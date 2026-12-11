import Mathlib

open Matrix Complex
open scoped ComplexConjugate

def wishpool_target_prop : Prop :=
  let hofstadterBloch : ℝ → ℝ → ℝ → Matrix (Fin 4) (Fin 4) ℂ :=
    fun k₁ k₂ m =>
      let d : ℂ := ((2 + m : ℝ) : ℂ);
      -!![d, 1 - I * exp (2 * I * k₁), 1 - I * exp (2 * I * k₂), 0;
          1 + I * exp (-2 * I * k₁), 0, 0, -I + exp (2 * I * k₂);
          1 + I * exp (-2 * I * k₂), 0, 0, 1 + I * exp (2 * I * k₁);
          0, I + exp (-2 * I * k₂), 1 - I * exp (-2 * I * k₁), -d]
  let phaseConj : ∀ k : ℝ, conj (exp (2 * I * k)) = exp (-(2 * I * k)) :=
    fun k => by
      simpa only [map_mul, map_ofNat, conj_I, conj_ofReal, mul_neg, neg_mul]
        using (Complex.exp_conj (2 * I * k)).symm
  let phaseConjNeg : ∀ k : ℝ, conj (exp (-(2 * I * k))) = exp (2 * I * k) :=
    fun k => by
      rw [← phaseConj k, conj_conj]
  let hofstadterHermitian :
      ∀ k₁ k₂ m : ℝ, (hofstadterBloch k₁ k₂ m).IsHermitian :=
    fun k₁ k₂ m => by
      change (hofstadterBloch k₁ k₂ m)ᴴ = hofstadterBloch k₁ k₂ m
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hofstadterBloch, Matrix.conjTranspose_apply, phaseConj k₁,
          phaseConj k₂, phaseConjNeg k₁, phaseConjNeg k₂, neg_mul] <;> ring
  let hofstadterBand : ℝ → ℝ → ℝ → Fin 4 → ℝ :=
    fun k₁ k₂ m j => (hofstadterHermitian k₁ k₂ m).eigenvalues₀ j.rev
  let fermiEnergy : ℝ :=
    hofstadterBand (Real.pi / 4) (Real.pi / 4) 0 2
  let fermiPoint : ℝ → ℝ → Prop :=
    fun k₁ k₂ =>
      ∃ n₁ n₂ : ℤ,
        k₁ = Real.pi / 4 + Real.pi * (n₁ : ℝ) ∧
          k₂ = Real.pi / 4 + Real.pi * (n₂ : ℝ)
  ∀ k₁ k₂ : ℝ,
    (hofstadterBand k₁ k₂ 0 2 = fermiEnergy ↔ fermiPoint k₁ k₂) ∧
      (hofstadterBand k₁ k₂ 0 3 = fermiEnergy ↔ fermiPoint k₁ k₂)
