import Target

open Matrix Complex

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    pow_zero, pow_one, pow_two, one_mul, neg_one_mul]
  have h1 : (Fin.succAbove (1 : Fin 4) 0 : Fin 4) = 0 := by decide
  have h2 : (Fin.succAbove (1 : Fin 4) 1 : Fin 4) = 2 := by decide
  have h3 : (Fin.succAbove (1 : Fin 4) 2 : Fin 4) = 3 := by decide
  have h4 : (Fin.succAbove (2 : Fin 4) 0 : Fin 4) = 0 := by decide
  have h5 : (Fin.succAbove (2 : Fin 4) 1 : Fin 4) = 1 := by decide
  have h6 : (Fin.succAbove (2 : Fin 4) 2 : Fin 4) = 3 := by decide
  have h7 : (Fin.succAbove (3 : Fin 4) 0 : Fin 4) = 0 := by decide
  have h8 : (Fin.succAbove (3 : Fin 4) 1 : Fin 4) = 1 := by decide
  have h9 : (Fin.succAbove (3 : Fin 4) 2 : Fin 4) = 2 := by decide
  have h10 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := by decide
  have h11 : ((3 : Fin 4) : ℕ) = 3 := by decide
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  ring

private noncomputable def hofBloch (k₁ k₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  -!![((2 + 0 : ℝ) : ℂ), 1 - I * exp (2 * I * k₁), 1 - I * exp (2 * I * k₂), 0;
      1 + I * exp (-2 * I * k₁), 0, 0, -I + exp (2 * I * k₂);
      1 + I * exp (-2 * I * k₂), 0, 0, 1 + I * exp (2 * I * k₁);
      0, I + exp (-2 * I * k₂), 1 - I * exp (-2 * I * k₁), -((2 + 0 : ℝ) : ℂ)]

private lemma exp_two_I (k : ℝ) :
    exp (2 * I * (k : ℂ)) = (Real.cos (2 * k) : ℂ) + (Real.sin (2 * k) : ℂ) * I := by
  have h := Complex.exp_mul_I ((2 * k : ℝ) : ℂ)
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  have harg : ((2 * k : ℝ) : ℂ) * I = 2 * I * (k : ℂ) := by push_cast; ring
  rw [harg] at h
  exact h

private lemma exp_neg_two_I (k : ℝ) :
    exp (-2 * I * (k : ℂ)) = (Real.cos (2 * k) : ℂ) - (Real.sin (2 * k) : ℂ) * I := by
  have h := Complex.exp_mul_I ((-(2 * k) : ℝ) : ℂ)
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg] at h
  have harg : ((-(2 * k) : ℝ) : ℂ) * I = -2 * I * (k : ℂ) := by push_cast; ring
  rw [harg, Complex.ofReal_neg] at h
  linear_combination h

private lemma poly_ident (c₁ s₁ c₂ s₂ μ : ℂ) (hc1 : c₁ ^ 2 + s₁ ^ 2 = 1)
    (hc2 : c₂ ^ 2 + s₂ ^ 2 = 1) :
    let e1 := c₁ + s₁ * I
    let e1n := c₁ - s₁ * I
    let e2 := c₂ + s₂ * I
    let e2n := c₂ - s₂ * I
    let m00 := -(2 : ℂ) - μ
    let m01 := -(1 - I * e1)
    let m02 := -(1 - I * e2)
    let m10 := -(1 + I * e1n)
    let m11 := -μ
    let m13 := -(-I + e2)
    let m20 := -(1 + I * e2n)
    let m22 := -μ
    let m23 := -(1 + I * e1)
    let m31 := -(I + e2n)
    let m32 := -(1 - I * e1n)
    let m33 := (2 : ℂ) - μ
    m00 * (m11 * (m22 * m33 - m23 * m32) + m13 * (-m22 * m31)) -
    m01 * (m10 * (m22 * m33 - m23 * m32) + m13 * (m20 * m32)) +
    m02 * (m10 * (-m23 * m31) - m11 * (m20 * m33) + m13 * (m20 * m31)) =
    μ ^ 4 - 12 * μ ^ 2 + 8 * (s₁ + s₂) * μ - 4 * s₁ ^ 2 - 4 * s₂ ^ 2 + 8 := by
  dsimp only
  have hc1' : c₁ ^ 2 = 1 - s₁ ^ 2 := by linear_combination hc1
  have hc2' : c₂ ^ 2 = 1 - s₂ ^ 2 := by linear_combination hc2
  have hc14 : c₁ ^ 4 = (1 - s₁ ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hc1']
  have hc24 : c₂ ^ 4 = (1 - s₂ ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hc2']
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI4 : (I : ℂ) ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hI2]; norm_num
  have hI6 : (I : ℂ) ^ 6 = -1 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hI2]; norm_num
  have hI8 : (I : ℂ) ^ 8 = 1 := by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, hI2]; norm_num
  ring_nf
  simp only [hI2, hI4, hI6, hI8, hc1', hc2', hc14, hc24]
  ring

private lemma hofBloch_det_sub_smul (k₁ k₂ μ : ℝ) :
    (hofBloch k₁ k₂ - (μ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det =
      ((μ ^ 4 - 12 * μ ^ 2 + 8 * (Real.sin (2 * k₁) + Real.sin (2 * k₂)) * μ -
        4 * Real.sin (2 * k₁) ^ 2 - 4 * Real.sin (2 * k₂) ^ 2 + 8 : ℝ) : ℂ) := by
  rw [det_fin_four]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hofBloch,
    Matrix.neg_apply, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    smul_eq_mul, mul_one, mul_zero, add_zero, sub_zero, Complex.ofReal_ofNat]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.head_cons, Matrix.tail_cons,
    Matrix.empty_val', Matrix.head_fin_const, Fin.isValue,
    mul_zero, zero_mul, add_zero, sub_zero, zero_sub, neg_zero, neg_neg,
    exp_two_I, exp_neg_two_I]
  have hc1 : (Real.cos (2 * k₁) : ℂ) ^ 2 + (Real.sin (2 * k₁) : ℂ) ^ 2 = 1 := by
    have h := Real.cos_sq_add_sin_sq (2 * k₁)
    exact_mod_cast h
  have hc2 : (Real.cos (2 * k₂) : ℂ) ^ 2 + (Real.sin (2 * k₂) : ℂ) ^ 2 = 1 := by
    have h := Real.cos_sq_add_sin_sq (2 * k₂)
    exact_mod_cast h
  have hid := poly_ident (Real.cos (2 * k₁) : ℂ) (Real.sin (2 * k₁) : ℂ)
    (Real.cos (2 * k₂) : ℂ) (Real.sin (2 * k₂) : ℂ) (μ : ℂ) hc1 hc2
  dsimp only at hid
  have hrhs : ((μ ^ 4 - 12 * μ ^ 2 + 8 * (Real.sin (2 * k₁) + Real.sin (2 * k₂)) * μ -
      4 * Real.sin (2 * k₁) ^ 2 - 4 * Real.sin (2 * k₂) ^ 2 + 8 : ℝ) : ℂ) =
      (μ : ℂ) ^ 4 - 12 * (μ : ℂ) ^ 2 +
        8 * ((Real.sin (2 * k₁) : ℂ) + (Real.sin (2 * k₂) : ℂ)) * (μ : ℂ) -
        4 * (Real.sin (2 * k₁) : ℂ) ^ 2 - 4 * (Real.sin (2 * k₂) : ℂ) ^ 2 + 8 := by
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
  rw [hrhs, ← hid]
  ring

private lemma isHermitian_det_sub_smul_fin4
    {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.IsHermitian) (μ : ℝ) :
    (A - (μ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det =
      ∏ i : Fin 4, ((hA.eigenvalues₀ i : ℂ) - (μ : ℂ)) := by
  have hspec := hA.spectral_theorem
  set U : Matrix (Fin 4) (Fin 4) ℂ := (hA.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ)
  have hU_mem := hA.eigenvectorUnitary.2
  have hUU : U * star U = 1 := hU_mem.2
  have hA_eq : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hspec
  have hdiag_const : Matrix.diagonal (fun _ : Fin 4 => (μ : ℂ)) = (μ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hsub : A - (μ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) =
      U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ) - (μ : ℂ)) * star U := by
    conv_lhs => rw [hA_eq]
    have h1 : (μ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) =
        U * Matrix.diagonal (fun _ : Fin 4 => (μ : ℂ)) * star U := by
      rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
    rfl
  rw [hsub, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUU,
    Matrix.det_one, one_mul, Matrix.det_diagonal]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin 4)).symm _ _
    (fun i => by simp [Matrix.IsHermitian.eigenvalues]; rfl)

private lemma eigenvalues₀_at_fermi (k₁ k₂ : ℝ) (hA : (hofBloch k₁ k₂).IsHermitian)
    (hs1 : Real.sin (2 * k₁) = 1) (hs2 : Real.sin (2 * k₂) = 1) :
    hA.eigenvalues₀ 0 = 2 ∧ hA.eigenvalues₀ 1 = 2 := by
  have hdet : ∀ μ : ℝ,
      ∏ i : Fin 4, (hA.eigenvalues₀ i - μ) = μ * (μ + 4) * (μ - 2) ^ 2 := by
    intro μ
    have hc := isHermitian_det_sub_smul_fin4 hA μ
    rw [hofBloch_det_sub_smul, hs1, hs2] at hc
    have hc' : ((∏ i : Fin 4, (hA.eigenvalues₀ i - μ) : ℝ) : ℂ) =
        ((μ * (μ + 4) * (μ - 2) ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_prod, Complex.ofReal_sub]
      rw [← hc]
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_ofNat, Complex.ofReal_one]
      ring
    exact_mod_cast hc'
  have hmem : ∀ i : Fin 4, hA.eigenvalues₀ i = 0 ∨ hA.eigenvalues₀ i = -4 ∨ hA.eigenvalues₀ i = 2 := by
    intro i
    have hi := hdet (hA.eigenvalues₀ i)
    have hzero : ∏ j : Fin 4, (hA.eigenvalues₀ j - hA.eigenvalues₀ i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [hzero] at hi
    have hmul : hA.eigenvalues₀ i * (hA.eigenvalues₀ i + 4) * (hA.eigenvalues₀ i - 2) ^ 2 = 0 := hi.symm
    rcases mul_eq_zero.mp hmul with h1 | h2
    · rcases mul_eq_zero.mp h1 with h0 | h4
      · exact Or.inl h0
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by nlinarith))
  have hant1 : hA.eigenvalues₀ (3 : Fin 4) ≤ hA.eigenvalues₀ (2 : Fin 4) :=
    hA.eigenvalues₀_antitone (by decide : (2 : Fin 4) ≤ 3)
  have hant2 : hA.eigenvalues₀ (2 : Fin 4) ≤ hA.eigenvalues₀ (1 : Fin 4) :=
    hA.eigenvalues₀_antitone (by decide : (1 : Fin 4) ≤ 2)
  have hant3 : hA.eigenvalues₀ (1 : Fin 4) ≤ hA.eigenvalues₀ (0 : Fin 4) :=
    hA.eigenvalues₀_antitone (by decide : (0 : Fin 4) ≤ 1)
  have h1 := hdet 1
  have hm1 := hdet (-1)
  simp only [Fin.prod_univ_four] at h1 hm1
  rcases hmem 0 with h0 | h0 | h0 <;>
  rcases hmem 1 with h1' | h1' | h1' <;>
  rcases hmem 2 with h2 | h2 | h2 <;>
  rcases hmem 3 with h3 | h3 | h3
  all_goals
    first
    | exact ⟨h0, h1'⟩
    | (exfalso; linarith [h0, h1', h2, h3, hant1, hant2, hant3])
    | (exfalso; rw [h0, h1', h2, h3] at h1; norm_num at h1; done)
    | (exfalso; rw [h0, h1', h2, h3] at hm1; norm_num at hm1)

private lemma sin_two_eq_one_iff (k : ℝ) :
    Real.sin (2 * k) = 1 ↔ ∃ n : ℤ, k = Real.pi / 4 + Real.pi * (n : ℝ) := by
  rw [Real.sin_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by linarith⟩

theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  intro k₁ k₂
  have hfermi_eq :
      ∀ (hH : (hofBloch (Real.pi / 4) (Real.pi / 4)).IsHermitian),
        hH.eigenvalues₀ (2 : Fin 4).rev = 2 := by
    intro hH
    have hs : Real.sin (2 * (Real.pi / 4)) = 1 := by
      have harg : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
      rw [harg, Real.sin_pi_div_two]
    exact (eigenvalues₀_at_fermi (Real.pi / 4) (Real.pi / 4) hH hs hs).2
  have hdet2 : (hofBloch k₁ k₂ - ((2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det =
      ((-4 * ((Real.sin (2 * k₁) - 2) ^ 2 + (Real.sin (2 * k₂) - 2) ^ 2 - 2) : ℝ) : ℂ) := by
    rw [hofBloch_det_sub_smul]
    congr 1
    ring
  have hzero_iff : ∀ (hH : (hofBloch k₁ k₂).IsHermitian) (j : Fin 4),
      hH.eigenvalues₀ j = 2 →
        Real.sin (2 * k₁) = 1 ∧ Real.sin (2 * k₂) = 1 := by
    intro hH j hj
    have hc := isHermitian_det_sub_smul_fin4 hH 2
    have hprod0 : ∏ i : Fin 4, ((hH.eigenvalues₀ i : ℂ) - ((2 : ℝ) : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj]; ring)
    rw [hprod0, hdet2] at hc
    have hr : -4 * ((Real.sin (2 * k₁) - 2) ^ 2 + (Real.sin (2 * k₂) - 2) ^ 2 - 2) = 0 := by
      exact_mod_cast hc
    have hs1_le : Real.sin (2 * k₁) ≤ 1 := Real.sin_le_one _
    have hs2_le : Real.sin (2 * k₂) ≤ 1 := Real.sin_le_one _
    have hsq1 : 1 ≤ (2 - Real.sin (2 * k₁)) ^ 2 := by nlinarith
    have hsq2 : 1 ≤ (2 - Real.sin (2 * k₂)) ^ 2 := by nlinarith
    constructor <;> nlinarith
  have hband : ∀ (hH : (hofBloch k₁ k₂).IsHermitian)
      (hH0 : (hofBloch (Real.pi / 4) (Real.pi / 4)).IsHermitian),
      (hH.eigenvalues₀ (2 : Fin 4).rev = hH0.eigenvalues₀ (2 : Fin 4).rev ↔
        ∃ n₁ n₂ : ℤ, k₁ = Real.pi / 4 + Real.pi * (n₁ : ℝ) ∧
          k₂ = Real.pi / 4 + Real.pi * (n₂ : ℝ)) ∧
      (hH.eigenvalues₀ (3 : Fin 4).rev = hH0.eigenvalues₀ (2 : Fin 4).rev ↔
        ∃ n₁ n₂ : ℤ, k₁ = Real.pi / 4 + Real.pi * (n₁ : ℝ) ∧
          k₂ = Real.pi / 4 + Real.pi * (n₂ : ℝ)) := by
    intro hH hH0
    rw [hfermi_eq hH0]
    constructor
    · constructor
      · intro h
        have ⟨hs1, hs2⟩ := hzero_iff hH (2 : Fin 4).rev h
        obtain ⟨n₁, hn₁⟩ := (sin_two_eq_one_iff k₁).mp hs1
        obtain ⟨n₂, hn₂⟩ := (sin_two_eq_one_iff k₂).mp hs2
        exact ⟨n₁, n₂, hn₁, hn₂⟩
      · rintro ⟨n₁, n₂, hn₁, hn₂⟩
        have hs1 := (sin_two_eq_one_iff k₁).mpr ⟨n₁, hn₁⟩
        have hs2 := (sin_two_eq_one_iff k₂).mpr ⟨n₂, hn₂⟩
        exact (eigenvalues₀_at_fermi k₁ k₂ hH hs1 hs2).2
    · constructor
      · intro h
        have ⟨hs1, hs2⟩ := hzero_iff hH (3 : Fin 4).rev h
        obtain ⟨n₁, hn₁⟩ := (sin_two_eq_one_iff k₁).mp hs1
        obtain ⟨n₂, hn₂⟩ := (sin_two_eq_one_iff k₂).mp hs2
        exact ⟨n₁, n₂, hn₁, hn₂⟩
      · rintro ⟨n₁, n₂, hn₁, hn₂⟩
        have hs1 := (sin_two_eq_one_iff k₁).mpr ⟨n₁, hn₁⟩
        have hs2 := (sin_two_eq_one_iff k₂).mpr ⟨n₂, hn₂⟩
        exact (eigenvalues₀_at_fermi k₁ k₂ hH hs1 hs2).1
  exact hband _ _
