import Canon.NumberTheory.ModularForms.ModularSymbols.Pairing

open Matrix CongruenceSubgroup
open scoped MatrixGroups

noncomputable section

namespace NT.Witnesses.NumberTheory.ModularForms.ModularSymbols.Pairing

/-- Every element of `SL(2, ℤ)` lies in `Γ₁(1)`. -/
theorem mem_gamma1_one (γ : SL(2, ℤ)) : γ ∈ Gamma1 1 :=
  (Gamma1_mem 1 γ).2 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Hermite reduction: an integer matrix of determinant `n > 0` is moved by `SL(2, ℤ)` on the
left to `(a b; 0 d)` with `a d = n`, `a > 0`, `0 ≤ b < d`. -/
theorem exists_sl_mul_eq_hermite (M : Matrix (Fin 2) (Fin 2) ℤ) (n : ℤ) (hn : 0 < n)
    (hM : M.det = n) : ∃ γ : SL(2, ℤ), ∃ a b d : ℤ,
      (γ : Matrix (Fin 2) (Fin 2) ℤ) * M = !![a, b; 0, d] ∧ 0 < a ∧ 0 ≤ b ∧ b < d ∧
        a * d = n := by
  obtain ⟨g, hgdef⟩ : ∃ g : ℤ, g = (Int.gcd (M 0 0) (M 1 0) : ℤ) := ⟨_, rfl⟩
  obtain ⟨x, y, hg⟩ : ∃ x y : ℤ, g = M 0 0 * x + M 1 0 * y :=
    ⟨_, _, hgdef.trans (Int.gcd_eq_gcd_ab _ _)⟩
  obtain ⟨a', ha'⟩ : g ∣ M 0 0 := hgdef ▸ Int.gcd_dvd_left _ _
  obtain ⟨c', hc'⟩ : g ∣ M 1 0 := hgdef ▸ Int.gcd_dvd_right _ _
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = n := by rw [← hM, det_fin_two]
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at ha' hc'
    rw [ha', hc'] at hdet
    omega
  have hxy : x * a' + y * c' = 1 := by
    apply mul_left_cancel₀ hg0
    calc g * (x * a' + y * c') = (g * a') * x + (g * c') * y := by ring
      _ = g * 1 := by rw [← ha', ← hc', ← hg, mul_one]
  let γ₁ : SL(2, ℤ) := ⟨!![x, y; -c', a'], by rw [det_fin_two_of]; linarith⟩
  set P := (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) * M with hP
  have hP00 : P 0 0 = g := by
    simp [hP, γ₁, Fin.sum_univ_two, vecMul, dotProduct, hg]; ring
  have hP10 : P 1 0 = 0 := by
    simp [hP, γ₁, Fin.sum_univ_two, vecMul, dotProduct]; rw [ha', hc']; ring
  have hPdet : P 0 0 * P 1 1 - P 0 1 * P 1 0 = n := by
    rw [← det_fin_two, hP, det_mul, hM, γ₁.2, one_mul]
  rw [hP00, hP10, mul_zero, sub_zero] at hPdet
  have hgpos : 0 < g := lt_of_le_of_ne (hgdef ▸ Int.natCast_nonneg _) (Ne.symm hg0)
  have hD : 0 < P 1 1 := pos_of_mul_pos_right (hPdet ▸ hn) hgpos.le
  let γ₂ : SL(2, ℤ) := ⟨!![1, -(P 0 1 / P 1 1); 0, 1], by rw [det_fin_two_of]; ring⟩
  have hmod := Int.emod_def (P 0 1) (P 1 1)
  refine ⟨γ₂ * γ₁, g, P 0 1 % P 1 1, P 1 1, ?_, hgpos, Int.emod_nonneg _ hD.ne',
    Int.emod_lt_of_pos _ hD, hPdet⟩
  change (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) * γ₁ * M = _
  rw [Matrix.mul_assoc, ← hP]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [γ₂, mul_apply, Fin.sum_univ_two, hP00, hP10, hmod]
  ring

/-- `(2 0; 0 1) ∈ GL(2, ℚ)`. -/
def repA : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1] (by norm_num)

/-- `(1 0; 0 2) ∈ GL(2, ℚ)`. -/
def repB : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, 2] (by norm_num)

/-- `(1 1; 0 2) ∈ GL(2, ℚ)`. -/
def repC : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 2] (by norm_num)

/-- The integer Hermite form `(a b; 0 d)` with `a d = 2`, `a > 0`, `0 ≤ b < d`, read in `ℚ`, is one
of the three representatives. -/
theorem hermite_two_mem (a b d : ℤ) (ha : 0 < a) (hb : 0 ≤ b) (hbd : b < d) (had : a * d = 2) :
    ∃ r ∈ ({repA, repB, repC} : Finset (GL (Fin 2) ℚ)),
      (!![a, b; 0, d] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) = r := by
  have hd : 0 < d := pos_of_mul_pos_right (had ▸ two_pos) ha.le
  have ha2 : a ≤ 2 := by nlinarith
  interval_cases a
  · have hd2 : d = 2 := by omega
    subst hd2
    interval_cases b
    · exact ⟨repB, by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp [repB]⟩
    · exact ⟨repC, by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp [repC]⟩
  · have hd1 : d = 1 := by omega
    subst hd1
    have hb0 : b = 0 := by omega
    subst hb0
    exact ⟨repA, by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp [repA]⟩

/-- Two of the representatives in one `SL(2, ℤ)`-orbit are equal. -/
theorem rep_eq_of_eq_mul {r₁ r₂ : GL (Fin 2) ℚ}
    (h₁ : r₁ ∈ ({repA, repB, repC} : Finset (GL (Fin 2) ℚ)))
    (h₂ : r₂ ∈ ({repA, repB, repC} : Finset (GL (Fin 2) ℚ))) (γ : SL(2, ℤ))
    (h : r₁ = SpecialLinearGroup.mapGL ℚ γ * r₂) : r₁ = r₂ := by
  have e : ∀ i j, (r₁ : Matrix (Fin 2) (Fin 2) ℚ) i j =
      ((SpecialLinearGroup.mapGL ℚ γ * r₂ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) i j :=
    fun i j => congrArg (fun g : GL (Fin 2) ℚ => (g : Matrix (Fin 2) (Fin 2) ℚ) i j) h
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;> try rfl
  all_goals
    simp [repA, repB, repC, SpecialLinearGroup.mapGL_coe_matrix, mul_apply,
      Fin.sum_univ_two] at e00 e01 e10 e11
    norm_cast at e00 e01 e10 e11
    omega

/-- Stein's `R_2` at level `1` (the classical `T_2` on `SL(2, ℤ)`): the representatives
`(2 0; 0 1)`, `(1 0; 0 2)`, `(1 1; 0 2)` of `Γ₁(1) \ Δ_2`, `Δ_2` the integer matrices of
determinant `2`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.5, unnumbered, p. 139 (with §8.3.1,
Lemma 8.7, p. 128). -/
def heckeRepsLevelOneTwo : Gamma1HeckeReps 1 2 where
  reps := {repA, repB, repC}
  subset := by
    intro r hr
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · refine ⟨!![2, 0; 0, 1], ⟨by simp [det_fin_two_of], Subsingleton.elim _ _,
        Subsingleton.elim _ _⟩, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [repA]
    · refine ⟨!![1, 0; 0, 2], ⟨by simp [det_fin_two_of], Subsingleton.elim _ _,
        Subsingleton.elim _ _⟩, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [repB]
    · refine ⟨!![1, 1; 0, 2], ⟨by simp [det_fin_two_of], Subsingleton.elim _ _,
        Subsingleton.elim _ _⟩, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [repC]
  existsUnique := by
    rintro δ ⟨M, ⟨hdet, -, -⟩, hδ⟩
    obtain ⟨γ, a, b, d, hγ, ha, hb, hbd, had⟩ :=
      exists_sl_mul_eq_hermite M 2 two_pos (by exact_mod_cast hdet)
    obtain ⟨r, hr, hrM⟩ := hermite_two_mem a b d ha hb hbd had
    have hγδ : SpecialLinearGroup.mapGL ℚ γ * δ = r := by
      apply Units.ext
      rw [Units.val_mul, SpecialLinearGroup.mapGL_coe_matrix, hδ, ← hrM, ← hγ]
      exact (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
    have hδr : δ = SpecialLinearGroup.mapGL ℚ γ⁻¹ * r := by
      rw [← hγδ, map_inv, inv_mul_cancel_left]
    refine ⟨r, ⟨hr, γ⁻¹, mem_gamma1_one _, hδr⟩, ?_⟩
    rintro r' ⟨hr', γ', -, hδr'⟩
    refine rep_eq_of_eq_mul hr' hr (γ'⁻¹ * γ⁻¹) ?_
    rw [map_mul, map_inv, mul_assoc, ← hδr, hδr', inv_mul_cancel_left]

end NT.Witnesses.NumberTheory.ModularForms.ModularSymbols.Pairing
