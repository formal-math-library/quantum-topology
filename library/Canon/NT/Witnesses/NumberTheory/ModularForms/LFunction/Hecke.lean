import Canon.NumberTheory.ModularForms.LFunction.Hecke

open scoped MatrixGroups

open Matrix

noncomputable section

namespace NT.Witnesses.NumberTheory.ModularForms.LFunction.Hecke

/-- The integer matrices of determinant `2`, as a subset of `GL₂(ℚ)`. -/
def detTwo : Set (GL (Fin 2) ℚ) :=
  {δ | ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.det = 2 ∧
    (δ : Matrix (Fin 2) (Fin 2) ℚ) = M.map (algebraMap ℤ ℚ)}

/-- `(1 0; 0 2) ∈ GL₂(ℚ)`. -/
def repA : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, 2] (by norm_num [det_fin_two_of])

/-- `(1 1; 0 2) ∈ GL₂(ℚ)`. -/
def repB : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 2] (by norm_num [det_fin_two_of])

/-- `(2 0; 0 1) ∈ GL₂(ℚ)`. -/
def repC : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1] (by norm_num [det_fin_two_of])

/-- For `ad - bc = 2` exactly one of the three parity conditions holds. -/
theorem parity_trichotomy (a b c d : ℤ) (h : a * d - b * c = 2) :
    ((2 ∣ b ∧ 2 ∣ d) ∧ ¬(2 ∣ b - a ∧ 2 ∣ d - c) ∧ ¬(2 ∣ a ∧ 2 ∣ c)) ∨
    (¬(2 ∣ b ∧ 2 ∣ d) ∧ (2 ∣ b - a ∧ 2 ∣ d - c) ∧ ¬(2 ∣ a ∧ 2 ∣ c)) ∨
    (¬(2 ∣ b ∧ 2 ∣ d) ∧ ¬(2 ∣ b - a ∧ 2 ∣ d - c) ∧ (2 ∣ a ∧ 2 ∣ c)) := by
  rcases Int.even_or_odd' a with ⟨p, rfl | rfl⟩ <;>
  rcases Int.even_or_odd' b with ⟨q, rfl | rfl⟩ <;>
  rcases Int.even_or_odd' c with ⟨r, rfl | rfl⟩ <;>
  rcases Int.even_or_odd' d with ⟨s, rfl | rfl⟩ <;>
  ring_nf at h <;> omega

/-- An element of `detTwo` is an integer matrix of determinant `2`. -/
theorem det_entries {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det = 2) :
    M 0 0 * M 1 1 - M 0 1 * M 1 0 = 2 := by
  rw [← hM, det_fin_two]

/-- The element `(a b; c d)` of `SL₂(ℤ)` for `ad - bc = 1`. -/
def slOf (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨!![a, b; c, d], by rw [det_fin_two_of]; exact h⟩

/-- The matrix of `slOf`. -/
@[simp]
theorem coe_slOf (a b c d : ℤ) (h : a * d - b * c = 1) :
    (slOf a b c d h : Matrix (Fin 2) (Fin 2) ℤ) = !![a, b; c, d] :=
  rfl

/-- The entries of `γ r` for `γ ∈ SL₂(ℤ)`. -/
theorem coe_mapGL_mul (γ : SL(2, ℤ)) (r : GL (Fin 2) ℚ) :
    ((SpecialLinearGroup.mapGL ℚ γ * r : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℚ) *
        (r : Matrix (Fin 2) (Fin 2) ℚ) :=
  rfl

/-- `M ∈ Γ (1 0; 0 2)` iff the second column of `M` is even. -/
theorem coset_repA_iff {δ : GL (Fin 2) ℚ} {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det = 2)
    (hδ : (δ : Matrix (Fin 2) (Fin 2) ℚ) = M.map (algebraMap ℤ ℚ)) :
    (∃ γ ∈ (⊤ : Subgroup SL(2, ℤ)), δ = SpecialLinearGroup.mapGL ℚ γ * repA) ↔
      (2 ∣ M 0 1 ∧ 2 ∣ M 1 1) := by
  constructor
  · rintro ⟨γ, -, rfl⟩
    rw [coe_mapGL_mul] at hδ
    have e01 := congrFun (congrFun hδ 0) 1
    have e11 := congrFun (congrFun hδ 1) 1
    simp [repA, Matrix.mul_apply, Fin.sum_univ_two] at e01 e11
    exact ⟨⟨γ 0 1, by exact_mod_cast e01.symm.trans (mul_comm _ _)⟩,
      ⟨γ 1 1, by exact_mod_cast e11.symm.trans (mul_comm _ _)⟩⟩
  · rintro ⟨⟨b, hb⟩, ⟨d, hd⟩⟩
    have h := det_entries hM
    refine ⟨slOf (M 0 0) b (M 1 0) d ?_, Subgroup.mem_top _, ?_⟩
    · rw [hb, hd] at h
      linarith
    · apply Units.ext
      rw [hδ]
      ext i j
      simp only [Units.val_mul, SpecialLinearGroup.mapGL_coe_matrix]
      fin_cases i <;> fin_cases j <;> simp [repA, Matrix.mul_apply,
        Fin.sum_univ_two, hb, hd] <;>
        ring

/-- `M ∈ Γ (1 1; 0 2)` iff the two columns of `M` are congruent mod `2`. -/
theorem coset_repB_iff {δ : GL (Fin 2) ℚ} {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det = 2)
    (hδ : (δ : Matrix (Fin 2) (Fin 2) ℚ) = M.map (algebraMap ℤ ℚ)) :
    (∃ γ ∈ (⊤ : Subgroup SL(2, ℤ)), δ = SpecialLinearGroup.mapGL ℚ γ * repB) ↔
      (2 ∣ M 0 1 - M 0 0 ∧ 2 ∣ M 1 1 - M 1 0) := by
  constructor
  · rintro ⟨γ, -, rfl⟩
    rw [coe_mapGL_mul] at hδ
    have e00 := congrFun (congrFun hδ 0) 0
    have e01 := congrFun (congrFun hδ 0) 1
    have e10 := congrFun (congrFun hδ 1) 0
    have e11 := congrFun (congrFun hδ 1) 1
    simp [repB, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
    have e00' : M 0 0 = γ 0 0 := by exact_mod_cast e00.symm
    have e01' : M 0 1 = γ 0 0 + γ 0 1 * 2 := by exact_mod_cast e01.symm
    have e10' : M 1 0 = γ 1 0 := by exact_mod_cast e10.symm
    have e11' : M 1 1 = γ 1 0 + γ 1 1 * 2 := by exact_mod_cast e11.symm
    exact ⟨⟨γ 0 1, by rw [e00', e01']; ring⟩, ⟨γ 1 1, by rw [e10', e11']; ring⟩⟩
  · rintro ⟨⟨b, hb⟩, ⟨d, hd⟩⟩
    have h := det_entries hM
    have hb' : M 0 1 = M 0 0 + 2 * b := by linarith
    have hd' : M 1 1 = M 1 0 + 2 * d := by linarith
    refine ⟨slOf (M 0 0) b (M 1 0) d ?_, Subgroup.mem_top _, ?_⟩
    · rw [hb', hd'] at h
      linarith
    · apply Units.ext
      rw [hδ]
      ext i j
      simp only [Units.val_mul, SpecialLinearGroup.mapGL_coe_matrix]
      fin_cases i <;> fin_cases j <;> simp [repB, Matrix.mul_apply,
        Fin.sum_univ_two, hb', hd'] <;>
        ring

/-- `M ∈ Γ (2 0; 0 1)` iff the first column of `M` is even. -/
theorem coset_repC_iff {δ : GL (Fin 2) ℚ} {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det = 2)
    (hδ : (δ : Matrix (Fin 2) (Fin 2) ℚ) = M.map (algebraMap ℤ ℚ)) :
    (∃ γ ∈ (⊤ : Subgroup SL(2, ℤ)), δ = SpecialLinearGroup.mapGL ℚ γ * repC) ↔
      (2 ∣ M 0 0 ∧ 2 ∣ M 1 0) := by
  constructor
  · rintro ⟨γ, -, rfl⟩
    rw [coe_mapGL_mul] at hδ
    have e00 := congrFun (congrFun hδ 0) 0
    have e10 := congrFun (congrFun hδ 1) 0
    simp [repC, Matrix.mul_apply, Fin.sum_univ_two] at e00 e10
    exact ⟨⟨γ 0 0, by exact_mod_cast e00.symm.trans (mul_comm _ _)⟩,
      ⟨γ 1 0, by exact_mod_cast e10.symm.trans (mul_comm _ _)⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
    have h := det_entries hM
    refine ⟨slOf a (M 0 1) c (M 1 1) ?_, Subgroup.mem_top _, ?_⟩
    · rw [ha, hc] at h
      linarith
    · apply Units.ext
      rw [hδ]
      ext i j
      simp only [Units.val_mul, SpecialLinearGroup.mapGL_coe_matrix]
      fin_cases i <;> fin_cases j <;> simp [repC, Matrix.mul_apply,
        Fin.sum_univ_two, ha, hc] <;>
        ring

/-- The system of representatives `X₂` of `SL₂(ℤ) \ {M ∈ M₂(ℤ) : det M = 2}`, the index set of
the level-one Hecke operator `T₂`.
See more: Stein, *Modular Forms: A Computational Approach*, §2.4, p. 22, and Remark 8.20, p. 139. -/
def heckeCosetRepsTwo : ModularForm.HeckeCosetReps ⊤ detTwo where
  reps := {repA, repB, repC}
  subset := by
    intro r hr
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨!![1, 0; 0, 2], by simp [det_fin_two_of], by
        ext i j; fin_cases i <;> fin_cases j <;> simp [repA]⟩
    · exact ⟨!![1, 1; 0, 2], by simp [det_fin_two_of], by
        ext i j; fin_cases i <;> fin_cases j <;> simp [repB]⟩
    · exact ⟨!![2, 0; 0, 1], by simp [det_fin_two_of], by
        ext i j; fin_cases i <;> fin_cases j <;> simp [repC]⟩
  det_pos := by
    rintro δ ⟨M, hM, hδ⟩
    have e := RingHom.map_det (algebraMap ℤ ℚ) M
    rw [RingHom.mapMatrix_apply] at e
    rw [hδ, ← e, hM]
    norm_num
  mapGL_mul_mem := by
    rintro γ - δ ⟨M, hM, hδ⟩
    refine ⟨(γ : Matrix (Fin 2) (Fin 2) ℤ) * M, by rw [det_mul, γ.2, hM, one_mul], ?_⟩
    rw [coe_mapGL_mul, hδ, Matrix.map_mul]
  mul_mapGL_mem := by
    rintro γ - δ ⟨M, hM, hδ⟩
    refine ⟨M * (γ : Matrix (Fin 2) (Fin 2) ℤ), by rw [det_mul, γ.2, hM, mul_one], ?_⟩
    rw [Units.val_mul, hδ, SpecialLinearGroup.mapGL_coe_matrix, Matrix.map_mul]
    rfl
  existsUnique := by
    rintro δ ⟨M, hM, hδ⟩
    have hA := coset_repA_iff hM hδ
    have hB := coset_repB_iff hM hδ
    have hC := coset_repC_iff hM hδ
    have mem : ∀ r, r ∈ ({repA, repB, repC} : Finset (GL (Fin 2) ℚ)) ↔
        r = repA ∨ r = repB ∨ r = repC := by
      intro r; simp
    rcases parity_trichotomy _ _ _ _ (det_entries hM) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩
    · refine ⟨repA, ⟨(mem _).2 (Or.inl rfl), hA.2 h1⟩, ?_⟩
      rintro r ⟨hr, hγ⟩
      rcases (mem r).1 hr with rfl | rfl | rfl
      · rfl
      · exact absurd (hB.1 hγ) h2
      · exact absurd (hC.1 hγ) h3
    · refine ⟨repB, ⟨(mem _).2 (Or.inr (Or.inl rfl)), hB.2 h2⟩, ?_⟩
      rintro r ⟨hr, hγ⟩
      rcases (mem r).1 hr with rfl | rfl | rfl
      · exact absurd (hA.1 hγ) h1
      · rfl
      · exact absurd (hC.1 hγ) h3
    · refine ⟨repC, ⟨(mem _).2 (Or.inr (Or.inr rfl)), hC.2 h3⟩, ?_⟩
      rintro r ⟨hr, hγ⟩
      rcases (mem r).1 hr with rfl | rfl | rfl
      · exact absurd (hA.1 hγ) h1
      · exact absurd (hB.1 hγ) h2
      · rfl

end NT.Witnesses.NumberTheory.ModularForms.LFunction.Hecke
