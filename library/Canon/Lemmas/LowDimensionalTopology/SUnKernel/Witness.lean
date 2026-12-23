/-
Points of the family at which the test polynomials are non-zero.
-/
import Canon.Lemmas.LowDimensionalTopology.SUnKernel.Family
import Canon.Lemmas.LowDimensionalTopology.SUnKernel.PairPolynomial

/-!
# Non-degenerate members of the family

For an element of the free group of the handles that is not a power of the relator some member of
the family has a non-zero trace of the squared bracket of the relator and the element: a generic
representation in `SL(2, ℂ)`, put in block form.  Some rational member has a cyclic test matrix.

## Main results

* `LowDimensionalTopology.SUnKernel.exists_commTrace_ne_zero`
* `LowDimensionalTopology.SUnKernel.exists_cycDet_ne_zero`
-/

open Matrix Port.SurfaceWord Port.CharacterVariety.HandlebodyDensity
  Port.CharacterVariety.CharacterRigidity
open scoped MatrixGroups commutatorElement

noncomputable section

namespace LowDimensionalTopology.SUnKernel

/-- A free group representation in `SL(2, ℂ)` in general position for a given element. -/
theorem exists_sl2_generic {p : ℕ} {x : FreeGroup (Fin (p + 1) × Fin 2)}
    (hx : x ∉ Subgroup.zpowers (orientableWord (p + 1))) :
    ∃ σ : FreeGroup (Fin (p + 1) × Fin 2) →* SL(2, ℂ),
      sTr ⁅σ (orientableWord (p + 1)), σ x⁆ ≠ 2 ∧ sTr (σ (.of (0, 0))) ^ 2 ≠ 4 ∧
        sTr (σ (.of (0, 1))) ≠ 0 := by
  obtain ⟨ρ, hρ⟩ := exists_genericPoint (g := p + 1 + 1) (by omega)
  have key : ∀ y, sTr (ρ (otherHandles (p + 1) y)) = 2 →
      ∀ σ : FreeGroup (Fin (p + 1) × Fin 2) →* SL(2, ℂ), sTr (σ y) = 2 := fun y hy σ => by
    obtain ⟨σ', hσ'⟩ := exists_extend_otherHandles σ
    rw [← hσ']
    exact hρ.sTr_eq_two σ' hy
  set mark : Fin (p + 1) × Fin 2 → FreeGroup (Fin (p + 1) × Fin 2) →* SL(2, ℂ) := fun i =>
    diag.comp (FreeGroup.lift fun q => if q = i then twoUnit else 1)
  have hmark : ∀ i, mark i (.of i) = diag twoUnit := fun i => by simp [mark]
  refine ⟨ρ.comp (otherHandles (p + 1)), fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨ι, hι⟩ := exists_injective_freeGroup (Fin (p + 1) × Fin 2)
    have h2 := key ⁅orientableWord (p + 1), x⁆
      (by rw [map_commutatorElement, map_commutatorElement]; exact h)
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ)).comp ι)
    rw [MonoidHom.comp_apply, sTr_map, map_commutatorElement] at h2
    have h3 : sTr ⁅ι (orientableWord (p + 1)), ι x⁆ = 2 := by
      apply Int.cast_injective (α := ℂ)
      simpa using h2
    have hc : Commute x (orientableWord (p + 1)) := by
      apply hι
      rw [map_mul, map_mul]
      exact (commute_of_sTr_commutator h3).symm
    exact hx (orientableWord_centralizer (by omega) hc)
  · simp only [MonoidHom.comp_apply] at h
    have h2 := key (.of (0, 0) * .of (0, 0))
      (by rw [map_mul, map_mul, sTr_mul_self, h]; norm_num) (mark (0, 0))
    rw [map_mul, hmark, sTr_mul_self, sTr_diag] at h2
    norm_num at h2
  · simp only [MonoidHom.comp_apply] at h
    have h2 := key (.of (0, 1) * .of (0, 1) * (.of (0, 1) * .of (0, 1)))
      (by rw [map_mul, map_mul, map_mul, map_mul, sTr_mul_self, sTr_mul_self, h]; norm_num)
      (mark (0, 1))
    rw [map_mul, map_mul, hmark, sTr_mul_self, sTr_mul_self, sTr_diag] at h2
    norm_num at h2

/-- The trace of the squared bracket in `SL₂` is twice the trace of the commutator less two. -/
theorem commTrace_coe {R : Type*} [CommRing R] (A B : SL(2, R)) :
    commTrace A.1 B.1 = 2 * (sTr ⁅A, B⁆ - 2) := by
  have h : commTrace A.1 B.1 = -2 * (A.1 * B.1 - B.1 * A.1).det := by
    simp [commTrace, Ring.lie_def, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
    ring
  have h2 : A.1 * B.1 - B.1 * A.1 = (⁅A, B⁆.1 - 1) * (B * A : SL(2, R)).1 := by
    rw [sub_mul, one_mul, ← Matrix.SpecialLinearGroup.coe_mul, commutatorElement_def]
    congr 1
    rw [← Matrix.SpecialLinearGroup.coe_mul, show A * B * A⁻¹ * B⁻¹ * (B * A) = A * B by group]
  rw [h, h2, Matrix.det_mul, (B * A).2, mul_one, Matrix.det_fin_two, sTr_eq]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by
    decide), Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
  linear_combination -2 * det_eq ⁅A, B⁆

section Block

variable (q : ℕ) {R : Type*} [CommRing R]

/-- The first two indices and the others. -/
def blockIndex : Fin 2 ⊕ Fin q ≃ Fin (q + 1 + 1) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- A `2 × 2` matrix in the first block, the identity elsewhere. -/
def blockHom : Matrix (Fin 2) (Fin 2) R →* Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) R where
  toFun A := (fromBlocks A 0 0 1).submatrix (blockIndex q).symm (blockIndex q).symm
  map_one' := by simp [fromBlocks_one, submatrix_one_equiv]
  map_mul' A B := by
    rw [submatrix_mul_equiv, fromBlocks_multiply]
    simp

/-- The block of a diagonal matrix is diagonal. -/
theorem blockHom_diagonal (d : Fin 2 → R) :
    blockHom q (diagonal d) =
      diagonal fun i => Sum.elim d 1 ((blockIndex q).symm i) := by
  rw [blockHom, MonoidHom.coe_mk, OneHom.coe_mk, ← diagonal_one (n := Fin q), fromBlocks_diagonal,
    submatrix_diagonal_equiv]
  rfl

/-- The block preserves the trace of squared brackets. -/
theorem commTrace_blockHom (A B : Matrix (Fin 2) (Fin 2) R) :
    commTrace (blockHom q A) (blockHom q B) = commTrace A B := by
  have hsub : ∀ M N : Matrix (Fin 2 ⊕ Fin q) (Fin 2 ⊕ Fin q) R,
      M.submatrix (blockIndex q).symm (blockIndex q).symm -
        N.submatrix (blockIndex q).symm (blockIndex q).symm =
      (M - N).submatrix (blockIndex q).symm (blockIndex q).symm := fun M N => rfl
  simp only [commTrace, Ring.lie_def, blockHom, MonoidHom.coe_mk, OneHom.coe_mk,
    submatrix_mul_equiv, fromBlocks_multiply, hsub]
  rw [show ∀ M : Matrix (Fin 2 ⊕ Fin q) (Fin 2 ⊕ Fin q) R,
      Matrix.trace (M.submatrix (blockIndex q).symm (blockIndex q).symm) = Matrix.trace M from
        fun M => by
    simp only [Matrix.trace, diag_apply, submatrix_apply]
    exact (blockIndex q).symm.sum_comp (fun i => M i i), sub_eq_add_neg, fromBlocks_neg,
    fromBlocks_add, fromBlocks_multiply]
  simp [Matrix.trace, Fintype.sum_sum_type, sub_eq_add_neg]

/-- The position of the first two indices. -/
theorem blockIndex_inl (i : Fin 2) : (blockIndex q (Sum.inl i) : ℕ) = i := by
  simp [blockIndex]

/-- The determinant of a block. -/
theorem det_blockHom (A : Matrix (Fin 2) (Fin 2) R) : (blockHom q A).det = A.det := by
  simp [blockHom, det_submatrix_equiv_self]

end Block

/-- Some member of the family over `ℂ` has a non-zero trace of the squared bracket of the relator
and of a given element outside its powers. -/
theorem exists_commTrace_ne_zero (q : ℕ) {p : ℕ} {x : FreeGroup (Fin (p + 1) × Fin 2)}
    (hx : x ∉ Subgroup.zpowers (orientableWord (p + 1))) :
    ∃ (v : FamilyVar (q + 1) p → ℂ) (w : Fin (q + 1) → ℂ),
      commTrace (adjWord (familyTuple v w) (orientableWord (p + 1)))
        (adjWord (familyTuple v w) x) ≠ 0 := by
  obtain ⟨σ₀, hσ, ha, hb⟩ := exists_sl2_generic hx
  obtain ⟨h₀, μ₀, hμ₀⟩ := exists_eq_conj_diag ha
  let J : SL(2, ℂ) := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩
  obtain ⟨h, μ, hμ, hb00⟩ : ∃ (h : SL(2, ℂ)) (μ : ℂˣ), σ₀ (.of (0, 0)) = h * diag μ * h⁻¹ ∧
      (h⁻¹ * σ₀ (.of (0, 1)) * h).1 0 0 ≠ 0 := by
    by_cases e : (h₀⁻¹ * σ₀ (.of (0, 1)) * h₀).1 0 0 = 0
    · refine ⟨h₀ * J, μ₀⁻¹, ?_, ?_⟩
      · rw [hμ₀]
        have hJ : J * diag μ₀⁻¹ * J⁻¹ = diag μ₀ := by
          rw [mul_inv_eq_iff_eq_mul]
          ext i j
          rw [mul_entry, mul_entry, coe_diag, coe_diag]
          fin_cases i <;> fin_cases j <;> simp [J]
        rw [← hJ]; group
      · have ht : sTr (h₀⁻¹ * σ₀ (.of (0, 1)) * h₀) = sTr (σ₀ (.of (0, 1))) := by
          simpa using sTr_conj h₀⁻¹ (σ₀ (.of (0, 1)))
        rw [sTr_eq, e, zero_add] at ht
        rw [show (h₀ * J)⁻¹ * σ₀ (.of (0, 1)) * (h₀ * J) =
          J⁻¹ * (h₀⁻¹ * σ₀ (.of (0, 1)) * h₀) * J by group]
        generalize h₀⁻¹ * σ₀ (.of (0, 1)) * h₀ = N at ht
        have hJ : (J⁻¹ : SL(2, ℂ)).1 = !![0, -1; 1, 0] := by
          rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
          ext i j; fin_cases i <;> fin_cases j <;> simp [J]
        rw [mul_entry, mul_entry, mul_entry, hJ]
        simpa [J, ht] using hb
    · exact ⟨h₀, μ₀, hμ₀, e⟩
  set Bm := h⁻¹ * σ₀ (.of (0, 1)) * h
  set a := Bm.1 0 0
  set b := Bm.1 0 1
  set c := Bm.1 1 0
  have hdet : a * Bm.1 1 1 - b * c = 1 := det_eq Bm
  set s : ℂ := -c / a
  let L : SL(2, ℂ) := ⟨!![1, 0; s, 1], by simp [Matrix.det_fin_two]⟩
  set k := L * h⁻¹
  set σ : FreeGroup (Fin (p + 1) × Fin 2) →* SL(2, ℂ) := (MulAut.conj k).toMonoidHom.comp σ₀
  set e := (blockIndex q).symm
  set one : Fin (q + 1 + 1) := blockIndex q (Sum.inl 1)
  set zero : Fin (q + 1 + 1) := blockIndex q (Sum.inl 0)
  set v : FamilyVar (q + 1) p → ℂ := fun z =>
    match z with
    | .scale i => Sum.elim ![(μ : ℂ), (μ⁻¹ : ℂˣ)] 1 (e i)
    | .torus i => Sum.elim ![a, a⁻¹] 1 (e i)
    | .lower i j => if i = one ∧ j = zero then s else 0
    | .upper i j => if i = zero ∧ j = one then b * a else 0
    | .other r i j => blockHom q (σ (.of (r.1.succ, r.2))).1 i j
  set w : Fin (q + 1) → ℂ := fun i =>
    if i.castSucc = zero ∧ one = Fin.last (q + 1) then b * a else 0
  have h01 : zero < one := by
    rw [Fin.lt_def, blockIndex_inl, blockIndex_inl]; decide
  have hzero : zero ≠ Fin.last (q + 1) := (lt_of_lt_of_le h01 (Fin.le_last _)).ne
  have hblock : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ), A 0 0 = 1 → A 1 1 = 1 →
      ∀ i j, blockHom q A i j =
        if i = j then 1 else if i = one ∧ j = zero then A 1 0
          else if i = zero ∧ j = one then A 0 1 else 0 := by
    intro A h0 h1 i j
    obtain ⟨i, rfl⟩ := (blockIndex q).surjective i
    obtain ⟨j, rfl⟩ := (blockIndex q).surjective j
    simp only [blockHom, MonoidHom.coe_mk, OneHom.coe_mk, submatrix_apply,
      Equiv.symm_apply_apply, one, zero, (blockIndex q).injective.eq_iff]
    rcases i with i | i <;> rcases j with j | j <;>
      [(fin_cases i <;> fin_cases j <;> simp [h0, h1]); simp; simp; simp [Matrix.one_apply]]
  have hlow : lowerPart v = blockHom q L.1 := by
    ext i j
    rw [hblock L.1 rfl rfl, lowerPart, Matrix.of_apply]
    by_cases h : i = one ∧ j = zero
    · obtain ⟨rfl, rfl⟩ := h
      simp [v, L, h01, h01.ne']
    · simp [v, L, h]
  have hup : upperPart v * colPart w = blockHom q !![1, b * a; 0, 1] := by
    ext i j
    rw [hblock _ rfl rfl, colPart, mul_add, mul_one, Matrix.add_apply, Matrix.mul_vecMulVec,
      vecMulVec_apply]
    by_cases hl : one = Fin.last (q + 1)
    · have hupI : upperPart v = 1 := by
        ext a' b'
        simp only [upperPart, v, Matrix.of_apply, Matrix.one_apply]
        split_ifs with h1 h2 h3 <;> try rfl
        exact absurd (h3.2.trans hl) h2.2
      rw [hupI, one_mulVec]
      simp only [lastVec, Pi.single_apply, Matrix.one_apply]
      cases i using Fin.lastCases with
      | last =>
        simp only [lastCol, Fin.snoc_last, zero_mul, add_zero]
        simp only [← hl, h01.ne', false_and, true_and, if_false]
        split_ifs <;> rfl
      | cast i =>
        simp only [lastCol, Fin.snoc_castSucc, w, hl, and_true]
        split_ifs <;> simp_all
    · have hw : w = 0 := by funext i; simp [w, hl]
      have hcol : upperPart v *ᵥ lastCol w = 0 := by
        rw [hw, show lastCol (0 : Fin (q + 1) → ℂ) = 0 from ?_, mulVec_zero]
        funext i; cases i using Fin.lastCases <;> simp [lastCol]
      rw [hcol, Pi.zero_apply, zero_mul, add_zero]
      simp only [upperPart, v, Matrix.of_apply]
      split_ifs with h1 h2 h3 h4 <;> simp_all
  have htor : diagonal (fun i => v (.torus i)) = blockHom q (diagonal ![a, a⁻¹]) := by
    rw [blockHom_diagonal]
  have hsc : diagonal (fun i => v (.scale i)) = blockHom q (diag μ).1 := by
    rw [coe_diag, show !![(μ : ℂ), 0; 0, ((μ⁻¹ : ℂˣ) : ℂ)] =
      diagonal ![(μ : ℂ), ((μ⁻¹ : ℂˣ) : ℂ)] by
        ext i j; fin_cases i <;> fin_cases j <;> simp, blockHom_diagonal]
  have hadj : (lowerPart v).adjugate = blockHom q (L⁻¹ : SL(2, ℂ)).1 := by
    have h1 : lowerPart v * blockHom q (L⁻¹ : SL(2, ℂ)).1 = 1 := by
      rw [hlow, ← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, map_one]
    have := congrArg (fun N => (lowerPart v).adjugate * N) h1
    simp only [← mul_assoc, adjugate_mul, det_lowerPart, one_smul, one_mul, mul_one] at this
    exact this.symm
  have hfam : ∀ r, familyTuple v w r = blockHom q (σ (.of r)).1 := by
    rintro ⟨i, j⟩
    cases i using Fin.cases with
    | zero =>
      fin_cases j
      · simp only [familyTuple, Fin.cases_zero, Fin.zero_eta, if_true]
        rw [famX, hadj, hlow, hsc, ← map_mul, ← map_mul, ← Matrix.SpecialLinearGroup.coe_mul,
          ← Matrix.SpecialLinearGroup.coe_mul]
        congr 2
        simp only [σ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hμ, k]
        group
        rfl
      · simp only [familyTuple, Fin.cases_zero, Fin.mk_one, one_ne_zero, if_false]
        rw [famY, hup, htor, hadj, ← map_mul, ← map_mul]
        congr 1
        have : (!![1, b * a; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * diagonal ![a, a⁻¹] =
            (L * Bm).1 := by
          ext i j
          rw [mul_entry]
          fin_cases i <;> fin_cases j <;>
            simp [L, s, Matrix.mul_apply, Fin.sum_univ_two]
          · rfl
          · rw [mul_assoc, mul_inv_cancel₀ hb00, mul_one]
          · change 0 = -c / a * a + c
            field_simp
            ring
          · change a⁻¹ = -c / a * b + Bm.1 1 1
            field_simp
            linear_combination -hdet
        rw [this, ← Matrix.SpecialLinearGroup.coe_mul]
        congr 1
        simp only [σ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, k, Bm]
        group
        rfl
    | succ i => ext a' b'; simp [familyTuple, otherPart, v]
  refine ⟨v, w, ?_⟩
  set u : Fin (p + 1) × Fin 2 → GL (Fin (q + 1 + 1)) ℂ := fun r =>
    Units.map (blockHom q) (Matrix.SpecialLinearGroup.toGL (σ (.of r)))
  have hu : (fun r => (u r : Matrix _ _ ℂ)) = familyTuple v w := funext fun r => (hfam r).symm
  obtain ⟨c₁, hc₁, e₁⟩ := exists_adjWord_eq_smul_units u (orientableWord (p + 1))
  obtain ⟨c₂, hc₂, e₂⟩ := exists_adjWord_eq_smul_units u x
  have hval : ∀ y, (FreeGroup.lift u y : GL (Fin (q + 1 + 1)) ℂ).1 = blockHom q (σ y).1 :=
    fun y => congrArg Units.val <| DFunLike.congr_fun
      (g := ((Units.map (blockHom q)).comp Matrix.SpecialLinearGroup.toGL).comp σ)
      (FreeGroup.ext_hom (FreeGroup.lift u) _ fun r => by simp [u]) y
  rw [hu, hval] at e₁ e₂
  rw [e₁, e₂, commTrace_smul, commTrace_blockHom, commTrace_coe]
  refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero hc₁ hc₂)) (mul_ne_zero two_ne_zero ?_)
  rw [sub_ne_zero]
  simp only [σ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rwa [← map_commutatorElement, MulAut.conj_apply, sTr_conj]

/-- The powers of a lower bidiagonal matrix have last rows that vanish before their band and are
non-zero on its edge. -/
theorem pow_bidiagonal_apply_last {R : Type*} [CommRing R] [IsDomain R] {l : ℕ}
    {B : Matrix (Fin (l + 1)) (Fin (l + 1)) R}
    (hB : ∀ i j : Fin (l + 1), (i : ℕ) ≠ j → (i : ℕ) ≠ j + 1 → B i j = 0)
    (hsub : ∀ i j : Fin (l + 1), (i : ℕ) = j + 1 → B i j ≠ 0) (k : ℕ) (i : Fin (l + 1)) :
    ((i : ℕ) + k < l → (B ^ k) (Fin.last l) i = 0) ∧
      ((i : ℕ) + k = l → (B ^ k) (Fin.last l) i ≠ 0) := by
  induction k generalizing i with
  | zero =>
    refine ⟨fun h => Matrix.one_apply_ne fun e => ?_, fun h => ?_⟩
    · subst e; simp at h
    · rw [pow_zero, show i = Fin.last l from Fin.ext (by simpa using h), Matrix.one_apply_eq]
      exact one_ne_zero
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine ⟨fun h => Finset.sum_eq_zero fun j _ => ?_, fun h => ?_⟩
    · by_cases hj : (j : ℕ) = i ∨ (j : ℕ) = i + 1
      · rw [(ih j).1 (by omega), zero_mul]
      · push Not at hj
        rw [hB j i hj.1 hj.2, mul_zero]
    · have hi : (i : ℕ) + 1 < l + 1 := by omega
      rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hi⟩]
      · exact mul_ne_zero ((ih _).2 (by simp; omega)) (hsub _ _ rfl)
      · intro j _ hj
        by_cases hji : (j : ℕ) = i
        · rw [(ih j).1 (by omega), zero_mul]
        · rw [hB j i hji fun e => hj (Fin.ext e), mul_zero]
      · simp

/-- Some rational member of the family has a cyclic test matrix. -/
theorem exists_cycDet_ne_zero (l p : ℕ) : ∃ v : FamilyVar l p → ℚ, cycDet v ≠ 0 := by
  set v : FamilyVar l p → ℚ := fun z =>
    match z with
    | .scale i => (i : ℚ) + 1
    | .torus _ => 1
    | .lower i j => (-1) ^ ((i : ℕ) - j) / Nat.factorial ((i : ℕ) - j)
    | .upper _ _ => 0
    | .other _ i j => (1 : Matrix _ _ ℚ) i j
  refine ⟨v, ?_⟩
  set Jb : Matrix (Fin (l + 1)) (Fin (l + 1)) ℚ := Matrix.of fun i j =>
    if i = j then (i : ℚ) + 1 else if (i : ℕ) = j + 1 then 1 else 0
  have hJ : Jb * lowerPart v = lowerPart v * diagonal (fun i => v (.scale i)) := by
    ext i j
    have hL : ∀ a b : Fin (l + 1), lowerPart v a b =
        if (b : ℕ) ≤ a then (-1 : ℚ) ^ ((a : ℕ) - b) / Nat.factorial ((a : ℕ) - b) else 0 := by
      intro a b
      simp only [lowerPart, v, Matrix.of_apply, Fin.ext_iff, Fin.lt_def]
      split_ifs with h1 h2 h3 h4 <;> first | rfl | omega | simp [h1]
    rw [mul_diagonal, mul_apply, hL]
    simp only [v]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · rw [Finset.sum_eq_single i]
      · rw [hL]
        simp only [Jb, Matrix.of_apply, if_true]
        split_ifs with hji
        · rw [show (j : ℕ) = i by omega]; simp [mul_comm]
        · ring
      · intro b _ hb
        rw [show Jb i b = 0 by simp [Jb, hb.symm, show ¬ (i : ℕ) = b + 1 by omega], zero_mul]
      · simp
    · have hi' : (i : ℕ) - 1 < l + 1 := by omega
      set i' : Fin (l + 1) := ⟨(i : ℕ) - 1, hi'⟩
      have hne : i ≠ i' := fun e => by simp [i', Fin.ext_iff] at e; omega
      rw [Finset.sum_eq_add i i' hne]
      · rw [hL, hL]
        have h1 : Jb i i = (i : ℚ) + 1 := by simp [Jb]
        have h2 : Jb i i' = 1 := by
          simp only [Jb, Matrix.of_apply, if_neg hne]
          exact if_pos (by simp only [i']; omega)
        rw [h1, h2]
        simp only [i']
        rcases lt_trichotomy (j : ℕ) i with hji | hji | hji
        · rw [if_pos hji.le, if_pos (show (j : ℕ) ≤ i - 1 by omega)]
          obtain ⟨d, hd⟩ : ∃ d, (i : ℕ) = j + (d + 1) := ⟨(i : ℕ) - j - 1, by omega⟩
          rw [show (i : ℕ) - j = d + 1 by omega, show (i : ℕ) - 1 - j = d by omega,
            Nat.factorial_succ, show ((i : ℕ) : ℚ) = (j : ℕ) + ((d : ℚ) + 1) by
              exact_mod_cast hd]
          push_cast
          have : (Nat.factorial d : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
          field_simp
          ring
        · rw [if_pos hji.le, if_neg (show ¬ (j : ℕ) ≤ i - 1 by omega), hji]
          simp [mul_comm]
        · rw [if_neg (by omega), if_neg (by omega)]; ring
      · intro b _ hb
        have hb' : ¬ (i : ℕ) = b + 1 := fun e => hb.2 (Fin.ext (by simp [i']; omega))
        rw [show Jb i b = 0 by simp [Jb, hb.1.symm, hb'], zero_mul]
      · simp
      · simp
  have hX : famX v = Jb := by
    rw [famX, ← hJ, mul_assoc, mul_adjugate, det_lowerPart, one_smul, mul_one]
  have hup : upperPart v = 1 := by
    ext i j; simp [upperPart, v, Matrix.one_apply]
  have hoth : adjWord (otherPart v) (orientableWord p) = 1 := by
    refine List.prod_eq_one fun z hz => ?_
    obtain ⟨⟨r, b⟩, -, rfl⟩ := List.mem_map.1 hz
    have : otherPart v r = 1 := by ext i j; simp [otherPart, v]
    cases b <;> simp [this]
  have hB : cycBase v = (diagonal fun i => v (.scale i)).adjugate * Jb := by
    rw [cycBase, hup, hoth, hX]; simp
  have hband : ∀ i j : Fin (l + 1), (i : ℕ) ≠ j → (i : ℕ) ≠ j + 1 → cycBase v i j = 0 := by
    intro i j h1 h2
    rw [hB, adjugate_diagonal, diagonal_mul,
      show Jb i j = 0 by simp [Jb, Fin.ext_iff, h1, h2], mul_zero]
  have hsub : ∀ i j : Fin (l + 1), (i : ℕ) = j + 1 → cycBase v i j ≠ 0 := by
    intro i j h
    rw [hB, adjugate_diagonal, diagonal_mul,
      show Jb i j = 1 by simp [Jb, Fin.ext_iff, h], mul_one]
    exact Finset.prod_ne_zero_iff.2 fun a _ => by simp [v]; positivity
  rw [cycDet]
  set K := Matrix.of fun (j : Fin (l + 1)) i => (cycBase v ^ (j : ℕ)) (Fin.last l) i
  intro h0
  have hK : (K.submatrix id Fin.revPerm).IsLowerTriangular := by
    intro j i hji
    have hji' : (j : ℕ) < i := hji
    exact ((pow_bidiagonal_apply_last hband hsub (j : ℕ) _).1 (by
      simp [Fin.revPerm_apply, Fin.val_rev]; omega))
  have h1 := det_of_isLowerTriangular _ hK
  rw [det_permute', h0, mul_zero, eq_comm, Finset.prod_eq_zero_iff] at h1
  obtain ⟨j, -, hj⟩ := h1
  exact (pow_bidiagonal_apply_last hband hsub (j : ℕ) _).2
    (by simp [Fin.revPerm_apply, Fin.val_rev]; omega) hj

end LowDimensionalTopology.SUnKernel
