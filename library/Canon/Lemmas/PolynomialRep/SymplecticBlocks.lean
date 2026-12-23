/-
The orthogonal group and the planes of coordinate pairs inside the symplectic group.
-/
import Canon.Lemmas.PolynomialRep.OrthogonalGeneration
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Subgroups of the symplectic group

* `SymplecticGroup.diagHom`: the orthogonal group, acting in the same way on both halves of the
  coordinates.
* `SymplecticGroup.pairsHom s`: `SL(2)`, acting on each of the coordinate pairs with index in `s`.
-/

open Matrix

namespace SymplecticGroup

variable {N : ℕ}

/-- The matrix that acts as `M` on each coordinate pair with index in `s`. -/
def pairsMatrix (s : Finset (Fin N)) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  fromBlocks (diagonal fun i => if i ∈ s then M 0 0 else 1)
    (diagonal fun i => if i ∈ s then M 0 1 else 0) (diagonal fun i => if i ∈ s then M 1 0 else 0)
    (diagonal fun i => if i ∈ s then M 1 1 else 1)

/-- The action on the first member of a pair. -/
theorem pairsMatrix_mulVec_inl (s : Finset (Fin N)) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin N ⊕ Fin N → ℂ) (i : Fin N) :
    (pairsMatrix s M *ᵥ v) (Sum.inl i) =
      if i ∈ s then M 0 0 * v (Sum.inl i) + M 0 1 * v (Sum.inr i) else v (Sum.inl i) := by
  rw [pairsMatrix, fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply, mulVec_diagonal, mulVec_diagonal]
  simp only [Function.comp_apply]
  split <;> simp

/-- The action on the second member of a pair. -/
theorem pairsMatrix_mulVec_inr (s : Finset (Fin N)) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin N ⊕ Fin N → ℂ) (i : Fin N) :
    (pairsMatrix s M *ᵥ v) (Sum.inr i) =
      if i ∈ s then M 1 0 * v (Sum.inl i) + M 1 1 * v (Sum.inr i) else v (Sum.inr i) := by
  rw [pairsMatrix, fromBlocks_mulVec, Sum.elim_inr, Pi.add_apply, mulVec_diagonal, mulVec_diagonal]
  simp only [Function.comp_apply]
  split <;> simp

/-- The matrices acting by `SL(2)` on pairs are symplectic. -/
theorem pairsMatrix_mem (s : Finset (Fin N)) (M : SpecialLinearGroup (Fin 2) ℂ) :
    pairsMatrix s M.1 ∈ symplecticGroup (Fin N) ℂ := by
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rw [← det_fin_two, M.2]
  rw [mem_iff, pairsMatrix, Matrix.J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [mul_zero, mul_one, zero_add, add_zero, mul_neg, neg_mul, diagonal_transpose,
    diagonal_mul_diagonal, diagonal_add, diagonal_neg, ← diagonal_one, ← diagonal_zero]
  congr 1 <;> refine congrArg diagonal (funext fun i => ?_) <;>
    by_cases h : i ∈ s <;> simp [h] <;>
    first | ring1 | linear_combination -hdet | linear_combination hdet

/-- `SL(2)` acting on the coordinate pairs with index in `s`. -/
noncomputable def pairsHom (s : Finset (Fin N)) :
    SpecialLinearGroup (Fin 2) ℂ →* symplecticGroup (Fin N) ℂ where
  toFun M := ⟨pairsMatrix s M.1, pairsMatrix_mem s M⟩
  map_one' := Subtype.ext (Matrix.ext_of_mulVec_single fun b => funext fun a => by
    rw [OneMemClass.coe_one, one_mulVec]
    rcases a with i | i
    · rw [pairsMatrix_mulVec_inl]
      simp
    · rw [pairsMatrix_mulVec_inr]
      simp)
  map_mul' M M' := Subtype.ext (Matrix.ext_of_mulVec_single fun b => funext fun a => by
    rw [Submonoid.coe_mul, ← mulVec_mulVec]
    rcases a with i | i
    · simp only [pairsMatrix_mulVec_inl, pairsMatrix_mulVec_inr, SpecialLinearGroup.coe_mul,
        mul_apply, Fin.sum_univ_two]
      split <;> ring
    · simp only [pairsMatrix_mulVec_inl, pairsMatrix_mulVec_inr, SpecialLinearGroup.coe_mul,
        mul_apply, Fin.sum_univ_two]
      split <;> ring)

/-- The action of `SL(2)` on the first member of a pair. -/
theorem pairsHom_mulVec_inl (s : Finset (Fin N)) (M : SpecialLinearGroup (Fin 2) ℂ)
    (v : Fin N ⊕ Fin N → ℂ) (i : Fin N) :
    ((pairsHom s M).1 *ᵥ v) (Sum.inl i) =
      if i ∈ s then M.1 0 0 * v (Sum.inl i) + M.1 0 1 * v (Sum.inr i) else v (Sum.inl i) :=
  pairsMatrix_mulVec_inl s M.1 v i

/-- The action of `SL(2)` on the second member of a pair. -/
theorem pairsHom_mulVec_inr (s : Finset (Fin N)) (M : SpecialLinearGroup (Fin 2) ℂ)
    (v : Fin N ⊕ Fin N → ℂ) (i : Fin N) :
    ((pairsHom s M).1 *ᵥ v) (Sum.inr i) =
      if i ∈ s then M.1 1 0 * v (Sum.inl i) + M.1 1 1 * v (Sum.inr i) else v (Sum.inr i) :=
  pairsMatrix_mulVec_inr s M.1 v i

/-- The matrices acting in the same way on both halves are symplectic. -/
theorem fromBlocks_mem (A : orthogonalGroup (Fin N) ℂ) :
    fromBlocks A.1 0 0 A.1 ∈ symplecticGroup (Fin N) ℂ := by
  rw [mem_iff, Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [show A.1 * A.1ᵀ = 1 from (mem_orthogonalGroup_iff _ _).1 A.2]

/-- The orthogonal group acting in the same way on both halves of the coordinates. -/
noncomputable def diagHom : orthogonalGroup (Fin N) ℂ →* symplecticGroup (Fin N) ℂ where
  toFun A := ⟨fromBlocks A.1 0 0 A.1, fromBlocks_mem A⟩
  map_one' := Subtype.ext fromBlocks_one
  map_mul' A B := Subtype.ext (by
    change fromBlocks (A.1 * B.1) 0 0 (A.1 * B.1) = fromBlocks A.1 0 0 A.1 * fromBlocks B.1 0 0 B.1
    simp [fromBlocks_multiply])

/-- The orthogonal group on the first half of the coordinates. -/
theorem diagHom_mulVec_inl (A : orthogonalGroup (Fin N) ℂ) (v : Fin N ⊕ Fin N → ℂ) (i : Fin N) :
    ((diagHom A).1 *ᵥ v) (Sum.inl i) = (A.1 *ᵥ (v ∘ Sum.inl)) i := by
  change (fromBlocks A.1 0 0 A.1 *ᵥ v) (Sum.inl i) = _
  simp [fromBlocks_mulVec]

/-- The orthogonal group on the second half of the coordinates. -/
theorem diagHom_mulVec_inr (A : orthogonalGroup (Fin N) ℂ) (v : Fin N ⊕ Fin N → ℂ) (i : Fin N) :
    ((diagHom A).1 *ᵥ v) (Sum.inr i) = (A.1 *ᵥ (v ∘ Sum.inr)) i := by
  change (fromBlocks A.1 0 0 A.1 *ᵥ v) (Sum.inr i) = _
  simp [fromBlocks_mulVec]

/-- The actions on disjoint sets of pairs commute. -/
theorem pairsHom_mul_comm {s t : Finset (Fin N)} (h : Disjoint s t)
    (M M' : SpecialLinearGroup (Fin 2) ℂ) :
    pairsHom s M * pairsHom t M' = pairsHom t M' * pairsHom s M := by
  refine Subtype.ext (Matrix.ext_of_mulVec_single fun b => funext fun a => ?_)
  rw [Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec]
  rcases a with i | i <;>
    · simp only [pairsHom_mulVec_inl, pairsHom_mulVec_inr]
      by_cases hs : i ∈ s
      · simp [hs, Finset.disjoint_left.1 h hs]
      · simp [hs]

/-- The action on a disjoint union of pairs is the product of the actions. -/
theorem pairsHom_disjUnion {s t : Finset (Fin N)} (h : Disjoint s t)
    (M : SpecialLinearGroup (Fin 2) ℂ) :
    pairsHom (s.disjUnion t h) M = pairsHom s M * pairsHom t M := by
  refine Subtype.ext (Matrix.ext_of_mulVec_single fun b => funext fun a => ?_)
  rw [Submonoid.coe_mul, ← mulVec_mulVec]
  rcases a with i | i <;>
    · simp only [pairsHom_mulVec_inl, pairsHom_mulVec_inr, Finset.mem_disjUnion]
      by_cases hs : i ∈ s
      · simp [hs, Finset.disjoint_left.1 h hs]
      · simp [hs]

/-- The orthogonal group commutes with `SL(2)` acting on all pairs at once. -/
theorem diagHom_mul_pairsHom_univ (A : orthogonalGroup (Fin N) ℂ)
    (M : SpecialLinearGroup (Fin 2) ℂ) :
    diagHom A * pairsHom Finset.univ M = pairsHom Finset.univ M * diagHom A := by
  refine Subtype.ext (Matrix.ext_of_mulVec_single fun b => funext fun a => ?_)
  rw [Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec]
  generalize (Pi.single b 1 : Fin N ⊕ Fin N → ℂ) = v
  have h1 : ((pairsHom Finset.univ M).1 *ᵥ v) ∘ Sum.inl =
      M.1 0 0 • (v ∘ Sum.inl) + M.1 0 1 • (v ∘ Sum.inr) :=
    funext fun i => by simp [pairsHom_mulVec_inl]
  have h2 : ((pairsHom Finset.univ M).1 *ᵥ v) ∘ Sum.inr =
      M.1 1 0 • (v ∘ Sum.inl) + M.1 1 1 • (v ∘ Sum.inr) :=
    funext fun i => by simp [pairsHom_mulVec_inr]
  rcases a with i | i
  · rw [diagHom_mulVec_inl, h1, pairsHom_mulVec_inl, diagHom_mulVec_inl, diagHom_mulVec_inr]
    simp [mulVec_add, mulVec_smul]
  · rw [diagHom_mulVec_inr, h2, pairsHom_mulVec_inr, diagHom_mulVec_inl, diagHom_mulVec_inr]
    simp [mulVec_add, mulVec_smul]

/-- A permutation carries the action on one set of pairs to that on the image set. -/
theorem diagHom_permElem_mul_pairsHom (σ : Equiv.Perm (Fin N)) (s : Finset (Fin N))
    (M : SpecialLinearGroup (Fin 2) ℂ) :
    diagHom (OrthogonalGroup.permElem σ) * pairsHom s M =
      pairsHom (s.map σ.toEmbedding) M * diagHom (OrthogonalGroup.permElem σ) := by
  refine Subtype.ext (Matrix.ext_of_mulVec_single fun b => funext fun a => ?_)
  rw [Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec]
  rcases a with i | i
  · rw [diagHom_mulVec_inl]
    change (OrthogonalGroup.permMatrixElem σ *ᵥ _) i = _
    rw [OrthogonalGroup.permMatrixElem_mulVec]
    simp only [Function.comp_apply, pairsHom_mulVec_inl, diagHom_mulVec_inl, diagHom_mulVec_inr,
      Finset.mem_map_equiv]
    simp only [OrthogonalGroup.permElem, MonoidHom.coe_mk, OneHom.coe_mk,
      OrthogonalGroup.permMatrixElem_mulVec, Function.comp_apply]
  · rw [diagHom_mulVec_inr]
    change (OrthogonalGroup.permMatrixElem σ *ᵥ _) i = _
    rw [OrthogonalGroup.permMatrixElem_mulVec]
    simp only [Function.comp_apply, pairsHom_mulVec_inr, diagHom_mulVec_inl, diagHom_mulVec_inr,
      Finset.mem_map_equiv]
    simp only [OrthogonalGroup.permElem, MonoidHom.coe_mk, OneHom.coe_mk,
      OrthogonalGroup.permMatrixElem_mulVec, Function.comp_apply]

/-- The upper unitriangular element of `SL(2)`. -/
def upper (c : ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, c; 0, 1], by simp [det_fin_two]⟩

/-- The lower unitriangular element of `SL(2)`. -/
def lower (c : ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, 0; c, 1], by simp [det_fin_two]⟩

/-- The quarter turn of `SL(2)`. -/
def weyl : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩

/-- The diagonal torus of `SL(2)`. -/
noncomputable def torus : ℂˣ →* SpecialLinearGroup (Fin 2) ℂ where
  toFun z := ⟨!![(z : ℂ), 0; 0, (z : ℂ)⁻¹], by simp [det_fin_two]⟩
  map_one' := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  map_mul' z w := Subtype.ext (by
    change !![((z * w : ℂˣ) : ℂ), 0; 0, ((z * w : ℂˣ) : ℂ)⁻¹] =
      !![(z : ℂ), 0; 0, (z : ℂ)⁻¹] * !![(w : ℂ), 0; 0, (w : ℂ)⁻¹]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mul_apply, Fin.sum_univ_two, mul_comm])

/-- The matrix of an element of the torus. -/
theorem torus_val (z : ℂˣ) : (torus z).1 = !![(z : ℂ), 0; 0, (z : ℂ)⁻¹] :=
  rfl

/-- The upper unitriangular elements form a one-parameter subgroup. -/
theorem upper_add (c d : ℂ) : upper (c + d) = upper c * upper d :=
  Subtype.ext (by
    rw [SpecialLinearGroup.coe_mul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [upper, mul_apply, Fin.sum_univ_two, add_comm])

/-- The torus scales the parameter of the unitriangular elements. -/
theorem torus_mul_upper (z : ℂˣ) (c : ℂ) :
    torus z * upper c = upper ((z : ℂ) * z * c) * torus z :=
  Subtype.ext (by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, torus_val]
    have := z.ne_zero
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [upper, mul_apply, Fin.sum_univ_two]
    field_simp)

/-- The quarter turn inverts the torus. -/
theorem torus_mul_weyl (z : ℂˣ) : torus z * weyl = weyl * torus z⁻¹ :=
  Subtype.ext (by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [weyl, torus_val, mul_apply, Fin.sum_univ_two])

/-- The lower unitriangular elements are conjugate to the upper ones. -/
theorem lower_eq (c : ℂ) : lower c = weyl * upper (-c) * weyl⁻¹ :=
  eq_mul_inv_of_mul_eq (Subtype.ext (by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [weyl, lower, upper, mul_apply, Fin.sum_univ_two]))

/-- The quarter turn as a product of unitriangular elements. -/
theorem weyl_eq : weyl = upper (-1) * lower 1 * upper (-1) :=
  Subtype.ext (by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [weyl, lower, upper, mul_apply, Fin.sum_univ_two])

/-- A subgroup of `SL(2)` with all upper unitriangular elements and the quarter turn is
everything. -/
theorem eq_top_of_upper_mem (K : Subgroup (SpecialLinearGroup (Fin 2) ℂ))
    (hu : ∀ c, upper c ∈ K) (hw : weyl ∈ K) : K = ⊤ := by
  have hl : ∀ c, lower c ∈ K := fun c => by
    rw [lower_eq]
    exact mul_mem (mul_mem hw (hu _)) (inv_mem hw)
  have hgen : ∀ M : SpecialLinearGroup (Fin 2) ℂ, M.1 1 0 ≠ 0 → M ∈ K := by
    intro M hM
    have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by rw [← det_fin_two, M.2]
    have : M = upper ((M.1 0 0 - 1) / M.1 1 0) * lower (M.1 1 0) *
        upper ((M.1 1 1 - 1) / M.1 1 0) := Subtype.ext (by
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [lower, upper, mul_apply, Fin.sum_univ_two] <;> field_simp <;>
        first | ring1 | linear_combination -hdet)
    rw [this]
    exact mul_mem (mul_mem (hu _) (hl _)) (hu _)
  refine (Subgroup.eq_top_iff' _).2 fun M => ?_
  by_cases hM : M.1 1 0 = 0
  · refine (Subgroup.mul_mem_cancel_left _ (hl 1)).1 (hgen _ ?_)
    have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by rw [← det_fin_two, M.2]
    rw [SpecialLinearGroup.coe_mul]
    simp [lower, mul_apply, Fin.sum_univ_two, hM]
    intro h
    rw [h, hM, zero_mul, mul_zero, sub_zero] at hdet
    exact zero_ne_one hdet
  · exact hgen M hM

end SymplecticGroup
