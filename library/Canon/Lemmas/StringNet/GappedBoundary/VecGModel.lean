/-
The Levin-Wen model with boundary of graded vector spaces, with the regular boundary.
-/
import Canon.Lemmas.StringNet.GappedBoundary.PlaquetteTerm
import Canon.Lemmas.StringNet.GappedBoundary.SpinSpaces
import Canon.Lemmas.TensorCat.ModuleCategoryInstances
import Canon.Lemmas.TensorCat.VecG.PositiveSpherical
import Canon.Lemmas.TensorCat.VecG.ScalarDimSum

/-!
# The model of graded vector spaces on its regular boundary

For a finite group `G` the category `Vec_G^ω` acts on itself, and the extended model is the
quantum double model of `G` with a boundary.

* `StringNet.GappedBoundary.finrank_bulkSpin_vecG`: a spin has one state when the labels
  multiply, and none otherwise.
* `StringNet.GappedBoundary.finrank_space_vecG`: every bulk or boundary edge carries `|G|`
  states and every vertex `|G|²`.
* `StringNet.GappedBoundary.latticeModel_vecG`: commuting projectors, local, with a common fixed
  state and natural eigenvalues.
* `StringNet.GappedBoundary.sum_scalarDim_sq_vecG`: `D² = |G|`.
-/

universe u

noncomputable section

namespace StringNet.GappedBoundary

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG

attribute [local instance] MonoidalCategory.selfLeftAction

section Spins

variable {k : Type u} [Field k] {G : Type u} [Group G] [DecidableEq G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- A spin has one state when the labels multiply and none otherwise. -/
theorem finrank_bulkSpin_vecG (split : Bool) (g h l : G) :
    Module.finrank k (bulkSpin k split (simpleClassEquiv k ω g).out (simpleClassEquiv k ω h).out
      (simpleClassEquiv k ω l).out) = if g = h * l then 1 else 0 := by
  obtain ⟨eg⟩ := nonempty_out_simpleClassEquiv_iso k ω g
  obtain ⟨eh⟩ := nonempty_out_simpleClassEquiv_iso k ω h
  obtain ⟨el⟩ := nonempty_out_simpleClassEquiv_iso k ω l
  obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) h l
  cases split
  · refine (Linear.homCongr k ((eh ⊗ᵢ el) ≪≫ e) eg).finrank_eq.trans ?_
    rw [finrank_single_hom_single, if_congr eq_comm rfl rfl]
  · refine (Linear.homCongr k eg ((eh ⊗ᵢ el) ≪≫ e)).finrank_eq.trans ?_
    rw [finrank_single_hom_single]

/-- A spin at a vertex of the regular boundary has one state when the labels multiply in the
direction of the boundary and none otherwise. -/
theorem finrank_boundarySpin_vecG (split : Bool) (x m n : G) :
    Module.finrank k (boundarySpin (M := VecG k ω) k split (simpleClassEquiv k ω x).out
      (simpleClassEquiv k ω m).out (simpleClassEquiv k ω n).out) =
      if (if split then m = x * n else n = x * m) then 1 else 0 := by
  cases split
  · exact (finrank_bulkSpin_vecG false n x m).trans (by simp)
  · exact (finrank_bulkSpin_vecG true m x n).trans (by simp)

variable [Fintype G]

/-- Over all labels a bulk vertex has `|G|²` states. -/
theorem sum_finrank_bulkSpin_vecG [Fintype (SimpleClass (VecG k ω))] (split : Bool) :
    ∑ t : Fin 3 → SimpleClass (VecG k ω),
      Module.finrank k (bulkSpin k split (t 0).out (t 1).out (t 2).out) =
        Fintype.card G ^ 2 := by
  let e : G × G × G ≃ (Fin 3 → SimpleClass (VecG k ω)) :=
    { toFun := fun p => ![simpleClassEquiv k ω p.1, simpleClassEquiv k ω p.2.1,
        simpleClassEquiv k ω p.2.2]
      invFun := fun t => ((simpleClassEquiv k ω).symm (t 0), (simpleClassEquiv k ω).symm (t 1),
        (simpleClassEquiv k ω).symm (t 2))
      left_inv := fun p => by simp
      right_inv := fun t => by
        funext i
        fin_cases i <;> simp }
  rw [← e.sum_comp]
  refine (Finset.sum_congr rfl fun p _ => finrank_bulkSpin_vecG split p.1 p.2.1 p.2.2).trans ?_
  rw [Fintype.sum_prod_type_right]
  simp [sq]

/-- Over all labels a boundary vertex has `|G|²` states. -/
theorem sum_finrank_boundarySpin_vecG [Fintype (SimpleClass (VecG k ω))] (split : Bool) :
    ∑ t : SimpleClass (VecG k ω) × SimpleClass (VecG k ω) × SimpleClass (VecG k ω),
      Module.finrank k (boundarySpin (M := VecG k ω) k split t.1.out t.2.1.out t.2.2.out) =
        Fintype.card G ^ 2 := by
  let s := simpleClassEquiv k ω
  rw [← (s.prodCongr (s.prodCongr s)).sum_comp]
  refine (Finset.sum_congr rfl fun p _ =>
    finrank_boundarySpin_vecG split p.1 p.2.1 p.2.2).trans ?_
  cases split
  · simp only [Bool.false_eq_true, if_false, Fintype.sum_prod_type]
    simp [sq]
  · simp only [if_true, Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
    simp [sq]

variable [IsAlgClosed k] {V W E : Type*} [Fintype V] [Fintype W] [Fintype E]
  (L : SurfaceLattice V W E)

omit [IsAlgClosed k] in
/-- Every bulk or boundary edge carries `|G|` states and every vertex `|G|²`. -/
theorem finrank_space_vecG :
    Module.finrank k (L.Space k (VecG k ω) (VecG k ω)) =
      Fintype.card G ^ (Fintype.card E + Fintype.card W + 2 * Fintype.card V +
        2 * Fintype.card W) := by
  let _ : Fintype (SimpleClass (VecG k ω)) := Fintype.ofEquiv G (simpleClassEquiv k ω)
  rw [SurfaceLattice.finrank_space, Finset.prod_congr rfl fun v _ =>
    sum_finrank_bulkSpin_vecG (ω := ω) (L.split v), Finset.prod_congr rfl fun w _ =>
    sum_finrank_boundarySpin_vecG (ω := ω) (L.boundarySplit w),
    ← Fintype.card_congr (simpleClassEquiv k ω)]
  simp [← pow_mul, ← pow_add, add_assoc]

end Spins

variable {G : Type} [Group G] [Finite G] (ω : groupCohomology.mulCocycles₃ G ℂˣ)

/-- `D² = |G|`. -/
theorem sum_scalarDim_sq_vecG :
    ∑ᶠ a : SimpleClass (VecG ℂ ω), PivotalCategoryB.scalarDim ℂ a.out ^ 2 = (Nat.card G : ℂ) :=
  (finsum_comp_scalarDim_out_eq_card fun x => x ^ 2).trans (by simp)

/-- The simple objects have dimension one. -/
theorem exists_dim_eq_vecG (X : VecG ℂ ω) (hX : Simple X) :
    ∃ r : ℝ, 0 < r ∧ PivotalCategoryB.dim X = (r : ℂ) • 𝟙 (𝟙_ (VecG ℂ ω)) := by
  refine ⟨1, one_pos, ?_⟩
  obtain ⟨a, ⟨e⟩⟩ := SimpleClass.exists_nonempty_iso_out X hX
  obtain ⟨g, rfl⟩ := (simpleClassEquiv ℂ ω).surjective a
  have h := PivotalCategoryB.scalarDim_eq_of_iso ℂ e
  rw [scalarDim_out] at h
  refine (endScalar_smul_id_eq (IsFusion.unit_end (k := ℂ) (C := VecG ℂ ω))
    (PivotalCategoryB.dim X)).symm.trans (congrArg (· • 𝟙 _) ?_)
  simpa [PivotalCategoryB.scalarDim] using h

/-- **The model of `Vec_G^ω` with the regular boundary**: commuting projectors, each supported
near a plaquette, a common fixed state, and natural eigenvalues of the Hamiltonian. -/
theorem latticeModel_vecG (V W E : Type) [Finite V] [Finite W] [Finite E]
    (L : SurfaceLattice V W E) :
    (∀ i, IsIdempotentElem (L.term ℂ (VecG ℂ ω) (VecG ℂ ω) i)) ∧
      (∀ i j, Commute (L.term ℂ (VecG ℂ ω) (VecG ℂ ω) i) (L.term ℂ (VecG ℂ ω) (VecG ℂ ω) j)) ∧
      (∀ p, L.IsSupportedNear ℂ (VecG ℂ ω) (VecG ℂ ω) p
        (L.term ℂ (VecG ℂ ω) (VecG ℂ ω) (.inr (.inr p)))) ∧
      (∀ i, ∃ p, L.IsSupportedNear ℂ (VecG ℂ ω) (VecG ℂ ω) p
        (L.term ℂ (VecG ℂ ω) (VecG ℂ ω) i)) ∧
      (∃ ψ : L.Space ℂ (VecG ℂ ω) (VecG ℂ ω), ψ ≠ 0 ∧
        ∀ i, L.term ℂ (VecG ℂ ω) (VecG ℂ ω) i ψ = ψ) ∧
      ∀ z, Module.End.HasEigenvalue (L.hamiltonian ℂ (VecG ℂ ω) (VecG ℂ ω)) z →
        ∃ n : ℕ, z = (n : ℂ) :=
  latticeModel (exists_dim_eq_vecG ω) (simpleClassEquiv ℂ ω 1) V W E L

end StringNet.GappedBoundary
