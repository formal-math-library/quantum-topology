/-
The other count of the families that absorb a loop at one vertex.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarFamilies
import Canon.Lemmas.StringNet.LoopAlgebra

/-!
# The members of the families into one colour

The families that absorb a loop `κ` at a vertex have, summed over the first colour with the
dimensions as weights, the dimension of the second colour times that of `κ` members.

## Main results

* `ShortProofs.TuraevViroExtended.sum_scalarDim_mul_card_starInj_left`: the count.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StateSum TensorNetwork StringNet

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {V : Type} [LinearOrder V] (p : V) (κ : C)

omit [LinearOrder V] [IsSpherical C] in
/-- The morphisms in the two directions span spaces of one dimension. -/
theorem finrank_hom_le_finrank_hom (X Y : C) :
    Module.finrank k (Y ⟶ X) ≤ Module.finrank k (X ⟶ Y) := by
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsLocallyFinite.finite_hom X Y
  have hspan : ⊤ ≤ Submodule.span k (Set.range (traceDualBasis k X Y)) := fun y _ => by
    rw [← (isDualPair_traceBasis k X Y).2 y]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  calc Module.finrank k (Y ⟶ X)
      = Module.finrank k (Submodule.span k (Set.range (traceDualBasis k X Y))) := by
        rw [top_unique hspan, finrank_top]
    _ ≤ _ := (finrank_range_le_card _).trans_eq (Fintype.card_fin _)

/-- **The count of the members into one colour**, weighted by the dimensions. -/
theorem sum_scalarDim_mul_card_starInj_left [Fintype (SimpleClass C)] (x : V)
    (c' : SimpleClass C) :
    ∑ c, PivotalCategoryB.scalarDim k c.out * (Fintype.card (StarIdx k p κ x c c') : k) =
      PivotalCategoryB.scalarDim k c'.out * PivotalCategoryB.scalarDim k κ := by
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  let _ : ExactPairing (κᘁ : C) κ := PivotalCategoryB.leftDualPairing κ
  have h1 : ∀ c, Fintype.card (StarIdx k p κ x c c') =
      Module.finrank k (starObj p x c' ⊗ (κᘁ : C) ⟶ starObj p x c) := fun c => by
    rw [(Semisimple.tensorRightHomLinearEquiv (k := k) (starObj p x c') (κᘁ : C) κ
      (starObj p x c)).finrank_eq, Fintype.card_fin]
    exact le_antisymm (finrank_hom_le_finrank_hom k _ _) (finrank_hom_le_finrank_hom k _ _)
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsLocallyFinite.finite_hom X Y
  have h := (isSplittingFamily_starObj k p x).tr_id_eq_sum (scalarTraceForm k)
    (fun X Y f g => scalarTraceForm_comp_comm k f g) (starObj p x c' ⊗ (κᘁ : C))
  simp only [scalarTraceForm_id_starObj] at h
  rw [Finset.sum_congr rfl fun c _ => by rw [h1], ← h, scalarTraceForm_id k hunit,
    PivotalCategoryB.scalarDim_tensor k hunit,
    PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hunit, ← scalarTraceForm_id k hunit,
    scalarTraceForm_id_starObj]

end ShortProofs.TuraevViroExtended
