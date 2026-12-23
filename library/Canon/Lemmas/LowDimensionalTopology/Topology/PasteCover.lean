/-
Homeomorphisms pasted from homeomorphisms of the members of finite closed covers.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.LocallyFinite

/-!
# Pasting homeomorphisms along a finite closed cover

Two spaces are covered by finitely many closed sets, with one index type.  Homeomorphisms of the
members that agree on the overlaps, and carry the overlaps onto the overlaps, paste to a
homeomorphism of the spaces.  Pieces and slabs of decompositions along tori are glued so.

## Main results

* `LowDimensionalTopology.exists_homeomorph_of_closed_cover`.
-/

open Set Topology

namespace LowDimensionalTopology

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Finite ι]

/-- **Pasting homeomorphisms.**  Agreement is asked in both directions. -/
theorem exists_homeomorph_of_closed_cover {A : ι → Set X} {B : ι → Set Y}
    (hA : ∀ i, IsClosed (A i)) (hB : ∀ i, IsClosed (B i)) (hAc : ∀ x, ∃ i, x ∈ A i)
    (hBc : ∀ y, ∃ i, y ∈ B i) (f : ∀ i, A i ≃ₜ B i)
    (hf : ∀ i j x (hi : x ∈ A i) (hj : x ∈ A j), (f i ⟨x, hi⟩ : Y) = f j ⟨x, hj⟩)
    (hg : ∀ i j y (hi : y ∈ B i) (hj : y ∈ B j),
      ((f i).symm ⟨y, hi⟩ : X) = (f j).symm ⟨y, hj⟩) :
    ∃ F : X ≃ₜ Y, ∀ i (x : A i), F x = f i x := by
  choose i hi using hAc
  choose j hj using hBc
  let F : X → Y := fun x => f (i x) ⟨x, hi x⟩
  let G : Y → X := fun y => (f (j y)).symm ⟨y, hj y⟩
  have hF : ∀ k (x : A k), F x = f k x := fun k x => hf _ k x (hi x) x.2
  have hG : ∀ k (y : B k), G y = (f k).symm y := fun k y => hg _ k y (hj y) y.2
  have hFc : Continuous F := (locallyFinite_of_finite A).continuous
    (iUnion_eq_univ_iff.2 fun x => ⟨i x, hi x⟩) hA fun k =>
      continuousOn_iff_continuous_domRestrict.2
        ((continuous_subtype_val.comp (f k).continuous).congr fun x => (hF k x).symm)
  have hGc : Continuous G := (locallyFinite_of_finite B).continuous
    (iUnion_eq_univ_iff.2 fun y => ⟨j y, hj y⟩) hB fun k =>
      continuousOn_iff_continuous_domRestrict.2
        ((continuous_subtype_val.comp (f k).symm.continuous).congr fun y => (hG k y).symm)
  have hl : Function.LeftInverse G F := fun x => (hG (i x) _).trans (by simp)
  have hr : Function.RightInverse G F := fun y => (hF (j y) _).trans (by simp)
  exact ⟨⟨⟨F, G, hl, hr⟩, hFc, hGc⟩, hF⟩

end LowDimensionalTopology
