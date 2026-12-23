import Canon.Lemmas.DerivedGeometry.MappingPrestack.RelativeMappingStack
import Canon.Lemmas.DerivedGeometry.Sieves.CoverBaseChange
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Sieves.ProductDetection

/-!
# Relative mapping stacks by covering sieves

When semifree dg algebras model the animated algebras, derived stacks descend along the covering
sieves, these detect the diagrams that define stacks, and the relative mapping object over a
derived stack into a derived stack is a derived stack.

## Main results

* `DerivedGeometry.IsEtaleCover.restricts`: descent along covering sieves.
* `DerivedGeometry.isDerivedStack_relativeMaps_of_isEquivalence`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.LeftLocalization
open InfinityCat.mappingFibration

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Derived stacks descend along covering sieves.** -/
theorem IsEtaleCover.restricts (hE : InfinityCat.IsEquivalence (toAnimated k))
    {V : Over (animatedAlgebras k)} (hV : IsDerivedStack V) {b : (animatedAlgebras k) _⦋0⦌}
    {R : (LeftLocalization.slice b).Subcomplex} (hR : IsEtaleCover b R) :
    Restricts (subι (sliceEnd b) R) V := by
  rcases hR with ⟨v, hv, hv', rfl⟩ | ⟨n, F, v, hF, hb, hv, rfl⟩
  · exact HasEtaleDescent.restricts_sieve hE hV.1 hV.2.2 v hv hv'
  · exact PreservesFiniteProductsOfPoints.restricts_sieve hE hF hV.1 hV.2.1 hb v hv

/-- **Relative mapping stacks.** For derived stacks `S` and `V` and a left fibration `Q` over
`S`, the relative mapping object of `Q` into `V` is a derived stack. -/
theorem isDerivedStack_relativeMaps_of_isEquivalence
    (hE : InfinityCat.IsEquivalence (toAnimated k)) {S V : Over (animatedAlgebras k)}
    (hS : IsDerivedStack S) (hV : IsDerivedStack V) {Q : Over S.left}
    (hQ : leftFibrations Q.hom) : IsDerivedStack (relativeMaps Q V) :=
  isDerivedStack_relativeMaps hE hS hV hQ IsEtaleCover
    (fun _ _ hR z ↦ hR.exists_baseChange hE z)
    (fun _ _ hR ↦ ⟨hR.leftFibrations_ι, hR.restricts hE hV⟩)
    (fun _ _ hF l _ hM h ↦ restricts_product_of_covers hE hF hS.1 l hM h)
    (fun _ _ _ hf hf' _ hX l _ hM h ↦ restricts_conerve_of_covers hS.1 hf hf' hX l hM h)

end SatakeTheory.RankOne.DerivedGeometry

end
