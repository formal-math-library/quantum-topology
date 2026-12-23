import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CompactSpread
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CompactObjects
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorDetection

/-!
# Products of compact crystals with dualisable sheaves

Let `B` be a prestack and consider the prestack of tuples of points of a curve with a map to `B`
from the neighbourhood of the entries.  Compact crystals on the tuples and dualisable sheaves on
`B`, one for each entry, have products there.  If `B` is the classifying stack of a connected
reductive group, then these are compact.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.crystalClasses`: the classes of these sheaves.
* `SatakeTheory.CoarseFunctor.factorsFiniteSums_of_mem_crystalClasses`: they are compact.
-/

universe u

open CategoryTheory Simplicial AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack SSet
  InfinityCat LanglandsStatement SatakeTheory.Tori
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (B : Prestack k)
  (J : Type u) [Fintype J]

/-- The classes of the products of a compact crystal on the tuples of points with dualisable sheaves
at the entries. -/
def crystalClasses : Set (SheafClasses (spreadPrestack X B J)) :=
  {c | ∃ (N : (QCoh (tuplesDeRham X J) : SSet.{u + 1}) _⦋0⦌) (v : J → SheafClasses B),
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 N ∧ (∀ j, v j ∈ dualisableClasses B) ∧
      c = pullbackClass (spreadProj X B J) (sheafClass N) * spreadClass X v}

variable {X B J} [IsAlgClosed k] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {H : Type u}
  [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {η : classifyingPoints k H ⟶ B.obj}

/-- **Products of compact crystals with dualisable sheaves are compact.** -/
theorem factorsFiniteSums_of_mem_crystalClasses (hη : IsClassifyingStack k H η)
    (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X B)) [Nonempty J]
    {O : (QCoh (spreadPrestack X B J) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O ∈ crystalClasses X B J) : factorsFiniteSums.{u}
      (StableHomotopy (isStableCategory_qcoh (spreadPrestack X B J))) (hoObj O) := by
  obtain ⟨N, v, hN, hv, h⟩ := hO
  have hN' := (StableHomotopy.isCardinalCompact_iff (hC := isStableCategory_qcoh _)
    (isCocomplete_qcoh _) N).1 hN
  have h' := factorsFiniteSums_spreadFunctor hη hH hL hv hN'
  obtain ⟨i⟩ := Tori.nonempty_tensorClass_obj_iso
    (h.trans (congrArg (· * _) (pullbackClass_sheafClass (spreadProj X B J) N)))
  exact (factorsFiniteSums.{u} _).prop_of_iso i h'

end SatakeTheory.CoarseFunctor
