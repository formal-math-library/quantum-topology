import Canon.Lemmas.MainEquivalence.Deformations.Proofs.FullRepresentations
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor

/-!
# The sheaves of representations determine the maps of representations

On a classifying stack two maps of representations with the same map of sheaves are equal.

## Main result

* `SatakeTheory.MainEquivalence.IsRealisation.faithful_sheaves`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.PerfectStacks DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

/-- **The sheaves of representations** are a faithful functor. -/
theorem IsRealisation.faithful_sheaves {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {Z : Prestack k}
    {η : classifyingPoints k H ⟶ Z.obj} {G : _} (hG : IsRealisation η G) :
    hG.sheaves.Faithful := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have : (toComod k H).Faithful := ⟨fun h ↦ FDComod.hom_ext (Comod.hom_ext_iff.1 h)⟩
  have := (fullyFaithful_representationSheaf (hm := hm) hG.isSymMon hG.isEquivalence).2
  exact .of_iso (Functor.isoWhiskerLeft (toComod k H) (representationColoursIso hG.isSymMon) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight degreeZeroPointIso
      (complexColours (D := qcohMonoidal hm Z) (isSymMonFunctor_toSections_comp hG.isSymMon)))

end SatakeTheory.MainEquivalence
