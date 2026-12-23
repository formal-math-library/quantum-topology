import Canon.Lemmas.MainEquivalence.FacedProducts.Proofs.ColourScalars
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.PointVectors

/-!
# Sheaves of representations are linear

The functor from the representations of an affine group scheme to the sheaves on its classifying
stack keeps multiplication by scalars.

## Main result

* `SatakeTheory.MainEquivalence.IsRealisation.map_smul_id`
-/

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.PerfectStacks LanglandsSpectral SatakeTheory.CoarseFunctor MainEquivalence
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
  {G : (TrivialTorsors.sections k H : SSet.{u + 1}) ⟶ (QCohTensor Z : SSet.{u + 1})}

/-- **Sheaves of representations** keep multiplication by scalars. -/
theorem IsRealisation.map_smul_id (hG : IsRealisation η G) (V : FDComod.{u, u} k H) (c : k) :
    hG.sheaves.map (c • 𝟙 V) = (colourScalar Z c).app _ := by
  have := quasicategory_dgAlgebra k
  let S : FDComod.{u, u} k H ⥤ qcohHo.obj (.op Z) :=
    nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (repObjects
      (isSymMonFunctor_toSections_comp (D := sheafTensor Z) hG.isSymMon).1))
  let i : hG.sheaves ≅ S ⋙ toSheafColours Z :=
    repColoursIso (hm := isCoCartesianFamily_moduleFamilyProj k) hG.isSymMon
  have h : S.map (c • 𝟙 V) = sectionScalar _ c := repObjects_map_smul hG.keepsScalars _ V c
  refine (cancel_mono (i.hom.app V)).1 ((i.hom.naturality (c • 𝟙 V)).trans ?_)
  refine (congrArg (fun x => i.hom.app V ≫ (toSheafColours Z).map x) h).trans ?_
  exact (congrArg (i.hom.app V ≫ ·) (toSheafColours_map_sectionScalar _ c)).trans
    ((colourScalar Z c).naturality (i.hom.app V))

end SatakeTheory.MainEquivalence

end
