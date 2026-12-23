import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.RepresentationElements
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.UnderlyingComplexes
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.UnitScalars
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.FunctorScalars

/-!
# Sheaves of representations are linear

The sheaf of a representation on a classifying stack is additive in the representation, and scalars
act on the structure sheaf as on the trivial representation.

## Main results

* `SatakeTheory.CoarseFunctor.additive_repColours`: sums.
* `SatakeTheory.CoarseFunctor.map_smul_repColour`: scalars.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.PerfectStacks
  DerivedGeometry.TrivialTorsors DerivedGeometry.ComoduleTuple LanglandsSpectral.RankOne
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours monoidalLinearColours linear_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Z : Prestack k}
  {G : (sections k H : SSet.{u + 1}) ⟶ (qcohMonoidal hm Z).total}
  (hG : IsSymMonFunctor (sectionsProj k H) (qcohProj Z) G)

/-- Representations as colours, through the homotopy category. -/
def repColoursIso : degreeZeroPoint k H ⋙ complexColours (D := qcohMonoidal hm Z)
      (isSymMonFunctor_toSections_comp hG) ≅
    (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (repObjects
      (isSymMonFunctor_toSections_comp (D := qcohMonoidal hm Z) hG).1))) ⋙
        underlyingToColours (qcohMonoidal hm Z) :=
  (Functor.isoWhiskerRight degreeZeroPointIso _).symm ≪≫
    Functor.isoWhiskerLeft (toComod k H)
      (representationColoursIso (D := qcohMonoidal hm Z) hG).symm ≪≫
    Functor.isoWhiskerRight (repObjectsIso hG.1 (isSymMonFunctor_toSections_comp
      (D := qcohMonoidal hm Z) hG).1) (underlyingToColours (qcohMonoidal hm Z))

/-- Functors that keep finite sums are additive. -/
theorem additive_of_preservesFiniteCoproducts {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D] [HasBinaryBiproducts C]
    (F : C ⥤ D) [PreservesFiniteCoproducts F] : F.Additive := by
  have : F.PreservesZeroMorphisms := inferInstance
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact Functor.additive_of_preservesBinaryBiproducts F

variable (hGe : InfinityCat.IsEquivalence G)

include hGe in
/-- **Sheaves of representations are additive.** -/
theorem additive_repColours : (degreeZeroPoint k H ⋙ complexColours (D := qcohMonoidal hm Z)
    (isSymMonFunctor_toSections_comp hG)).Additive := by
  have hS := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration
  have hQ := (qcohMonoidal hm Z).isSymmetricMonoidal.isCoCartesianFibration
  have := hS.1
  have := hQ.1
  have hg : InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG.1) :=
    (hGe.isEquivalenceOver hS hQ hG.1).isEquivalence_underlyingMap
  have h := preservesFiniteCoproducts_repObjects hG.1 hg
    (isSymMonFunctor_toSections_comp (D := qcohMonoidal hm Z) hG).1
  have := isEquivalence_underlyingToColours (qcohMonoidal hm Z)
  have : PreservesFiniteCoproducts (underlyingToColours (qcohMonoidal hm Z)) :=
    ⟨fun _ => inferInstance⟩
  have h' : PreservesFiniteCoproducts (degreeZeroPoint k H ⋙ complexColours
      (D := qcohMonoidal hm Z) (isSymMonFunctor_toSections_comp hG)) := by
    have := comp_preservesFiniteCoproducts (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map
      (repObjects (isSymMonFunctor_toSections_comp (D := qcohMonoidal hm Z) hG).1)))
        (underlyingToColours (qcohMonoidal hm Z))
    exact ⟨fun n => preservesColimitsOfShape_of_natIso (repColoursIso hG).symm⟩
  exact additive_of_preservesFiniteCoproducts _

/-- **Sheaves of trivial representations are linear.** -/
theorem map_smul_repColour (hs : KeepsScalars (a := resolutionsMap k H)
      (a' := dgPoints.algebra Z) hG.1) {V : FDComod.{u, u} k H}
    (e : (complexColours (D := qcohMonoidal hm Z) (isSymMonFunctor_toSections_comp hG)).obj
      (repColour V) ≅ 𝟙_ (ColoursQCoh hm Z)) (c : k) :
    (complexColours (D := qcohMonoidal hm Z) (isSymMonFunctor_toSections_comp hG)).map
      (repColourMap (c • 𝟙 V)) = c • (𝟙 _ : (_ : ColoursQCoh hm Z) ⟶ _) := by
  let Q : ComplexColours k H ⥤ ColoursQCoh hm Z :=
    complexColours (D := qcohMonoidal hm Z) (isSymMonFunctor_toSections_comp hG)
  let S : FDComod.{u, u} k H ⥤ StableHomotopy (isStableCategory_qcoh Z) :=
    nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (repObjects
      (isSymMonFunctor_toSections_comp (D := qcohMonoidal hm Z) hG).1))
  let i : degreeZeroPoint k H ⋙ Q ≅ S ⋙ toColours hm Z := repColoursIso hG
  have h₁ : S.map (c • 𝟙 V) = sectionScalar (S.obj V) c := repObjects_map_smul hs _ V c
  obtain ⟨j₀⟩ := nonempty_toColours_unitObject_iso hm Z
  let j : S.obj V ≅ unitObject Z :=
    (toColours hm Z).preimageIso ((i.app V).symm ≪≫ e ≪≫ j₀.symm)
  have h₂ : sectionScalar (S.obj V) c = c • 𝟙 (S.obj V) := by
    refine (cancel_mono j.hom).1 ((sectionScalar_comp j.hom c).trans ?_)
    refine (congrArg (j.hom ≫ ·) (sectionScalar_unitObject Z c)).trans ?_
    rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
  refine (cancel_mono (i.hom.app V)).1 ((i.hom.naturality (c • 𝟙 V)).trans ?_)
  refine (congrArg (fun x => i.hom.app V ≫ (toColours hm Z).map x) (h₁.trans h₂)).trans ?_
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Linear.smul_comp]
  exact congrArg (c • ·) ((Category.comp_id _).trans (Category.id_comp _).symm)

end SatakeTheory.CoarseFunctor

end
