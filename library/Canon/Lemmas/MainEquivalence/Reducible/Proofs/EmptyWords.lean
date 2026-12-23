import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.EmptyTuples
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelWord
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ProductForms

/-!
# Words without labels

The tuples of no points are the point.  So shifts of the structure sheaf are compact there, and the
words without labels in them are shifts of the structure sheaf of the stack of local systems.

## Main results

* `MainEquivalence.compactCrystals_unit_shift`: shifts of the structure sheaf are compact.
* `MainEquivalence.nonempty_labelWords_iso_shift`: words without labels.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne MonoidalCategory
  SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open SatakeTheory.Tori (isEquivalence_colourPullback)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours commShiftPullback

/-- Shifts of the structure sheaf on the point of empty tuples are compact. -/
theorem compactCrystals_unit_shift (i : ℤ) :
    compactCrystals X 0 ((shiftFunctor (ColoursQCoh hm (pointTuples X 0)) i).obj (𝟙_ _)) := by
  have := isIso_toPoint_tuplesDeRham X (ULift.{u} (Fin 0))
  let F := pullbackColourMap hm (toPoint (pointTuples X 0))
  have : F.IsEquivalence := isEquivalence_colourPullback (isPointwiseEquivalence_of_isIso _)
  have : F.asEquivalence.inverse.Additive := Functor.additive_of_preserves_binary_products _
  have h := Triangulated.factorsFiniteSums_obj F.asEquivalence.toAdjunction
    (factorsFiniteSums_of_exactPairing (isPerfectArtinStack_pointPrestack k) (𝟙_ _) (𝟙_ _))
  change compactColours hm _ _
  rw [compactColours_eq]
  exact (factorsFiniteSums.{u} _).le_shift i _
    ((factorsFiniteSums.{u} _).prop_of_iso (Functor.Monoidal.εIso F).symm h)

/-- **Words without labels** are shifts of the structure sheaf. -/
theorem nonempty_labelWords_iso_shift [IsProper X.hom] (x : point k ⟶ schemeDeRham X)
    {B : Prestack k} {𝒰 𝒱 : Type*} [Category* 𝒰] [MonoidalCategory 𝒰] [Category* 𝒱]
    (V : 𝒰 ⥤ sheafColours B) [V.Monoidal] (D : 𝒱 ⥤ 𝒰) {U : 𝒰} (j : U ≅ 𝟙_ 𝒰) (W : Fin 0 → 𝒱)
    (i : ℤ) : Nonempty ((labelWords x V D 0).obj
      ((U, W), (shiftFunctor (ColoursQCoh hm (pointTuples X 0)) i).obj (𝟙_ _)) ≅
        (shiftFunctor (ColoursQCoh hm (localSystems X B)) i).obj (𝟙_ _)) := by
  have := isIso_prodFst (localSystems X B) (isIso_toPoint_tuplesDeRham X (ULift.{u} (Fin 0)))
  let P := pullbackColourMap hm (prod.fst (localSystems X B) (pointTuples X 0))
  let Q := pullbackColourMap hm (prod.snd (localSystems X B) (pointTuples X 0))
  let K := V ⋙ colourPullback (prod.fst (localSystems X B) (pointTuples X 0) ≫ evaluationAt x B)
  have : P.IsEquivalence := isEquivalence_colourPullback (isPointwiseEquivalence_of_isIso _)
  have e : K.obj U ⊗ 𝟙_ _ ≅ 𝟙_ _ := ρ_ _ ≪≫ K.mapIso j ≪≫ (Functor.Monoidal.εIso K).symm
  have e' : Q.obj ((shiftFunctor _ i).obj (𝟙_ _)) ≅ P.obj ((shiftFunctor _ i).obj (𝟙_ _)) :=
    (Q.commShiftIso i).app _ ≪≫ (shiftFunctor _ i).mapIso
      ((Functor.Monoidal.εIso Q).symm ≪≫ Functor.Monoidal.εIso P) ≪≫ ((P.commShiftIso i).app _).symm
  exact ⟨(integrate X _ _).mapIso ((e ⊗ᵢ e') ≪≫ λ_ _) ≪≫
    asIso ((integrateAdjunction X _ _).counit.app _)⟩

end MainEquivalence

end
