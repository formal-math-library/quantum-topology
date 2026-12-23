import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SheafMultiples
import Canon.Lemmas.MainEquivalence.FacedProducts.Proofs.ColourScalars
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SatakeLines
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SpreadScalars
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ActionKernels
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.ActionScalars

/-!
# Kernels of the actions of colours are linear

A map from the categories of representations to half-twisted crystals preserves colimits and is the
identity on the crystals on tuples, so it is linear over the ground field.  So are the kernels of
the actions of its values.

## Main definition

* `SatakeTheory.MainEquivalence.labelsToFibre`: D-modules as sheaves over a Hecke colour, with
  `SatakeTheory.MainEquivalence.isEquivalence_labelsToFibre`.

## Main results

* `MainEquivalence.IsActionKernel.additive`: kernels are additive in the colour.
* `MainEquivalence.IsActionKernel.map_colourScalar`: they keep multiplication by scalars.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsTheory
  LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsSpectral hiding localOperations localAlgebras
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.LocalHecke (localAlgebras)
open SatakeTheory.ModuleFibre SatakeTheory.Tori
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Colour

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (n s : ℕ)

/-- D-modules on the chains over the identity of a colour, as sheaves over this colour. -/
abbrev labelsToFibre : (Prestack.QCoh (labelsFibre hG n s).deRham : SSet.{u + 1}) ⟶
    fibre (correspondenceFamily.proj (localOperations k H X) (localAlgebras k H X)
      (moduleFamilyProj k)) (nerveEquiv.symm (heckeObject.{u + 1} n).points) :=
  correspondenceFamily.sectionsToFibre (π := FactorisationOperad.toFinPtd)
    (X := (heckeObject.{u + 1} n).points) (r := (0 : Fin 1))
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) (localOperations k H X) (localAlgebras k H X)
    (moduleFamilyProj k) (Prestack.dgPoints.algebra _) (toLabelsFibre hG n s)
    (toLabelsFibre_algebra hG n s)

/-- **Sheaves over a colour are given by their D-modules.** -/
theorem colourSheaves_labelsToFibre : colourSheaves hG n s ≫ labelsToFibre hG n s =
    toFibre (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
      (ComposableArrows.mk₀ (heckeObject.{u + 1} n).points) := by
  have h {Z : SSet.{u + 1}} (ω : Z ⟶ nerve FactorisationOperation.{u + 1}) :
      Sections.toParts ω (ComposableArrows.mk₀ (heckeObject.{u + 1} n).points) (0 : Fin 1) ≫
        partPoints.toIdentity (π := FactorisationOperad.toFinPtd)
          (X := (heckeObject.{u + 1} n).points) (r := (0 : Fin 1))
          (fun _ => Subsingleton.elim (α := Fin 1) _ _) ω 0 = 𝟙 _ :=
    pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      ((Category.assoc _ _ _).trans ((congrArg (Sections.toParts _ _ _ ≫ ·)
        (pullback.lift_snd _ _ _)).trans ((pullback.lift_snd _ _ _).trans
          (Category.id_comp _).symm)))
  obtain ⟨R, hR, hR'⟩ := exists_vertexSections_of_one (π := FactorisationOperad.toFinPtd)
    (X := (heckeObject.{u + 1} n).points) (r := (0 : Fin 1))
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) (localOperations k H X) (localAlgebras k H X)
    (moduleFamilyProj k) (Prestack.dgPoints.algebra _) (toLabelsFibre hG n s)
    (toLabelsFibre_algebra hG n s) (toLabelsFibre_algebra hG n s)
    ((Category.assoc _ _ _).symm.trans ((h _ =≫ toLabelsFibre hG n s).trans (Category.id_comp _)))
  refine (colourSheaves hG n s ≫= hR).symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ toFibre _ _ _ _) (vertexSections_hom_ext fun r' => ?_)).trans
      (Category.id_comp _)))
  obtain rfl : r' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact (Category.assoc _ _ _).trans ((colourSheaves hG n s ≫= hR').trans
    ((colourSheaves_ofLabelsSheaf hG n s).trans (Category.id_comp _).symm))

/-- **These are all sheaves over the colour.** -/
theorem isEquivalence_labelsToFibre [InnerFibration (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))] :
    InfinityCat.IsEquivalence (labelsToFibre hG n s) := by
  have := isIso_ofLabelsSheaf hG n s
  have : IsIso (colourSheaves hG n s) := IsIso.comp_isIso'
    (LocalHecke.isIso_colourValue fun _ => Subsingleton.elim (α := Fin 1) _ _) (Iso.isIso_inv _)
  have h := isEquivalence_toFibre_sheafFamily (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) (heckeObject.{u + 1} n).points
  have := h.1
  refine (isEquivalence_of_isIso (colourSheaves hG n s)).of_comp_left ?_
  exact (colourSheaves_labelsToFibre hG n s).symm ▸ h

/-- A scalar multiplies the sheaf over the colour of a D-module. -/
theorem map_labelsToFibre_sectionScalar
    (M : hoFunctor.obj (Prestack.QCoh (labelsFibre hG n s).deRham : SSet.{u + 1})) (c : k) :
    (mapHomotopyCategory ((truncation 2).map (fibre (correspondenceFamily.proj
        (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k))
          (nerveEquiv.symm (heckeObject.{u + 1} n).points)).ι)).map
      ((hoFunctor.map (labelsToFibre hG n s)).toFunctor.map (sectionScalar M c)) =
        scalarMap _ fun _ => c :=
  (mapHomotopyCategory_comp_map (labelsToFibre hG n s) _ _).symm.trans
    (map_ofSections_sectionScalar (π := FactorisationOperad.toFinPtd)
      (X := (heckeObject.{u + 1} n).points) (r := (0 : Fin 1))
      (fun _ => Subsingleton.elim (α := Fin 1) _ _) (localOperations k H X) (localAlgebras k H X)
      (Prestack.dgPoints.algebra _) (toLabelsFibre hG n s) (toLabelsFibre_algebra hG n s) M c)

end Colour

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (hH : HopfAlgebra.IsReductive k H)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG) (automorphicFamily.proj k H X)
    S) {n s : ℕ} (e : Fin (n + 1) → Fin s)
  {C : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) ⟶
    sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject n).points)}
  (hC : AreNaturallyEquivalent (C ≫ toFullFibre _ _)
    (fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _))

include hC

/-- The D-modules of the values of a map on representations are the values. -/
theorem areNaturallyEquivalent_labelsToFibre :
    AreNaturallyEquivalent (((C ≫ (sectionsInto _ _).ι) ≫ colourSheaves hG n s) ≫
      labelsToFibre hG n s) (fromSpreadSheaves X BG n ≫
        fibreMap (S ≫ (automorphicFamily k H X).ι) (preservesValuesAndColimits_comp hS
          (preservesValuesAndColimits_automorphicInclusion hH)).choose
            (nerveEquiv.symm (heckeObject.{u + 1} n).points)) := by
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  refine (congrArg₂ AreNaturallyEquivalent ?_ (Category.assoc _ _ _)).mp (hC.comp_right (fibreMap
    (automorphicFamily k H X).ι (preservesValuesAndColimits_automorphicInclusion (X := X) hH).choose
      (nerveEquiv.symm (heckeObject.{u + 1} n).points)))
  refine (Category.assoc _ _ _).trans ((C ≫= toFullFibre_fibreMap _ _).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (((C ≫ (sectionsInto _ _).ι) ≫=
    (colourSheaves_labelsToFibre hG n s).symm).trans (Category.assoc _ _ _).symm)

include hH

/-- **The D-modules of the values** on the chains preserve small colimits. -/
theorem preservesSmallColimits_valueSheaves :
    SSet.PreservesSmallColimits.{u} (C ≫ chainSheaves hG e) := by
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  have hΦ := preservesValuesAndColimits_comp hS
    (preservesValuesAndColimits_automorphicInclusion hH)
  have hJ := isEquivalence_labelsToFibre hG n s
  have hF := isEquivalence_fromSpreadSheaves X BG n
  have := hJ.2.1
  have := hF.1
  have := hF.2.1
  have h := FurtherTheory.ModuleAlong.preservesSmallColimits_of_comp hJ
    ((FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
      (areNaturallyEquivalent_labelsToFibre hG hH hS (s := s) hC)).2
        (PresentableObj.preservesSmallColimits_comp hF.preservesSmallColimits (hΦ.choose_spec.2 _)))
  exact (congrArg _ (Category.assoc C _ _)).mp (PresentableObj.preservesSmallColimits_comp h
    (Prestack.preservesSmallColimits_underlyingPullback_field _))

/-- **The D-modules of the values** on the chains keep multiplication by scalars. -/
theorem map_valueSheaves_sectionScalar (hI : IsIdentityOnTuples S)
    (O : hoFunctor.obj (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}))
    (c : k) : (hoFunctor.map (C ≫ chainSheaves hG e)).toFunctor.map (sectionScalar O c) =
      sectionScalar _ c := by
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have : InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) := hq.1
  have : InnerFibration (localProjection k H X) := hq.1
  have := quasicategory_of_innerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))
  have hr := isCoCartesianFibration_representationFamily X BG
  have := hr.1
  have := quasicategory_of_innerFibration (representationFamily.proj X BG)
  have hΦ := preservesValuesAndColimits_comp hS
    (preservesValuesAndColimits_automorphicInclusion hH)
  have hJ := isEquivalence_labelsToFibre hG n s
  have := hJ.2.1
  have := (isEquivalence_fromSpreadSheaves X BG n).1
  have := isEquivalence_hoFunctor_map hJ
  obtain ⟨O, rfl⟩ := HomotopyCategory.mk_surjective O
  let G : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) ⟶
    (Prestack.QCoh (labelsFibre hG n s).deRham : SSet.{u + 1}) :=
      (C ≫ (sectionsInto _ _).ι) ≫ colourSheaves hG n s
  let F := fromSpreadSheaves X BG n ≫ fibreMap (S ≫ (automorphicFamily k H X).ι) hΦ.choose
    (nerveEquiv.symm (heckeObject.{u + 1} n).points)
  let I := (fibre (localProjection k H X) (nerveEquiv.symm (heckeObject.{u + 1} n).points)).ι
  let T := mapHomotopyCategory ((truncation 2).map I)
  let σ := sectionScalar (HomotopyCategory.mk (V := (truncation 2).obj
    (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1})) O) c
  suffices h : (hoFunctor.map G).toFunctor.map σ = sectionScalar _ c from
    (mapHomotopyCategory_comp_map G (Prestack.underlyingPullback _) _).trans
      ((congrArg (hoFunctor.map (Prestack.underlyingPullback _)).toFunctor.map h).trans
        (map_underlyingPullback_sectionScalar _ _ c))
  obtain ⟨i⟩ := (areNaturallyEquivalent_labelsToFibre hG hH hS (s := s) hC).nonempty_iso_hoFunctor
  have hM := isFibreModel_fibreHo (p := localProjection k H X) (heckeObject.{u + 1} n).points
  refine (hoFunctor.map (labelsToFibre hG n s)).toFunctor.map_injective (hM.map_injective
    (Eq.trans ?_ (map_labelsToFibre_sectionScalar hG n s _ c).symm))
  have h₁ : T.map ((hoFunctor.map F).toFunctor.map σ) = scalarMap _ fun _ => c :=
    (mapHomotopyCategory_comp_map F I σ).symm.trans (map_fromSpreadSheaves_sectionScalar _ _ _
      (hasTuples_localHeckeSheaves hH) hΦ.choose (keepsAt_of_preservesValuesAndColimits hr hq hΦ) hI
        O c)
  have h₂ : (hoFunctor.map (labelsToFibre hG n s)).toFunctor.map
      ((hoFunctor.map G).toFunctor.map σ) =
        i.hom.app _ ≫ (hoFunctor.map F).toFunctor.map σ ≫ i.inv.app _ :=
    (mapHomotopyCategory_comp_map G (labelsToFibre hG n s) σ).symm.trans
      (NatIso.naturality_2 i σ).symm
  refine (congrArg T.map h₂).trans ((T.map_comp _ _).trans ((congrArg (T.map _ ≫ ·)
    ((T.map_comp _ _).trans (congrArg (· ≫ T.map _) h₁))).trans ?_))
  exact hom_comp_scalarMap_comp_inv (T.mapIso (i.app (HomotopyCategory.mk O))) c (hM.isHomLift _)

end SatakeTheory.MainEquivalence

namespace MainEquivalence.IsActionKernel

open SatakeTheory SatakeTheory.MainEquivalence

attribute [local instance] additiveColours

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS₀ : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG} {n s : ℕ}
  {e : Fin (n + 1) → Fin s} {𝒦 : sheafColours (spreadPrestack X BG (Labels.{u} n)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)}
  (h : IsActionKernel hS₀ hG e 𝒦) (hH : HopfAlgebra.IsReductive k H)
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG) (automorphicFamily.proj k H X)
    S)

include h hH hS

/-- **Kernels are additive in the colour.** -/
theorem additive : 𝒦.Additive := by
  obtain ⟨C, hC, ⟨i⟩⟩ := h
  have := quasicategory_dgAlgebra k
  let Y := spreadPrestack X BG (Labels.{u} n)
  let T : StableHomotopy (isStableCategory_qcoh Y) ⥤ sheafColours Y := toSheafColours Y
  have : T.Additive :=
    LanglandsTheory.Hecke.additive_sheafToColours (isCoCartesianFamily_moduleFamilyProj k) Y
  have : T.IsEquivalence := Operators.isEquivalence_underlyingToColours (sheafTensor Y)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_qcoh _) (preservesSmallColimits_valueSheaves hG hH hS e hC)
  have : (T ⋙ 𝒦).Additive := Functor.additive_of_iso (F := StableHomotopy.map
    (isStableCategory_qcoh Y) (isStableCategory_qcoh _) (C ≫ chainSheaves hG e)) i.symm
  exact Functor.additive_of_full_essSurj_comp T 𝒦

/-- **Kernels keep multiplication by scalars** of colours. -/
theorem map_colourScalar (hI : IsIdentityOnTuples S)
    (A : sheafColours (spreadPrestack X BG (Labels.{u} n))) (c : k) :
    𝒦.map ((colourScalar _ c).app A) = c • 𝟙 (𝒦.obj A) := by
  obtain ⟨C, hC, ⟨i⟩⟩ := h
  let Y := spreadPrestack X BG (Labels.{u} n)
  have : (toSheafColours Y).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (sheafTensor Y)
  let M := (toSheafColours Y).objPreimage A
  let f : (toSheafColours Y).obj M ≅ A := (toSheafColours Y).objObjPreimageIso A
  have h₁ : 𝒦.map ((colourScalar Y c).app ((toSheafColours Y).obj M)) = c • 𝟙 _ := by
    rw [← toSheafColours_map_sectionScalar]
    refine (NatIso.naturality_2 i (sectionScalar M c)).symm.trans ?_
    refine (congrArg (i.hom.app M ≫ · ≫ i.inv.app M) ((map_valueSheaves_sectionScalar hG hH hS e hC
      hI M c).trans (CoarseFunctor.sectionScalar_eq_smul_id _ c))).trans ?_
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp]
    exact congrArg (c • ·) (i.hom_inv_id_app M)
  refine (cancel_epi (𝒦.map f.hom)).1 ((𝒦.map_comp _ _).symm.trans ((congrArg 𝒦.map
    ((colourScalar Y c).naturality f.hom)).trans ((𝒦.map_comp _ _).trans ?_)))
  refine (congrArg (· ≫ 𝒦.map f.hom) h₁).trans ?_
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

end MainEquivalence.IsActionKernel

end
