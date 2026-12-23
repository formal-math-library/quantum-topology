import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.SectionsValueEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.ExtendKFlat
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.Proofs.CoverLocalisations
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.Proofs.PointsSectionsCriterion
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Resolution.KFlatNerveLocalization

/-!
# Complexes of D-modules localise to sections over classical points if they do so on affine parts

Let `X` be smooth, separated and of finite type over a field of characteristic zero, covered by
finitely many affine opens, and let `Ψ` send K-flat complexes of quasi-coherent D-modules to
sections of the modules over the classical points. If on the points in each open `Ψ` is a
localisation of the complexes of modules over the differential operators of the open, and complexes
supported in an open have Cartesian values along the universal maps to the points in it, then `Ψ`
is a localisation at quasi-isomorphisms.

## Main results

* `DerivedGeometry.SmoothCrystals.isLocalizationAt_sections_of_affine_parts`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  Opposite Simplicial SSet InfinityCat InfinityCat.MarkedPair MonoidalCategory
  CartesianMonoidalCategory CobordismGeneral.Localisation

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

open _root_.DerivedGeometry

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- The extension of a K-projective complex, among the K-flat complexes. -/
abbrev kFlatExtension [Smooth X.hom] [X.left.IsSeparated] {W : X.left.Opens} (hW : IsAffineOpen W)
    (P : CochainComplex (ModuleCat.{u} (differentialOperators k Γ(X.left, W))) ℤ)
    [P.IsKProjective] : (isKFlatDModuleComplex X).FullSubcategory :=
  ⟨extendSectionsComplex hW P, isKFlatDModuleComplex_extendSections_of_isKProjective hW P⟩

/-- It is the extension. -/
def fromKFlatExtensionIso [Smooth X.hom] [X.left.IsSeparated] {W : X.left.Opens}
    (hW : IsAffineOpen W)
    (P : CochainComplex (ModuleCat.{u} (differentialOperators k Γ(X.left, W))) ℤ)
    [P.IsKProjective] :
    ((extendSections hW).mapHomologicalComplex _).obj P ≅
      (fromKFlat X).obj (kFlatExtension hW P) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) fun _ _ _ =>
    (Category.id_comp _).trans (Category.comp_id _).symm

/-- **Complexes of D-modules localise to sections over the classical points when they do so on
affine parts and the supported ones have Cartesian values.** -/
theorem isLocalizationAt_sections_of_affine_parts (hX : smoothSeparatedFiniteType k X) {n : ℕ}
    (W : Fin n → X.left.Opens) (hW : ∀ m, IsAffineOpen (W m)) (hcover : ∀ x, ∃ m, x ∈ W m)
    (Ψ : nerve (isKFlatDModuleComplex X).FullSubcategory ⟶
      sectionsOver (moduleOneProj k) (nerveMap (ReductionPoint.forget X) ≫ resolvedPoints k))
    (hΨ : ∀ e, nerveEdges ((qcQuasiIso X).inverseImage (fromKFlat X)) e →
      (sectionsOver (moduleOneProj k)
        (nerveMap (ReductionPoint.forget X) ≫ resolvedPoints k)).IsInvertibleEdge (Ψ.app _ e))
    (hparts : ∀ m, ∃ c : nerve (CochainComplex
          (ModuleCat.{u} (differentialOperators k Γ(X.left, W m))) ℤ) ⟶
        sectionsOver (moduleOneProj k) ((ReductionPoint.landsInPart (W m)).ι ≫
          nerveMap (ReductionPoint.forget X) ≫ resolvedPoints k),
      IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
        (ModuleCat.{u} (differentialOperators k Γ(X.left, W m))) (ComplexShape.up ℤ))) c ∧
      NatEquiv (Ψ ≫ restriction (moduleOneProj k) (ReductionPoint.landsInPart (W m)).ι rfl)
        (nerveMap (fromKFlat X ⋙ (openSections (hW m)).mapHomologicalComplex _) ≫ c))
    (hcart : ∀ m (K : (isKFlatDModuleComplex X).FullSubcategory),
      (∀ i, IsAffineOpen.IsSupported (W m) (((forgetActionComplex X).obj K.obj).X i)) →
      ∀ (z : ReductionPoint X) (N : (ReductionPoint.landsIn (W m)).FullSubcategory)
        (η : z ⟶ (ReductionPoint.landsIn (W m)).ι.obj N),
        (ReductionPoint.landsIn (W m)).ι.IsUniversalArrowTo η →
        SSet.IsCartesianEdge (moduleOneProj k)
          ((sectionsAt.value (moduleOneProj k)
            (fst (nerve (ReductionPoint X)) Δ[0] ≫
              nerveMap (ReductionPoint.forget X) ≫ resolvedPoints k)
            (stdSimplex.obj₀Equiv.symm 0) (Ψ.app _ (ComposableArrows.mk₀ K))).app _
              (ComposableArrows.mk₁ η))) :
    IsLocalizationAt (nerveEdges ((qcQuasiIso X).inverseImage (fromKFlat X))) Ψ := by
  have := hX.1
  have := hX.2.1
  have := isSeparated_of_smoothSeparatedFiniteType hX
  have := isNoetherian_of_smoothSeparatedFiniteType hX
  have : IsGrothendieckAbelian.{u} (DModule X) :=
    ClassicalLanglands.isGrothendieckAbelian_dModule X
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  have := hq.1
  let v : nerve (ReductionPoint X) ⟶ DGAlgebra k :=
    nerveMap (ReductionPoint.forget X) ≫ resolvedPoints k
  have hQv : Quasicategory (sectionsOver (moduleOneProj k) v) := quasicategory_sectionsOver hq.1 v
  -- the derived categories of `X` and of the opens
  obtain ⟨LA, i, hLA, hi, hAs, hAc, -⟩ :=
    exists_stable_cocomplete_localisation_of_isGrothendieckAbelian (DModule X)
  choose LB j hLB hj hBs hBc _ using fun m =>
    exists_stable_cocomplete_localisation (differentialOperators k Γ(X.left, W m))
  let A' : SSet.QCat.{u + 1} := ⟨LA, hLA⟩
  let i' : nerveQCat (CochainComplex (DModule X) ℤ) ⟶ A' := ObjectProperty.homMk i
  let B' : Fin n → SSet.QCat.{u + 1} := fun m => ⟨LB m, hLB m⟩
  let j' : ∀ m, nerveQCat
      (CochainComplex (ModuleCat.{u} (differentialOperators k Γ(X.left, W m))) ℤ) ⟶ B' m :=
    fun m => ObjectProperty.homMk (j m)
  choose L R hL hR hp a ha using fun m =>
    exists_derived_openSections (hW m) (i := i') (j := j' m) hi (hj m)
  -- the functor from the derived category of `X`
  have hqc : qcQuasiIso X = HomologicalComplex.quasiIso (DModule X) (ComplexShape.up ℤ) :=
    MorphismProperty.ext _ _ fun _ _ f =>
      HomologicalComplex.quasiIso_map_iff_of_preservesHomology f (isQuasicoherentDModule X).ι
  have hi₀ : IsLocalizationAt (nerveEdges ((qcQuasiIso X).inverseImage (fromKFlat X)))
      (nerveMap (fromKFlat X) ≫ i) := isLocalizationAt_nerveMap_fromKFlat (hqc.symm ▸ hi)
  obtain ⟨Φ, hΦ⟩ := CobordismGeneral.Localisation.exists_extension hi₀ hQv Ψ hΨ
  suffices hE : IsEquivalence Φ from
    isLocalizationAt_of_natEquiv inferInstance hQv
      (isLocalizationAt_comp_of_isEquivalence hi₀ hE) hΦ
  -- the functors from the derived categories of the opens
  choose c hc hpart using hparts
  have hQp : ∀ m, Quasicategory (sectionsOver (moduleOneProj k)
      ((ReductionPoint.landsInPart (W m)).ι ≫ v)) := fun m => quasicategory_sectionsOver hq.1 _
  choose T hT hjT using fun m =>
    haveI := hQp m
    haveI := hLB m
    exists_isEquivalence_of_isLocalizationAt (hj m) (hc m)
  obtain ⟨H, htrack, hcrit⟩ := ReductionPoint.exists_parts_criterion W hW hcover
  refine hcrit (C := A') hAs (fun K hK => hasColimitsOfShape_of_isCocomplete hAc hK) Φ
    (D := B') hBs L R a ha T hT (fun m => ?_) (fun m M y => ?_) (fun x hx => ?_)
  · have := hQp m
    have := hLB m
    refine areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hi₀ (hQp m) ?_)
    have e₁ : NatEquiv (i ≫ (L m).hom)
        (nerveMap ((openSections (hW m)).mapHomologicalComplex _) ≫ j m) :=
      natEquiv_of_areNaturallyEquivalent (hL m)
    have e₂ := natEquiv_comp_left (nerveMap (fromKFlat X)) (natEquiv_comp_right e₁ (T m))
    have e₃ := natEquiv_comp_left
      (nerveMap (fromKFlat X) ≫ nerveMap ((openSections (hW m)).mapHomologicalComplex _)) (hjT m)
    have e₄ := natEquiv_comp_right (natEquiv_symm hΦ)
      (restriction (moduleOneProj k) (ReductionPoint.landsInPart (W m)).ι rfl)
    have e₅ : NatEquiv _ _ := natEquiv_trans (natEquiv_symm (hpart m)) e₄
    rw [← nerveMap_trans (fromKFlat X)] at e₅
    simp only [Category.assoc] at e₂ e₃ e₅ ⊢
    exact natEquiv_trans e₂ (natEquiv_trans e₃ e₅)
  · have := hQp m
    have := hLB m
    -- an object over the open is the image of a K-projective complex
    obtain ⟨a₀, ⟨eM⟩⟩ := exists_vertexIso_of_isLocalizationAt (hj m) M
    obtain ⟨P, p, hP, -, hpq⟩ := CochainComplex.exists_isKProjective_free_quasiIso (a₀.obj 0)
    obtain ⟨ep⟩ := nonempty_hoIso_of_edge ((nerve.edgeMk p).map (j m))
      ((isInvertibleEdge_iff_edge _).2 ((hj m).1 _ hpq))
    obtain ⟨eR⟩ := vertexIso_app_of_areNaturallyEquivalent (hR m) (ComposableArrows.mk₀ P)
    let e := fromKFlatExtensionIso (hW m) P
    obtain ⟨eI⟩ := nonempty_hoIso_of_edge ((nerve.edgeMk e.hom).map i)
      ((isInvertibleEdge_iff_edge _).2 (hi.1 _ (show QuasiIso e.hom from inferInstance)))
    obtain ⟨eΦ⟩ := vertexIso_app_of_areNaturallyEquivalent
      (areNaturallyEquivalent_of_natEquiv hΦ) (ComposableArrows.mk₀ (kFlatExtension (hW m) P))
    have ha₀ : a₀ = ComposableArrows.mk₀ (a₀.obj 0) := ComposableArrows.ext₀ rfl
    rw [ha₀] at eM
    let FR := (hoFunctor.map (R m).hom).toFunctor
    let FΦ := (hoFunctor.map Φ).toFunctor
    have hext : (nerveMap ((extendSections (hW m)).mapHomologicalComplex _)).app (op ⦋0⦌)
        (ComposableArrows.mk₀ P) =
          ComposableArrows.mk₀ (((extendSections (hW m)).mapHomologicalComplex _).obj P) :=
      ComposableArrows.ext₀ rfl
    have hflat : (nerveMap (fromKFlat X)).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (kFlatExtension (hW m) P)) =
          ComposableArrows.mk₀ ((fromKFlat X).obj (kFlatExtension (hW m) P)) :=
      ComposableArrows.ext₀ rfl
    let iR : SSet.hoObj (i.app _ (ComposableArrows.mk₀
        (((extendSections (hW m)).mapHomologicalComplex _).obj P))) ≅
          SSet.hoObj ((R m).hom.app _ M) :=
      eqToIso (congrArg (fun y => SSet.hoObj (i.app (op ⦋0⦌) y)) hext.symm) ≪≫ eR.symm ≪≫
        FR.mapIso (ep ≪≫ eM)
    let iso : SSet.hoObj (Ψ.app _ (ComposableArrows.mk₀ (kFlatExtension (hW m) P))) ≅
        SSet.hoObj (Φ.app _ ((R m).hom.app _ M)) :=
      eΦ.symm ≪≫ FΦ.mapIso
        (eqToIso (congrArg (fun y => SSet.hoObj (i.app (op ⦋0⦌) y)) hflat) ≪≫ eI.symm ≪≫ iR)
    obtain ⟨N, η, hη, hτ⟩ := htrack m y
    refine cast (congrArg (SSet.IsCartesianEdge (moduleOneProj k))
      ((SSet.yonedaEquiv_comp _ _).trans
        (congrArg ((sectionsAt.value (moduleOneProj k) _ _ _).app (op ⦋1⦌)) hτ)).symm)
      (isCartesianEdge_value_of_iso hq.1 iso ?_)
    exact hcart m (kFlatExtension (hW m) P)
      (fun l => isSupported_extendSections (hW m) (P.X l)) _ N η hη
  · exact isZero_of_derived_openSections hW hcover (i := i') (j := j') hi hj L hL hx

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

end
