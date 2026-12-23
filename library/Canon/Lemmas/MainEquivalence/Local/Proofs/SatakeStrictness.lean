import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ConstantKernel
import Canon.Lemmas.MainEquivalence.Local.Proofs.LowestValues
import Canon.Lemmas.MainEquivalence.Local.Proofs.SatakeClasses
import Canon.Lemmas.MainEquivalence.Local.UnitValues

/-!
# Satake functors have strict values

A Satake functor takes the representations of the dual group to sheaves on the local Hecke spaces
over one label.  The value at the trivial representation is the unit on chains.  The values at the
other irreducible representations have nothing in the lowest degree at the trivial chains: they are
those of a functor constructed from the Satake category, up to lines on the curve.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `SatakeTheory.MainEquivalence.hasStrictValues_of_isSatakeMap`: Satake functors have strict values,
  keep units and are linear over the ground field.
-/

universe w u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry LanglandsStatement SSet
  DerivedGeometry LanglandsTheory InfinityCat Simplicial
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.Prestack (sheafClass pullbackClass sheafClass_eq_iff)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.LocalHecke SatakeTheory.OneLabel
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup
  smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))] {BG : Prestack k}
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {hH : HopfAlgebra.IsReductive k H}
  {hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {A : Type u} [CommRing A] [HopfAlgebra k A] {η : classifyingPoints k A ⟶ BG.obj}
  {R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X BG))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

section Values

variable {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)}
  (hη : IsClassifyingStack k A η)
  (hR : ∀ V : FDComod.{u, u} k A, ∃ v : (representationFamily X BG) _⦋0⦌,
    R.toFunctor.obj V = HomotopyCategory.mk v ∧
      IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
  (hS : IsSatakeMap P Pd η S) [Quasicategory (localHeckeSheaves k H X)]
  (hΦ : PreservesValuesAndColimits (representationFamily.proj X BG)
    (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (S ≫ (automorphicFamily k H X).ι))
  (hP : HasTuples (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))))

variable [InnerFibration (automorphicFamily.proj k H X)]
  [Quasicategory (automorphicFamily k H X : SSet.{u + 1})]
  (hA₀ : IsCoCartesianFibration (automorphicFamily.proj k H X))
  (hQ : HasTuples (twistedIndex k H X))

include hA₀ hQ hR hS hη in
/-- **The value at the trivial representation** is the unit on chains. -/
theorem isChainUnit_imageFunctor (B)
    (i : (imageFunctor hq hP R hΦ).toFunctor.obj (𝟙_ _) ≅
      ((localRealisation hL hH hq).incl _).obj B)
    (hi : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom) :
    IsChainUnit hL hH ((colourCrystal hL hH (steps 1) (0 : Fin 1)).app _ B.as.as) := by
  have h : IsChainUnit hL hH
      ((stepCrystals hL).obj ((imageFunctor hA₀ hQ R hS.1).toFiber.obj (𝟙_ _))).as.as :=
    isChainUnit_satake hL hH hS.hasSatakeValues hη hR
  have e := sheafClass_colourCrystal_of_iso hq hL hH
    ((imageFunctor hA₀ hQ R hS.1).toFiber.obj (𝟙_ _)) i hi
  obtain ⟨e⟩ := sheafClass_eq_iff.1 e.symm
  exact h.of_iso e

variable {𝒜 : HalfFormAtlas X} {F₀ : AdjointForm k H}
  [∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Z.obj)]
  {E : ∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Z.obj) ⥤
    HoCrystals (schemePrestack Z.obj)}
  (hE₀ : ∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty ((E Z).obj
    ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Z.obj)) ≅
      SSet.hoObj (Prestack.structureSheaf (schemePrestack Z.obj).deRham)))
  (hE : ∀ Z, IsCrystalComparison Z (E Z)) (T : ConstructedSatake hH 𝒜 F₀ hL E P Pd η)
  (hline : HasLineFactors hL R (imageFunctor hA₀ hQ R T.isSatakeMap.1) S)

include hE₀ hE hline hR hS in
/-- **Values at the other irreducible representations** have nothing in the lowest degree at the
trivial chains, if they are those of a constructed functor up to a line. -/
theorem triviallyCoconnective_imageFunctor (V : FDComod.{u, u} k A) [Simple V]
    (hV : IsEmpty (V ≅ 𝟙_ _)) (B)
    (i : (imageFunctor hq hP R hΦ).toFunctor.obj V ≅ ((localRealisation hL hH hq).incl _).obj B)
    (hi : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom) :
    triviallyCoconnective hL hH (steps 1) (0 : Fin 1) (B⟦(1 : ℤ)⟧) := by
  have := T.isEquivalence
  have hC : LanglandsSatake.IsDeltaAtBasePoint T.realisation P (T.system.obj (𝟙_ _)) :=
    isDeltaAtBasePoint_of_isIntersectionCohomologySystem hH
      (T.isIntersectionCohomologySystem 0 _ inferInstance
        (isHighestWeight_zero FDComod.finrank_tensorUnit fun _ => rfl))
  have hV' : Subsingleton (T.system.obj (𝟙_ _) ⟶ T.system.obj V) := by
    have h (f : 𝟙_ (FDComod.{u, u} k A) ⟶ V) : f = 0 := by
      by_contra hf
      have := isIso_of_hom_simple hf
      exact hV.false (asIso f).symm
    exact ⟨fun f g => by
      obtain ⟨f, rfl⟩ := T.system.map_surjective f
      obtain ⟨g, rfl⟩ := T.system.map_surjective g
      rw [h f, h g]⟩
  obtain ⟨B₀, i₀, hi₀⟩ := (localRealisation hL hH hq).exists_iso _ (T.functor.obj_toFunctor V)
  have h₀ := OneLabelFunctor.triviallyCoconnective_shift_of_subsingleton hE₀ hE T.crystal_eq hC
    T.toFunctor_eq hq hV' i₀ hi₀
  obtain ⟨l, -, hl⟩ := hline
  obtain ⟨v, hv', hv⟩ := hR V
  let y := (imageFunctor hA₀ hQ R hS.1).toFiber.obj V
  let y₀ := (imageFunctor hA₀ hQ R T.isSatakeMap.1).toFiber.obj V
  obtain ⟨j, hj⟩ : ∃ j : T.functor.toFunctor.obj V ≅
      (mapHo (T.map ≫ (automorphicFamily k H X).ι)).obj (R.toFunctor.obj V),
        (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) j.hom :=
    hv' ▸ T.exists_iso hv
  have e := sheafClass_colourCrystal_of_iso hq hL hH y i hi
  have e₀ := sheafClass_colourCrystal_of_iso hq hL hH y₀ (j.symm ≪≫ i₀) (by
    have := IsHomLift.lift_id_inv (indexFunctor (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))) (steps 1) j
    exact IsHomLift.comp_of_lift_id _ (steps 1) j.inv i₀.hom)
  refine triviallyCoconnective_shift_of_line ((chainsIso hL _).hom ≫ kindCurve hL true) (l V) ?_ h₀
  rw [e, e₀, sheafClass_stepCrystals, sheafClass_stepCrystals]
  have hy : y.1 = HomotopyCategory.mk (S.app _ v) := congrArg (mapHo S).obj hv'
  have key {x y : TwistedHo k H X} (e : x = y) (hx hy) : crystalClass hL (y := x) hx (alone
      (FactorisationColour.whole 0 true)) = crystalClass hL (y := y) hy (alone _) := by
    subst e
    rfl
  refine (congrArg _ ((key hy _ (hy ▸ y.2)).trans (hl V inferInstance v hv' _))).trans ?_
  refine (map_mul _ _ _).trans (congrArg (· * _) ?_)
  exact Prestack.pullbackClass_pullbackClass _ _ _

end Values

variable {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k A (Module.Dual ℤ Λ)}
  [ConnectedSpace (PrimeSpectrum A)]

/-- **Satake functors have strict values**, keep units and are linear over the ground field. -/
theorem hasStrictValues_of_isSatakeMap (θ : CanonicalSquareRoot X.hom)
    (hA : HopfAlgebra.IsReductive k A) (hdual : P.IsDual Pd) (hη : IsClassifyingStack k A η)
    (hRl : ∀ V (c : k), R.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c)
    (hR : ∀ V : FDComod.{u, u} k A, ∃ v : (representationFamily X BG) _⦋0⦌,
      R.toFunctor.obj V = HomotopyCategory.mk v ∧
        IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    [Quasicategory (localHeckeSheaves k H X)]
    (hΦ : PreservesValuesAndColimits (representationFamily.proj X BG)
      (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) (S ≫ (automorphicFamily k H X).ι))
    (hP : HasTuples (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)))) :
    HasStrictValues hL hH hq (imageFunctor hq hP R hΦ) ∧
      (imageFunctor hq hP R hΦ).KeepsUnitsIn (halfTwisted k H X) hP ∧
        ∀ V (c : k),
          (imageFunctor hq hP R hΦ).toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c := by
  have := hA.1
  have := hH.1
  have : Algebra.FiniteType k A := inferInstance
  have : Algebra.FinitePresentation k H := inferInstance
  have hA₀ : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH)
  have := hA₀.1
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have hQ := hasTuples_automorphicFamily hH hA₀
  have (Z : (smoothSeparatedFiniteType k).FullSubcategory) :
    HasDerivedCategory.{u + 1} (DModule Z.obj) := HasDerivedCategory.standard _
  obtain ⟨𝒜⟩ := nonempty_halfFormAtlas θ
  obtain ⟨F₀⟩ := nonempty_adjointForm hH
  obtain ⟨E, hE, hloc, hpull, hEc, hE₀, hext, -⟩ := exists_monoidal_isCrystalComparison.{u + 1} k
  obtain ⟨T⟩ := nonempty_constructedSatake hH 𝒜 F₀ hL hA hE hloc hpull hEc hE₀ hext hdual hη
  obtain ⟨R', hRe, _, hRl', hR'⟩ := exists_representationLabels X hη
  have hline := T.hasLineFactors hA hRe hRl' hR' hE₀ hE hloc hpull hext.takesExternalFunctors hη hS
    hA₀ hQ
  refine ⟨⟨fun B i hi => isChainUnit_imageFunctor hη hR hS hΦ hP hA₀ hQ B i hi, fun V _ hV B i hi =>
    ?_⟩, ?_, imageFunctor_map_smul hq hP hS.2.1 hΦ hRl⟩
  · obtain ⟨a, ha⟩ : ∃ a : R'.toFunctor.obj V ≅ R.toFunctor.obj V,
        (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (steps 1)) a.hom := by
      obtain ⟨v, hv, hv'⟩ := hR V
      obtain ⟨w, hw, hw'⟩ := hR' V
      rw [hv, hw]
      exact exists_iso_of_isGivenByRepresentation hη hw' hv'
    let b : (imageFunctor hq hP R' hΦ).toFunctor.obj V ≅
        (imageFunctor hq hP R hΦ).toFunctor.obj V :=
      (mapHo (S ≫ (automorphicFamily k H X).ι)).mapIso a
    have hb : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) b.hom :=
      Hecke.isHomLift_map ((mapHomotopyCategory_comp_indexFunctor _ _).trans
        (congrArg indexFunctor hΦ.choose)) ha
    exact triviallyCoconnective_imageFunctor hR' hS hΦ hP hA₀ hQ hE₀ hE T hline V hV B (b ≪≫ i)
      (IsHomLift.comp_of_lift_id _ (steps 1) b.hom i.hom)
  · obtain ⟨e, he⟩ : ∃ e : T.functor.toFunctor.obj (𝟙_ _) ≅
        (mapHo (T.map ≫ (automorphicFamily k H X).ι)).obj (R.toFunctor.obj (𝟙_ _)),
          (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
            (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) e.hom := by
      obtain ⟨v, hv, hv'⟩ := hR (𝟙_ _)
      rw [hv]
      exact T.exists_iso hv'
    obtain ⟨j, hj⟩ := exists_iso_unit hq hL hH T.isSatakeMap hη hR hS
    exact (T.keepsUnitsIn hP).of_unitIso (e ≪≫ j)
      (IsHomLift.comp_of_lift_id _ (steps 1) e.hom j.hom)

end SatakeTheory.MainEquivalence

end
