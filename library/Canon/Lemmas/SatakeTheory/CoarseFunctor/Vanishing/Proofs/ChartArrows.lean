import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.OperatorRestriction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.AffineStacks
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.InducedCrystals
import Canon.Lemmas.SatakeTheory.Existence.SmoothParts

/-!
# Sections of crystals over affine charts

Over an affine open `W` of a smooth scheme the crystal of differential operators is induced from
the structure sheaf: maps from it are sections.  The chart `W` may be any prestack with an initial
dg point whose image in the de Rham prestack is the inclusion of `W`.

## Main results

* `SatakeTheory.CoarseFunctor.exists_openDeRham_chart`: charts of opens.
* `SatakeTheory.ExtendsReductionPoints.nonempty_operatorModule_iso`: the crystal of operators
  restricts to that of an open subscheme.
* `SatakeTheory.ExtendsReductionPoints.exists_chartArrow`: its maps are the sections.
-/

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat Opposite
  Simplicial SSet
open DerivedCategory (singleFunctor)
open DerivedGeometry.SmoothCrystals (fromKFlat)
open LanglandsTheory.CrystalPoint (dgPoint finiteTypePoints isSeparated_of_fullSubcategory
  ofReductionPoint openDeRham schemePrestack smooth_of_fullSubcategory toDgPoints)

noncomputable section

namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

namespace CoarseFunctor

/-- An open immersion is an isomorphism onto its image. -/
theorem exists_isIso_openι_eq {B : Scheme.{u}} {A X : Over B} {W : X.left.Opens} (p : A ⟶ X)
    [IsOpenImmersion p.left] (hW : Set.range p.left = W) :
    ∃ q : A ⟶ openOver W, IsIso q ∧ q ≫ openι W = p := by
  obtain ⟨q, hq, -⟩ := openOver_lift W p hW.le
  have h : q.left ≫ W.ι = p.left := congrArg CommaMorphism.left hq
  have : IsOpenImmersion (q.left ≫ W.ι) := h ▸ ‹IsOpenImmersion p.left›
  have : IsOpenImmersion q.left := IsOpenImmersion.of_comp _ W.ι
  have : IsIso q.left := by
    refine isIso_of_isOpenImmersion_of_opensRange_eq_top _ (top_le_iff.1 fun x _ => ?_)
    obtain ⟨a, ha⟩ := hW.ge x.2
    exact ⟨a, W.ι.injective ((congrArg (fun f : A.left ⟶ X.left => f a) h).trans ha)⟩
  have : IsIso ((Over.forget B).map q) := ‹IsIso q.left›
  exact ⟨q, isIso_of_reflects_iso q (Over.forget B), hq⟩

variable {k : Type u} [Field k]

/-- The points of the de Rham prestack of an open are points of that of the scheme. -/
theorem mono_dgPointsMap_openDeRham [CharZero k] {X : Over (Spec (CommRingCat.of k))}
    (W : X.left.Opens) : Mono (dgPointsMap (openDeRham W)) := by
  have := LanglandsTheory.CrystalPoint.mono_schemePoints_openι W
  exact MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u + 1})
    (isPullback_dgPointsMap (openDeRham W)) (MorphismProperty.monomorphisms.infer_property _
      (hf := mono_points_functorDeRham ((Scheme.schemePoints (CommRingCat.of k)).map (openι W))))

variable [CharZero k]

/-- The dg point of a point in a reduction. -/
theorem finiteTypePoints_app {X : Over (Spec (CommRingCat.of k))} (p : ReductionPoint X) :
    (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm p) = dgPoint ((ofReductionPoint X).obj p) :=
  congrArg ((toDgPoints (schemePrestack X)).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- **Charts of opens**: a point in the reduction of an algebra with image in an open `W` is that of
a prestack over the de Rham prestack of `W` with an initial dg point. -/
theorem exists_openDeRham_chart {X : Over (Spec (CommRingCat.of k))} {W : X.left.Opens}
    (p : ReductionPoint X) (hW : Set.range p.2.left ⊆ W) :
    ∃ (U : Prestack k) (y : (dgPoints U : SSet.{u + 1}) _⦋0⦌)
      (d : U ⟶ (schemePrestack (openOver W)).deRham), IsStronglyInitial y ∧
        (dgPointsMap (d ≫ openDeRham W)).app _ y = dgPoint ((ofReductionPoint X).obj p) := by
  obtain ⟨q, hq, -⟩ := openOver_lift W p.2 hW
  let p' : ReductionPoint (openOver W) := ⟨p.1, q⟩
  let V := (schemePrestack (openOver W)).deRham
  let z := dgPoint ((ofReductionPoint (openOver W)).obj p')
  refine ⟨pointSlice V z.1.1, pointSlice.identityDGPoint V z, pointSlice.toBase V z.1.1,
    pointSlice.isStronglyInitial_identityDGPoint V z (isEquivalence_toAnimated k), ?_⟩
  have ev {A B : SSet.{u + 1}} {f g : A ⟶ B} (h : f = g) (a : A _⦋0⦌) : f.app _ a = g.app _ a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) a
  refine (ev (dgPointsMap_comp _ (openDeRham W)) _).trans ?_
  refine (congrArg ((dgPointsMap (openDeRham W)).app (op ⦋0⦌))
    ((pointSlice.dgPointsMap_identityDGPoint V z).trans (finiteTypePoints_app p').symm)).trans ?_
  refine (ev (LanglandsTheory.CrystalPoint.finiteTypePoints_natural (openι W))
    (nerveEquiv.symm p')).symm.trans (Eq.trans ?_ (finiteTypePoints_app p))
  exact congrArg ((finiteTypePoints X).app (op ⦋0⦌))
    (ComposableArrows.ext₀ (Sigma.ext rfl (heq_of_eq hq)))

/-- Universal arrows from the structure sheaf pull back along equivalences of prestacks. -/
theorem exists_isUniversalArrowTo_comp {U V T : Prestack k} {g : U ⟶ V}
    (hg : IsPointwiseEquivalence g) {c : V ⟶ T} {d : U ⟶ T} (h : g ≫ c = d)
    {M M' : StableHomotopy (isStableCategory_qcoh T)} {η : unitObject V ⟶ (hoPull c).obj M}
    (hη : (hoPull c).IsUniversalArrowTo η) (i : M ≅ M') :
    ∃ a : unitObject U ⟶ (hoPull d).obj M', (hoPull d).IsUniversalArrowTo a := by
  subst h
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have hG : (hoPull g).IsEquivalence := hg.isEquivalence_qcohHo_map
  let u : unitObject U ≅ (hoPull g).obj (unitObject V) :=
    eqToIso (congrArg hoObj (underlyingPullback_structureSheaf g)).symm
  rw [show hoPull (g ≫ c) = hoPull c ⋙ hoPull g from (congrArg (StableHomotopy.map _ _)
    (underlyingPullback_comp g c)).trans (StableHomotopy.map_comp _ _)]
  refine ⟨u.hom ≫ (hoPull g).map (η ≫ (hoPull c).map i.hom), fun K => ?_⟩
  refine (congrArg Function.Bijective (funext fun v => ?_)).mp
    ((u.homCongr (Iso.refl _)).symm.bijective.comp
      (((Functor.FullyFaithful.ofFullyFaithful (hoPull g)).map_bijective _ _).comp
        ((hη K).comp (i.homCongr (Iso.refl K)).symm.bijective)))
  simp [Functor.map_comp]

/-- **Affine charts are stacks of opens**: a prestack over the de Rham prestack of an affine open
`W` with an initial dg point whose image is the inclusion of `W` is the stack of `W`. -/
theorem exists_schemeStack_map {X : Over (Spec (CommRingCat.of k))} {W : X.left.Opens}
    {p : ReductionPoint X} (hp : Algebra.Smooth k p.1.obj) (hp' : IsOpenImmersion p.2.left)
    (hW : Set.range p.2.left = W) {U : Prestack k} {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hy : IsStronglyInitial y) {d : U ⟶ (schemePrestack (openOver W)).deRham}
    (hd : (dgPointsMap (d ≫ openDeRham W)).app _ y = dgPoint ((ofReductionPoint X).obj p))
    {F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k}
    {θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}
    (hθ : ∀ Y, IsUniversalMapTo IsDerivedStack (θ.app Y))
    {s : F.obj (openOver W) ⟶ deRham (F.obj (openOver W))} (hs : IsToDeRham s)
    {φ : deRham (F.obj (openOver W)) ⟶ (schemePrestack (openOver W)).deRham}
    (hφ : ReductionPoint.toDgPoints (θ.app (openOver W)) ≫ dgPointsMap φ =
      finiteTypePoints (openOver W)) :
    ∃ g : U ⟶ F.obj (openOver W), IsPointwiseEquivalence g ∧ g ≫ s ≫ φ = d := by
  obtain ⟨q, hq, hqp⟩ := exists_isIso_openι_eq p.2 hW
  let p' : ReductionPoint (openOver W) := ⟨p.1, q⟩
  have : _root_.IsReduced p'.1.obj := Algebra.Smooth.isReduced_of_field k
  have : IsIso p'.2 := hq
  obtain ⟨z, hz, hz'⟩ := exists_isStronglyInitial_schemeStack hθ hs hφ p'
  have key : (dgPointsMap d).app _ y = (dgPointsMap (s ≫ φ)).app _ z := by
    have := mono_dgPointsMap_openDeRham W
    have ev {A B : SSet.{u + 1}} {f g : A ⟶ B} (h : f = g) (a : A _⦋0⦌) : f.app _ a = g.app _ a :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) a
    refine (mono_iff_injective ((dgPointsMap (openDeRham W)).app (op ⦋0⦌))).1 inferInstance ?_
    refine (ev (dgPointsMap_comp d (openDeRham W)) y).symm.trans (hd.trans (Eq.symm ?_))
    refine (congrArg ((dgPointsMap (openDeRham W)).app (op ⦋0⦌))
      (hz'.trans (finiteTypePoints_app p').symm)).trans ?_
    refine (ev (LanglandsTheory.CrystalPoint.finiteTypePoints_natural (openι W))
      (nerveEquiv.symm p')).symm.trans (Eq.trans ?_ (finiteTypePoints_app p))
    exact congrArg ((finiteTypePoints X).app (op ⦋0⦌))
      (ComposableArrows.ext₀ (Sigma.ext rfl (heq_of_eq hqp)))
  exact exists_isPointwiseEquivalence_comp_eq (isDiscreteLeftFibration_functorDeRham _) hy hz key

end CoarseFunctor

open CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]
  [hD : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
  (hE : ExtendsReductionPoints E)

include hE

/-- Pullbacks of crystals are the inverse images of D-modules. -/
theorem ExtendsReductionPoints.nonempty_pullback_iso
    {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X) :
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
        (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor) := by
  obtain ⟨Φ, Λ, hΦ, -, h⟩ := hE
  obtain ⟨s, l, hs, hl, ⟨e⟩⟩ := h X
  obtain ⟨s', l', hs', hl', ⟨e'⟩⟩ := h Y
  have := quasicategory_qcoh (((smoothSeparatedFiniteType k).ι ⋙ schemeDeRham k).obj Y)
  exact nonempty_comp_iso_of_areNaturallyEquivalent (transferKFlat f.hom)
    (areNaturallyEquivalent_transferKFlat (fun _ h => h.1) hΦ f hs hs' hl hl')
    (Functor.associator _ _ _ ≪≫ e) (Functor.associator _ _ _ ≪≫ e')

/-- **The crystal of operators** of an open subscheme is the restriction of that of the scheme. -/
theorem ExtendsReductionPoints.nonempty_operatorModule_iso
    {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X)
    [IsOpenImmersion f.hom.left] :
    Nonempty ((hoPull ((schemeDeRham k).map f.hom)).obj
      ((E X).obj ((singleFunctor _ 0).obj (operatorModule X.obj))) ≅
        (E Y).obj ((singleFunctor _ 0).obj (operatorModule Y.obj))) := by
  obtain ⟨i⟩ := hE.nonempty_pullback_iso f
  obtain ⟨-, -, h, -⟩ := exists_isCrystalComparison_pullback.{w} k
  obtain ⟨α⟩ := nonempty_singleCrystal_pullback_iso f (h X) i 0
  obtain ⟨β⟩ := nonempty_transferDModule_operatorModule_iso f.hom
  exact ⟨α.app (operatorModule X.obj) ≪≫ (singleFunctor _ 0 ⋙ E Y).mapIso β⟩

/-- **Sections of crystals over an affine chart** `U` of a smooth scheme, with image `W`, are the
maps from the crystal of differential operators, restricted to `W`. -/
theorem ExtendsReductionPoints.exists_chartArrow
    (X : (smoothSeparatedFiniteType k).FullSubcategory) {W : X.obj.left.Opens}
    {p : ReductionPoint X.obj} (hp : Algebra.Smooth k p.1.obj) (hp' : IsOpenImmersion p.2.left)
    (hW : Set.range p.2.left = W) {U : Prestack k} {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hy : IsStronglyInitial y) {d : U ⟶ (schemePrestack (openOver W)).deRham}
    (hd : (dgPointsMap (d ≫ openDeRham W)).app _ y = dgPoint ((ofReductionPoint X.obj).obj p)) :
    ∃ a : unitObject U ⟶ (hoPull d).obj ((hoPull (openDeRham W)).obj
        ((E X).obj ((singleFunctor _ 0).obj (operatorModule X.obj)))),
      ∀ K, Function.Bijective fun v : (hoPull (openDeRham W)).obj
        ((E X).obj ((singleFunctor _ 0).obj (operatorModule X.obj))) ⟶ K =>
          a ≫ (hoPull d).map v := by
  have : IsOpenImmersion (openι W).left := inferInstanceAs (IsOpenImmersion W.ι)
  let Y : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨openOver W, smoothSeparatedFiniteType_of_isOpenImmersion X.property (openι W)⟩
  let j : Y ⟶ X := ObjectProperty.homMk (openι W)
  have : IsOpenImmersion j.hom.left := inferInstanceAs (IsOpenImmersion W.ι)
  obtain ⟨i⟩ := hE.nonempty_operatorModule_iso j
  obtain ⟨F, θ, hθ, -, hcl⟩ := exists_schemeStacks_points k
  obtain ⟨s, hs⟩ := exists_isToDeRham (F.obj Y.obj)
  obtain ⟨φ, -, hφ⟩ := exists_deRham_reductionPoints (θ.app Y.obj) (hcl Y.obj)
  obtain ⟨η, hη⟩ := hE.exists_operatorArrow Y hθ hs hφ
  obtain ⟨g, hg, hgd⟩ := exists_schemeStack_map hp hp' hW hy hd hθ hs hφ
  exact exists_isUniversalArrowTo_comp hg hgd hη i.symm

end SatakeTheory

end
