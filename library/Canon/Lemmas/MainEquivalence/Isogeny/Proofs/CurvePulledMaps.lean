import Canon.Lemmas.MainEquivalence.Isogeny.CurveLifts
import Canon.Lemmas.MainEquivalence.Isogeny.HeckeChains
import Canon.Lemmas.MainEquivalence.Isogeny.MappedSquares
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PulledGlobalValues
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.UniversalElements
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.OperationTransport
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ReachedVanishing

/-!
# Maps of crystals on chains of Hecke actions and on the curve

The chains of Hecke actions over an operation with the module as output are those on the curve.  So
are those with a lift of their part along an isogeny.

## Main results

* `MainEquivalence.bijective_sheafPullback_toHeckeLifts`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra Opposite DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.ModuleFibre
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (sheafPullback qcohHo)

noncomputable section

namespace MainEquivalence

section Squares

variable {k : Type u} [Field k] [CharZero k] {A A' P P' : ClassicalPrestack k}
  {S : A.toBasedCategory ⥤ᵇ P.toBasedCategory} {J : A'.toBasedCategory ⥤ᵇ P'.toBasedCategory}
  {I : A.toBasedCategory ⥤ᵇ A'.toBasedCategory} {E : P.toBasedCategory ⥤ᵇ P'.toBasedCategory}

/-- Isomorphic functors are bijective on the same maps. -/
theorem bijective_map_of_natIso {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (i : F ≅ G)
    {M N : C} (h : Function.Bijective (F.map : (M ⟶ N) → _)) :
    Function.Bijective (G.map : (M ⟶ N) → _) := by
  have e : (G.map : (M ⟶ N) → _) = (i.app M).homCongr (i.app N) ∘ F.map :=
    funext fun f => (NatIso.naturality_1 i f).symm
  exact e ▸ (Equiv.bijective _).comp h

/-- **Maps of crystals pull back bijectively** along a morphism that is another one up to
equivalences. -/
theorem bijective_sheafPullback_of_square (hI : IsPointEquivalence I) (hE : IsPointEquivalence E)
    (α : I.comp J ⟶ S.comp E) {M N : qcohHo.obj (op P'.deRham)}
    (h : Function.Bijective ((sheafPullback (deRhamMap S)).map :
      ((sheafPullback (deRhamMap E)).obj M ⟶ (sheafPullback (deRhamMap E)).obj N) → _)) :
    Function.Bijective ((sheafPullback (deRhamMap J)).map : (M ⟶ N) → _) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have : (sheafPullback (deRhamMap I)).IsEquivalence :=
    hI.isPointwiseEquivalence.isEquivalence_qcohHo_map
  have : (sheafPullback (deRhamMap E)).IsEquivalence :=
    hE.isPointwiseEquivalence.isEquivalence_qcohHo_map
  obtain ⟨i⟩ := nonempty_sheafPullback_iso α
  rw [sheafPullback_deRhamMap_comp, sheafPullback_deRhamMap_comp] at i
  have h' := bijective_map_of_natIso i.symm (h.comp
    ((Functor.FullyFaithful.ofFullyFaithful (sheafPullback (deRhamMap E))).map_bijective M N))
  exact (Function.Bijective.of_comp_iff' ((Functor.FullyFaithful.ofFullyFaithful (sheafPullback
    (deRhamMap I))).map_bijective _ _) _).1 h'

end Squares

/-- Maps of objects over one operation that fix the algebra agree over operations and algebras. -/
theorem map_eq_of_isHomLift_id {k : Type u} [CommRing k] {B C : Type (u + 1)} [Category.{0} B]
    [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
    {hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
      ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
    {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
      p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g} {σ : B}
    {a b : (operationFibre p hlift hfac σ).obj} {m m' : a ⟶ b} {R : CommAlgCat.{u} k}
    (h : (operationFibre p hlift hfac σ).p.IsHomLift (𝟙 R) m)
    (h' : (operationFibre p hlift hfac σ).p.IsHomLift (𝟙 R) m') : p.map m.1 = p.map m'.1 :=
  Prod.ext ((fiber_map_fst p m).trans (fiber_map_fst p m').symm)
    ((IsHomLift.fac' (operationFibre p hlift hfac σ).p (𝟙 R) m).trans
      (IsHomLift.fac' (operationFibre p hlift hfac σ).p (𝟙 R) m').symm)

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) {χ : RatioFamily.{u, u + 1} L₂}
  (hχ : IsDetRatio χ) (hG₂ : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ)

/-- The arrow to a part of a chain on the curve, among chains of Hecke actions. -/
theorem transportHom_comp_inclusionTransport (x : (rootedCurveFibre L₂ ρ).obj) :
    Collage.inclLeft.map (transportHom (rootedCurveBase L₂) (rootedCurveBase_exists_lift L₂) o x) ≫
        ((inclusionTransport hG₂ o).toNatTrans.app x).1 =
      transportHom (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG₂)
        (ModuleOperation.toOperation.map o) ((chainInclusion hG₂ ρ).obj x) :=
  (fibreTransportApp_spec Collage.inclLeft ModuleOperation.toOperation (inclLeft_comp_toBase χ hχ)
    (rootedCurveBase_exists_lift L₂) (exists_isHomLift_of_leftFibrations hG₂)
    (existsUnique_factor_of_leftFibrations hG₂) o x).2

/-- The arrow to a part of a chain on the curve along an isogeny. -/
theorem transportHom_comp_curveTransportAlong (x : (rootedCurveFibre L₁ ρ).obj) :
    transportHom (rootedCurveBase L₂) (rootedCurveBase_exists_lift L₂) o
          ((curveFibreMap i ρ).obj x) ≫
        ((curveTransportAlong i o).inv.toNatTrans.app x).1 =
      (rootedGlobalFunctor X i).map
        (transportHom (rootedCurveBase L₁) (rootedCurveBase_exists_lift L₁) o x) :=
  PointArrows.transportHom_comp_transportAlong (rootedCurveBase_exists_lift L₁)
    (rootedCurveBase_existsUnique_factor L₁) (rootedCurveBase_exists_lift L₂)
    (rootedCurveBase_existsUnique_factor L₂) (rootedGlobalFunctor X i) rfl o x

/-- **Over an operation with the module as output the chains of Hecke actions are those on the
curve.** -/
theorem isPointEquivalence_chainInclusion (ρ : ModuleOperation.{u + 1}) :
    IsPointEquivalence (chainInclusion hG₂ ρ) :=
  have : (chainProjection hG₂ ρ).toFunctor.IsEquivalence :=
    isEquivalence_curveProjection χ hχ _ (existsUnique_factor_of_leftFibrations hG₂) ρ
  .of_comp_hom (F := chainProjection hG₂ ρ) (G := BasedFunctor.id _)
    (.of_full_faithful (reachesPoints_curveProjection χ hχ _
      (existsUnique_factor_of_leftFibrations hG₂) ρ))
    ⟨fun _ _ => Function.bijective_id, fun y => ⟨y, 𝟙 y, IsHomLift.id rfl⟩⟩ (𝟙 (BasedFunctor.id _))

variable [Algebra.FiniteType k H₁] (hφ : DetTransfer.{u, u + 1} φ)
  (hG₁ : SSet.leftFibrations (nerveMap
    (HeckeChain.toBase (ratioAlong hφ i χ) (isDetRatio_ratioAlong hφ i hχ))))

/-- The chains of Hecke actions over one operation along an isogeny. -/
abbrev heckeFibreMap (σ : HeckeOperation.{u}) :=
  fibreFunctor (heckeChainFunctor hφ i hχ) (𝟭 _) (heckeChainFunctor_toBase hφ i hχ)
    (exists_isHomLift_of_leftFibrations hG₁) (existsUnique_factor_of_leftFibrations hG₁)
    (exists_isHomLift_of_leftFibrations hG₂) (existsUnique_factor_of_leftFibrations hG₂) σ

/-- Their comparison with parts. -/
abbrev heckeTransportAlong {ρ σ : HeckeOperation.{u}} (o : ρ ⟶ σ) :=
  PointArrows.transportAlong (exists_isHomLift_of_leftFibrations hG₁)
    (existsUnique_factor_of_leftFibrations hG₁) (exists_isHomLift_of_leftFibrations hG₂)
    (existsUnique_factor_of_leftFibrations hG₂) (heckeChainFunctor hφ i hχ)
    (heckeChainFunctor_toBase hφ i hχ) o

/-- The chains on the curve along an isogeny, among those of Hecke actions. -/
def inclusionAlong (σ : ModuleOperation.{u + 1}) :
    (curveFibreMap i σ).comp (chainInclusion hG₂ σ) ⟶ (chainInclusion hG₁ σ).comp
      (heckeFibreMap i hχ hG₂ hφ hG₁ (ModuleOperation.toOperation.obj σ)) :=
  𝟙 ((curveFibreMap i σ).comp (chainInclusion hG₂ σ))

/-- The isomorphism of a chain on the curve as one with a lift of a part. -/
theorem mapFiberProductHom_inclusionTransport (x : (rootedCurveFibre L₁ ρ).obj) :
    (mapFiberProductHom (inclusionTransport hG₂ o)
        (inclusionAlong i hχ hG₂ hφ hG₁ σ)).toNatTrans.app ((toCurveLifts i o).obj x) =
      (heckeTransportAlong i hχ hG₂ hφ hG₁ (ModuleOperation.toOperation.map o)).inv.toNatTrans.app
          ((chainInclusion hG₁ ρ).obj x) ≫
        (heckeFibreMap i hχ hG₂ hφ hG₁ (ModuleOperation.toOperation.obj σ)).map
          ((CoarseFunctor.invTransformation (inclusionTransport hG₁ o)).toNatTrans.app x) := by
  let v := (CoarseFunctor.invTransformation (inclusionTransport hG₁ o)).toNatTrans.app x
  refine Subtype.ext (hom_ext_of_comp (existsUnique_factor_of_leftFibrations hG₂)
    (transportHom (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG₂)
      (ModuleOperation.toOperation.map o) ((chainInclusion hG₂ ρ).obj ((curveFibreMap i ρ).obj x)))
    ?_ ?_)
  · refine map_eq_of_isHomLift_id (R := (rootedCurveFibre L₁ ρ).p.obj x) ?_ ?_
    · exact (mapFiberProductHom (inclusionTransport hG₂ o)
        (inclusionAlong i hχ hG₂ hφ hG₁ σ)).isHomLift ((toCurveLifts i o).w_obj x)
    · have h₁ := (heckeTransportAlong i hχ hG₂ hφ hG₁
        (ModuleOperation.toOperation.map o)).inv.isHomLift ((chainInclusion hG₁ ρ).w_obj x)
      have h₂ := ((heckeFibreMap i hχ hG₂ hφ hG₁ (ModuleOperation.toOperation.obj σ)).isHomLift_iff
        _ v).2 ((CoarseFunctor.invTransformation (inclusionTransport hG₁ o)).isHomLift' x)
      exact @IsHomLift.comp_of_lift_id _ _ _ _ _ _ _ _ _ _ _ h₁ h₂
  · have h₁ := transportHom_comp_inclusionTransport hχ hG₂ o ((curveFibreMap i ρ).obj x)
    have h₂ := transportHom_comp_curveTransportAlong i o x
    have h₃ := congrArg Subtype.val (comp_mapFiberProductHom (inclusionTransport hG₂ o)
      (inclusionAlong i hχ hG₂ hφ hG₁ σ) ((toCurveLifts i o).obj x))
    have h₄ := PointArrows.transportHom_comp_transportAlong (exists_isHomLift_of_leftFibrations hG₁)
      (existsUnique_factor_of_leftFibrations hG₁) (exists_isHomLift_of_leftFibrations hG₂)
      (existsUnique_factor_of_leftFibrations hG₂) (heckeChainFunctor hφ i hχ)
      (heckeChainFunctor_toBase hφ i hχ) (ModuleOperation.toOperation.map o)
        ((chainInclusion hG₁ ρ).obj x)
    have h₅ := transportHom_comp_inclusionTransport (isDetRatio_ratioAlong hφ i hχ) hG₁ o x
    have h₆ := congrArg Subtype.val (@IsIso.hom_inv_id _ _ _ _ _
      (CoarseFunctor.isIso_transformation_app (inclusionTransport hG₁ o) x))
    refine (congrArg (· ≫ _) h₁.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h₃).trans ?_))
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₄)).symm
    refine Eq.trans ?_ ((heckeChainFunctor hφ i hχ).map_comp (transportHom _ _
      (ModuleOperation.toOperation.map o) ((chainInclusion hG₁ ρ).obj x)) v.1)
    refine Eq.trans ?_ (congrArg (heckeChainFunctor hφ i hχ).map ((congrArg (· ≫ v.1) h₅.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₆).trans (Category.comp_id _))))).symm
    let F : RootedGlobalChain.{u, u + 1} L₂ ⥤ HeckeChain χ hχ := Collage.inclLeft
    refine ((congrArg (F.map _ ≫ ·) (Category.comp_id (F.map _))).trans
      (F.map_comp _ _).symm).trans ?_
    exact congrArg F.map h₂

/-- **The chains on the curve with a lift of a part** among those of Hecke actions. -/
def liftsInclusion : (curveLifts i o).toBasedCategory ⥤ᵇ
    (heckeLifts (heckeChainFunctor_toBase hφ i hχ) hG₁ hG₂
      (ModuleOperation.toOperation.map o)).toBasedCategory :=
  mapFiberProduct (inclusionTransport hG₂ o) (inclusionAlong i hχ hG₂ hφ hG₁ σ)

/-- The map to chains with a lift of a part, on the curve and among chains of Hecke actions. -/
def liftsInclusionAlong : (chainInclusion hG₁ ρ).comp (toHeckeLifts
      (heckeChainFunctor_toBase hφ i hχ) hG₁ hG₂ (ModuleOperation.toOperation.map o)) ⟶
    (toCurveLifts i o).comp (liftsInclusion i hχ hG₂ o hφ hG₁) where
  app x := ⟨𝟙 _, (CoarseFunctor.invTransformation (inclusionTransport hG₁ o)).toNatTrans.app x,
    (congrArg (· ≫ _) ((chainTransport hG₂ o).map_id _)).trans ((Category.id_comp _).trans
      (mapFiberProductHom_inclusionTransport i hχ hG₂ o hφ hG₁ x))⟩
  naturality _ _ m := ClassicalPrestack.FiberProductPoint.Hom.ext
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((CoarseFunctor.invTransformation (inclusionTransport hG₁ o)).toNatTrans.naturality m)
  isHomLift' x := IsHomLift.of_fac' _ _ _ (BasedFunctor.w_obj _ x) (BasedFunctor.w_obj _ x)
    (@IsHomLift.fac' _ _ _ _ (chainFibre hG₂ ρ).p _ _ _ _ (𝟙 _) (𝟙 _)
      (IsHomLift.id (BasedFunctor.w_obj ((curveFibreMap i ρ).comp (chainInclusion hG₂ ρ)) x)))

/-- **Maps of crystals on chains of Hecke actions** with a lift of a part are those of the pullbacks
to all chains when this holds on the curve. -/
theorem bijective_sheafPullback_toHeckeLifts [CharZero k]
    {M N : qcohHo.obj (op (heckeLifts (heckeChainFunctor_toBase hφ i hχ) hG₁ hG₂
      (ModuleOperation.toOperation.map o)).deRham)}
    (h : Function.Bijective ((sheafPullback (deRhamMap (toCurveLifts i o))).map :
      ((sheafPullback (deRhamMap (liftsInclusion i hχ hG₂ o hφ hG₁))).obj M ⟶
        (sheafPullback (deRhamMap (liftsInclusion i hχ hG₂ o hφ hG₁))).obj N) → _)) :
    Function.Bijective ((sheafPullback (deRhamMap (toHeckeLifts (heckeChainFunctor_toBase hφ i hχ)
      hG₁ hG₂ (ModuleOperation.toOperation.map o)))).map : (M ⟶ N) → _) :=
  bijective_sheafPullback_of_square (isPointEquivalence_chainInclusion _ hG₁ ρ)
    (isPointEquivalence_mapFiberProduct (isPointEquivalence_chainInclusion hχ hG₂ ρ)
      (isPointEquivalence_chainInclusion _ hG₁ σ) (isPointEquivalence_chainInclusion hχ hG₂ σ))
    (liftsInclusionAlong i hχ hG₂ o hφ hG₁) h

end MainEquivalence

end
