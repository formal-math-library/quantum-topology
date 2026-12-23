import Canon.Lemmas.MainEquivalence.Isogeny.FamilyPullback
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LiftedValues
import Canon.Lemmas.SatakeTheory.HeckeKernel.FibreProducts
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.OperationSpace

/-!
# Universal values on the automorphic spaces along an isogeny

An isogeny of groups maps the chains of Hecke actions over an operation of the first group to those
of the second with a lift of their part to the first.  If maps of sheaves out of the value of a
section on these are those of the pullbacks, universal values pull back along the isogeny.

## Main definitions

* `MainEquivalence.PointArrows.transportAlong`: transports commute with functors.
* `MainEquivalence.PointArrows.imageLifts`: objects with a lift of their image.
* `MainEquivalence.PointArrows.toImageLifts`: the map to them.

## Main results

* `MainEquivalence.isUniversalValue_globalHeckePullback`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra SSet Simplicial Opposite Limits
  InfinityCat MonoidalCategory CartesianMonoidalCategory DerivedGeometry LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory SatakeTheory.HeckeKernel
  SatakeTheory.Tori
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct)

noncomputable section

namespace MainEquivalence

namespace PointArrows

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{0} B]
  {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C'] {p : C ⥤ B × CommAlgCat.{u} k}
  {p' : C' ⥤ B × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  (hlift' : ∀ (a : C') {d : B × CommAlgCat.{u} k} (f : p'.obj a ⟶ d),
    ∃ (b : C') (φ : a ⟶ b), p'.IsHomLift f φ)
  (hfac' : ∀ {a b c : C'} (φ : a ⟶ b) (g : a ⟶ c) (w : p'.obj b ⟶ p'.obj c),
    p'.map φ ≫ w = p'.map g → ∃! χ : b ⟶ c, p'.map χ = w ∧ φ ≫ χ = g)
  (R : C ⥤ C') (hR : R ⋙ p' = p) {ρ σ : B} (o : ρ ⟶ σ)

/-- **Transports commute with functors** over operations and algebras. -/
def transportAlong : (operationTransport p hlift hfac o).comp
      (fibreFunctor R (𝟭 _) hR hlift hfac hlift' hfac' σ) ≅
    (fibreFunctor R (𝟭 _) hR hlift hfac hlift' hfac' ρ).comp
      (operationTransport p' hlift' hfac' o) :=
  BasedNatIso.mkNatIso (fibreTransportIso R (𝟭 _) hR hlift hfac hlift' hfac' o) fun a =>
    IsHomLift.of_fac' _ _ _
      (BasedFunctor.w_obj ((operationTransport p hlift hfac o).comp
        (fibreFunctor R (𝟭 _) hR hlift hfac hlift' hfac' σ)) a)
      (BasedFunctor.w_obj ((fibreFunctor R (𝟭 _) hR hlift hfac hlift' hfac' ρ).comp
        (operationTransport p' hlift' hfac' o)) a)
      ((map_fibreTransportIso_hom R (𝟭 _) hR hlift hfac hlift' hfac' o a).trans (by simp))

/-- The arrow to the image of an object, along a functor. -/
theorem transportHom_comp_transportAlong (a : (operationFibre p hlift hfac ρ).obj) :
    transportHom p' hlift' o (fibreObj R (𝟭 _) hR a) ≫
        ((transportAlong hlift hfac hlift' hfac' R hR o).inv.app a).1 =
      R.map (transportHom p hlift o a) := by
  let i := fibreTransportApp R (𝟭 _) hR hlift hlift' hfac' o a
  refine (congrArg (· ≫ i.inv.1) (fibreTransportApp_spec R (𝟭 _) hR hlift hlift' hfac' o
    a).2.symm).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) (congrArg Subtype.val i.hom_inv_id)).trans (Category.comp_id _)

/-- The objects of the second category with a lift of their image to the first. -/
abbrev imageLifts : ClassicalPrestack k :=
  fiberProduct (operationTransport p' hlift' hfac' o)
    (fibreFunctor R (𝟭 _) hR hlift hfac hlift' hfac' σ)

/-- **The map along a functor to the objects with a lift of their image.** -/
def toImageLifts : (operationFibre p hlift hfac ρ).toBasedCategory ⥤ᵇ
    (imageLifts hlift hfac hlift' hfac' R hR o).toBasedCategory :=
  pairLift (fibreFunctor R (𝟭 _) hR hlift hfac hlift' hfac' ρ) (operationTransport p hlift hfac o)
    (transportAlong hlift hfac hlift' hfac' R hR o).inv

end PointArrows

variable {k H₁ H₂ : Type u} [Field k] [CharZero k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {χ₁ : RatioFamily.{u, u + 1} L₁} {hχ₁ : IsDetRatio χ₁} {χ₂ : RatioFamily.{u, u + 1} L₂}
  {hχ₂ : IsDetRatio χ₂} {Φ : HeckeChain χ₁ hχ₁ ⥤ HeckeChain χ₂ hχ₂}
  (hΦ : Φ ⋙ HeckeChain.toBase χ₂ hχ₂ = HeckeChain.toBase χ₁ hχ₁)
  (hG₁ : leftFibrations (nerveMap (HeckeChain.toBase χ₁ hχ₁)))
  (hG₂ : leftFibrations (nerveMap (HeckeChain.toBase χ₂ hχ₂)))

/-- The chains over an operation with a lift of their part along a functor of chains. -/
abbrev heckeLifts {ρ σ : HeckeOperation.{u}} (o : ρ ⟶ σ) : ClassicalPrestack k :=
  PointArrows.imageLifts (exists_isHomLift_of_leftFibrations hG₁)
    (existsUnique_factor_of_leftFibrations hG₁) (exists_isHomLift_of_leftFibrations hG₂)
    (existsUnique_factor_of_leftFibrations hG₂) Φ hΦ o

/-- The map to them. -/
abbrev toHeckeLifts {ρ σ : HeckeOperation.{u}} (o : ρ ⟶ σ) :
    (operationFibre (HeckeChain.toBase χ₁ hχ₁) (exists_isHomLift_of_leftFibrations hG₁)
      (existsUnique_factor_of_leftFibrations hG₁) ρ).toBasedCategory ⥤ᵇ
        (heckeLifts hΦ hG₁ hG₂ o).toBasedCategory :=
  PointArrows.toImageLifts (exists_isHomLift_of_leftFibrations hG₁)
    (existsUnique_factor_of_leftFibrations hG₁) (exists_isHomLift_of_leftFibrations hG₂)
    (existsUnique_factor_of_leftFibrations hG₂) Φ hΦ o

variable {τ : ComposableArrows HeckeActionOperad.{u + 1} 1}

/-- The paths to parts, for the chains of the second group whose part lifts to the first. -/
abbrev heckePath (c : Fin (HeckeActionOperad.toFinPtd.obj (τ.obj 1)).card) :=
  PointArrows.liftedPath (exists_isHomLift_of_leftFibrations hG₁)
    (existsUnique_factor_of_leftFibrations hG₁) (exists_isHomLift_of_leftFibrations hG₂)
    (existsUnique_factor_of_leftFibrations hG₂) (isPullback_globalChains χ₂ hχ₂)
    (ModuleFibre.leftFibrations_globalPoints hG₂) Φ hΦ (pushHom c)

/-- **Universal values pull back along a functor of chains** if maps out of the product of the
start, on chains whose part lifts, are the maps of its pullback. -/
theorem isUniversalValue_globalHeckePullback
    {s : partPoints (globalOperations χ₂ hχ₂) τ ⟶ moduleFamily k}
    {hs : IsCorrespondenceSection (globalOperations χ₂ hχ₂)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ₂ hχ₂) (toAnimated k)) (moduleFamilyProj k)
      τ s}
    {c : Fin (HeckeActionOperad.toFinPtd.obj (τ.obj 1)).card}
    (hU : Prestack.IsUniversallyLeftAdjointable (deRhamMap (operationTransport
      (HeckeChain.toBase χ₂ hχ₂) (exists_isHomLift_of_leftFibrations hG₂)
      (existsUnique_factor_of_leftFibrations hG₂)
      ((SubOperation.toOperation τ).map (pushHom c)))))
    (he : IsUniversalValue hs (pushHom c) (𝟙 _))
    (hJ : ∀ (M N : Prestack.qcohHo.obj (op (heckeLifts hΦ hG₁ hG₂
        ((SubOperation.toOperation τ).map (pushHom c))).deRham))
      (v : (sectionsFunctor (moduleFamilyProj k) _ (heckePath hΦ hG₁ hG₂ c).source_base).obj
        (valueObj hs (startPart c)) ⟶ ((toSheafColours _).obj M).1),
      Operators.IsUniversalArrow (sectionsIndex (moduleFamilyProj k) _) v →
      (sectionsIndex (moduleFamilyProj k) _).IsHomLift
        ((SubOperation.toFinPtd τ).map (pushHom c) ≫ eqToHom (toFinPtd_endPart c)) v →
        Function.Bijective ((Prestack.sheafPullback (deRhamMap (toHeckeLifts hΦ hG₁ hG₂
          ((SubOperation.toOperation τ).map (pushHom c))))).map : (M ⟶ N) → _)) :
    IsUniversalValue ((globalHeckePullback hΦ).app _ (⟨τ, s, hs⟩ : (globalHeckeSheaves χ₂ hχ₂)
      _⦋1⦌)).2.2 (pushHom c) (𝟙 _) :=
  PointArrows.isUniversalValue_comp_map_of_comp (exists_isHomLift_of_leftFibrations hG₁)
    (existsUnique_factor_of_leftFibrations hG₁) (isPullback_globalChains χ₁ hχ₁)
    (ModuleFibre.leftFibrations_globalPoints hG₁) (exists_isHomLift_of_leftFibrations hG₂)
    (existsUnique_factor_of_leftFibrations hG₂) (isPullback_globalChains χ₂ hχ₂)
    (ModuleFibre.leftFibrations_globalPoints hG₂) Φ hΦ (g := globalAutomorphicMap hΦ)
    (pullback.lift_snd _ _ _)
    (G := dgPointsOverMap (globalAutomorphicMap hΦ) (globalAutomorphicMap_toAlgebras hΦ))
    (pullback.lift_fst _ _ _) (globalAutomorphicMap_operations hΦ) (pullback.lift_snd _ _ _) hU
    (toFinPtd_endPart c) hs
    (J := toHeckeLifts hΦ hG₁ hG₂ ((SubOperation.toOperation τ).map (pushHom c)))
    (PointArrows.precomp_pairLift _ _ _ _ _ _ _
      (PointArrows.transportHom_comp_transportAlong (exists_isHomLift_of_leftFibrations hG₁)
        (existsUnique_factor_of_leftFibrations hG₁) (exists_isHomLift_of_leftFibrations hG₂)
        (existsUnique_factor_of_leftFibrations hG₂) Φ hΦ _)) rfl he hJ

end MainEquivalence

end
