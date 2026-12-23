import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Inverse images of crystals at points

The restriction of an inverse image of a crystal to a point is the restriction of the crystal to the
image of the point. So on charts of a functor of points both have the same modules over the
differential operators.

## Main results

* `SatakeTheory.CoarseFunctor.Frame.areNaturallyEquivalent_pointFunctor_comp`: the restrictions.
* `SatakeTheory.CoarseFunctor.Joint.nonempty_chartModule_map_iso`: the modules.
-/

noncomputable section

universe u

open CategoryTheory Opposite SSet AlgebraicGeometry InfinityCat
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor

namespace Frame

variable {k : Type u} [Field k] {X Y : ClassicalPrestack k}
  (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {a : X.obj} {S : Over (Spec (CommRingCat.of k))}
  (e : (algSpec (CommRingCat.of k)).obj (op (X.p.obj a)) ⟶ S)
  (e' : (algSpec (CommRingCat.of k)).obj (op (Y.p.obj (F.obj a))) ⟶ S)
  (h : (algSpec (CommRingCat.of k)).map (eqToHom (F.w_obj a)).op ≫ e' = e)

variable (a) in
/-- The images of the maps out of a point. -/
def mapsFromMap : (X.mapsFrom a).Elements ⥤ (Y.mapsFrom (F.obj a)).Elements where
  obj z := ⟨F.obj z.1, ULift.up (F.map z.2.down)⟩
  map {z w} χ := ⟨F.map χ.1, by
    have h : z.2.down ≫ χ.1 = w.2.down := congrArg ULift.down χ.2
    exact congrArg ULift.up ((F.map_comp _ _).symm.trans (congrArg F.map h))⟩
  map_id z := CategoryOfElements.ext _ _ _ (F.map_id _)
  map_comp f g := CategoryOfElements.ext _ _ _ (F.map_comp _ _)

/-- Points of a scheme over equal algebras. -/
theorem schemePoint_eq {B B' : CommAlgCat.{u} k} (hB : B = B')
    {φ : (algSpec (CommRingCat.of k)).obj (op B) ⟶ S}
    {ψ : (algSpec (CommRingCat.of k)).obj (op B') ⟶ S}
    (h : (algSpec (CommRingCat.of k)).map (eqToHom hB).op ≫ φ = ψ) :
    (⟨B, φ⟩ : ((Scheme.schemePoints (CommRingCat.of k)).obj S).Elements) = ⟨B', ψ⟩ := by
  subst hB
  subst h
  simp

include h in
/-- The images of the maps out of a point lie over the same points of its scheme. -/
theorem mapsFromMap_comp_sliceToScheme :
    mapsFromMap F a ⋙ sliceToScheme Y e' = sliceToScheme X e := by
  have h₁ (z : X.obj) : Y.p.obj (F.obj z) = X.p.obj z := F.w_obj z
  have h₂ {z w : X.obj} (f : z ⟶ w) : Y.p.map (F.map f) =
    eqToHom (h₁ z) ≫ X.p.map f ≫ eqToHom (h₁ w).symm := Functor.congr_hom F.w f
  refine CategoryTheory.Functor.ext (fun z => schemePoint_eq (h₁ z.1) ?_) fun z w χ => ?_
  · subst h
    change (algSpec (CommRingCat.of k)).map _ ≫
        (algSpec (CommRingCat.of k)).map (Y.p.map (F.map z.2.down)).op ≫ e' =
      (algSpec (CommRingCat.of k)).map (X.p.map (Y := z.1) z.2.down).op ≫
        (algSpec (CommRingCat.of k)).map _ ≫ e'
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← op_comp, ← op_comp, h₂]
    simp
  · refine CategoryOfElements.ext _ _ _ ((h₂ χ.val).trans (Eq.symm ?_))
    refine CategoryOfElements.comp_val.trans ((congrArg₂ (· ≫ ·) (val_eqToHom _)
      CategoryOfElements.comp_val).trans ?_)
    exact congrArg (fun t => _ ≫ _ ≫ t) (val_eqToHom _)

variable [IsIso e] [IsIso e']

include h in
/-- **Restrictions of inverse images to points** are restrictions to the images of the points. -/
theorem areNaturallyEquivalent_pointFunctor_comp [CharZero k] :
    AreNaturallyEquivalent
      (underlyingPullback (deRhamMap F) ≫ underlyingPullback (deRhamMap (pointFunctor X e)))
      (underlyingPullback (deRhamMap (pointFunctor Y e'))) := by
  obtain ⟨_, _, -⟩ := full_faithful_surjective_sliceToScheme Y e'
  have h₁ : (sliceSection X e ⋙ mapsFromMap F a) ⋙ sliceToScheme Y e' =
      sliceSection Y e' ⋙ sliceToScheme Y e' := by
    rw [Functor.assoc, mapsFromMap_comp_sliceToScheme F e e' h, sliceSection_comp,
      sliceSection_comp]
  let α := Functor.fullyFaithfulCancelRight (sliceToScheme Y e') (eqToIso h₁)
  have hα (z : ((Scheme.schemePoints (CommRingCat.of k)).obj S).Elements) :
      (sliceToScheme Y e').map (α.hom.app z) = eqToHom (Functor.congr_obj h₁ z) :=
    (Functor.map_preimage _ _).trans (eqToHom_app _ _)
  have hF : deRhamMap (BasedFunctor.comp (pointFunctor X e) F) =
      deRhamMap (pointFunctor X e) ≫ deRhamMap F :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (by ext d x; rfl))
  refine ((congrArg underlyingPullback hF).trans (Prestack.underlyingPullback_comp _ _)) ▸
    LanglandsSpectral.areNaturallyEquivalent_dmodPullback_of_reduced
      (F := BasedFunctor.comp (pointFunctor X e) F) (G := pointFunctor Y e')
      (fun z _ => (CategoryOfElements.π (Y.mapsFrom (F.obj a))).map (α.hom.app z))
      (fun z _ => (congrArg Subtype.val (hα z)).trans (val_eqToHom _)) fun _ _ f => ?_
  exact (Functor.map_comp _ _ _).symm.trans ((congrArg (CategoryOfElements.π _).map
    (α.hom.naturality f)).trans (Functor.map_comp _ _ _))

end Frame

namespace Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {F F' : CommAlgCat.{u} k ⥤ Type u} (f : F ⟶ F')

/-- **The module of an inverse image** at a chart is the module at the image of the chart. -/
theorem nonempty_chartModule_map_iso (w : F.Elements) [hw : Algebra.Smooth k w.1] :
    haveI : Algebra.Smooth k ((ofFunctor F).p.obj w) := hw
    haveI : Algebra.Smooth k ((ofFunctor F').p.obj ((CategoryOfElements.map f).obj w)) := hw
    Nonempty (hoPull (deRhamMap (ofFunctorMap f)) ⋙ chartModule (X := ofFunctor F) w ≅
      chartModule (X := ofFunctor F') ((CategoryOfElements.map f).obj w)) := by
  let e := 𝟙 (pointSpec (X := ofFunctor F) w)
  let e' : (algSpec (CommRingCat.of k)).obj (op ((ofFunctor F').p.obj ((ofFunctorMap f).obj w))) ⟶
    pointSpec (X := ofFunctor F) w := e
  have : IsIso e' := inferInstanceAs (IsIso e)
  have h : AreNaturallyEquivalent
      (underlyingPullback (deRhamMap (ofFunctorMap f)) ≫ Frame.pointRestriction (ofFunctor F) w)
      (Frame.pointRestriction (ofFunctor F') ((CategoryOfElements.map f).obj w)) :=
    Frame.areNaturallyEquivalent_pointFunctor_comp (ofFunctorMap f) e e'
      ((Category.comp_id _).trans ((algSpec (CommRingCat.of k)).map_id _))
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh (ofFunctor F').deRham)
    (hD := isStableCategory_qcoh _) h
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh (ofFunctor F).deRham)] at i
  exact ⟨Functor.isoWhiskerRight i
    ((moduleCrystal k w.1).inv ⋙ DerivedCategory.homologyFunctor _ 0)⟩

end Joint

end SatakeTheory.CoarseFunctor

end
