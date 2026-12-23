import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.EmbeddingLift

/-!
# The second action on homomorphisms into inverse images

For a module `M` with two actions of `R` the module `Hom(T, f⁻¹M)` carries the second action
along. It lifts the functor `M ↦ Hom(T, f⁻¹M)` for the first action, and the second action is the
one that this functor gives by functoriality.

## Main definitions

* `ClassicalLanglands.RelativeBimodule.biRestrictionIso`

## Main results

* `ClassicalLanglands.RelativeBimodule.biRestrictionIso_smul`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits SheafOfModules

universe u

namespace SatakePackage.ClassicalLanglands.RelativeBimodule

open _root_.ClassicalLanglands

open SatakePackage

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {K : Type u} [CommRing K]
  {α : CentralConstants K R} {γ : CentralConstants K A}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj A.obj}
  (hT : T.HasConstants (α.pullback f) γ)

variable (T) in
/-- `M ↦ Hom(T, f⁻¹M)` is local along `f`. -/
theorem isLocalAlong_embeddingRestriction : IsLocalAlong f T.embeddingRestriction :=
  (isLocalAlong_inverseImageModules f R).comp T.isLocalAlong_sheafHom

variable {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {φ₀ π₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ π : R ⟶ E}
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE]
  (h : IsTensorPair α.toRingHom α.toRingHom φ₀ π₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)

/-- `biRestriction` lifts `M ↦ Hom(T, f⁻¹M)`. -/
def biRestrictionIso :
    biRestriction hT h hφ hπ ⋙ SheafOfModules.restrictScalars (pairFirst γ (α.pullback f)) ≅
      SheafOfModules.restrictScalars φ ⋙ T.embeddingRestriction :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (biHomIso hT) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (h.inverseImageFunctorIso hφ hπ
      (isTensorPair_pairPresheaf (α.pullback f) (α.pullback f))
      (toE' := toPairSheaf (α.pullback f) (α.pullback f))
      (φ' := pairFirst (α.pullback f) (α.pullback f))
      (π' := pairSecond (α.pullback f) (α.pullback f)) rfl rfl) T.sheafHom ≪≫
    Functor.associator _ _ _

omit [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE] in
/-- It takes the second action to the action carried along. -/
theorem biRestrictionIso_smul (N : SheafOfModules.{u} E) {U : Opens X} {V : Opens Y}
    (hU : U ≤ (Opens.map f).obj V) (p : R.obj.obj (op V))
    (x : ((biRestriction hT h hφ hπ).obj N).val.obj (op U)) :
    ((biRestrictionIso hT h hφ hπ).hom.app N).val.app (op U)
        ((pairSecond γ (α.pullback f)).hom.app (op U) (toGerms hU p) • x) =
      (h.moduleAction hφ hπ N).mapEnd (isLocalAlong_embeddingRestriction T) hU p
        (((biRestrictionIso hT h hφ hπ).hom.app N).val.app (op U) x) := by
  let h2 := isTensorPair_pairPresheaf (α.pullback f) (α.pullback f)
  let N' := (h.inverseImageFunctor hφ hπ h2 (toE' := toPairSheaf (α.pullback f) (α.pullback f))
    (φ' := pairFirst (α.pullback f) (α.pullback f))
    (π' := pairSecond (α.pullback f) (α.pullback f)) rfl rfl).obj N
  let c := h2.moduleAction (φ := pairFirst (α.pullback f) (α.pullback f))
    (π := pairSecond (α.pullback f) (α.pullback f)) rfl rfl N'
  let a := h.moduleAction hφ hπ N
  let hΘ := isLocalAlong_inverseImageModules f R
  let e := (h.inverseImageFunctorIso hφ hπ h2
    (toE' := toPairSheaf (α.pullback f) (α.pullback f))
    (φ' := pairFirst (α.pullback f) (α.pullback f))
    (π' := pairSecond (α.pullback f) (α.pullback f)) rfl rfl).hom.app N
  have he : c.IsHom (a.pullback hΘ) e := h.isHom_inverseImageFunctorIso_hom hφ hπ h2 rfl rfl N
  have h₁ : ((biRestrictionIso hT h hφ hπ).hom.app N).val.app (op U)
      ((pairSecond γ (α.pullback f)).hom.app (op U) (toGerms hU p) • x) =
        (T.sheafHom.map e).val.app (op U)
          (c.mapEnd T.isLocalAlong_sheafHom (U := U) (V := U) (le_refl U) (toGerms hU p) x) :=
    congrArg ((T.sheafHom.map e).val.app (op U))
      ((isTensorPair_pairPresheaf γ (α.pullback f)).liftModule_smul_right
        (toE := toPairSheaf γ (α.pullback f)) (π := pairSecond γ (α.pullback f)) _ _ rfl U
        (toGerms hU p) x)
  refine h₁.trans ((he.map_mapEnd T.isLocalAlong_sheafHom (le_refl U) (toGerms hU p) x).trans ?_)
  refine a.mapEnd_mapEnd hΘ hU T.isLocalAlong_sheafHom (a.pullback hΘ) p (toGerms hU p)
    (fun W i y => ?_) _
  refine Eq.trans (congrArg (fun q => (a.pullback hΘ).act W q y) ?_)
    (a.pullback_act_toGerms hΘ (i.trans hU) p y)
  exact Subtype.ext (funext fun z => rfl)

end SatakePackage.ClassicalLanglands.RelativeBimodule

end
