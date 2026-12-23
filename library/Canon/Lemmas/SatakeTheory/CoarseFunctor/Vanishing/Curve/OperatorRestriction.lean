import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Transfer
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.OperatorExtension
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SmoothPullback

/-!
# Restriction of the D-module of operators

The inverse image of the sheaf of differential operators of a smooth scheme along an open immersion
is the sheaf of differential operators of the open subscheme.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_transferDModule_operatorModule_iso`
-/

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- The canonical map from a sheaf of rings to the pushforward of another one is an isomorphism if
the map of sheaves of rings is. -/
theorem isIso_unitToPushforwardObjUnit {C D : Type*} [Category* C] [Category* D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D} {S : Sheaf J RingCat.{u}}
    {R : Sheaf K RingCat.{u}} [Functor.IsContinuous F J K]
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R) [IsIso φ] :
    IsIso (SheafOfModules.unitToPushforwardObjUnit φ) := by
  have : IsIso ((SheafOfModules.toSheaf S ⋙ sheafToPresheaf _ _).map
      (SheafOfModules.unitToPushforwardObjUnit φ)) := by
    have : IsIso φ.hom := inferInstanceAs (IsIso ((sheafToPresheaf J _).map φ))
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun X => inferInstanceAs (IsIso ((forget₂ RingCat AddCommGrpCat).map (φ.hom.app X)))
  exact isIso_of_reflects_iso _ (SheafOfModules.toSheaf S ⋙ sheafToPresheaf _ _)

/-- **Operators on an open subscheme** are the restriction of those on the scheme. -/
theorem nonempty_transferDModule_operatorModule_iso {k : Type u} [Field k] [CharZero k]
    {X V : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth V.hom] (j : V ⟶ X)
    [IsOpenImmersion j.left] :
    Nonempty ((transferDModule j).obj (operatorModule X) ≅ operatorModule V) := by
  have := isIso_unitToPushforwardObjUnit (openOperatorsIso j).inv
  exact ⟨(isQuasicoherentDModule V).isoMk ((sheafTensorTransferIso j).app _ ≪≫
    (asIso (SheafOfModules.unitToPushforwardObjUnit (openOperatorsIso j).inv)).symm)⟩

end SatakeTheory.CoarseFunctor

end
