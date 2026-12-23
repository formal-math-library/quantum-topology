import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModule
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Basic

/-!
# Module functors over vector spaces

Between cocontinuous module functors over vector spaces every natural transformation commutes with
the lineators: both sides are cocontinuous in the vector space, and at the line this is unitality.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear

namespace Canon.CocontinuousModuleFunctor

universe w u₁ u₂

variable {k : Type w} [Field k]
  {M : Type u₁} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (ModuleCat.{w} k) M]
  {L : Type u₂} [Category.{w} L] [Preadditive L] [Linear k L]
  [MonoidalLeftAction (ModuleCat.{w} k) L]

/-- Natural transformations of cocontinuous module functors over vector spaces commute with the
lineators. -/
theorem app_μₗ_of_moduleCat
    (hL : ∀ l : L, IsCocontinuousLinear k (MonoidalLeftAction.actionRight (ModuleCat.{w} k) l))
    (F G : CocontinuousModuleFunctor k (ModuleCat.{w} k) M L)
    (φ : F.obj.functor ⟶ G.obj.functor) (c : ModuleCat.{w} k) (m : M) :
    μₗ F.obj.functor c m ≫ φ.app (c ⊙ₗ m) = c ⊴ₗ φ.app m ≫ μₗ G.obj.functor c m := by
  let η₁ : MonoidalLeftAction.actionRight (ModuleCat.{w} k) (F.obj.functor.obj m) ⟶
      MonoidalLeftAction.actionRight (ModuleCat.{w} k) m ⋙ G.obj.functor :=
    { app := fun c ↦ μₗ F.obj.functor c m ≫ φ.app (c ⊙ₗ m)
      naturality := fun c c' f ↦ (μₗ_naturality_left_assoc F.obj.functor f m _).trans
        ((congrArg (_ ≫ ·) (φ.naturality (f ⊵ₗ m))).trans (Category.assoc _ _ _).symm) }
  let η₂ : MonoidalLeftAction.actionRight (ModuleCat.{w} k) (F.obj.functor.obj m) ⟶
      MonoidalLeftAction.actionRight (ModuleCat.{w} k) m ⋙ G.obj.functor :=
    { app := fun c ↦ c ⊴ₗ φ.app m ≫ μₗ G.obj.functor c m
      naturality := fun c c' f ↦ (action_exchange_assoc f (φ.app m) _).symm.trans
        ((congrArg (_ ≫ ·) (μₗ_naturality_left G.obj.functor f m)).trans
          (Category.assoc _ _ _).symm) }
  refine congr_app (CocontinuousModule.natTrans_ext (hL _) (η := η₁) (θ := η₂) ?_) c
  have hF := μₗ_unitality F.obj.functor (C := ModuleCat.{w} k) m
  have hG := μₗ_unitality G.obj.functor (C := ModuleCat.{w} k) m
  change μₗ F.obj.functor (𝟙_ (ModuleCat.{w} k)) m ≫ φ.app (𝟙_ (ModuleCat.{w} k) ⊙ₗ m) =
    𝟙_ (ModuleCat.{w} k) ⊴ₗ φ.app m ≫ μₗ G.obj.functor (𝟙_ (ModuleCat.{w} k)) m
  rw [← cancel_mono (G.obj.functor.map (λₗ[ModuleCat.{w} k] m).hom), Category.assoc,
    Category.assoc, ← φ.naturality, ← hG, ← Category.assoc, ← hF, actionUnitIso_hom_naturality]

end Canon.CocontinuousModuleFunctor
