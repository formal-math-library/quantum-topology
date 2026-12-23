import Canon.Other.Proofs.Category.RestrictedAction
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso

/-!
# Linear functors under restriction of actions

A functor linear over a monoidal category is linear over every monoidal category mapping to it.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B]
  {M : Type u₃} [Category.{v₃} M] {M' : Type u₄} [Category.{v₄} M']
  (J : A ⥤ B) [J.Monoidal] (H : M ⥤ M')

section

variable [MonoidalLeftAction B M] [MonoidalLeftAction B M'] [H.LeftLinear B]

/-- A functor linear over an action is linear over its restriction along a monoidal functor. -/
@[instance_reducible]
def restrictLeftLinear :
    letI := restrictLeftAction J M
    letI := restrictLeftAction J M'
    H.LeftLinear A :=
  letI := restrictLeftAction J M
  letI := restrictLeftAction J M'
  leftLinearOfIso (fun a m ↦ Functor.LeftLinear.μₗIso H (J.obj a) m)
    (fun f m ↦ μₗ_naturality_left H (J.map f) m)
    (fun a _ _ f ↦ μₗ_naturality_right H (J.obj a) f)
    (fun a a' m ↦ by
      change μₗ H (J.obj (a ⊗ a')) m ≫
          H.map (δ J a a' ⊵ₗ m ≫ (αₗ (J.obj a) (J.obj a') m).hom) =
        (δ J a a' ⊵ₗ H.obj m ≫ (αₗ (J.obj a) (J.obj a') (H.obj m)).hom) ≫
          J.obj a ⊴ₗ μₗ H (J.obj a') m ≫ μₗ H (J.obj a) (J.obj a' ⊙ₗ m)
      rw [H.map_comp, ← μₗ_naturality_left_assoc, μₗ_associativity, Category.assoc])
    (fun m ↦ by
      change η J ⊵ₗ H.obj m ≫ (λₗ (H.obj m)).hom =
        μₗ H (J.obj (𝟙_ A)) m ≫ H.map (η J ⊵ₗ m ≫ (λₗ m).hom)
      rw [H.map_comp, ← μₗ_naturality_left_assoc, ← μₗ_unitality])

end

section

variable [MonoidalRightAction B M] [MonoidalRightAction B M'] [H.RightLinear B]

/-- A functor linear over a right action is linear over its restriction along a monoidal
functor. -/
@[instance_reducible]
def restrictRightLinear :
    letI := restrictRightAction J M
    letI := restrictRightAction J M'
    H.RightLinear A :=
  letI := restrictRightAction J M
  letI := restrictRightAction J M'
  rightLinearOfIso (fun m a ↦ Functor.RightLinear.μᵣIso H m (J.obj a))
    (fun m _ _ f ↦ μᵣ_naturality_right H m (J.map f))
    (fun f a ↦ μᵣ_naturality_left H f (J.obj a))
    (fun m a a' ↦ by
      change μᵣ H m (J.obj (a ⊗ a')) ≫
          H.map (m ⊴ᵣ δ J a a' ≫ (αᵣ m (J.obj a) (J.obj a')).hom) =
        (H.obj m ⊴ᵣ δ J a a' ≫ (αᵣ (H.obj m) (J.obj a) (J.obj a')).hom) ≫
          μᵣ H m (J.obj a) ⊵ᵣ J.obj a' ≫ μᵣ H (m ⊙ᵣ J.obj a) (J.obj a')
      rw [H.map_comp, ← μᵣ_naturality_right_assoc, μᵣ_associativity, Category.assoc])
    (fun m ↦ by
      change H.obj m ⊴ᵣ η J ≫ (ρᵣ (H.obj m)).hom =
        μᵣ H m (J.obj (𝟙_ A)) ≫ H.map (m ⊴ᵣ η J ≫ (ρᵣ m).hom)
      rw [H.map_comp, ← μᵣ_naturality_right_assoc, ← μᵣ_unitality])

end

end Canon
