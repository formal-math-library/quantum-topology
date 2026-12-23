import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPullback

/-!
# Transformations between pullbacks of a balanced functor

Transformations of linear functors act between the pullbacks of a balanced functor along them.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxLeftLinear Functor.OplaxRightLinear

namespace Canon

universe w v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {k : Type w} [CommRing k]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction D M]
  {M' : Type u₃} [Category.{v₃} M'] [Preadditive M'] [Linear k M'] [MonoidalRightAction D M']
  {N : Type u₄} [Category.{v₄} N] [Preadditive N] [Linear k N] [MonoidalLeftAction D N]
  {N' : Type u₅} [Category.{v₅} N'] [Preadditive N'] [Linear k N'] [MonoidalLeftAction D N']
  {P : Type u₆} [Category.{v₆} P] [Preadditive P] [Linear k P]

/-- Transformations compatible with the linear structures act between the pullbacks of a balanced
functor along the linear functors. -/
def BalancedFunctor.pullbackMap (B : BalancedFunctor k D M' N' P) {F F' : M ⥤ M'}
    [F.RightLinear D] [F'.RightLinear D] {G G' : N ⥤ N'} [G.LeftLinear D] [G'.LeftLinear D]
    (hF : IsRightExactLinear k F) (hG : IsRightExactLinear k G) (hF' : IsRightExactLinear k F')
    (hG' : IsRightExactLinear k G') (τ : F ⟶ F') (σ : G ⟶ G')
    (hτ : ∀ m (a : D), τ.app (m ⊙ᵣ a) ≫ δᵣ F' m a = δᵣ F m a ≫ τ.app m ⊵ᵣ a)
    (hσ : ∀ (a : D) n, a ⊴ₗ σ.app n ≫ μₗ G' a n = μₗ G a n ≫ σ.app (a ⊙ₗ n)) :
    B.pullback F G hF hG ⟶ B.pullback F' G' hF' hG' where
  toNatTrans :=
    { app := fun m ↦
        { app := fun n ↦ (B.toFunctor.map (τ.app m)).app (G.obj n) ≫
            (B.toFunctor.obj (F'.obj m)).map (σ.app n)
          naturality := fun n n' g ↦ by
            dsimp [BalancedFunctor.pullback]
            rw [NatTrans.naturality_assoc, Category.assoc, ← Functor.map_comp, σ.naturality,
              Functor.map_comp] }
      naturality := fun m m' f ↦ by
        ext n
        dsimp [BalancedFunctor.pullback]
        rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, τ.naturality, Functor.map_comp,
          NatTrans.comp_app_assoc, ← NatTrans.naturality, Category.assoc] }
  comm m a n := by
    change ((B.toFunctor.map (δᵣ F m a)).app _ ≫ (B.balance _ a _).hom ≫
        (B.toFunctor.obj _).map (μₗ G a n)) ≫ (B.toFunctor.map (τ.app m)).app _ ≫
          (B.toFunctor.obj _).map (σ.app (a ⊙ₗ n)) =
      ((B.toFunctor.map (τ.app (m ⊙ᵣ a))).app _ ≫ (B.toFunctor.obj _).map (σ.app n)) ≫
        (B.toFunctor.map (δᵣ F' m a)).app _ ≫ (B.balance _ a _).hom ≫
          (B.toFunctor.obj _).map (μₗ G' a n)
    simp only [Category.assoc, NatTrans.naturality_assoc]
    rw [← Functor.map_comp, ← hσ, Functor.map_comp,
      ← reassoc_of% B.balance_naturality_left (τ.app m),
      ← reassoc_of% B.balance_naturality_right (F'.obj m) a (σ.app n),
      ← NatTrans.comp_app_assoc, ← Functor.map_comp, ← hτ, Functor.map_comp,
      NatTrans.comp_app_assoc]

end Canon
