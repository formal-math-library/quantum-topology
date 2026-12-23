import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Balancing
import Canon.TensorCat.Balanced

/-!
# Balancings of a functor of two variables

A balancing of a functor of two variables, `Canon.Balancing`, is the part of an official balanced
functor that is added to its functor of two variables.
-/

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

namespace Published3.Links.Balancing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- **Balancings.**  The balancings of a functor of two variables that is right exact and linear in
each of them are the official balanced functors with this functor. -/
def balancedFunctorEquiv {F : M ⥤ N ⥤ L} (hF : TensorCat.IsRightExactBilinear k F) :
    Canon.Balancing C F ≃ {G : TensorCat.BalancedFunctor k C M N L // G.functor = F} where
  toFun β :=
    ⟨{  functor := F
        isRightExactBilinear := hF
        balancing := β.balance
        balancing_naturality := fun {m m' c c' n n'} f g h => by
          rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
            Functor.map_comp, NatTrans.comp_app, Functor.map_comp]
          simp only [Category.assoc]
          rw [β.naturality_right, reassoc_of% (β.naturality_middle m' g n),
            reassoc_of% (β.naturality_left f c n)]
        pentagon := fun m c c' n => (β.pentagon m c c' n).symm
        triangle := β.triangle }, rfl⟩
  invFun G := G.2 ▸
    { balance := G.1.balancing
      naturality_left := fun f c n => by simpa using G.1.balancing_naturality f (𝟙 c) (𝟙 n)
      naturality_middle := fun m _ _ g n => by simpa using G.1.balancing_naturality (𝟙 m) g (𝟙 n)
      naturality_right := fun m c _ _ h => by simpa using G.1.balancing_naturality (𝟙 m) (𝟙 c) h
      pentagon := fun m c c' n => (G.1.pentagon m c c' n).symm
      triangle := G.1.triangle }
  left_inv _ := rfl
  right_inv := by
    rintro ⟨G, rfl⟩
    rfl

/-- The balancing isomorphisms correspond. -/
theorem balancedFunctorEquiv_balancing {F : M ⥤ N ⥤ L} (hF : TensorCat.IsRightExactBilinear k F)
    (β : Canon.Balancing C F) (m : M) (c : C) (n : N) :
    (balancedFunctorEquiv hF β).1.balancing m c n = β.balance m c n :=
  rfl

end Published3.Links.Balancing
