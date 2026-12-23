/-
The lineators of a balanced functor of bimodule categories, as one bundle.
-/
import Canon.Lemmas.TensorCat.Lineators

/-!
# The lineators of a balanced functor of bimodule categories

* `TensorCat.BalancedFunctor.Lineators.ofIsBimoduleBalanced`: the linear structures of a balanced
  functor of bimodule categories, bundled.
-/

namespace TensorCat.BalancedFunctor.Lineators

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]
variable {A B C : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {F : BalancedFunctor k B M N P}

section Naturality

variable (l : F.Lineators A C)

/-- The left lineator is natural in the second variable. -/
@[reassoc]
theorem leftLineator_map (a : A) (m : M) {n n' : N} (g : n ⟶ n') :
    (F.functor.obj (a ⊙ₗ m)).map g ≫ (l.leftLineator a m n').hom =
      (l.leftLineator a m n).hom ≫ a ⊴ₗ (F.functor.obj m).map g := by
  simpa [MonoidalLeftAction.actionHom_def] using l.leftLineator_naturality (𝟙 a) (𝟙 m) g

/-- The right lineator is natural in the first variable. -/
@[reassoc]
theorem rightLineator_app {m m' : M} (f : m ⟶ m') (n : N) (c : C) :
    (F.functor.map f).app (n ⊙ᵣ c) ≫ (l.rightLineator m' n c).hom =
      (l.rightLineator m n c).hom ≫ (F.functor.map f).app n ⊵ᵣ c := by
  simpa [MonoidalRightAction.actionHom_def] using l.rightLineator_naturality f (𝟙 n) (𝟙 c)

/-- The right lineator is natural in the second variable. -/
@[reassoc]
theorem rightLineator_map (m : M) {n n' : N} (g : n ⟶ n') (c : C) :
    (F.functor.obj m).map (g ⊵ᵣ c) ≫ (l.rightLineator m n' c).hom =
      (l.rightLineator m n c).hom ≫ (F.functor.obj m).map g ⊵ᵣ c := by
  simpa [MonoidalRightAction.actionHom_def] using l.rightLineator_naturality (𝟙 m) g (𝟙 c)

/-- The right lineator is natural in the acting object. -/
@[reassoc]
theorem rightLineator_act (m : M) (n : N) {c c' : C} (f : c ⟶ c') :
    (F.functor.obj m).map (n ⊴ᵣ f) ≫ (l.rightLineator m n c').hom =
      (l.rightLineator m n c).hom ≫ (F.functor.obj m).obj n ⊴ᵣ f := by
  simpa [MonoidalRightAction.actionHom_def] using l.rightLineator_naturality (𝟙 m) (𝟙 n) f

end Naturality

variable [∀ n : N, Functor.LeftLinear (F.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (F.functor.obj m) C]

/-- The lineators of a balanced functor of bimodule categories. -/
def ofIsBimoduleBalanced (hF : F.IsBimoduleBalanced A C) : F.Lineators A C where
  leftLineator a m n :=
    { hom := δₗ (F.functor.flip.obj n) a m
      inv := μₗ (F.functor.flip.obj n) a m
      hom_inv_id := Functor.LeftLinear.δₗ_comp_μₗ (F.functor.flip.obj n) a m
      inv_hom_id := Functor.LeftLinear.μₗ_comp_δₗ (F.functor.flip.obj n) a m }
  leftLineator_naturality {a a' m m' n n'} f g h := by
    have key (δ : ∀ (a : A) (m : M) (n : N),
        (F.functor.obj (a ⊙ₗ m)).obj n ⟶ a ⊙ₗ (F.functor.obj m).obj n)
        (h₁ : (F.functor.map (f ⊵ₗ m)).app n ≫ δ a' m n = δ a m n ≫ f ⊵ₗ (F.functor.obj m).obj n)
        (h₂ : (F.functor.map (a' ⊴ₗ g)).app n ≫ δ a' m' n =
          δ a' m n ≫ a' ⊴ₗ (F.functor.map g).app n)
        (h₃ : (F.functor.obj (a' ⊙ₗ m')).map h ≫ δ a' m' n' =
          δ a' m' n ≫ a' ⊴ₗ (F.functor.obj m').map h) :
        (F.functor.map (f ⊙ₗₘ g)).app n ≫ (F.functor.obj (a' ⊙ₗ m')).map h ≫ δ a' m' n' =
          δ a m n ≫ (f ⊙ₗₘ ((F.functor.map g).app n ≫ (F.functor.obj m').map h)) := by
      rw [h₃, MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHom_def, Functor.map_comp,
        NatTrans.comp_app, Category.assoc, reassoc_of% h₂, reassoc_of% h₁,
        MonoidalLeftAction.actionHomRight_comp]
    exact key (fun a m n => δₗ (F.functor.flip.obj n) a m)
      (δₗ_naturality_left (F.functor.flip.obj n) f m)
      (δₗ_naturality_right (F.functor.flip.obj n) a' g) (hF.1 a' m' h)
  leftLineator_assoc a a' m n := δₗ_associativity (F.functor.flip.obj n) a a' m
  leftLineator_unit m n := δₗ_unitality_hom (F.functor.flip.obj n) m
  rightLineator m n c :=
    { hom := δᵣ (F.functor.obj m) n c
      inv := μᵣ (F.functor.obj m) n c
      hom_inv_id := Functor.RightLinear.δᵣ_comp_μᵣ (F.functor.obj m) n c
      inv_hom_id := Functor.RightLinear.μᵣ_comp_δᵣ (F.functor.obj m) n c }
  rightLineator_naturality {m m' n n' c c'} g h f := by
    rw [MonoidalRightAction.actionHom_def, MonoidalRightAction.actionHom_def, Functor.map_comp,
      Category.assoc, δᵣ_naturality_right, δᵣ_naturality_left_assoc, reassoc_of% (hF.2.1 g n c),
      MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rightLineator_assoc m n c c' := δᵣ_associativity (F.functor.obj m) n c c'
  rightLineator_unit m n := δᵣ_unitality_hom (F.functor.obj m) n
  middle := hF.2.2.1
  leftLineator_balancing := hF.2.2.2.1
  rightLineator_balancing := hF.2.2.2.2

end TensorCat.BalancedFunctor.Lineators
