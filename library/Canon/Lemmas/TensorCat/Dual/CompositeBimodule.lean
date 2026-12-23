/-
The middle associator that a relative Deligne tensor product of bimodule categories inherits
from the outer actions.
-/
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.RelativeDeligne

/-!
# The bimodule structure of a relative Deligne tensor product

Let `M` be an `A`–`B`-bimodule category, `N` a `B`–`C`-bimodule category and let
`T : M × N → P` exhibit `P` as the relative Deligne tensor product of `M` and `N` over `B`.
Suppose that `A` acts on `P` from the left and `C` from the right, by right exact linear
functors, and that the functors `T (-, n)` are left `A`-linear and the functors `T (m, -)`
right `C`-linear, with lineators natural in the other variable and compatible with the
balancing. Then the two actions on `P` commute: there is a middle associator making `P` an
`A`–`C`-bimodule category and `T` a balanced functor of bimodule categories.

* `TensorCat.IsRelativeDeligneProduct.exists_bimoduleCategory`: the bimodule structure.

At the objects `T (m, n)` the lineators prescribe the middle associator: it is the composite
`(a ⊙ₗ T (m, n)) ⊙ᵣ c ≅ T (a ⊙ₗ m, n) ⊙ᵣ c ≅ T (a ⊙ₗ m, n ⊙ᵣ c) ≅ a ⊙ₗ T (m, n ⊙ᵣ c) ≅
a ⊙ₗ (T (m, n) ⊙ᵣ c)`. The universal property extends it to all objects of `P`
(`IsRelativeDeligneProduct.exists_iso`), and its laws hold because they hold at the objects
`T (m, n)` (`IsRelativeDeligneProduct.natTrans_ext`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]
variable {A B C : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable [MonoidalLeftAction A M] [MonoidalRightAction C N]
  [MonoidalLeftAction A P] [MonoidalRightAction C P]

/-- If a square whose vertical sides are invertible commutes, so does the square of the
inverses. -/
private theorem comp_eq_comp_of_inv {X : Type*} [Category X] {W X' Y Z : X} {x : W ⟶ X'}
    {δ' : X' ⟶ Z} {δ : W ⟶ Y} {y : Y ⟶ Z} {μ : Y ⟶ W} {μ' : Z ⟶ X'} (h : x ≫ δ' = δ ≫ y)
    (h₁ : μ ≫ δ = 𝟙 Y) (h₂ : δ' ≫ μ' = 𝟙 X') : y ≫ μ' = μ ≫ x := by
  rw [← Category.id_comp y, ← h₁, Category.assoc, Category.assoc, ← reassoc_of% h, h₂,
    Category.comp_id]

/-- If `x ≫ f = g ≫ y` and `y'` is a retraction of `y`, then `g = x ≫ f ≫ y'`. -/
private theorem eq_comp_comp_of_inv {X : Type*} [Category X] {W X' Y Z : X} {x : W ⟶ X'}
    {f : X' ⟶ Z} {g : W ⟶ Y} {y : Y ⟶ Z} {y' : Z ⟶ Y} (h : x ≫ f = g ≫ y)
    (hy : y ≫ y' = 𝟙 Y) : g = x ≫ f ≫ y' := by
  rw [reassoc_of% h, hy, Category.comp_id]

/-- For a balanced functor `T : M × N → P` whose functors `T (-, n)` are left `A`-linear and
whose functors `T (m, -)` are right `C`-linear, the isomorphism
`(a ⊙ₗ T (m, n)) ⊙ᵣ c ≅ a ⊙ₗ (T (m, n) ⊙ᵣ c)` through `T (a ⊙ₗ m, n) ⊙ᵣ c`,
`T (a ⊙ₗ m, n ⊙ᵣ c)` and `a ⊙ₗ T (m, n ⊙ᵣ c)`, made of the four lineators. -/
private def BalancedFunctor.middleIso (T : BalancedFunctor k B M N P)
    [∀ n : N, Functor.LeftLinear (T.functor.flip.obj n) A]
    [∀ m : M, Functor.RightLinear (T.functor.obj m) C] (a : A) (m : M) (n : N) (c : C) :
    (a ⊙ₗ (T.functor.obj m).obj n) ⊙ᵣ c ≅ a ⊙ₗ ((T.functor.obj m).obj n ⊙ᵣ c) where
  hom := (μₗ (T.functor.flip.obj n) a m ⊵ᵣ c) ≫ μᵣ (T.functor.obj (a ⊙ₗ m)) n c ≫
    δₗ (T.functor.flip.obj (n ⊙ᵣ c)) a m ≫ (a ⊴ₗ δᵣ (T.functor.obj m) n c)
  inv := (a ⊴ₗ μᵣ (T.functor.obj m) n c) ≫ μₗ (T.functor.flip.obj (n ⊙ᵣ c)) a m ≫
    δᵣ (T.functor.obj (a ⊙ₗ m)) n c ≫ (δₗ (T.functor.flip.obj n) a m ⊵ᵣ c)
  hom_inv_id := by
    have h1 : (a ⊴ₗ δᵣ (T.functor.obj m) n c) ≫ (a ⊴ₗ μᵣ (T.functor.obj m) n c) = 𝟙 _ := by
      rw [← MonoidalLeftAction.actionHomRight_comp, Functor.RightLinear.δᵣ_comp_μᵣ,
        MonoidalLeftAction.actionHomRight_id]
    have h2 : (μₗ (T.functor.flip.obj n) a m ⊵ᵣ c) ≫ (δₗ (T.functor.flip.obj n) a m ⊵ᵣ c) =
        𝟙 _ := by
      rw [← MonoidalRightAction.comp_actionHomLeft, Functor.LeftLinear.μₗ_comp_δₗ,
        MonoidalRightAction.id_actionHomLeft]
    simp only [Category.assoc]
    rw [reassoc_of% h1, Functor.LeftLinear.δₗ_comp_μₗ_assoc,
      Functor.RightLinear.μᵣ_comp_δᵣ_assoc, h2]
    rfl
  inv_hom_id := by
    have h1 : (a ⊴ₗ μᵣ (T.functor.obj m) n c) ≫ (a ⊴ₗ δᵣ (T.functor.obj m) n c) = 𝟙 _ := by
      rw [← MonoidalLeftAction.actionHomRight_comp, Functor.RightLinear.μᵣ_comp_δᵣ,
        MonoidalLeftAction.actionHomRight_id]
    have h2 : (δₗ (T.functor.flip.obj n) a m ⊵ᵣ c) ≫ (μₗ (T.functor.flip.obj n) a m ⊵ᵣ c) =
        𝟙 _ := by
      rw [← MonoidalRightAction.comp_actionHomLeft, Functor.LeftLinear.δₗ_comp_μₗ,
        MonoidalRightAction.id_actionHomLeft]
    simp only [Category.assoc]
    rw [reassoc_of% h2, Functor.RightLinear.δᵣ_comp_μᵣ_assoc,
      Functor.LeftLinear.μₗ_comp_δₗ_assoc, h1]

variable {T : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (T.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (T.functor.obj m) C]

/-- The isomorphisms `middleIso` are natural in the variable in `M`. -/
private theorem middleIso_naturality_left
    (h₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N) (c : C),
      (T.functor.map f).app (n ⊙ᵣ c) ≫ δᵣ (T.functor.obj m') n c =
        δᵣ (T.functor.obj m) n c ≫ (T.functor.map f).app n ⊵ᵣ c)
    (a : A) {m m' : M} (f : m ⟶ m') (n : N) (c : C) :
    ((a ⊴ₗ (T.functor.map f).app n) ⊵ᵣ c) ≫ (T.middleIso a m' n c).hom =
      (T.middleIso a m n c).hom ≫ (a ⊴ₗ ((T.functor.map f).app n ⊵ᵣ c)) := by
  have e1 := μₗ_naturality_right (T.functor.flip.obj n) a f
  have e2 := comp_eq_comp_of_inv (h₂ (a ⊴ₗ f) n c)
    (Functor.RightLinear.μᵣ_comp_δᵣ (T.functor.obj (a ⊙ₗ m)) n c)
    (Functor.RightLinear.δᵣ_comp_μᵣ (T.functor.obj (a ⊙ₗ m')) n c)
  have e3 := δₗ_naturality_right (T.functor.flip.obj (n ⊙ᵣ c)) a f
  have e4 := h₂ f n c
  dsimp only [BalancedFunctor.middleIso, Functor.flip_obj_map, Functor.flip_obj_obj] at *
  simp only [Category.assoc]
  rw [← MonoidalRightAction.comp_actionHomLeft_assoc, e1,
    MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% e2, reassoc_of% e3,
    ← MonoidalLeftAction.actionHomRight_comp, e4, MonoidalLeftAction.actionHomRight_comp]

/-- The isomorphisms `middleIso` are natural in the variable in `N`. -/
private theorem middleIso_naturality_right
    (h₁ : ∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
      (T.functor.obj (a ⊙ₗ m)).map g ≫ δₗ (T.functor.flip.obj n') a m =
        δₗ (T.functor.flip.obj n) a m ≫ a ⊴ₗ (T.functor.obj m).map g)
    (a : A) (m : M) {n n' : N} (g : n ⟶ n') (c : C) :
    ((a ⊴ₗ (T.functor.obj m).map g) ⊵ᵣ c) ≫ (T.middleIso a m n' c).hom =
      (T.middleIso a m n c).hom ≫ (a ⊴ₗ ((T.functor.obj m).map g ⊵ᵣ c)) := by
  have e1 := comp_eq_comp_of_inv (h₁ a m g)
    (Functor.LeftLinear.μₗ_comp_δₗ (T.functor.flip.obj n) a m)
    (Functor.LeftLinear.δₗ_comp_μₗ (T.functor.flip.obj n') a m)
  have e2 := μᵣ_naturality_left (T.functor.obj (a ⊙ₗ m)) g c
  have e3 := h₁ a m (g ⊵ᵣ c)
  have e4 := δᵣ_naturality_left (T.functor.obj m) g c
  dsimp only [BalancedFunctor.middleIso, Functor.flip_obj_map, Functor.flip_obj_obj] at *
  simp only [Category.assoc]
  rw [← MonoidalRightAction.comp_actionHomLeft_assoc, e1,
    MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% e2, reassoc_of% e3,
    ← MonoidalLeftAction.actionHomRight_comp, e4, MonoidalLeftAction.actionHomRight_comp]

/-- The isomorphisms `middleIso` are natural in the object of `A`. -/
private theorem middleIso_naturality_actionLeft
    (h₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N) (c : C),
      (T.functor.map f).app (n ⊙ᵣ c) ≫ δᵣ (T.functor.obj m') n c =
        δᵣ (T.functor.obj m) n c ≫ (T.functor.map f).app n ⊵ᵣ c)
    {a a' : A} (f : a ⟶ a') (m : M) (n : N) (c : C) :
    ((f ⊵ₗ (T.functor.obj m).obj n) ⊵ᵣ c) ≫ (T.middleIso a' m n c).hom =
      (T.middleIso a m n c).hom ≫ (f ⊵ₗ ((T.functor.obj m).obj n ⊙ᵣ c)) := by
  have e1 := μₗ_naturality_left (T.functor.flip.obj n) f m
  have e2 := comp_eq_comp_of_inv (h₂ (f ⊵ₗ m) n c)
    (Functor.RightLinear.μᵣ_comp_δᵣ (T.functor.obj (a ⊙ₗ m)) n c)
    (Functor.RightLinear.δᵣ_comp_μᵣ (T.functor.obj (a' ⊙ₗ m)) n c)
  have e3 := δₗ_naturality_left (T.functor.flip.obj (n ⊙ᵣ c)) f m
  have e4 := MonoidalLeftAction.action_exchange f (δᵣ (T.functor.obj m) n c)
  dsimp only [BalancedFunctor.middleIso, Functor.flip_obj_map, Functor.flip_obj_obj] at *
  simp only [Category.assoc]
  rw [← MonoidalRightAction.comp_actionHomLeft_assoc, e1,
    MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% e2, reassoc_of% e3, e4]

/-- The isomorphisms `middleIso` are natural in the object of `C`. -/
private theorem middleIso_naturality_actionRight
    (h₁ : ∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
      (T.functor.obj (a ⊙ₗ m)).map g ≫ δₗ (T.functor.flip.obj n') a m =
        δₗ (T.functor.flip.obj n) a m ≫ a ⊴ₗ (T.functor.obj m).map g)
    (a : A) (m : M) (n : N) {c c' : C} (h : c ⟶ c') :
    ((a ⊙ₗ (T.functor.obj m).obj n) ⊴ᵣ h) ≫ (T.middleIso a m n c').hom =
      (T.middleIso a m n c).hom ≫ (a ⊴ₗ ((T.functor.obj m).obj n ⊴ᵣ h)) := by
  have e1 := MonoidalRightAction.action_exchange (μₗ (T.functor.flip.obj n) a m) h
  have e2 := μᵣ_naturality_right (T.functor.obj (a ⊙ₗ m)) n h
  have e3 := h₁ a m (n ⊴ᵣ h)
  have e4 := δᵣ_naturality_right (T.functor.obj m) n h
  dsimp only [BalancedFunctor.middleIso, Functor.flip_obj_map, Functor.flip_obj_obj] at *
  simp only [Category.assoc]
  rw [reassoc_of% e1, reassoc_of% e2, reassoc_of% e3,
    ← MonoidalLeftAction.actionHomRight_comp, e4, MonoidalLeftAction.actionHomRight_comp]

/-- The isomorphisms `middleIso` are compatible with the balancing of `T`. -/
private theorem middleIso_balancing [BimoduleCategory A B M] [BimoduleCategory B C N]
    (h₁ : ∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
      (T.functor.obj (a ⊙ₗ m)).map g ≫ δₗ (T.functor.flip.obj n') a m =
        δₗ (T.functor.flip.obj n) a m ≫ a ⊴ₗ (T.functor.obj m).map g)
    (h₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N) (c : C),
      (T.functor.map f).app (n ⊙ᵣ c) ≫ δᵣ (T.functor.obj m') n c =
        δᵣ (T.functor.obj m) n c ≫ (T.functor.map f).app n ⊵ᵣ c)
    (h₄ : ∀ (a : A) (m : M) (β : B) (n : N),
      (T.balancing (a ⊙ₗ m) β n).hom ≫ δₗ (T.functor.flip.obj (β ⊙ₗ n)) a m =
        (T.functor.map (BimoduleCategory.middleAssocIso a m β).hom).app n ≫
          δₗ (T.functor.flip.obj n) a (m ⊙ᵣ β) ≫ a ⊴ₗ (T.balancing m β n).hom)
    (h₅ : ∀ (m : M) (β : B) (n : N) (c : C),
      (T.balancing m β (n ⊙ᵣ c)).hom ≫
          (T.functor.obj m).map (BimoduleCategory.middleAssocIso β n c).inv ≫
            δᵣ (T.functor.obj m) (β ⊙ₗ n) c =
        δᵣ (T.functor.obj (m ⊙ᵣ β)) n c ≫ (T.balancing m β n).hom ⊵ᵣ c)
    (a : A) (m : M) (β : B) (n : N) (c : C) :
    ((a ⊴ₗ (T.balancing m β n).hom) ⊵ᵣ c) ≫ (T.middleIso a m (β ⊙ₗ n) c).hom =
      (T.middleIso a (m ⊙ᵣ β) n c).hom ≫ (a ⊴ₗ ((T.balancing m β n).hom ⊵ᵣ c)) := by
  have e0 : (T.functor.map (BimoduleCategory.middleAssocIso a m β).inv).app (n ⊙ᵣ c) ≫
      (T.functor.map (BimoduleCategory.middleAssocIso a m β).hom).app (n ⊙ᵣ c) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      NatTrans.id_app]
  have e1 : (a ⊴ₗ (T.balancing m β n).hom) ≫ μₗ (T.functor.flip.obj (β ⊙ₗ n)) a m =
      μₗ (T.functor.flip.obj n) a (m ⊙ᵣ β) ≫
        (T.functor.map (BimoduleCategory.middleAssocIso a m β).inv).app n ≫
          (T.balancing (a ⊙ₗ m) β n).hom := by
    refine comp_eq_comp_of_inv ?_ (Functor.LeftLinear.μₗ_comp_δₗ (T.functor.flip.obj n) a
      (m ⊙ᵣ β)) (Functor.LeftLinear.δₗ_comp_μₗ (T.functor.flip.obj (β ⊙ₗ n)) a m)
    rw [Category.assoc, h₄ a m β n, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  have e2 : ((T.balancing (a ⊙ₗ m) β n).hom ⊵ᵣ c) ≫ μᵣ (T.functor.obj (a ⊙ₗ m)) (β ⊙ₗ n) c =
      μᵣ (T.functor.obj ((a ⊙ₗ m) ⊙ᵣ β)) n c ≫ (T.balancing (a ⊙ₗ m) β (n ⊙ᵣ c)).hom ≫
        (T.functor.obj (a ⊙ₗ m)).map (BimoduleCategory.middleAssocIso β n c).inv := by
    refine comp_eq_comp_of_inv ?_
      (Functor.RightLinear.μᵣ_comp_δᵣ (T.functor.obj ((a ⊙ₗ m) ⊙ᵣ β)) n c)
      (Functor.RightLinear.δᵣ_comp_μᵣ (T.functor.obj (a ⊙ₗ m)) (β ⊙ₗ n) c)
    rw [Category.assoc, h₅ (a ⊙ₗ m) β n c]
  have e3 := comp_eq_comp_of_inv (h₂ (BimoduleCategory.middleAssocIso a m β).inv n c)
    (Functor.RightLinear.μᵣ_comp_δᵣ (T.functor.obj (a ⊙ₗ (m ⊙ᵣ β))) n c)
    (Functor.RightLinear.δᵣ_comp_μᵣ (T.functor.obj ((a ⊙ₗ m) ⊙ᵣ β)) n c)
  have e4 := h₁ a m (BimoduleCategory.middleAssocIso β n c).inv
  have e5 := h₄ a m β (n ⊙ᵣ c)
  have e7 := congrArg (fun t => a ⊴ₗ t) (h₅ m β n c)
  dsimp only [BalancedFunctor.middleIso, Functor.flip_obj_map, Functor.flip_obj_obj] at *
  simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp] at e7 ⊢
  rw [← MonoidalRightAction.comp_actionHomLeft_assoc, e1]
  simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
  rw [reassoc_of% e2, reassoc_of% e3, reassoc_of% e4, reassoc_of% e5, reassoc_of% e0, e7]

/-- The isomorphisms `middleIso` satisfy the pentagon of a middle associator with the
associator of the left action, where the middle associator at `a' ⊙ₗ T (m, n)` is taken to be
the conjugate of the one at `T (a' ⊙ₗ m, n)` by the left lineator. -/
private theorem middleIso_pentagon_left
    (h₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N) (c : C),
      (T.functor.map f).app (n ⊙ᵣ c) ≫ δᵣ (T.functor.obj m') n c =
        δᵣ (T.functor.obj m) n c ≫ (T.functor.map f).app n ⊵ᵣ c)
    (a a' : A) (m : M) (n : N) (c : C) :
    ((αₗ a a' ((T.functor.obj m).obj n)).hom ⊵ᵣ c) ≫
        ((a ⊴ₗ μₗ (T.functor.flip.obj n) a' m) ⊵ᵣ c) ≫ (T.middleIso a (a' ⊙ₗ m) n c).hom ≫
          (a ⊴ₗ (δₗ (T.functor.flip.obj n) a' m ⊵ᵣ c)) ≫ (a ⊴ₗ (T.middleIso a' m n c).hom) =
      (T.middleIso (a ⊗ a') m n c).hom ≫ (αₗ a a' ((T.functor.obj m).obj n ⊙ᵣ c)).hom := by
  have k1 : (a ⊴ₗ (δₗ (T.functor.flip.obj n) a' m ⊵ᵣ c)) ≫
      (a ⊴ₗ (μₗ (T.functor.flip.obj n) a' m ⊵ᵣ c)) = 𝟙 _ := by
    rw [← MonoidalLeftAction.actionHomRight_comp, ← MonoidalRightAction.comp_actionHomLeft,
      Functor.LeftLinear.δₗ_comp_μₗ, MonoidalRightAction.id_actionHomLeft,
      MonoidalLeftAction.actionHomRight_id]
  have k2 : (a ⊴ₗ δᵣ (T.functor.obj (a' ⊙ₗ m)) n c) ≫
      (a ⊴ₗ μᵣ (T.functor.obj (a' ⊙ₗ m)) n c) = 𝟙 _ := by
    rw [← MonoidalLeftAction.actionHomRight_comp, Functor.RightLinear.δᵣ_comp_μᵣ,
      MonoidalLeftAction.actionHomRight_id]
  have k3 := congrArg (fun t => t ⊵ᵣ c) (μₗ_associativity (T.functor.flip.obj n) a a' m)
  have k4 := comp_eq_comp_of_inv (h₂ (αₗ a a' m).hom n c)
    (Functor.RightLinear.μᵣ_comp_δᵣ (T.functor.obj ((a ⊗ a') ⊙ₗ m)) n c)
    (Functor.RightLinear.δᵣ_comp_μᵣ (T.functor.obj (a ⊙ₗ a' ⊙ₗ m)) n c)
  have k5 := δₗ_associativity (T.functor.flip.obj (n ⊙ᵣ c)) a a' m
  have k6 : ((a ⊗ a') ⊴ₗ δᵣ (T.functor.obj m) n c) ≫
      (αₗ a a' ((T.functor.obj m).obj n ⊙ᵣ c)).hom =
      (αₗ a a' ((T.functor.obj m).obj (n ⊙ᵣ c))).hom ≫
        (a ⊴ₗ (a' ⊴ₗ δᵣ (T.functor.obj m) n c)) := by
    simp
  dsimp only [BalancedFunctor.middleIso, Functor.flip_obj_map, Functor.flip_obj_obj] at *
  simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
    MonoidalRightAction.comp_actionHomLeft] at k3 ⊢
  rw [reassoc_of% k1, reassoc_of% k2, ← reassoc_of% k3, reassoc_of% k4, k6,
    reassoc_of% k5]

/-- The isomorphisms `middleIso` satisfy the pentagon of a middle associator with the
associator of the right action, where the middle associator at `T (m, n) ⊙ᵣ c` is taken to be
the conjugate of the one at `T (m, n ⊙ᵣ c)` by the right lineator. -/
private theorem middleIso_pentagon_right
    (h₁ : ∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
      (T.functor.obj (a ⊙ₗ m)).map g ≫ δₗ (T.functor.flip.obj n') a m =
        δₗ (T.functor.flip.obj n) a m ≫ a ⊴ₗ (T.functor.obj m).map g)
    (a : A) (m : M) (n : N) (c c' : C) :
    (T.middleIso a m n (c ⊗ c')).hom ≫ (a ⊴ₗ (αᵣ ((T.functor.obj m).obj n) c c').hom) =
      (αᵣ (a ⊙ₗ (T.functor.obj m).obj n) c c').hom ≫ ((T.middleIso a m n c).hom ⊵ᵣ c') ≫
        ((a ⊴ₗ μᵣ (T.functor.obj m) n c) ⊵ᵣ c') ≫ (T.middleIso a m (n ⊙ᵣ c) c').hom ≫
          (a ⊴ₗ (δᵣ (T.functor.obj m) n c ⊵ᵣ c')) := by
  have k1 : ((a ⊴ₗ δᵣ (T.functor.obj m) n c) ⊵ᵣ c') ≫
      ((a ⊴ₗ μᵣ (T.functor.obj m) n c) ⊵ᵣ c') = 𝟙 _ := by
    rw [← MonoidalRightAction.comp_actionHomLeft, ← MonoidalLeftAction.actionHomRight_comp,
      Functor.RightLinear.δᵣ_comp_μᵣ, MonoidalLeftAction.actionHomRight_id,
      MonoidalRightAction.id_actionHomLeft]
  have k2 : (δₗ (T.functor.flip.obj (n ⊙ᵣ c)) a m ⊵ᵣ c') ≫
      (μₗ (T.functor.flip.obj (n ⊙ᵣ c)) a m ⊵ᵣ c') = 𝟙 _ := by
    rw [← MonoidalRightAction.comp_actionHomLeft, Functor.LeftLinear.δₗ_comp_μₗ,
      MonoidalRightAction.id_actionHomLeft]
  have k3 : (αᵣ (a ⊙ₗ (T.functor.obj m).obj n) c c').hom ≫
      ((μₗ (T.functor.flip.obj n) a m ⊵ᵣ c) ⊵ᵣ c') =
      (μₗ (T.functor.flip.obj n) a m ⊵ᵣ (c ⊗ c')) ≫
        (αᵣ ((T.functor.obj (a ⊙ₗ m)).obj n) c c').hom := by
    simp
  have k4 := μᵣ_associativity (T.functor.obj (a ⊙ₗ m)) n c c'
  have k5 := h₁ a m (αᵣ n c c').hom
  have k6 := congrArg (fun t => a ⊴ₗ t) (δᵣ_associativity (T.functor.obj m) n c c')
  dsimp only [BalancedFunctor.middleIso, Functor.flip_obj_map, Functor.flip_obj_obj] at *
  simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
    MonoidalRightAction.comp_actionHomLeft] at k6 ⊢
  rw [reassoc_of% k1, reassoc_of% k2, reassoc_of% k3, ← reassoc_of% k4, reassoc_of% k5,
    k6]

/-- The isomorphisms `middleIso` satisfy the triangle of a middle associator with the unit
isomorphism of the left action. -/
private theorem middleIso_triangle_left
    (h₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N) (c : C),
      (T.functor.map f).app (n ⊙ᵣ c) ≫ δᵣ (T.functor.obj m') n c =
        δᵣ (T.functor.obj m) n c ≫ (T.functor.map f).app n ⊵ᵣ c)
    (m : M) (n : N) (c : C) :
    (T.middleIso (𝟙_ A) m n c).hom ≫ (λₗ ((T.functor.obj m).obj n ⊙ᵣ c)).hom =
      (λₗ ((T.functor.obj m).obj n)).hom ⊵ᵣ c := by
  have k1 := MonoidalLeftAction.actionUnitIso_hom_naturality (C := A)
    (δᵣ (T.functor.obj m) n c)
  have k2 := δₗ_unitality_hom (C := A) (T.functor.flip.obj (n ⊙ᵣ c)) m
  have k3 := h₂ (λₗ[A] m).hom n c
  have k5 := congrArg (fun t => t ⊵ᵣ c) (μₗ_unitality (C := A) (T.functor.flip.obj n) m)
  dsimp only [BalancedFunctor.middleIso, Functor.flip_obj_map, Functor.flip_obj_obj] at *
  simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft] at k5 ⊢
  rw [← k1, reassoc_of% k2, k3, Functor.RightLinear.μᵣ_comp_δᵣ_assoc, k5]

/-- The isomorphisms `middleIso` satisfy the triangle of a middle associator with the unit
isomorphism of the right action. -/
private theorem middleIso_triangle_right
    (h₁ : ∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
      (T.functor.obj (a ⊙ₗ m)).map g ≫ δₗ (T.functor.flip.obj n') a m =
        δₗ (T.functor.flip.obj n) a m ≫ a ⊴ₗ (T.functor.obj m).map g)
    (a : A) (m : M) (n : N) :
    (T.middleIso a m n (𝟙_ C)).hom ≫ (a ⊴ₗ (ρᵣ ((T.functor.obj m).obj n)).hom) =
      (ρᵣ (a ⊙ₗ (T.functor.obj m).obj n)).hom := by
  have k1 := congrArg (fun t => a ⊴ₗ t) (δᵣ_unitality_hom (C := C) (T.functor.obj m) n)
  have k2 := h₁ a m (ρᵣ[C] n).hom
  have k3 := μᵣ_unitality (C := C) (T.functor.obj (a ⊙ₗ m)) n
  have k4 := MonoidalRightAction.actionUnitIso_hom_naturality (C := C)
    (μₗ (T.functor.flip.obj n) a m)
  dsimp only [BalancedFunctor.middleIso, Functor.flip_obj_map, Functor.flip_obj_obj] at *
  simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp] at k1 ⊢
  rw [k1, ← k2, ← reassoc_of% k3, ← reassoc_of% k4, Functor.LeftLinear.μₗ_comp_δₗ]
  exact Category.comp_id _

omit [MonoidalLeftAction A M] [MonoidalRightAction C N] [MonoidalLeftAction A P]
  [MonoidalRightAction C P] in
/-- Two natural families of morphisms between the values of two right exact linear
endofunctors of a relative Deligne tensor product agree as soon as they agree at the objects
`T (m, n)`. -/
private theorem IsRelativeDeligneProduct.family_ext (hT : IsRelativeDeligneProduct k T)
    {H H' : P ⥤ P} (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H')
    {x y : ∀ p : P, H.obj p ⟶ H'.obj p}
    (hx : ∀ {p q : P} (g : p ⟶ q), H.map g ≫ x q = x p ≫ H'.map g)
    (hy : ∀ {p q : P} (g : p ⟶ q), H.map g ≫ y q = y p ≫ H'.map g)
    (h : ∀ (m : M) (n : N), x ((T.functor.obj m).obj n) = y ((T.functor.obj m).obj n))
    (p : P) : x p = y p :=
  congrArg (fun t : H ⟶ H' => t.app p)
    (hT.natTrans_ext hT.abelian hH hH' (γ := { app := x, naturality := fun _ _ g => hx g })
      (γ' := { app := y, naturality := fun _ _ g => hy g }) h)

/-- The isomorphisms `middleIso` extend to isomorphisms `(a ⊙ₗ p) ⊙ᵣ c ≅ a ⊙ₗ (p ⊙ᵣ c)` for all
objects `p` of a relative Deligne tensor product `P`, natural in `p`. -/
private theorem IsRelativeDeligneProduct.exists_middleIso_extension [BimoduleCategory A B M]
    [BimoduleCategory B C N] (hT : IsRelativeDeligneProduct k T)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (h₁ : ∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
      (T.functor.obj (a ⊙ₗ m)).map g ≫ δₗ (T.functor.flip.obj n') a m =
        δₗ (T.functor.flip.obj n) a m ≫ a ⊴ₗ (T.functor.obj m).map g)
    (h₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N) (c : C),
      (T.functor.map f).app (n ⊙ᵣ c) ≫ δᵣ (T.functor.obj m') n c =
        δᵣ (T.functor.obj m) n c ≫ (T.functor.map f).app n ⊵ᵣ c)
    (h₄ : ∀ (a : A) (m : M) (β : B) (n : N),
      (T.balancing (a ⊙ₗ m) β n).hom ≫ δₗ (T.functor.flip.obj (β ⊙ₗ n)) a m =
        (T.functor.map (BimoduleCategory.middleAssocIso a m β).hom).app n ≫
          δₗ (T.functor.flip.obj n) a (m ⊙ᵣ β) ≫ a ⊴ₗ (T.balancing m β n).hom)
    (h₅ : ∀ (m : M) (β : B) (n : N) (c : C),
      (T.balancing m β (n ⊙ᵣ c)).hom ≫
          (T.functor.obj m).map (BimoduleCategory.middleAssocIso β n c).inv ≫
            δᵣ (T.functor.obj m) (β ⊙ₗ n) c =
        δᵣ (T.functor.obj (m ⊙ᵣ β)) n c ≫ (T.balancing m β n).hom ⊵ᵣ c) :
    ∃ mid : ∀ (a : A) (p : P) (c : C), (a ⊙ₗ p) ⊙ᵣ c ≅ a ⊙ₗ (p ⊙ᵣ c),
      (∀ (a : A) (c : C) {p q : P} (g : p ⟶ q),
        ((a ⊴ₗ g) ⊵ᵣ c) ≫ (mid a q c).hom = (mid a p c).hom ≫ (a ⊴ₗ (g ⊵ᵣ c))) ∧
      ∀ (a : A) (m : M) (n : N) (c : C),
        (mid a ((T.functor.obj m).obj n) c).hom = (T.middleIso a m n c).hom := by
  have key : ∀ (a : A) (c : C), ∃ φ : (MonoidalLeftAction.curriedAction A P).obj a ⋙
      (MonoidalRightAction.curriedAction C P).obj c ≅
        (MonoidalRightAction.curriedAction C P).obj c ⋙
          (MonoidalLeftAction.curriedAction A P).obj a,
      ∀ (m : M) (n : N), φ.hom.app ((T.functor.obj m).obj n) = (T.middleIso a m n c).hom := by
    intro a c
    have hnat : ∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
        ((a ⊴ₗ ((T.functor.map f).app n ≫ (T.functor.obj m').map g)) ⊵ᵣ c) ≫
            (T.middleIso a m' n' c).hom =
          (T.middleIso a m n c).hom ≫
            (a ⊴ₗ (((T.functor.map f).app n ≫ (T.functor.obj m').map g) ⊵ᵣ c)) := by
      intro m m' n n' f g
      simp only [MonoidalLeftAction.actionHomRight_comp,
        MonoidalRightAction.comp_actionHomLeft, Category.assoc]
      rw [middleIso_naturality_right h₁ a m' g c,
        reassoc_of% middleIso_naturality_left h₂ a f n c]
    exact hT.exists_iso hT.abelian ((hPl a).comp (hPr c)) ((hPr c).comp (hPl a))
      (fun m n => T.middleIso a m n c) hnat
      (fun m β n => middleIso_balancing h₁ h₂ h₄ h₅ a m β n c)
  choose φ hφ using key
  exact ⟨fun a p c => (φ a c).app p, fun a c p q g => (φ a c).hom.naturality g,
    fun a m n c => hφ a c m n⟩

section Extension

variable (hT : IsRelativeDeligneProduct k T)
  (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
  (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
  (mid : ∀ (a : A) (p : P) (c : C), (a ⊙ₗ p) ⊙ᵣ c ≅ a ⊙ₗ (p ⊙ᵣ c))
  (hnat : ∀ (a : A) (c : C) {p q : P} (g : p ⟶ q),
    ((a ⊴ₗ g) ⊵ᵣ c) ≫ (mid a q c).hom = (mid a p c).hom ≫ (a ⊴ₗ (g ⊵ᵣ c)))
  (hmid : ∀ (a : A) (m : M) (n : N) (c : C),
    (mid a ((T.functor.obj m).obj n) c).hom = (T.middleIso a m n c).hom)

include hT hPl hPr hnat hmid

/-- An extension of `middleIso` to all objects of `P` is natural in the object of `A`. -/
private theorem extension_naturality_actionLeft
    (h₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N) (c : C),
      (T.functor.map f).app (n ⊙ᵣ c) ≫ δᵣ (T.functor.obj m') n c =
        δᵣ (T.functor.obj m) n c ≫ (T.functor.map f).app n ⊵ᵣ c)
    {a a' : A} (f : a ⟶ a') (p : P) (c : C) :
    ((f ⊵ₗ p) ⊵ᵣ c) ≫ (mid a' p c).hom = (mid a p c).hom ≫ (f ⊵ₗ (p ⊙ᵣ c)) := by
  have hx : ∀ {p q : P} (g : p ⟶ q),
      ((a ⊴ₗ g) ⊵ᵣ c) ≫ ((f ⊵ₗ q) ⊵ᵣ c) ≫ (mid a' q c).hom =
        (((f ⊵ₗ p) ⊵ᵣ c) ≫ (mid a' p c).hom) ≫ (a' ⊴ₗ (g ⊵ᵣ c)) := by
    intro p q g
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc, MonoidalLeftAction.action_exchange,
      MonoidalRightAction.comp_actionHomLeft_assoc, hnat a' c g, Category.assoc]
  have hy : ∀ {p q : P} (g : p ⟶ q),
      ((a ⊴ₗ g) ⊵ᵣ c) ≫ (mid a q c).hom ≫ (f ⊵ₗ (q ⊙ᵣ c)) =
        ((mid a p c).hom ≫ (f ⊵ₗ (p ⊙ᵣ c))) ≫ (a' ⊴ₗ (g ⊵ᵣ c)) := by
    intro p q g
    rw [reassoc_of% hnat a c g, MonoidalLeftAction.action_exchange, Category.assoc]
  exact hT.family_ext (H := (MonoidalLeftAction.curriedAction A P).obj a ⋙
      (MonoidalRightAction.curriedAction C P).obj c)
    (H' := (MonoidalRightAction.curriedAction C P).obj c ⋙
      (MonoidalLeftAction.curriedAction A P).obj a')
    ((hPl a).comp (hPr c)) ((hPr c).comp (hPl a'))
    (x := fun p => ((f ⊵ₗ p) ⊵ᵣ c) ≫ (mid a' p c).hom)
    (y := fun p => (mid a p c).hom ≫ (f ⊵ₗ (p ⊙ᵣ c))) hx hy
    (fun m n => by
      rw [hmid, hmid]
      exact middleIso_naturality_actionLeft h₂ f m n c) p

/-- An extension of `middleIso` to all objects of `P` is natural in the object of `C`. -/
private theorem extension_naturality_actionRight
    (h₁ : ∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
      (T.functor.obj (a ⊙ₗ m)).map g ≫ δₗ (T.functor.flip.obj n') a m =
        δₗ (T.functor.flip.obj n) a m ≫ a ⊴ₗ (T.functor.obj m).map g)
    (a : A) (p : P) {c c' : C} (h : c ⟶ c') :
    ((a ⊙ₗ p) ⊴ᵣ h) ≫ (mid a p c').hom = (mid a p c).hom ≫ (a ⊴ₗ (p ⊴ᵣ h)) := by
  have hx : ∀ {p q : P} (g : p ⟶ q),
      ((a ⊴ₗ g) ⊵ᵣ c) ≫ ((a ⊙ₗ q) ⊴ᵣ h) ≫ (mid a q c').hom =
        (((a ⊙ₗ p) ⊴ᵣ h) ≫ (mid a p c').hom) ≫ (a ⊴ₗ (g ⊵ᵣ c')) := by
    intro p q g
    rw [← MonoidalRightAction.action_exchange_assoc, hnat a c' g, Category.assoc]
  have hy : ∀ {p q : P} (g : p ⟶ q),
      ((a ⊴ₗ g) ⊵ᵣ c) ≫ (mid a q c).hom ≫ (a ⊴ₗ (q ⊴ᵣ h)) =
        ((mid a p c).hom ≫ (a ⊴ₗ (p ⊴ᵣ h))) ≫ (a ⊴ₗ (g ⊵ᵣ c')) := by
    intro p q g
    rw [reassoc_of% hnat a c g, ← MonoidalLeftAction.actionHomRight_comp,
      ← MonoidalRightAction.action_exchange, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
  exact hT.family_ext (H := (MonoidalLeftAction.curriedAction A P).obj a ⋙
      (MonoidalRightAction.curriedAction C P).obj c)
    (H' := (MonoidalRightAction.curriedAction C P).obj c' ⋙
      (MonoidalLeftAction.curriedAction A P).obj a)
    ((hPl a).comp (hPr c)) ((hPr c').comp (hPl a))
    (x := fun p => ((a ⊙ₗ p) ⊴ᵣ h) ≫ (mid a p c').hom)
    (y := fun p => (mid a p c).hom ≫ (a ⊴ₗ (p ⊴ᵣ h))) hx hy
    (fun m n => by
      rw [hmid, hmid]
      exact middleIso_naturality_actionRight h₁ a m n h) p

/-- An extension of `middleIso` to all objects of `P` satisfies the pentagon with the
associator of the left action. -/
private theorem extension_pentagon_left
    (h₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N) (c : C),
      (T.functor.map f).app (n ⊙ᵣ c) ≫ δᵣ (T.functor.obj m') n c =
        δᵣ (T.functor.obj m) n c ≫ (T.functor.map f).app n ⊵ᵣ c)
    (a a' : A) (p : P) (c : C) :
    ((αₗ a a' p).hom ⊵ᵣ c) ≫ (mid a (a' ⊙ₗ p) c).hom ≫ (a ⊴ₗ (mid a' p c).hom) =
      (mid (a ⊗ a') p c).hom ≫ (αₗ a a' (p ⊙ᵣ c)).hom := by
  have hx : ∀ {p q : P} (g : p ⟶ q),
      (((a ⊗ a') ⊴ₗ g) ⊵ᵣ c) ≫ ((αₗ a a' q).hom ⊵ᵣ c) ≫ (mid a (a' ⊙ₗ q) c).hom ≫
          (a ⊴ₗ (mid a' q c).hom) =
        (((αₗ a a' p).hom ⊵ᵣ c) ≫ (mid a (a' ⊙ₗ p) c).hom ≫ (a ⊴ₗ (mid a' p c).hom)) ≫
          (a ⊴ₗ (a' ⊴ₗ (g ⊵ᵣ c))) := by
    intro p q g
    have n0 : ((a ⊗ a') ⊴ₗ g) ≫ (αₗ a a' q).hom = (αₗ a a' p).hom ≫ (a ⊴ₗ (a' ⊴ₗ g)) := by
      simp
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc, n0,
      MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% hnat a c (a' ⊴ₗ g),
      ← MonoidalLeftAction.actionHomRight_comp, hnat a' c g,
      MonoidalLeftAction.actionHomRight_comp]
    simp only [Category.assoc]
  have hy : ∀ {p q : P} (g : p ⟶ q),
      (((a ⊗ a') ⊴ₗ g) ⊵ᵣ c) ≫ (mid (a ⊗ a') q c).hom ≫ (αₗ a a' (q ⊙ᵣ c)).hom =
        ((mid (a ⊗ a') p c).hom ≫ (αₗ a a' (p ⊙ᵣ c)).hom) ≫ (a ⊴ₗ (a' ⊴ₗ (g ⊵ᵣ c))) := by
    intro p q g
    have n4 : ((a ⊗ a') ⊴ₗ (g ⊵ᵣ c)) ≫ (αₗ a a' (q ⊙ᵣ c)).hom =
        (αₗ a a' (p ⊙ᵣ c)).hom ≫ (a ⊴ₗ (a' ⊴ₗ (g ⊵ᵣ c))) := by
      simp
    rw [reassoc_of% hnat (a ⊗ a') c g, n4, Category.assoc]
  exact hT.family_ext (H := (MonoidalLeftAction.curriedAction A P).obj (a ⊗ a') ⋙
      (MonoidalRightAction.curriedAction C P).obj c)
    (H' := (MonoidalRightAction.curriedAction C P).obj c ⋙
      (MonoidalLeftAction.curriedAction A P).obj a' ⋙
        (MonoidalLeftAction.curriedAction A P).obj a)
    ((hPl (a ⊗ a')).comp (hPr c)) ((hPr c).comp ((hPl a').comp (hPl a)))
    (x := fun p => ((αₗ a a' p).hom ⊵ᵣ c) ≫ (mid a (a' ⊙ₗ p) c).hom ≫
      (a ⊴ₗ (mid a' p c).hom))
    (y := fun p => (mid (a ⊗ a') p c).hom ≫ (αₗ a a' (p ⊙ᵣ c)).hom) hx hy
    (fun m n => by
      have k : (a ⊴ₗ (μₗ (T.functor.flip.obj n) a' m ⊵ᵣ c)) ≫
          (a ⊴ₗ (δₗ (T.functor.flip.obj n) a' m ⊵ᵣ c)) = 𝟙 _ := by
        rw [← MonoidalLeftAction.actionHomRight_comp, ← MonoidalRightAction.comp_actionHomLeft,
          Functor.LeftLinear.μₗ_comp_δₗ, MonoidalRightAction.id_actionHomLeft,
          MonoidalLeftAction.actionHomRight_id]
      have e' : (mid a (a' ⊙ₗ (T.functor.obj m).obj n) c).hom =
          ((a ⊴ₗ μₗ (T.functor.flip.obj n) a' m) ⊵ᵣ c) ≫
            (mid a ((T.functor.obj (a' ⊙ₗ m)).obj n) c).hom ≫
              (a ⊴ₗ (δₗ (T.functor.flip.obj n) a' m ⊵ᵣ c)) :=
        eq_comp_comp_of_inv (hnat a c (μₗ (T.functor.flip.obj n) a' m)) k
      change ((αₗ a a' ((T.functor.obj m).obj n)).hom ⊵ᵣ c) ≫
          (mid a (a' ⊙ₗ (T.functor.obj m).obj n) c).hom ≫
            (a ⊴ₗ (mid a' ((T.functor.obj m).obj n) c).hom) =
        (mid (a ⊗ a') ((T.functor.obj m).obj n) c).hom ≫
          (αₗ a a' ((T.functor.obj m).obj n ⊙ᵣ c)).hom
      rw [e', hmid, hmid, hmid]
      simp only [Category.assoc]
      exact middleIso_pentagon_left h₂ a a' m n c) p

/-- An extension of `middleIso` to all objects of `P` satisfies the pentagon with the
associator of the right action. -/
private theorem extension_pentagon_right
    (h₁ : ∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
      (T.functor.obj (a ⊙ₗ m)).map g ≫ δₗ (T.functor.flip.obj n') a m =
        δₗ (T.functor.flip.obj n) a m ≫ a ⊴ₗ (T.functor.obj m).map g)
    (a : A) (p : P) (c c' : C) :
    (mid a p (c ⊗ c')).hom ≫ (a ⊴ₗ (αᵣ p c c').hom) =
      (αᵣ (a ⊙ₗ p) c c').hom ≫ ((mid a p c).hom ⊵ᵣ c') ≫ (mid a (p ⊙ᵣ c) c').hom := by
  have hx : ∀ {p q : P} (g : p ⟶ q),
      ((a ⊴ₗ g) ⊵ᵣ (c ⊗ c')) ≫ (mid a q (c ⊗ c')).hom ≫ (a ⊴ₗ (αᵣ q c c').hom) =
        ((mid a p (c ⊗ c')).hom ≫ (a ⊴ₗ (αᵣ p c c').hom)) ≫
          (a ⊴ₗ ((g ⊵ᵣ c) ⊵ᵣ c')) := by
    intro p q g
    have n2 : (g ⊵ᵣ (c ⊗ c')) ≫ (αᵣ q c c').hom = (αᵣ p c c').hom ≫ ((g ⊵ᵣ c) ⊵ᵣ c') := by
      simp
    rw [reassoc_of% hnat a (c ⊗ c') g, ← MonoidalLeftAction.actionHomRight_comp, n2,
      MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  have hy : ∀ {p q : P} (g : p ⟶ q),
      ((a ⊴ₗ g) ⊵ᵣ (c ⊗ c')) ≫ (αᵣ (a ⊙ₗ q) c c').hom ≫ ((mid a q c).hom ⊵ᵣ c') ≫
          (mid a (q ⊙ᵣ c) c').hom =
        ((αᵣ (a ⊙ₗ p) c c').hom ≫ ((mid a p c).hom ⊵ᵣ c') ≫ (mid a (p ⊙ᵣ c) c').hom) ≫
          (a ⊴ₗ ((g ⊵ᵣ c) ⊵ᵣ c')) := by
    intro p q g
    have n3 : ((a ⊴ₗ g) ⊵ᵣ (c ⊗ c')) ≫ (αᵣ (a ⊙ₗ q) c c').hom =
        (αᵣ (a ⊙ₗ p) c c').hom ≫ (((a ⊴ₗ g) ⊵ᵣ c) ⊵ᵣ c') := by
      simp
    rw [reassoc_of% n3, ← MonoidalRightAction.comp_actionHomLeft_assoc, hnat a c g,
      MonoidalRightAction.comp_actionHomLeft_assoc, hnat a c' (g ⊵ᵣ c)]
    simp only [Category.assoc]
  exact hT.family_ext (H := (MonoidalLeftAction.curriedAction A P).obj a ⋙
      (MonoidalRightAction.curriedAction C P).obj (c ⊗ c'))
    (H' := (MonoidalRightAction.curriedAction C P).obj c ⋙
      (MonoidalRightAction.curriedAction C P).obj c' ⋙
        (MonoidalLeftAction.curriedAction A P).obj a)
    ((hPl a).comp (hPr (c ⊗ c'))) ((hPr c).comp ((hPr c').comp (hPl a)))
    (x := fun p => (mid a p (c ⊗ c')).hom ≫ (a ⊴ₗ (αᵣ p c c').hom))
    (y := fun p => (αᵣ (a ⊙ₗ p) c c').hom ≫ ((mid a p c).hom ⊵ᵣ c') ≫
      (mid a (p ⊙ᵣ c) c').hom) hx hy
    (fun m n => by
      have k : (a ⊴ₗ (μᵣ (T.functor.obj m) n c ⊵ᵣ c')) ≫
          (a ⊴ₗ (δᵣ (T.functor.obj m) n c ⊵ᵣ c')) = 𝟙 _ := by
        rw [← MonoidalLeftAction.actionHomRight_comp, ← MonoidalRightAction.comp_actionHomLeft,
          Functor.RightLinear.μᵣ_comp_δᵣ, MonoidalRightAction.id_actionHomLeft,
          MonoidalLeftAction.actionHomRight_id]
      have e' : (mid a ((T.functor.obj m).obj n ⊙ᵣ c) c').hom =
          ((a ⊴ₗ μᵣ (T.functor.obj m) n c) ⊵ᵣ c') ≫
            (mid a ((T.functor.obj m).obj (n ⊙ᵣ c)) c').hom ≫
              (a ⊴ₗ (δᵣ (T.functor.obj m) n c ⊵ᵣ c')) :=
        eq_comp_comp_of_inv (hnat a c' (μᵣ (T.functor.obj m) n c)) k
      change (mid a ((T.functor.obj m).obj n) (c ⊗ c')).hom ≫
          (a ⊴ₗ (αᵣ ((T.functor.obj m).obj n) c c').hom) =
        (αᵣ (a ⊙ₗ (T.functor.obj m).obj n) c c').hom ≫
          ((mid a ((T.functor.obj m).obj n) c).hom ⊵ᵣ c') ≫
            (mid a ((T.functor.obj m).obj n ⊙ᵣ c) c').hom
      rw [e', hmid, hmid, hmid]
      exact middleIso_pentagon_right h₁ a m n c c') p

/-- An extension of `middleIso` to all objects of `P` satisfies the triangle with the unit
isomorphism of the left action. -/
private theorem extension_triangle_left
    (h₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N) (c : C),
      (T.functor.map f).app (n ⊙ᵣ c) ≫ δᵣ (T.functor.obj m') n c =
        δᵣ (T.functor.obj m) n c ≫ (T.functor.map f).app n ⊵ᵣ c)
    (p : P) (c : C) :
    (mid (𝟙_ A) p c).hom ≫ (λₗ (p ⊙ᵣ c)).hom = (λₗ p).hom ⊵ᵣ c := by
  have hx : ∀ {p q : P} (g : p ⟶ q),
      ((𝟙_ A ⊴ₗ g) ⊵ᵣ c) ≫ (mid (𝟙_ A) q c).hom ≫ (λₗ (q ⊙ᵣ c)).hom =
        ((mid (𝟙_ A) p c).hom ≫ (λₗ (p ⊙ᵣ c)).hom) ≫ (g ⊵ᵣ c) := by
    intro p q g
    rw [reassoc_of% hnat (𝟙_ A) c g, ← MonoidalLeftAction.actionUnitIso_hom_naturality,
      Category.assoc]
  have hy : ∀ {p q : P} (g : p ⟶ q),
      ((𝟙_ A ⊴ₗ g) ⊵ᵣ c) ≫ ((λₗ q).hom ⊵ᵣ c) = ((λₗ p).hom ⊵ᵣ c) ≫ (g ⊵ᵣ c) := by
    intro p q g
    rw [← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
      ← MonoidalLeftAction.actionUnitIso_hom_naturality]
  exact hT.family_ext (H := (MonoidalLeftAction.curriedAction A P).obj (𝟙_ A) ⋙
      (MonoidalRightAction.curriedAction C P).obj c)
    (H' := (MonoidalRightAction.curriedAction C P).obj c) ((hPl (𝟙_ A)).comp (hPr c)) (hPr c)
    (x := fun p => (mid (𝟙_ A) p c).hom ≫ (λₗ (p ⊙ᵣ c)).hom)
    (y := fun p => (λₗ p).hom ⊵ᵣ c) hx hy
    (fun m n => by
      change (mid (𝟙_ A) ((T.functor.obj m).obj n) c).hom ≫
          (λₗ ((T.functor.obj m).obj n ⊙ᵣ c)).hom = (λₗ ((T.functor.obj m).obj n)).hom ⊵ᵣ c
      rw [hmid]
      exact middleIso_triangle_left h₂ m n c) p

/-- An extension of `middleIso` to all objects of `P` satisfies the triangle with the unit
isomorphism of the right action. -/
private theorem extension_triangle_right
    (h₁ : ∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
      (T.functor.obj (a ⊙ₗ m)).map g ≫ δₗ (T.functor.flip.obj n') a m =
        δₗ (T.functor.flip.obj n) a m ≫ a ⊴ₗ (T.functor.obj m).map g)
    (a : A) (p : P) :
    (mid a p (𝟙_ C)).hom ≫ (a ⊴ₗ (ρᵣ p).hom) = (ρᵣ (a ⊙ₗ p)).hom := by
  have hx : ∀ {p q : P} (g : p ⟶ q),
      ((a ⊴ₗ g) ⊵ᵣ 𝟙_ C) ≫ (mid a q (𝟙_ C)).hom ≫ (a ⊴ₗ (ρᵣ q).hom) =
        ((mid a p (𝟙_ C)).hom ≫ (a ⊴ₗ (ρᵣ p).hom)) ≫ (a ⊴ₗ g) := by
    intro p q g
    rw [reassoc_of% hnat a (𝟙_ C) g, ← MonoidalLeftAction.actionHomRight_comp,
      ← MonoidalRightAction.actionUnitIso_hom_naturality,
      MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  have hy : ∀ {p q : P} (g : p ⟶ q),
      ((a ⊴ₗ g) ⊵ᵣ 𝟙_ C) ≫ (ρᵣ (a ⊙ₗ q)).hom = (ρᵣ (a ⊙ₗ p)).hom ≫ (a ⊴ₗ g) :=
    fun g => (MonoidalRightAction.actionUnitIso_hom_naturality (a ⊴ₗ g)).symm
  exact hT.family_ext (H := (MonoidalLeftAction.curriedAction A P).obj a ⋙
      (MonoidalRightAction.curriedAction C P).obj (𝟙_ C))
    (H' := (MonoidalLeftAction.curriedAction A P).obj a) ((hPl a).comp (hPr (𝟙_ C))) (hPl a)
    (x := fun p => (mid a p (𝟙_ C)).hom ≫ (a ⊴ₗ (ρᵣ p).hom))
    (y := fun p => (ρᵣ (a ⊙ₗ p)).hom) hx hy
    (fun m n => by
      change (mid a ((T.functor.obj m).obj n) (𝟙_ C)).hom ≫
          (a ⊴ₗ (ρᵣ ((T.functor.obj m).obj n)).hom) = (ρᵣ (a ⊙ₗ (T.functor.obj m).obj n)).hom
      rw [hmid]
      exact middleIso_triangle_right h₁ a m n) p

end Extension

/-- **The bimodule structure of a relative Deligne tensor product.** Let `M` be an
`A`–`B`-bimodule category, `N` a `B`–`C`-bimodule category and let `T : M × N → P` exhibit `P`
as the relative Deligne tensor product of `M` and `N` over `B`. Suppose that `A` acts on `P`
from the left and `C` from the right, by right exact linear functors, that the functors
`T (-, n)` are left `A`-linear and the functors `T (m, -)` are right `C`-linear, and that the
lineators are natural in the other variable (`h₁`, `h₂`) and compatible with the balancing
(`h₄`, `h₅`). Then `P` carries a middle associator making it an `A`–`C`-bimodule category for
which `T` is a balanced functor of bimodule categories. -/
theorem IsRelativeDeligneProduct.exists_bimoduleCategory [BimoduleCategory A B M]
    [BimoduleCategory B C N] (hT : IsRelativeDeligneProduct k T)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (h₁ : ∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
      (T.functor.obj (a ⊙ₗ m)).map g ≫ δₗ (T.functor.flip.obj n') a m =
        δₗ (T.functor.flip.obj n) a m ≫ a ⊴ₗ (T.functor.obj m).map g)
    (h₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N) (c : C),
      (T.functor.map f).app (n ⊙ᵣ c) ≫ δᵣ (T.functor.obj m') n c =
        δᵣ (T.functor.obj m) n c ≫ (T.functor.map f).app n ⊵ᵣ c)
    (h₄ : ∀ (a : A) (m : M) (β : B) (n : N),
      (T.balancing (a ⊙ₗ m) β n).hom ≫ δₗ (T.functor.flip.obj (β ⊙ₗ n)) a m =
        (T.functor.map (BimoduleCategory.middleAssocIso a m β).hom).app n ≫
          δₗ (T.functor.flip.obj n) a (m ⊙ᵣ β) ≫ a ⊴ₗ (T.balancing m β n).hom)
    (h₅ : ∀ (m : M) (β : B) (n : N) (c : C),
      (T.balancing m β (n ⊙ᵣ c)).hom ≫
          (T.functor.obj m).map (BimoduleCategory.middleAssocIso β n c).inv ≫
            δᵣ (T.functor.obj m) (β ⊙ₗ n) c =
        δᵣ (T.functor.obj (m ⊙ᵣ β)) n c ≫ (T.balancing m β n).hom ⊵ᵣ c) :
    ∃ _ : BimoduleCategory A C P, T.IsBimoduleBalanced A C := by
  obtain ⟨mid, hnat, hmid⟩ := hT.exists_middleIso_extension hPl hPr h₁ h₂ h₄ h₅
  refine ⟨{ middleAssocIso := mid
            middleAssocIso_hom_naturality := fun {a a' p p' c c'} f g h => ?_
            pentagon_left := extension_pentagon_left hT hPl hPr mid hnat hmid h₂
            pentagon_right := extension_pentagon_right hT hPl hPr mid hnat hmid h₁
            triangle_left := extension_triangle_left hT hPl hPr mid hnat hmid h₂
            triangle_right := extension_triangle_right hT hPl hPr mid hnat hmid h₁ },
    And.intro h₁ (And.intro h₂ (And.intro (fun a m n c => ?_) (And.intro h₄ h₅)))⟩
  · rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
      MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def,
      MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc, Category.assoc,
      extension_naturality_actionRight hT hPl hPr mid hnat hmid h₁ a' p' h,
      reassoc_of% hnat a' c g,
      reassoc_of% extension_naturality_actionLeft hT hPl hPr mid hnat hmid h₂ f p c]
  · have k : (δₗ (T.functor.flip.obj n) a m ⊵ᵣ c) ≫ (μₗ (T.functor.flip.obj n) a m ⊵ᵣ c) =
        𝟙 _ := by
      rw [← MonoidalRightAction.comp_actionHomLeft, Functor.LeftLinear.δₗ_comp_μₗ,
        MonoidalRightAction.id_actionHomLeft]
    change _ = _ ≫ _ ≫ (mid a ((T.functor.obj m).obj n) c).hom
    rw [hmid]
    dsimp only [BalancedFunctor.middleIso]
    rw [reassoc_of% k, Functor.RightLinear.δᵣ_comp_μᵣ_assoc]

end TensorCat
