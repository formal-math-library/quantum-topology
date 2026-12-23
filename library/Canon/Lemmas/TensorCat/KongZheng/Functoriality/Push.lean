/-
Morphisms between translates in a relative product, from a morphism into the action of a
central object and a morphism out of its action.
-/
import Canon.Lemmas.TensorCat.Dual.CompositeExtension
import Canon.TensorCat.Balanced
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Pushing along a central object

Let `T : M × N → K` be balanced over `B` and let `X` be an object with a half-braiding.  A
morphism `v : a ⟶ a' ⊙ᵣ X` and a morphism `t : X ⊙ₗ b ⟶ b'` give for every `Z` a morphism
`T (a ⊙ᵣ Z, b) ⟶ T (a' ⊙ᵣ Z, b')` (`TensorCat.BalancedFunctor.push`): move `X` past `Z` by
the half-braiding, balance and apply `t`.  It is natural in all its arguments and
compatible with balancing an object across.
-/

noncomputable section

namespace TensorCat.BalancedFunctor

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [MonoidalCategory B]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]

/-- The morphism `a ⊙ᵣ Z ⟶ (a' ⊙ᵣ Z) ⊙ᵣ X` of `v : a ⟶ a' ⊙ᵣ X`. -/
def translate {X : Center B} {a a' : M} (v : a ⟶ a' ⊙ᵣ X.1) (Z : B) :
    a ⊙ᵣ Z ⟶ (a' ⊙ᵣ Z) ⊙ᵣ X.1 :=
  v ⊵ᵣ Z ≫ (αᵣ a' X.1 Z).inv ≫ a' ⊴ᵣ (X.2.β Z).hom ≫ (αᵣ a' Z X.1).hom

/-- The morphism `X ⊙ₗ (Z ⊙ₗ b) ⟶ Z ⊙ₗ (X ⊙ₗ b)` of the half-braiding. -/
def actSwap (X : Center B) (Z : B) (b : N) : X.1 ⊙ₗ (Z ⊙ₗ b) ⟶ Z ⊙ₗ (X.1 ⊙ₗ b) :=
  (αₗ X.1 Z b).inv ≫ (X.2.β Z).hom ⊵ₗ b ≫ (αₗ Z X.1 b).hom

variable (T : BalancedFunctor k B M N K)

/-- The morphism `T (a ⊙ᵣ Z, b) ⟶ T (a' ⊙ᵣ Z, b')` of `v : a ⟶ a' ⊙ᵣ X` and
`t : X ⊙ₗ b ⟶ b'`. -/
def push {X : Center B} {a a' : M} (v : a ⟶ a' ⊙ᵣ X.1) {b b' : N} (t : X.1 ⊙ₗ b ⟶ b')
    (Z : B) : (T.functor.obj (a ⊙ᵣ Z)).obj b ⟶ (T.functor.obj (a' ⊙ᵣ Z)).obj b' :=
  (T.functor.map (translate v Z)).app b ≫ (T.balancing (a' ⊙ᵣ Z) X.1 b).hom ≫
    (T.functor.obj (a' ⊙ᵣ Z)).map t

variable {X Y : Center B} {a a' : M} {b b' : N}

/-- Postcomposing in the right variable. -/
theorem push_comp_map (v : a ⟶ a' ⊙ᵣ X.1) (t : X.1 ⊙ₗ b ⟶ b') {b'' : N} (s : b' ⟶ b'')
    (Z : B) :
    T.push v t Z ≫ (T.functor.obj (a' ⊙ᵣ Z)).map s = T.push v (t ≫ s) Z := by
  simp [push]

/-- Precomposing in the right variable. -/
theorem map_comp_push (v : a ⟶ a' ⊙ᵣ X.1) (t : X.1 ⊙ₗ b ⟶ b') {b₀ : N} (s : b₀ ⟶ b) (Z : B) :
    (T.functor.obj (a ⊙ᵣ Z)).map s ≫ T.push v t Z = T.push v (X.1 ⊴ₗ s ≫ t) Z := by
  simp only [push, Functor.map_comp, NatTrans.naturality_assoc]
  rw [← Category.assoc ((T.functor.obj _).map s), T.balancing_naturality_right, Category.assoc]

/-- Precomposing in the left variable. -/
theorem app_comp_push {a₀ : M} (p : a₀ ⟶ a) (v : a ⟶ a' ⊙ᵣ X.1) (t : X.1 ⊙ₗ b ⟶ b') (Z : B) :
    (T.functor.map (p ⊵ᵣ Z)).app b ≫ T.push v t Z = T.push (p ≫ v) t Z := by
  simp [push, translate]

/-- Postcomposing in the left variable. -/
theorem push_comp_app (v : a ⟶ a' ⊙ᵣ X.1) (t : X.1 ⊙ₗ b ⟶ b') {a'' : M} (p : a' ⟶ a'')
    (Z : B) :
    T.push v t Z ≫ (T.functor.map (p ⊵ᵣ Z)).app b' = T.push (v ≫ p ⊵ᵣ X.1) t Z := by
  have h : translate v Z ≫ (p ⊵ᵣ Z) ⊵ᵣ X.1 = translate (v ≫ p ⊵ᵣ X.1) Z := by
    have e1 : (αᵣ a' Z X.1).hom ≫ (p ⊵ᵣ Z) ⊵ᵣ X.1 =
        p ⊵ᵣ (Z ⊗ X.1) ≫ (αᵣ a'' Z X.1).hom := by
      rw [MonoidalRightAction.actionHomLeft_tensor]
      simp
    have e2 : (p ⊵ᵣ X.1) ⊵ᵣ Z ≫ (αᵣ a'' X.1 Z).inv =
        (αᵣ a' X.1 Z).inv ≫ p ⊵ᵣ (X.1 ⊗ Z) := by
      rw [MonoidalRightAction.actionHomLeft_tensor]
      simp
    simp only [translate, Category.assoc, e1, MonoidalRightAction.comp_actionHomLeft,
      reassoc_of% e2, MonoidalRightAction.action_exchange_assoc]
  rw [push, push, ← h]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [T.balancing_naturality_left_assoc, NatTrans.naturality]

/-- A morphism of central objects moves from one side to the other. -/
theorem push_hom (v : a ⟶ a' ⊙ᵣ X.1) (φ : X ⟶ Y) (t : Y.1 ⊙ₗ b ⟶ b') (Z : B) :
    T.push (v ≫ a' ⊴ᵣ φ.f) t Z = T.push v (φ.f ⊵ₗ b ≫ t) Z := by
  have h : translate (v ≫ a' ⊴ᵣ φ.f) Z = translate v Z ≫ (a' ⊙ᵣ Z) ⊴ᵣ φ.f := by
    have e1 : (a' ⊴ᵣ φ.f) ⊵ᵣ Z ≫ (αᵣ a' Y.1 Z).inv =
        (αᵣ a' X.1 Z).inv ≫ a' ⊴ᵣ (φ.f ▷ Z) := by
      rw [MonoidalRightAction.actionHomRight_whiskerRight]
      simp
    have e2 : (αᵣ a' Z X.1).hom ≫ (a' ⊙ᵣ Z) ⊴ᵣ φ.f =
        a' ⊴ᵣ (Z ◁ φ.f) ≫ (αᵣ a' Z Y.1).hom := by
      rw [MonoidalRightAction.action_actionHomRight]
      simp
    simp only [translate, MonoidalRightAction.comp_actionHomLeft, Category.assoc, reassoc_of% e1,
      e2, ← MonoidalRightAction.actionHomRight_comp_assoc, φ.comm]
  rw [push, push, h]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [T.balancing_naturality_middle_assoc]

/-- Pushing is natural in the translating object. -/
theorem push_naturality (v : a ⟶ a' ⊙ᵣ X.1) (t : X.1 ⊙ₗ b ⟶ b') {Z Z' : B} (r : Z ⟶ Z') :
    (T.functor.map (a ⊴ᵣ r)).app b ≫ T.push v t Z' =
      T.push v t Z ≫ (T.functor.map (a' ⊴ᵣ r)).app b' := by
  have h : a ⊴ᵣ r ≫ translate v Z' = translate v Z ≫ (a' ⊴ᵣ r) ⊵ᵣ X.1 := by
    have e1 : (a' ⊙ᵣ X.1) ⊴ᵣ r ≫ (αᵣ a' X.1 Z').inv =
        (αᵣ a' X.1 Z).inv ≫ a' ⊴ᵣ (X.1 ◁ r) := by
      rw [MonoidalRightAction.action_actionHomRight]
      simp
    have e2 : (αᵣ a' Z X.1).hom ≫ (a' ⊴ᵣ r) ⊵ᵣ X.1 =
        a' ⊴ᵣ (r ▷ X.1) ≫ (αᵣ a' Z' X.1).hom := by
      rw [MonoidalRightAction.actionHomRight_whiskerRight]
      simp
    simp only [translate, Category.assoc, e2, MonoidalRightAction.action_exchange_assoc,
      reassoc_of% e1, ← MonoidalRightAction.actionHomRight_comp_assoc, HalfBraiding.naturality]
  simp only [push, Category.assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
  rw [h]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [T.balancing_naturality_left_assoc, NatTrans.naturality]

omit [Preadditive M] in
/-- Translating by a tensor product is translating twice. -/
theorem translate_tensor (v : a ⟶ a' ⊙ᵣ X.1) (Z d : B) :
    translate v (Z ⊗ d) ≫ (αᵣ a' Z d).hom ⊵ᵣ X.1 =
      (αᵣ a Z d).hom ≫ translate v Z ⊵ᵣ d ≫ (αᵣ (a' ⊙ᵣ Z) X.1 d).inv ≫
        (a' ⊙ᵣ Z) ⊴ᵣ (X.2.β d).hom ≫ (αᵣ (a' ⊙ᵣ Z) d X.1).hom := by
  have p0 : (αᵣ a Z d).hom ≫ (v ⊵ᵣ Z) ⊵ᵣ d = v ⊵ᵣ (Z ⊗ d) ≫ (αᵣ (a' ⊙ᵣ X.1) Z d).hom := by
    rw [MonoidalRightAction.actionHomLeft_tensor]
    simp
  have p1 : (αᵣ (a' ⊙ᵣ X.1) Z d).hom ≫ (αᵣ a' X.1 Z).inv ⊵ᵣ d =
      (αᵣ a' X.1 (Z ⊗ d)).inv ≫ a' ⊴ᵣ (α_ X.1 Z d).inv ≫ (αᵣ a' (X.1 ⊗ Z) d).hom := by
    rw [Iso.eq_inv_comp, ← cancel_mono ((αᵣ a' X.1 Z).hom ⊵ᵣ d)]
    simp only [Category.assoc, MonoidalRightAction.inv_hom_actionHomLeft, Category.comp_id,
      ← MonoidalRightAction.actionHom_associator,
      MonoidalRightAction.actionHomRight_inv_hom_assoc]
  have p2 : (αᵣ a' (X.1 ⊗ Z) d).hom ≫ (a' ⊴ᵣ (X.2.β Z).hom) ⊵ᵣ d =
      a' ⊴ᵣ ((X.2.β Z).hom ▷ d) ≫ (αᵣ a' (Z ⊗ X.1) d).hom := by
    rw [MonoidalRightAction.actionHomRight_whiskerRight]
    simp
  have p3 : (αᵣ a' (Z ⊗ X.1) d).hom ≫ (αᵣ a' Z X.1).hom ⊵ᵣ d ≫
      (αᵣ (a' ⊙ᵣ Z) X.1 d).inv = a' ⊴ᵣ (α_ Z X.1 d).hom ≫ (αᵣ a' Z (X.1 ⊗ d)).hom := by
    rw [← reassoc_of% (MonoidalRightAction.actionHom_associator Z X.1 d a'), Iso.hom_inv_id,
      Category.comp_id]
  have p4 : (αᵣ a' Z (X.1 ⊗ d)).hom ≫ (a' ⊙ᵣ Z) ⊴ᵣ (X.2.β d).hom =
      a' ⊴ᵣ (Z ◁ (X.2.β d).hom) ≫ (αᵣ a' Z (d ⊗ X.1)).hom := by
    rw [MonoidalRightAction.action_actionHomRight]
    simp
  have p5 : (αᵣ a' Z (d ⊗ X.1)).hom ≫ (αᵣ (a' ⊙ᵣ Z) d X.1).hom =
      a' ⊴ᵣ (α_ Z d X.1).inv ≫ (αᵣ a' (Z ⊗ d) X.1).hom ≫ (αᵣ a' Z d).hom ⊵ᵣ X.1 := by
    rw [← MonoidalRightAction.actionHom_associator,
      MonoidalRightAction.actionHomRight_inv_hom_assoc]
  simp only [translate, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [reassoc_of% p0, reassoc_of% p1, reassoc_of% p2, reassoc_of% p3, reassoc_of% p4, p5,
    X.2.monoidal]
  simp only [MonoidalRightAction.actionHomRight_comp, Category.assoc]

/-- Pushing at a tensor product, balanced, is pushing at the first factor with the
half-braiding applied. -/
theorem push_tensor (v : a ⟶ a' ⊙ᵣ X.1) (t : X.1 ⊙ₗ b ⟶ b') (Z d : B) :
    T.push v t (Z ⊗ d) ≫ (T.functor.map (αᵣ a' Z d).hom).app b' ≫
        (T.balancing (a' ⊙ᵣ Z) d b').hom =
      (T.functor.map (αᵣ a Z d).hom).app b ≫ (T.balancing (a ⊙ᵣ Z) d b).hom ≫
        T.push v (actSwap X d b ≫ d ⊴ₗ t) Z := by
  have q1 : (T.functor.map (αᵣ (a' ⊙ᵣ Z) d X.1).hom).app b ≫
      (T.balancing ((a' ⊙ᵣ Z) ⊙ᵣ d) X.1 b).hom ≫ (T.balancing (a' ⊙ᵣ Z) d (X.1 ⊙ₗ b)).hom =
        (T.balancing (a' ⊙ᵣ Z) (d ⊗ X.1) b).hom ≫
          (T.functor.obj (a' ⊙ᵣ Z)).map (αₗ d X.1 b).hom := T.pentagon _ _ _ _
  have q2 : (T.functor.map (αᵣ (a' ⊙ᵣ Z) X.1 d).inv).app b ≫
      (T.balancing (a' ⊙ᵣ Z) (X.1 ⊗ d) b).hom =
        (T.balancing ((a' ⊙ᵣ Z) ⊙ᵣ X.1) d b).hom ≫
          (T.balancing (a' ⊙ᵣ Z) X.1 (d ⊙ₗ b)).hom ≫
            (T.functor.obj (a' ⊙ᵣ Z)).map (αₗ X.1 d b).inv := by
    rw [← cancel_mono ((T.functor.obj (a' ⊙ᵣ Z)).map (αₗ X.1 d b).hom)]
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
    rw [← T.pentagon, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  simp only [push, Category.assoc]
  rw [NatTrans.naturality_assoc, T.balancing_naturality_right,
    ← T.balancing_naturality_left_assoc (αᵣ a' Z d).hom, ← NatTrans.comp_app_assoc,
    ← Functor.map_comp, translate_tensor]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [reassoc_of% q1, T.balancing_naturality_middle_assoc, reassoc_of% q2,
    T.balancing_naturality_left_assoc]
  simp only [actSwap, Functor.map_comp, Category.assoc]

end TensorCat.BalancedFunctor
