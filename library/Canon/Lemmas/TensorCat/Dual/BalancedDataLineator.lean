/-
Lineators of a functor of two variables with a balancing, for actions on the outer
variables.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedDataConj

/-!
# Lineators of balanced functors on generators

A functor of two variables `Φ : M × N → L` with a balancing over `X` is compared with left
actions of a monoidal category `A` on `M` and on `L` and with right actions of a monoidal
category `C` on `N` and on `L`, where `M` is an `A`–`X`-bimodule category and `N` an
`X`–`C`-bimodule category. The categories carry no linear structure: this is the form in
which the outer actions of a composite of bimodule categories are computed on generators.

* `TensorCat.BalancedData.LeftLineator Φ A`: isomorphisms `Φ (a ⊙ₗ m, n) ≅ a ⊙ₗ Φ (m, n)`,
  coherent and compatible with the balancing.
* `TensorCat.BalancedData.RightLineator Φ C`: isomorphisms `Φ (m, n ⊙ᵣ c) ≅ Φ (m, n) ⊙ᵣ c`,
  coherent and compatible with the balancing.
* `TensorCat.BalancedData.LeftLineator.IsCompatible`: a left and a right lineator commute.
* `TensorCat.BalancedData.LeftLineator.ofIso`, `TensorCat.BalancedData.RightLineator.ofIso`,
  `TensorCat.BalancedData.LeftLineator.IsCompatible.ofIso`: lineators are carried along
  isomorphisms of functors of two variables with balancings.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

namespace BalancedData

variable {X : Type u} [Category.{v} X] [MonoidalCategory X] {M : Type u} [Category.{v} M]
  [MonoidalRightAction X M] {N : Type u} [Category.{v} N] [MonoidalLeftAction X N]
  {L : Type u} [Category.{v} L]

/-- A left lineator of a functor of two variables `Φ : M × N → L` with a balancing over `X`,
for left actions of a monoidal category `A` on `M`, which is an `A`–`X`-bimodule category,
and on `L`: isomorphisms `Φ (a ⊙ₗ m, n) ≅ a ⊙ₗ Φ (m, n)`, natural in the three variables,
compatible with the associators and the unitors of the two actions of `A`, and commuting
with the balancing up to the middle associator of `M`. -/
structure LeftLineator (Φ : BalancedData X M N L) (A : Type u) [Category.{v} A]
    [MonoidalCategory A] [MonoidalLeftAction A M] [BimoduleCategory A X M]
    [MonoidalLeftAction A L] where
  /-- The isomorphism `Φ (a ⊙ₗ m, n) ≅ a ⊙ₗ Φ (m, n)`. -/
  iso (a : A) (m : M) (n : N) : (Φ.functor.obj (a ⊙ₗ m)).obj n ≅ a ⊙ₗ (Φ.functor.obj m).obj n
  /-- The lineator is natural in the object of `A`. -/
  naturality_left {a a' : A} (f : a ⟶ a') (m : M) (n : N) :
    (Φ.functor.map (f ⊵ₗ m)).app n ≫ (iso a' m n).hom =
      (iso a m n).hom ≫ f ⊵ₗ (Φ.functor.obj m).obj n
  /-- The lineator is natural in the first variable. -/
  naturality_middle (a : A) {m m' : M} (g : m ⟶ m') (n : N) :
    (Φ.functor.map (a ⊴ₗ g)).app n ≫ (iso a m' n).hom =
      (iso a m n).hom ≫ a ⊴ₗ (Φ.functor.map g).app n
  /-- The lineator is natural in the second variable. -/
  naturality_right (a : A) (m : M) {n n' : N} (h : n ⟶ n') :
    (Φ.functor.obj (a ⊙ₗ m)).map h ≫ (iso a m n').hom =
      (iso a m n).hom ≫ a ⊴ₗ (Φ.functor.obj m).map h
  /-- The lineator is compatible with the associators of the actions of `A`. -/
  associativity (a a' : A) (m : M) (n : N) :
    (iso (a ⊗ a') m n).hom ≫ (αₗ a a' ((Φ.functor.obj m).obj n)).hom =
      (Φ.functor.map (αₗ a a' m).hom).app n ≫ (iso a (a' ⊙ₗ m) n).hom ≫
        a ⊴ₗ (iso a' m n).hom
  /-- The lineator is compatible with the unitors of the actions of `A`. -/
  unitality (m : M) (n : N) :
    (iso (𝟙_ A) m n).hom ≫ (λₗ ((Φ.functor.obj m).obj n)).hom =
      (Φ.functor.map (λₗ m).hom).app n
  /-- The lineator commutes with the balancing, up to the middle associator of `M`. -/
  balancing (a : A) (m : M) (x : X) (n : N) :
    (Φ.balancing (a ⊙ₗ m) x n).hom ≫ (iso a m (x ⊙ₗ n)).hom =
      (Φ.functor.map (BimoduleCategory.middleAssocIso a m x).hom).app n ≫
        (iso a (m ⊙ᵣ x) n).hom ≫ a ⊴ₗ (Φ.balancing m x n).hom

/-- A right lineator of a functor of two variables `Φ : M × N → L` with a balancing over
`X`, for right actions of a monoidal category `C` on `N`, which is an `X`–`C`-bimodule
category, and on `L`: isomorphisms `Φ (m, n ⊙ᵣ c) ≅ Φ (m, n) ⊙ᵣ c`, natural in the three
variables, compatible with the associators and the unitors of the two actions of `C`, and
commuting with the balancing up to the middle associator of `N`. -/
structure RightLineator (Φ : BalancedData X M N L) (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [MonoidalRightAction C N] [BimoduleCategory X C N]
    [MonoidalRightAction C L] where
  /-- The isomorphism `Φ (m, n ⊙ᵣ c) ≅ Φ (m, n) ⊙ᵣ c`. -/
  iso (m : M) (n : N) (c : C) : (Φ.functor.obj m).obj (n ⊙ᵣ c) ≅ (Φ.functor.obj m).obj n ⊙ᵣ c
  /-- The lineator is natural in the first variable. -/
  naturality_left {m m' : M} (g : m ⟶ m') (n : N) (c : C) :
    (Φ.functor.map g).app (n ⊙ᵣ c) ≫ (iso m' n c).hom =
      (iso m n c).hom ≫ (Φ.functor.map g).app n ⊵ᵣ c
  /-- The lineator is natural in the second variable. -/
  naturality_middle (m : M) {n n' : N} (h : n ⟶ n') (c : C) :
    (Φ.functor.obj m).map (h ⊵ᵣ c) ≫ (iso m n' c).hom =
      (iso m n c).hom ≫ (Φ.functor.obj m).map h ⊵ᵣ c
  /-- The lineator is natural in the object of `C`. -/
  naturality_right (m : M) (n : N) {c c' : C} (f : c ⟶ c') :
    (Φ.functor.obj m).map (n ⊴ᵣ f) ≫ (iso m n c').hom =
      (iso m n c).hom ≫ (Φ.functor.obj m).obj n ⊴ᵣ f
  /-- The lineator is compatible with the associators of the actions of `C`. -/
  associativity (m : M) (n : N) (c c' : C) :
    (iso m n (c ⊗ c')).hom ≫ (αᵣ ((Φ.functor.obj m).obj n) c c').hom =
      (Φ.functor.obj m).map (αᵣ n c c').hom ≫ (iso m (n ⊙ᵣ c) c').hom ≫
        (iso m n c).hom ⊵ᵣ c'
  /-- The lineator is compatible with the unitors of the actions of `C`. -/
  unitality (m : M) (n : N) :
    (iso m n (𝟙_ C)).hom ≫ (ρᵣ ((Φ.functor.obj m).obj n)).hom =
      (Φ.functor.obj m).map (ρᵣ n).hom
  /-- The lineator commutes with the balancing, up to the middle associator of `N`. -/
  balancing (m : M) (x : X) (n : N) (c : C) :
    (Φ.balancing m x (n ⊙ᵣ c)).hom ≫
        (Φ.functor.obj m).map (BimoduleCategory.middleAssocIso x n c).inv ≫
          (iso m (x ⊙ₗ n) c).hom =
      (iso (m ⊙ᵣ x) n c).hom ≫ (Φ.balancing m x n).hom ⊵ᵣ c

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [MonoidalLeftAction A M]
  [BimoduleCategory A X M] [MonoidalLeftAction A L]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalRightAction C N]
  [BimoduleCategory X C N] [MonoidalRightAction C L]

/-- A left and a right lineator of a functor of two variables with a balancing, into an
`A`–`C`-bimodule category, are compatible when they commute with each other up to the
middle associator of the target. -/
def LeftLineator.IsCompatible [BimoduleCategory A C L] {Φ : BalancedData X M N L}
    (t : Φ.LeftLineator A) (s : Φ.RightLineator C) : Prop :=
  ∀ (a : A) (m : M) (n : N) (c : C),
    (t.iso a m (n ⊙ᵣ c)).hom ≫ a ⊴ₗ (s.iso m n c).hom =
      (s.iso (a ⊙ₗ m) n c).hom ≫ (t.iso a m n).hom ⊵ᵣ c ≫
        (BimoduleCategory.middleAssocIso a ((Φ.functor.obj m).obj n) c).hom

/-- The left lineator of `Φ` obtained from a left lineator of an isomorphic functor of two
variables with a balancing, by conjugation with the isomorphism. -/
def LeftLineator.ofIso {Φ Ψ : BalancedData X M N L} (e : Φ.Iso Ψ) (t : Ψ.LeftLineator A) :
    Φ.LeftLineator A where
  iso a m n :=
    { hom := (e.iso (a ⊙ₗ m) n).hom ≫ (t.iso a m n).hom ≫ a ⊴ₗ (e.iso m n).inv
      inv := a ⊴ₗ (e.iso m n).hom ≫ (t.iso a m n).inv ≫ (e.iso (a ⊙ₗ m) n).inv
      hom_inv_id := by simp
      inv_hom_id := by simp }
  naturality_left f m n := by
    simp only [Category.assoc]
    rw [reassoc_of% (e.naturality_left (f ⊵ₗ m) n), reassoc_of% (t.naturality_left f m n),
      MonoidalLeftAction.action_exchange]
  naturality_middle a m m' g n := by
    have h : (Ψ.functor.map g).app n ≫ (e.iso m' n).inv =
        (e.iso m n).inv ≫ (Φ.functor.map g).app n := e.symm.naturality_left g n
    simp only [Category.assoc]
    rw [reassoc_of% (e.naturality_left (a ⊴ₗ g) n), reassoc_of% (t.naturality_middle a g n),
      ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp, h]
  naturality_right a m n n' h := by
    have h' : (Ψ.functor.obj m).map h ≫ (e.iso m n').inv =
        (e.iso m n).inv ≫ (Φ.functor.obj m).map h := e.symm.naturality_right m h
    simp only [Category.assoc]
    rw [reassoc_of% (e.naturality_right (a ⊙ₗ m) h), reassoc_of% (t.naturality_right a m h),
      ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp, h']
  associativity a a' m n := by
    have h := t.associativity a a' m n
    simp only [Category.assoc, MonoidalLeftAction.tensor_actionHomRight, Iso.inv_hom_id,
      Category.comp_id, MonoidalLeftAction.actionHomRight_comp,
      MonoidalLeftAction.actionHomRight_inv_hom_assoc]
    rw [reassoc_of% h, reassoc_of% (e.naturality_left (αₗ a a' m).hom n)]
  unitality m n := by
    have h := t.unitality m n
    simp only [Category.assoc, MonoidalLeftAction.unit_actionHomRight, Iso.inv_hom_id,
      Category.comp_id]
    rw [reassoc_of% h, ← reassoc_of% (e.naturality_left (λₗ m).hom n), Iso.hom_inv_id,
      Category.comp_id]
  balancing a m x n := by
    have h : (Ψ.balancing m x n).hom ≫ (e.iso m (x ⊙ₗ n)).inv =
        (e.iso (m ⊙ᵣ x) n).inv ≫ (Φ.balancing m x n).hom := e.symm.comm m x n
    simp only [Category.assoc]
    rw [reassoc_of% (e.comm (a ⊙ₗ m) x n), reassoc_of% (t.balancing a m x n),
      ← MonoidalLeftAction.actionHomRight_comp, h,
      reassoc_of% (e.naturality_left (BimoduleCategory.middleAssocIso a m x).hom n),
      ← MonoidalLeftAction.actionHomRight_comp]

/-- The right lineator of `Φ` obtained from a right lineator of an isomorphic functor of two
variables with a balancing, by conjugation with the isomorphism. -/
def RightLineator.ofIso {Φ Ψ : BalancedData X M N L} (e : Φ.Iso Ψ) (s : Ψ.RightLineator C) :
    Φ.RightLineator C where
  iso m n c :=
    { hom := (e.iso m (n ⊙ᵣ c)).hom ≫ (s.iso m n c).hom ≫ (e.iso m n).inv ⊵ᵣ c
      inv := (e.iso m n).hom ⊵ᵣ c ≫ (s.iso m n c).inv ≫ (e.iso m (n ⊙ᵣ c)).inv
      hom_inv_id := by simp
      inv_hom_id := by simp }
  naturality_left {m m'} g n c := by
    have h : (Ψ.functor.map g).app n ≫ (e.iso m' n).inv =
        (e.iso m n).inv ≫ (Φ.functor.map g).app n := e.symm.naturality_left g n
    simp only [Category.assoc]
    rw [reassoc_of% (e.naturality_left g (n ⊙ᵣ c)), reassoc_of% (s.naturality_left g n c),
      ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft, h]
  naturality_middle m n n' h c := by
    have h' : (Ψ.functor.obj m).map h ≫ (e.iso m n').inv =
        (e.iso m n).inv ≫ (Φ.functor.obj m).map h := e.symm.naturality_right m h
    simp only [Category.assoc]
    rw [reassoc_of% (e.naturality_right m (h ⊵ᵣ c)), reassoc_of% (s.naturality_middle m h c),
      ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft, h']
  naturality_right m n c c' f := by
    simp only [Category.assoc]
    rw [reassoc_of% (e.naturality_right m (n ⊴ᵣ f)), reassoc_of% (s.naturality_right m n f),
      MonoidalRightAction.action_exchange]
  associativity m n c c' := by
    have h := s.associativity m n c c'
    simp only [Category.assoc, MonoidalRightAction.actionHomLeft_tensor, Iso.inv_hom_id,
      Category.comp_id, MonoidalRightAction.comp_actionHomLeft,
      MonoidalRightAction.inv_hom_actionHomLeft_assoc]
    rw [reassoc_of% h, reassoc_of% (e.naturality_right m (αᵣ n c c').hom)]
  unitality m n := by
    have h := s.unitality m n
    simp only [Category.assoc, MonoidalRightAction.unit_actionHomRight, Iso.inv_hom_id,
      Category.comp_id]
    rw [reassoc_of% h, ← reassoc_of% (e.naturality_right m (ρᵣ n).hom), Iso.hom_inv_id,
      Category.comp_id]
  balancing m x n c := by
    have h : (Ψ.balancing m x n).hom ≫ (e.iso m (x ⊙ₗ n)).inv =
        (e.iso (m ⊙ᵣ x) n).inv ≫ (Φ.balancing m x n).hom := e.symm.comm m x n
    simp only [Category.assoc]
    rw [reassoc_of% (e.naturality_right m (BimoduleCategory.middleAssocIso x n c).inv),
      reassoc_of% (e.comm m x (n ⊙ᵣ c)), reassoc_of% (s.balancing m x n c),
      ← MonoidalRightAction.comp_actionHomLeft, h, MonoidalRightAction.comp_actionHomLeft]

/-- Conjugation with an isomorphism of functors of two variables with balancings takes
compatible lineators to compatible lineators. -/
theorem LeftLineator.IsCompatible.ofIso [BimoduleCategory A C L] {Φ Ψ : BalancedData X M N L}
    (e : Φ.Iso Ψ) {t : Ψ.LeftLineator A} {s : Ψ.RightLineator C} (h : t.IsCompatible s) :
    (LeftLineator.ofIso e t).IsCompatible (RightLineator.ofIso e s) := by
  intro a m n c
  have h1 := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) (e.iso m n).inv (𝟙 c)
  rw [MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id,
    MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom] at h1
  change ((e.iso (a ⊙ₗ m) (n ⊙ᵣ c)).hom ≫ (t.iso a m (n ⊙ᵣ c)).hom ≫
      a ⊴ₗ (e.iso m (n ⊙ᵣ c)).inv) ≫
        a ⊴ₗ ((e.iso m (n ⊙ᵣ c)).hom ≫ (s.iso m n c).hom ≫ (e.iso m n).inv ⊵ᵣ c) =
    ((e.iso (a ⊙ₗ m) (n ⊙ᵣ c)).hom ≫ (s.iso (a ⊙ₗ m) n c).hom ≫
      (e.iso (a ⊙ₗ m) n).inv ⊵ᵣ c) ≫
        ((e.iso (a ⊙ₗ m) n).hom ≫ (t.iso a m n).hom ≫ a ⊴ₗ (e.iso m n).inv) ⊵ᵣ c ≫
          (BimoduleCategory.middleAssocIso a ((Φ.functor.obj m).obj n) c).hom
  simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
    MonoidalLeftAction.actionHomRight_inv_hom_assoc, MonoidalRightAction.comp_actionHomLeft,
    MonoidalRightAction.inv_hom_actionHomLeft_assoc]
  rw [h1, reassoc_of% (h a m n c)]

end BalancedData

end TensorCat
