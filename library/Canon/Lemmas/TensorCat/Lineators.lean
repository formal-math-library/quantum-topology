/-
Lineators of a balanced functor between bimodule categories, as one bundle of data from which
its linear structures are built.
-/
import Canon.TensorCat.BimoduleBalanced

/-!
# Lineators of a balanced functor, bundled

Let `M` be an `A`–`B`-bimodule category, `N` a `B`–`C`-bimodule category, `P` an
`A`–`C`-bimodule category and `F : M × N → P` a `B`-balanced functor. The library says that
`F` commutes with the outer actions through linear structures on the functors `F (-, n)` and
`F (m, -)` and the property `TensorCat.BalancedFunctor.IsBimoduleBalanced`. In examples the
same data is most easily given at once, as isomorphisms `F (a ⊙ₗ m, n) ≅ a ⊙ₗ F (m, n)` and
`F (m, n ⊙ᵣ c) ≅ F (m, n) ⊙ᵣ c` that are natural in all three variables.

* `TensorCat.BalancedFunctor.Lineators F A C`: such isomorphisms, with their coherence.
* `TensorCat.BalancedFunctor.Lineators.leftLinear`,
  `TensorCat.BalancedFunctor.Lineators.rightLinear`: the linear structures that they give to
  the functors of one variable.
* `TensorCat.BalancedFunctor.Lineators.isBimoduleBalanced`: with these, `F` is a balanced
  functor of bimodule categories.
* `TensorCat.BalancedFunctor.Lineators.bimoduleStructure`: the resulting bimodule structure
  of `F`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

/-- Lineators of a `B`-balanced functor `F : M × N → P` for the outer actions, where `M` is
an `A`–`B`-bimodule category, `N` a `B`–`C`-bimodule category and `P` an `A`–`C`-bimodule
category:
* a left lineator `F (a ⊙ₗ m, n) ≅ a ⊙ₗ F (m, n)`, natural in `a`, `m`, `n` and compatible
  with the associators and the unitors of the left actions of `A` on `M` and on `P`;
* a right lineator `F (m, n ⊙ᵣ c) ≅ F (m, n) ⊙ᵣ c`, natural in `m`, `n`, `c` and compatible
  with the associators and the unitors of the right actions of `C` on `N` and on `P`;

such that the two lineators commute with each other up to the middle associator of `P`,
the left lineator commutes with the balancing up to the middle associator of `M`, and the
right lineator commutes with the balancing up to the middle associator of `N`. -/
structure BalancedFunctor.Lineators {k : Type w} [Field k] {B : Type u} [Category.{v} B]
    [MonoidalCategory B] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction B M] {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction B N] {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
    (F : BalancedFunctor k B M N P) (A C : Type u) [Category.{v} A] [MonoidalCategory A]
    [Category.{v} C] [MonoidalCategory C] [MonoidalLeftAction A M] [BimoduleCategory A B M]
    [MonoidalRightAction C N] [BimoduleCategory B C N] [MonoidalLeftAction A P]
    [MonoidalRightAction C P] [BimoduleCategory A C P] where
  /-- The left lineator `F (a ⊙ₗ m, n) ≅ a ⊙ₗ F (m, n)`. -/
  leftLineator (a : A) (m : M) (n : N) :
    (F.functor.obj (a ⊙ₗ m)).obj n ≅ a ⊙ₗ (F.functor.obj m).obj n
  /-- The left lineator is natural in the three variables. -/
  leftLineator_naturality {a a' : A} {m m' : M} {n n' : N} (f : a ⟶ a') (g : m ⟶ m')
      (h : n ⟶ n') :
    (F.functor.map (f ⊙ₗₘ g)).app n ≫ (F.functor.obj (a' ⊙ₗ m')).map h ≫
        (leftLineator a' m' n').hom =
      (leftLineator a m n).hom ≫ (f ⊙ₗₘ ((F.functor.map g).app n ≫ (F.functor.obj m').map h))
  /-- The left lineator is compatible with the associators of the left actions. -/
  leftLineator_assoc (a a' : A) (m : M) (n : N) :
    (leftLineator (a ⊗ a') m n).hom ≫ (αₗ a a' ((F.functor.obj m).obj n)).hom =
      (F.functor.map (αₗ a a' m).hom).app n ≫ (leftLineator a (a' ⊙ₗ m) n).hom ≫
        (a ⊴ₗ (leftLineator a' m n).hom)
  /-- The left lineator is compatible with the unitors of the left actions. -/
  leftLineator_unit (m : M) (n : N) :
    (leftLineator (𝟙_ A) m n).hom ≫ (λₗ ((F.functor.obj m).obj n)).hom =
      (F.functor.map (λₗ m).hom).app n
  /-- The right lineator `F (m, n ⊙ᵣ c) ≅ F (m, n) ⊙ᵣ c`. -/
  rightLineator (m : M) (n : N) (c : C) :
    (F.functor.obj m).obj (n ⊙ᵣ c) ≅ (F.functor.obj m).obj n ⊙ᵣ c
  /-- The right lineator is natural in the three variables. -/
  rightLineator_naturality {m m' : M} {n n' : N} {c c' : C} (g : m ⟶ m') (h : n ⟶ n')
      (f : c ⟶ c') :
    (F.functor.map g).app (n ⊙ᵣ c) ≫ (F.functor.obj m').map (h ⊙ᵣₘ f) ≫
        (rightLineator m' n' c').hom =
      (rightLineator m n c).hom ≫ (((F.functor.map g).app n ≫ (F.functor.obj m').map h) ⊙ᵣₘ f)
  /-- The right lineator is compatible with the associators of the right actions. -/
  rightLineator_assoc (m : M) (n : N) (c c' : C) :
    (rightLineator m n (c ⊗ c')).hom ≫ (αᵣ ((F.functor.obj m).obj n) c c').hom =
      (F.functor.obj m).map (αᵣ n c c').hom ≫ (rightLineator m (n ⊙ᵣ c) c').hom ≫
        ((rightLineator m n c).hom ⊵ᵣ c')
  /-- The right lineator is compatible with the unitors of the right actions. -/
  rightLineator_unit (m : M) (n : N) :
    (rightLineator m n (𝟙_ C)).hom ≫ (ρᵣ ((F.functor.obj m).obj n)).hom =
      (F.functor.obj m).map (ρᵣ n).hom
  /-- The two lineators commute, through the middle associator of the target. -/
  middle (a : A) (m : M) (n : N) (c : C) :
    (leftLineator a m (n ⊙ᵣ c)).hom ≫ (a ⊴ₗ (rightLineator m n c).hom) =
      (rightLineator (a ⊙ₗ m) n c).hom ≫ ((leftLineator a m n).hom ⊵ᵣ c) ≫
        (BimoduleCategory.middleAssocIso a ((F.functor.obj m).obj n) c).hom
  /-- The left lineator commutes with the balancing, through the middle associator of the
  first variable. -/
  leftLineator_balancing (a : A) (m : M) (β : B) (n : N) :
    (F.balancing (a ⊙ₗ m) β n).hom ≫ (leftLineator a m (β ⊙ₗ n)).hom =
      (F.functor.map (BimoduleCategory.middleAssocIso a m β).hom).app n ≫
        (leftLineator a (m ⊙ᵣ β) n).hom ≫ (a ⊴ₗ (F.balancing m β n).hom)
  /-- The right lineator commutes with the balancing, through the middle associator of the
  second variable. -/
  rightLineator_balancing (m : M) (β : B) (n : N) (c : C) :
    (F.balancing m β (n ⊙ᵣ c)).hom ≫
        (F.functor.obj m).map (BimoduleCategory.middleAssocIso β n c).inv ≫
          (rightLineator m (β ⊙ₗ n) c).hom =
      (rightLineator (m ⊙ᵣ β) n c).hom ≫ ((F.balancing m β n).hom ⊵ᵣ c)

namespace BalancedFunctor.Lineators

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

/-- For a balanced functor `F` with lineators and an object `n`, the functor `m ↦ F (m, n)`
commutes with the left actions of `A` in the sense of Mathlib, with the left lineator of
`F` as lineator `δₗ`. -/
@[reducible]
def leftLinear (l : F.Lineators A C) (n : N) : Functor.LeftLinear (F.functor.flip.obj n) A :=
  leftLinearOfLineator _ (fun a m => l.leftLineator a m n)
    (fun {a a'} f m => by
      have h := l.leftLineator_naturality f (𝟙 m) (𝟙 n)
      simpa [MonoidalLeftAction.actionHom_def] using h)
    (fun a {m m'} g => by
      have h := l.leftLineator_naturality (𝟙 a) g (𝟙 n)
      simpa [MonoidalLeftAction.actionHom_def] using h)
    (fun a a' m => by simpa using l.leftLineator_assoc a a' m n)
    (fun m => by simpa using l.leftLineator_unit m n)

/-- For a balanced functor `F` with lineators and an object `m`, the functor `n ↦ F (m, n)`
commutes with the right actions of `C` in the sense of Mathlib, with the right lineator of
`F` as lineator `δᵣ`. -/
@[reducible]
def rightLinear (l : F.Lineators A C) (m : M) : Functor.RightLinear (F.functor.obj m) C :=
  rightLinearOfLineator _ (fun n c => l.rightLineator m n c)
    (fun n {c c'} f => by
      have h := l.rightLineator_naturality (𝟙 m) (𝟙 n) f
      simpa [MonoidalRightAction.actionHom_def] using h)
    (fun {n n'} g c => by
      have h := l.rightLineator_naturality (𝟙 m) g (𝟙 c)
      simpa [MonoidalRightAction.actionHom_def] using h)
    (fun n c c' => by simpa using l.rightLineator_assoc m n c c')
    (fun n => by simpa using l.rightLineator_unit m n)

/-- A balanced functor with lineators is a balanced functor of bimodule categories, for the
linear structures that the lineators give to its functors of one variable. -/
theorem isBimoduleBalanced (l : F.Lineators A C) :
    letI := l.leftLinear
    letI := l.rightLinear
    F.IsBimoduleBalanced A C := by
  refine ⟨fun a m {n n'} g => ?_, fun {m m'} f n c => ?_, l.middle, l.leftLineator_balancing,
    l.rightLineator_balancing⟩
  · change (F.functor.obj (a ⊙ₗ m)).map g ≫ (l.leftLineator a m n').hom =
      (l.leftLineator a m n).hom ≫ a ⊴ₗ (F.functor.obj m).map g
    have h := l.leftLineator_naturality (𝟙 a) (𝟙 m) g
    simpa [MonoidalLeftAction.actionHom_def] using h
  · change (F.functor.map f).app (n ⊙ᵣ c) ≫ (l.rightLineator m' n c).hom =
      (l.rightLineator m n c).hom ≫ (F.functor.map f).app n ⊵ᵣ c
    have h := l.rightLineator_naturality f (𝟙 n) (𝟙 c)
    simpa [MonoidalRightAction.actionHom_def] using h

/-- The bimodule structure that lineators give to a balanced functor. -/
def bimoduleStructure (l : F.Lineators A C) : F.BimoduleStructure A C :=
  ⟨(l.leftLinear, l.rightLinear), l.isBimoduleBalanced⟩

end BalancedFunctor.Lineators

end TensorCat
