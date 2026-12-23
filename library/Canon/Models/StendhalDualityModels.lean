import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic

namespace StendhalDualityModels

open CategoryTheory

/-- The grading of `A` concentrated in degree `0`. -/
def trivGrade (A : Type) [Ring A] [Algebra ℚ A] : ℤ → Submodule ℚ A :=
  fun n => if n = 0 then ⊤ else ⊥

/-- An element lies in the part of degree `n` iff `n = 0` or it is `0`. -/
theorem mem_trivGrade {A : Type} [Ring A] [Algebra ℚ A] {n : ℤ} {a : A} :
    a ∈ trivGrade A n ↔ n = 0 ∨ a = 0 := by
  unfold trivGrade; split_ifs with h <;> simp [h]

/-- The grading concentrated in degree `0` is multiplicative. -/
theorem trivGrade_gradedMonoid (A : Type) [Ring A] [Algebra ℚ A] :
    SetLike.GradedMonoid (trivGrade A) where
  one_mem := mem_trivGrade.2 (.inl rfl)
  mul_mem := by
    intro i j a b ha hb
    rw [mem_trivGrade] at *
    rcases ha with rfl | rfl
    · rcases hb with rfl | rfl
      · exact .inl rfl
      · exact .inr (mul_zero _)
    · exact .inr (zero_mul _)

/-- The pair `(x, 0)`. -/
def sg {V : Type} [AddCommGroup V] (x : V) : Fin 2 → V := Pi.single 0 x

/-- The first entry of `(x, 0)`. -/
@[scoped simp] theorem sg_zero {V : Type} [AddCommGroup V] (x : V) : sg x 0 = x :=
  Pi.single_eq_same _ _

/-- The second entry of `(x, 0)`. -/
@[scoped simp] theorem sg_one {V : Type} [AddCommGroup V] (x : V) : sg x 1 = 0 :=
  Pi.single_eq_of_ne (by decide) _

/-- `(x + y, 0) = (x, 0) + (y, 0)`. -/
theorem sg_add {V : Type} [AddCommGroup V] (x y : V) : sg (x + y) = sg x + sg y := by
  funext i; fin_cases i <;> simp

/-- `(c x, 0) = c (x, 0)`. -/
theorem sg_smul {V : Type} [AddCommGroup V] [Module ℚ V] (c : ℚ) (x : V) :
    sg (c • x) = c • sg x := by
  funext i; fin_cases i <;> simp

/-- Naturality of `α` applied to an element. -/
theorem natApplyK {k : Type} [CommRing k] {C : Type} [Category C] {F G : C ⥤ ModuleCat.{0} k}
    (α : F ⟶ G) {a b : C} (f : a ⟶ b) (x : F.obj a) :
    (α.app b).hom ((F.map f).hom x) = (G.map f).hom ((α.app a).hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (α.naturality f)) x

/-- Postcomposition with `h` on the hom module of a product of `k`-linear categories. -/
def postcomp {k : Type} [CommRing k] {n : ℕ} {A : Fin n → Type} [∀ j, Category.{0} (A j)]
    [∀ j, Preadditive (A j)] [∀ j, Linear k (A j)] {a y y' : ∀ j, A j} (h : ∀ j, y j ⟶ y' j) :
    (∀ j, a j ⟶ y j) →ₗ[k] (∀ j, a j ⟶ y' j) where
  toFun g j := g j ≫ h j
  map_add' _ _ := funext fun _ => Preadditive.add_comp _ _ _ _ _ _
  map_smul' _ _ := funext fun _ => Linear.smul_comp _ _ _ _ _ _

/-- On `Fin 1`, updating `f` at `0` by `g 0` gives `g`. -/
theorem update_fin1 {A : Fin 1 → Type} [∀ j, Category.{0} (A j)] {a b : ∀ j, A j}
    (f g : ∀ j, a j ⟶ b j) : Function.update f 0 (g 0) = g := by
  funext j; obtain rfl : j = 0 := Subsingleton.elim _ _; simp

end StendhalDualityModels
