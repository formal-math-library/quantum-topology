/-
The nerve of a monoid.
-/
import Canon.Lemmas.StatementNotions.Tricategory.SimplicialCocycle
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj

/-!
# The nerve of a monoid

* `StatementNotions.monoidNerve S`: the nerve of a monoid, with the strings of elements as simplices.
* `StatementNotions.edge x ij`: the product of the elements of a string between two vertices.
* `StatementNotions.string₁`, `string₂`, `string₃`, `string₄`: the strings of given elements.
-/

universe t

open CategoryTheory CobordismLurie Simplicial

namespace StatementNotions

variable (S : Type t) [Monoid S]

/-- The nerve of a monoid. -/
abbrev monoidNerve : SSet.{t} := nerve (SingleObj Sᵐᵒᵖ)

variable {S} {n : ℕ} (x : (monoidNerve S) _⦋n⦌) {i j k : Fin (n + 1)}

/-- The element on the edge from `i` to `j`. -/
def edge (ij : i ≤ j) : S := MulOpposite.unop (x.map (homOfLE ij))

theorem edge_mul_edge (ij : i ≤ j) (jk : j ≤ k) : edge x ij * edge x jk = edge x (ij.trans jk) :=
  congrArg MulOpposite.unop (x.map_comp (homOfLE ij) (homOfLE jk)).symm

theorem edge_self (i : Fin (n + 1)) : edge x (le_refl i) = 1 :=
  congrArg MulOpposite.unop (x.map_id i)

/-- The string without elements. -/
def string₀ : (monoidNerve S) _⦋0⦌ :=
  ComposableArrows.mk₀ (SingleObj.star _)

/-- The string of an element. -/
def string₁ (g : S) : (monoidNerve S) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _) (MulOpposite.op g)

/-- The string of two elements. -/
def string₂ (g h : S) : (monoidNerve S) _⦋2⦌ :=
  ComposableArrows.mk₂ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _) (X₂ := SingleObj.star _)
    (MulOpposite.op g) (MulOpposite.op h)

/-- The string of three elements. -/
def string₃ (g h k : S) : (monoidNerve S) _⦋3⦌ :=
  ComposableArrows.mk₃ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _) (X₂ := SingleObj.star _)
    (X₃ := SingleObj.star _) (MulOpposite.op g) (MulOpposite.op h) (MulOpposite.op k)

/-- The string of four elements. -/
def string₄ (g h k l : S) : (monoidNerve S) _⦋4⦌ :=
  ComposableArrows.mk₄ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _) (X₂ := SingleObj.star _)
    (X₃ := SingleObj.star _) (X₄ := SingleObj.star _) (MulOpposite.op g) (MulOpposite.op h)
    (MulOpposite.op k) (MulOpposite.op l)

variable {l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)

theorem face_one_eq (i : Fin (n + 1)) : Cocycle.face x (Cocycle.one i) = string₀ :=
  ComposableArrows.ext₀ rfl

theorem face_two_eq : Cocycle.face x (Cocycle.two ij) = string₁ (edge x ij) :=
  ComposableArrows.ext₁ rfl rfl (by simp; rfl)

theorem face_three_eq :
    Cocycle.face x (Cocycle.three ij jk) = string₂ (edge x ij) (edge x jk) :=
  ComposableArrows.ext₂ rfl rfl rfl (by simp; rfl) (by simp; rfl)

theorem face_four_eq : Cocycle.face x (Cocycle.four ij jk kl) =
    string₃ (edge x ij) (edge x jk) (edge x kl) :=
  ComposableArrows.ext₃ rfl rfl rfl rfl (by simp; rfl) (by simp; rfl) (by simp; rfl)

end StatementNotions
