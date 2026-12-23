/-
The weight system of sl_n with the trace form on series of trivalent graphs.
-/
import Canon.Jacobi.Truncation
import Canon.LieSuper.GraphWeightSystem
import Mathlib.Algebra.Lie.Classical

/-!
# The weight system of `sl_n` on the completed algebra of trivalent graphs

The Lie algebra `sl_n` with the form `(X, Y) ↦ tr(XY)` of the defining representation gives a
number to every vertex-oriented trivalent graph.  On formal series it gives a power series: a
graph of degree `d` goes to its number times `ℏ ^ d`.

## Main definitions

* `Jacobi.slWeightSeries K n`: the map `Ŵ_{sl_n} : Â(∅; K) → K⟦ℏ⟧`.
-/

noncomputable section

namespace Jacobi

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra.SpecialLinear

variable (K : Type*) [Field K] (n : ℕ)

/-- The Lie algebra `sl_n` of matrices of trace zero as a Lie superalgebra without odd part. -/
def slWeightSeries.algebra : LieSuperalgebraB K (sl (Fin n) K) where
  part := fun i => if i = 0 then ⊤ else ⊥
  isCompl := by simpa using isCompl_top_bot
  bracket := LinearMap.mk₂ K (fun x y => ⁅x, y⁆) add_lie (fun c x y => smul_lie c x y) lie_add
    (fun c x y => lie_smul c x y)
  bracket_mem := by
    intro i j x y hx hy
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl <;>
      rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) j with rfl | rfl <;> simp_all
  bracket_skew := by
    intro i j x y hx hy
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl <;>
      rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) j with rfl | rfl <;> simp_all
  jacobi := by
    intro i j k x y z hx hy hz
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl <;>
      rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) j with rfl | rfl <;>
      rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) k with rfl | rfl <;> simp_all
    rw [leibniz_lie x y z, ← lie_skew z ⁅x, y⁆, ← lie_skew x z, lie_neg]
    abel

/-- The trace form `(X, Y) ↦ tr(XY)` on `sl_n`. -/
def slWeightSeries.form : LinearMap.BilinForm K (sl (Fin n) K) :=
  LinearMap.mk₂ K (fun x y => Matrix.trace (x.1 * y.1))
    (fun x x' y => by simp [add_mul])
    (fun c x y => by simp)
    (fun x y y' => by simp [mul_add])
    (fun c x y => by simp)

/-- The map `Ŵ_{sl_n} : Â(∅; K) → K⟦ℏ⟧`: the coefficient of `ℏ ^ d` of the image of a series is
the value on its part of degree `d` of the weight system of `sl_n` with the form
`(X, Y) ↦ tr(XY)` of the defining representation, in which the structure tensor is put at each
vertex in its cyclic order and the edges contract by the form.

See more: ohtsuki-problems-invariants p.117
See more: standard textbooks
Convention: the form is the trace form of the defining representation, and a graph of `2 d` vertices goes to its number times `ℏ ^ d`; over any field, the rationals or complex numbers in the sources; where the trace form is degenerate on `sl_n`, as for `n ≥ 2` in characteristic dividing `n`, the map is zero. -/
def slWeightSeries : Space.Completed K →ₗ[K] PowerSeries K where
  toFun x := PowerSeries.mk fun d =>
    (slWeightSeries.algebra K n).graphWeightSystem K (slWeightSeries.form K n)
      (Space.relabelLegs K (Equiv.equivOfIsEmpty Empty (Fin 0))
        (GradedCompletion.component (Space.degreePart K) d x))
  map_add' x y := by
    ext d
    simp
  map_smul' a x := by
    ext d
    simp

end Jacobi

end
