/-
The value of a class function of the fundamental group on closed paths at any base point.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# Class functions on closed paths

Let `f` be a function on the fundamental group `π₁(X, x)` of a path-connected space that is
constant on conjugacy classes.  Then `f` has a value on every closed path of `X`, whatever its base
point: carry the path to the base point `x` along any path.  This file defines this value,
`FundamentalGroup.loopValue f a`, for a homotopy class `a` of closed paths at a point `y`, and
proves the rules used to compute with it: it does not depend on the connecting path, it is
invariant under cyclic permutation of a concatenation and, when `f` is, under reversal, it takes
the trace identity `f g * f h = f (g * h) + f (g * h⁻¹)` to all base points, and it is the value
of `f` on every element representing a closed curve that runs along the path.

## Main definitions and results

* `FundamentalGroup.loopValue`: the value of a class function on a closed path.
* `FundamentalGroup.loopValue_eq`: independence of the connecting path.
* `FundamentalGroup.loopValue_trans_comm`: cyclic invariance.
* `FundamentalGroup.loopValue_symm`: invariance under reversal.
* `FundamentalGroup.loopValue_mul_loopValue`: the trace identity at any base point.
* `FundamentalGroup.RepresentsLoop.apply_eq_loopValue`: the value on representatives of a closed
  curve.
-/

open unitInterval

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {R : Type*}

/-- The value of a function `f` on the fundamental group at `x` on a homotopy class `a` of closed
paths at any point `y` of a path-connected space: the class is carried to `x` along a chosen path.
For a function that is constant on conjugacy classes the choice does not matter
(`FundamentalGroup.loopValue_eq`). -/
noncomputable def loopValue (f : FundamentalGroup X x → R) {y : X}
    (a : Path.Homotopic.Quotient y y) : R :=
  f (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath y x) (fromPath a))

variable {f : FundamentalGroup X x → R}

/-- The value of a class function on a closed path may be computed with any connecting path. -/
theorem loopValue_eq (hconj : ∀ a g, f (a * g * a⁻¹) = f g) {y : X} (q : Path y x)
    (a : Path.Homotopic.Quotient y y) :
    loopValue f a = f (fundamentalGroupMulEquivOfPath q (fromPath a)) := by
  have key : fundamentalGroupMulEquivOfPath q (fromPath a) =
      fundamentalGroupMulEquivOfPath ((PathConnectedSpace.somePath y x).symm.trans q)
        (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath y x) (fromPath a)) := by
    rw [fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_symm_apply]
  rw [key, fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply, hconj]
  rfl

/-- The value of a class function on a concatenation of two paths, from `y` to `z` and back, does
not depend on which of the two comes first. -/
theorem loopValue_trans_comm (hconj : ∀ a g, f (a * g * a⁻¹) = f g) {y z : X}
    (u : Path.Homotopic.Quotient y z) (v : Path.Homotopic.Quotient z y) :
    loopValue f (u.trans v) = loopValue f (v.trans u) := by
  induction u using Path.Homotopic.Quotient.ind with | mk u =>
  set q : Path z x := PathConnectedSpace.somePath z x with hq
  rw [loopValue_eq hconj (u.trans q), loopValue_eq hconj q]
  congr 1
  rw [fundamentalGroupMulEquivOfPath_apply, fundamentalGroupMulEquivOfPath_apply]
  show (Path.Homotopic.Quotient.mk (u.trans q).symm).trans
      (((Path.Homotopic.Quotient.mk u).trans v).trans (Path.Homotopic.Quotient.mk (u.trans q))) =
    (Path.Homotopic.Quotient.mk q.symm).trans
      ((v.trans (Path.Homotopic.Quotient.mk u)).trans (Path.Homotopic.Quotient.mk q))
  rw [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc ((Path.Homotopic.Quotient.mk u).symm),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- The value of a class function that is invariant under inversion on a closed path and on the
reversed path agree. -/
theorem loopValue_symm (hinv : ∀ g, f g⁻¹ = f g) {y : X} (a : Path.Homotopic.Quotient y y) :
    loopValue f a.symm = loopValue f a := by
  have h : fromPath a.symm = (fromPath a)⁻¹ := rfl
  unfold loopValue
  rw [h, map_inv, hinv]

/-- The value of a function on the constant path is its value at the unit. -/
theorem loopValue_refl (y : X) : loopValue f (Path.Homotopic.Quotient.refl y) = f 1 := by
  unfold loopValue
  rw [← map_one (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath y x))]
  rfl

/-- **The trace identity at any base point.**  If a class function `f` on the fundamental group
satisfies `f g * f h = f (g * h) + f (g * h⁻¹)`, then for closed paths `a`, `b` at any point the
product of the values on `a` and `b` is the sum of the values on the concatenation of `a` and `b`
and on the concatenation of `a` and `b` reversed. -/
theorem loopValue_mul_loopValue [Mul R] [Add R] (hconj : ∀ a g, f (a * g * a⁻¹) = f g)
    (hrel : ∀ g h, f g * f h = f (g * h) + f (g * h⁻¹)) {y : X}
    (a b : Path.Homotopic.Quotient y y) :
    loopValue f a * loopValue f b = loopValue f (a.trans b) + loopValue f (a.trans b.symm) := by
  rw [loopValue_trans_comm hconj a b, loopValue_trans_comm hconj a b.symm]
  unfold loopValue
  rw [hrel, ← map_inv, ← map_mul, ← map_mul]
  rfl

/-- **The value on a closed curve.**  If the element `g` of the fundamental group represents the
closed curve `c`, and `c` runs along the closed path `P`, then a class function takes at `g` its
value on `P`. -/
theorem RepresentsLoop.apply_eq_loopValue (hconj : ∀ a g, f (a * g * a⁻¹) = f g)
    {g : FundamentalGroup X x} {c : C(Circle, X)} (hg : RepresentsLoop g c) {y : X}
    (P : Path y y) (hP : ∀ t : I, c (Circle.exp (2 * Real.pi * t)) = P t) :
    f g = loopValue f (Path.Homotopic.Quotient.mk P) := by
  have h1 : RepresentsLoop (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath y x)
      (fromPath (Path.Homotopic.Quotient.mk P))) c :=
    (representsLoop_mulEquivOfPath_iff _).2 (representsLoop_fromPath P c hP)
  obtain ⟨a, ha⟩ := isConj_iff.1 (h1.isConj hg)
  rw [← ha, hconj]
  rfl

end FundamentalGroup
