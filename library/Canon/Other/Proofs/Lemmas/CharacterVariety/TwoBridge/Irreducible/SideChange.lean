import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Characters
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.TraceMoves

/-!
# The characters in the pair at the other side of the tangle

At the roots of the relation polynomial the moves of the continued fraction exchange the trace of
the free pair with the trace at the other ends, polynomially in both directions; the latter runs
through the roots of the relation polynomial of the moves taken back.

## Main results

* `Canon.CharacterVariety.eval_undoPolynomial_sideTrace`
* `Canon.CharacterVariety.isRoot_relationPolynomial_backTrace`
-/

noncomputable section

open Polynomial

namespace Canon.CharacterVariety

open UnorientedVirtualTangleDiagram

variable {R : Type*} [CommRing R]

/-- The relation polynomial in the trace at the other ends: that of the moves taken back. -/
def undoPolynomial (l : List ℤ) (c : R) : R[X] :=
  (undoTraces (C c) true l (2, X, C c - X)).1 - 2

/-- The trace at the other ends as a polynomial in the trace of the free pair. -/
def sidePolynomial (l : List ℤ) (c : R) : R[X] := (endTraces (C c) X true l).2.1

/-- The trace of the free pair as a polynomial in the trace at the other ends. -/
def backPolynomial (l : List ℤ) (c : R) : R[X] := (undoTraces (C c) true l (2, X, C c - X)).2.1

theorem isTraceTriple_moveTraces (c : R) (h : Bool) (l : List ℤ) {x : R × R × R}
    (hx : IsTraceTriple c x) :
    IsTraceTriple c (moveTraces c h l x) ∧ IsTraceTriple c (undoTraces c h l x) := by
  obtain ⟨A, B, C', D, -, -, hG⟩ := exists_slopes_moveTraces (c := c) h l
  obtain ⟨h1, h2⟩ := hG (fun _ _ => True) ⟨fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩ x
    (0, 1) (1, 0) ⟨by simp [slopeDet], hx, trivial, trivial, trivial⟩
  exact ⟨h1.quadric, h2.quadric⟩

theorem eval_undoPolynomial (l : List ℤ) (c t : R) :
    (undoPolynomial l c).eval t = (undoTraces c true l (2, t, c - t)).1 - 2 := by
  have h := congrArg Prod.fst (map_undoTraces (evalRingHom t) (C c) true l (2, X, C c - X))
  simp only [Prod.map_apply', coe_evalRingHom, eval_ofNat, eval_X, eval_sub, eval_C] at h
  rw [undoPolynomial, eval_sub, eval_ofNat, h]

theorem eval_backPolynomial (l : List ℤ) (c t : R) :
    (backPolynomial l c).eval t = (undoTraces c true l (2, t, c - t)).2.1 := by
  have h := congrArg (·.2.1) (map_undoTraces (evalRingHom t) (C c) true l (2, X, C c - X))
  simp only [Prod.map_apply', coe_evalRingHom, eval_ofNat, eval_X, eval_sub, eval_C] at h
  exact h

theorem eval_sidePolynomial (l : List ℤ) (c y : R) :
    (sidePolynomial l c).eval y = (endTraces c y true l).2.1 := by
  have h := congrArg (·.2.1) (map_endTraces (evalRingHom y) (C c) X true l)
  simp only [coe_evalRingHom, eval_C, eval_X, Prod.map_fst, Prod.map_snd] at h
  exact h

variable [IsDomain R]

/-- A root of the relation polynomial goes to one of the moves taken back, and comes back. -/
theorem eval_undoPolynomial_sideTrace {l : List ℤ} {x y : R}
    (h : (relationPolynomial l x).IsRoot y) :
    (undoPolynomial l (x * x)).IsRoot ((sidePolynomial l (x * x)).eval y) ∧
      (backPolynomial l (x * x)).eval ((sidePolynomial l (x * x)).eval y) = y := by
  rw [IsRoot.def, eval_relationPolynomial, sub_eq_zero] at h
  have hq := (isTraceTriple_moveTraces (x * x) true l (isTraceTriple_base (x * x) y)).1
  rw [← endTraces_eq_moveTraces] at hq
  have hmove := endTraces_eq_moveTraces (x * x) y true l
  rw [IsRoot.def, eval_undoPolynomial, eval_backPolynomial, eval_sidePolynomial,
    ← hq.eq_sub h, hmove, undoTraces_moveTraces]
  exact ⟨sub_self _, rfl⟩

/-- A root of the moves taken back comes from one of the relation polynomial. -/
theorem isRoot_relationPolynomial_backTrace {l : List ℤ} {x t : R}
    (h : (undoPolynomial l (x * x)).IsRoot t) :
    (relationPolynomial l x).IsRoot ((backPolynomial l (x * x)).eval t) ∧
      (sidePolynomial l (x * x)).eval ((backPolynomial l (x * x)).eval t) = t := by
  rw [IsRoot.def, eval_undoPolynomial, sub_eq_zero] at h
  have hq := (isTraceTriple_moveTraces (x * x) true l (isTraceTriple_base (x * x) t)).2
  have hmove : endTraces (x * x) ((backPolynomial l (x * x)).eval t) true l =
      (2, t, x * x - t) := by
    rw [endTraces_eq_moveTraces, eval_backPolynomial, ← hq.eq_sub h, moveTraces_undoTraces]
  rw [IsRoot.def, eval_relationPolynomial, eval_sidePolynomial, hmove]
  exact ⟨sub_self _, rfl⟩

end Canon.CharacterVariety

end
