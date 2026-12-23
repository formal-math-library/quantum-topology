import Canon.Other.Proofs.Lemmas.CharacterVariety.PretzelTwoThree.Basic
import Canon.Other.Proofs.Lemmas.CharacterVariety.SL2Spectrum
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.Presentation
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Traces of the relation of the `(-2, 3, 2n + 1)` pretzel knot groups

For `a` and `w` in `SL₂` over a commutative ring let `e = a w a⁻¹ w⁻¹ a⁻¹` and
`f = a⁻¹ w⁻¹ a w a w⁻¹`, so that the relation of the knot group is `w ^ n e = f w ^ n`. In the
traces `x`, `y`, `z` of `a`, `w`, `a w` the trace of `e - f` is the first trace equation, that of
`(w ^ n e - f w ^ n) a` is the second one, and the traces of `w ^ n e - f w ^ n` against `1`, `w`
and `a w` lie in the ideal of these two.
-/

open Matrix Polynomial
open scoped MatrixGroups

namespace Canon.PretzelTwoThree

open CharacterVariety

variable {R : Type*} [CommRing R]

theorem trace_mul_inv (g h : SL(2, R)) : (g * h⁻¹).1.trace =
    g.1.trace * h.1.trace - (g * h).1.trace := by
  simp [SpecialLinearGroup.coe_inv, SpecialLinearGroup.coe_mul, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  ring

theorem trace_mul_self_mul (g h : SL(2, R)) : (g * (g * h)).1.trace =
    g.1.trace * (g * h).1.trace - h.1.trace := by
  rw [show g * (g * h) = g * (g * h) * h⁻¹ * h by group]
  have h' := trace_mul_inv g (g * h)
  rw [show g * (g * h)⁻¹ = g * h⁻¹ * g⁻¹ by group, SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_comm, ← SpecialLinearGroup.coe_mul, inv_mul_cancel_left, trace_inv_eq] at h'
  rw [show g * (g * h) * h⁻¹ * h = g * (g * h) by group]
  linear_combination h'

theorem trace_mul_comm' (g h : SL(2, R)) : (g * h).1.trace = (h * g).1.trace := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm]

theorem trace_inv_mul_mul (g h : SL(2, R)) : (g⁻¹ * h * g).1.trace = h.1.trace := by
  rw [trace_mul_comm', mul_inv_cancel_left]

/-- Powers by the Chebyshev recursion, read on traces. -/
theorem trace_zpow_mul (g h : SL(2, R)) (n : ℤ) :
    (g ^ n * h).1.trace = (Chebyshev.S R (n - 1)).eval (g.1.trace) * (g * h).1.trace -
      (Chebyshev.S R (n - 2)).eval (g.1.trace) * h.1.trace := by
  suffices ∀ m : ℤ, (g ^ m * h).1.trace =
      (Chebyshev.S R (m - 1)).eval (g.1.trace) * (g * h).1.trace -
        (Chebyshev.S R (m - 2)).eval (g.1.trace) * h.1.trace ∧
      (g ^ (m + 1) * h).1.trace = (Chebyshev.S R m).eval (g.1.trace) * (g * h).1.trace -
        (Chebyshev.S R (m - 1)).eval (g.1.trace) * h.1.trace from (this n).1
  intro m
  induction m with
  | zero => constructor <;> simp
  | succ m ih =>
    refine ⟨by simpa [add_sub_cancel_right, show (m : ℤ) + 1 - 2 = m - 1 by ring] using ih.2, ?_⟩
    rw [show g ^ ((m : ℤ) + 1 + 1) * h = g * (g * (g ^ (m : ℤ) * h)) by group,
      trace_mul_self_mul, show g * (g ^ (m : ℤ) * h) = g ^ ((m : ℤ) + 1) * h by group, ih.2, ih.1,
      Chebyshev.S_add_one, add_sub_cancel_right, Chebyshev.S_eq R (m : ℤ)]
    simp only [eval_sub, eval_mul, eval_X]
    ring
  | pred m ih =>
    refine ⟨?_, by simpa [show -(m : ℤ) - 1 - 1 = -m - 2 by ring] using ih.1⟩
    have key := trace_mul_self_mul g (g ^ (-(m : ℤ) - 1) * h)
    rw [show g * (g * (g ^ (-(m : ℤ) - 1) * h)) = g ^ (-(m : ℤ) + 1) * h by group,
      show g * (g ^ (-(m : ℤ) - 1) * h) = g ^ (-(m : ℤ)) * h by group, ih.1, ih.2] at key
    have hS := congrArg (eval (g.1.trace)) (Chebyshev.S_sub_two R (-(m : ℤ) - 1))
    rw [show -(m : ℤ) - 1 - 1 = -(m : ℤ) - 2 by ring] at hS ⊢
    have hT := congrArg (eval (g.1.trace)) (Chebyshev.S_sub_two R (-(m : ℤ)))
    simp only [eval_sub, eval_mul, eval_X] at hS hT
    linear_combination key + h.1.trace * hS - (g * h).1.trace * hT

variable (a w : SL(2, R))

/-- The traces of the short words that the relation produces. -/
private theorem base_traces :
    (w * a).1.trace = (a * w).1.trace ∧
    (a * w * w).1.trace = w.1.trace * (a * w).1.trace - a.1.trace ∧
    (a * a * w).1.trace = a.1.trace * (a * w).1.trace - w.1.trace ∧
    (a * w * a⁻¹ * w⁻¹).1.trace =
      a.1.trace ^ 2 + w.1.trace ^ 2 +
          (a * w).1.trace ^ 2 - a.1.trace * w.1.trace * (a * w).1.trace - 2 ∧
    (w * a * w * a⁻¹).1.trace =
        a.1.trace * (w.1.trace * (a * w).1.trace - a.1.trace) - (a * w).1.trace ^ 2 + 2 := by
  have h1 := trace_mul_comm' w a
  have h2 : (a * w * w).1.trace = w.1.trace * (a * w).1.trace - a.1.trace := by
    rw [mul_assoc, trace_mul_comm', mul_assoc, trace_mul_self_mul, h1]
  have h3 : (a * a * w).1.trace = a.1.trace * (a * w).1.trace - w.1.trace := by
    rw [mul_assoc, trace_mul_self_mul]
  have h5 : (w * a * w * a⁻¹).1.trace =
      a.1.trace * (w.1.trace * (a * w).1.trace - a.1.trace) - (a * w).1.trace ^ 2 + 2 := by
    rw [trace_mul_inv, show w * a * w = w * (a * w) by group, trace_mul_comm' w (a * w), h2,
      show w * (a * w) * a = w * a * (w * a * 1) by group, trace_mul_self_mul, mul_one, h1]
    simp [Matrix.trace_one]
    ring
  refine ⟨h1, h2, h3, ?_, h5⟩
  rw [trace_mul_inv, trace_mul_comm' (a * w * a⁻¹) w,
    show w * (a * w * a⁻¹) = w * a * w * a⁻¹ by group, h5,
    show a * w * a⁻¹ = (a⁻¹)⁻¹ * w * a⁻¹ by group, trace_inv_mul_mul]
  ring

/-- The trace of the difference of the two words is the first trace equation. -/
theorem trace_wordE_sub :
    (wordE a w).1.trace - (wordF a w).1.trace =
        surfacePoly (a.1.trace) (w.1.trace) ((a * w).1.trace) := by
  obtain ⟨h1, h2, -, hK, -⟩ := base_traces a w
  have hE : (wordE a w).1.trace = a.1.trace := by
    rw [wordE, show a * w * a⁻¹ * w⁻¹ * a⁻¹ = (a⁻¹)⁻¹ * (w * a⁻¹ * w⁻¹) * a⁻¹ by group,
      trace_inv_mul_mul, show w * a⁻¹ * w⁻¹ = (w⁻¹)⁻¹ * a⁻¹ * w⁻¹ by group, trace_inv_mul_mul,
      trace_inv_eq]
  have hFw : (wordF a w * w).1.trace = a.1.trace := by
    rw [wordF, show a⁻¹ * w⁻¹ * a * w * a * w⁻¹ * w = a⁻¹ * (w⁻¹ * a * w) * a by group,
      trace_inv_mul_mul, trace_inv_mul_mul]
  have hFww : (wordF a w * w * w).1.trace =
      (a * w).1.trace * ((a * w * a⁻¹ * w⁻¹).1.trace - 1) := by
    rw [wordF, show a⁻¹ * w⁻¹ * a * w * a * w⁻¹ * w * w =
        a⁻¹ * w⁻¹ * (a * w * (a * w)) by group, trace_mul_comm', mul_assoc (a * w),
      trace_mul_self_mul, show a * w * (a⁻¹ * w⁻¹) = a * w * a⁻¹ * w⁻¹ by group,
      show a⁻¹ * w⁻¹ = (w * a)⁻¹ by group, trace_inv_eq, h1]
    ring
  have hF := trace_mul_inv (wordF a w * w) w
  rw [mul_inv_cancel_right, hFww, hFw, hK] at hF
  rw [hE, hF, surfacePoly]
  ring

/-- The trace equations follow from the relation: against `w` the difference of the two words
again has the first trace equation as its trace, up to sign. -/
theorem trace_wordE_mul_sub :
    (wordE a w * w).1.trace - (wordF a w * w).1.trace =
      -surfacePoly (a.1.trace) (w.1.trace) ((a * w).1.trace) := by
  obtain ⟨h1, h2, -, -, h5⟩ := base_traces a w
  have hFw : (wordF a w * w).1.trace = a.1.trace := by
    rw [wordF, show a⁻¹ * w⁻¹ * a * w * a * w⁻¹ * w = a⁻¹ * (w⁻¹ * a * w) * a by group,
      trace_inv_mul_mul, trace_inv_mul_mul]
  have h6 : (w * a * w * a⁻¹ * (a * w)).1.trace =
      w.1.trace * (a * w * w).1.trace - (a * w).1.trace := by
    rw [show w * a * w * a⁻¹ * (a * w) = w⁻¹ * (w * (w * a * w)) * w by group, trace_inv_mul_mul,
      show w * (w * a * w) = w⁻¹ * (w * (w * (w * a))) * w by group, trace_inv_mul_mul,
      trace_mul_self_mul, trace_mul_self_mul, h2, h1]
  rw [hFw, wordE, show a * w * a⁻¹ * w⁻¹ * a⁻¹ * w =
      w⁻¹ * (w * a * w * a⁻¹ * (a * w)⁻¹) * w by group, trace_inv_mul_mul, trace_mul_inv, h5, h6,
    h2, surfacePoly]
  ring

private theorem trace_mul_wordE_mul_sub :
    (w * wordE a w * a).1.trace - (wordF a w * w * a).1.trace =
      w.1.trace + 1 - a.1.trace ^ 2 +
        (a.1.trace ^ 2 + w.1.trace ^ 2 +
            (a * w).1.trace ^ 2 - a.1.trace * w.1.trace * (a * w).1.trace - 3) := by
  obtain ⟨h1, h2, h3, -, -⟩ := base_traces a w
  have hE : (w * wordE a w * a).1.trace = w.1.trace := by
    rw [wordE, show w * (a * w * a⁻¹ * w⁻¹ * a⁻¹) * a =
        (a⁻¹ * w⁻¹)⁻¹ * (a⁻¹ * (a * w * a⁻¹) * a) * (a⁻¹ * w⁻¹) by group,
      trace_inv_mul_mul, trace_inv_mul_mul,
      show a * w * a⁻¹ = (a⁻¹)⁻¹ * w * a⁻¹ by group, trace_inv_mul_mul]
  have hF : (wordF a w * w * a).1.trace =
      (a * w * a).1.trace * w.1.trace - (a * w * (a * w)).1.trace := by
    rw [wordF, show a⁻¹ * w⁻¹ * a * w * a * w⁻¹ * w * a =
        a⁻¹ * (w⁻¹ * (a * w * a)) * a by group, trace_inv_mul_mul, trace_mul_comm', trace_mul_inv,
      show a * w * a * w = a * w * (a * w) by group]
  rw [hE, hF, trace_mul_comm' (a * w) a, ← mul_assoc, h3,
    show a * w * (a * w) = a * w * (a * w * 1) by group, trace_mul_self_mul]
  simp [Matrix.trace_one]
  ring

private theorem trace_wordE_mul_sub' :
    (wordE a w * a).1.trace - (wordF a w * a).1.trace =
      1 + a.1.trace * (a * w).1.trace - a.1.trace ^ 2 * w.1.trace + (1 + w.1.trace) *
        (a.1.trace ^ 2 + w.1.trace ^ 2 +
            (a * w).1.trace ^ 2 - a.1.trace * w.1.trace * (a * w).1.trace - 3) := by
  obtain ⟨h1, h2, h3, hK, -⟩ := base_traces a w
  have hF : (wordF a w * a).1.trace =
      ((a * w * a).1.trace * w.1.trace - (a * w * (a * w)).1.trace) * w.1.trace -
          (a * w * a).1.trace := by
    rw [wordF, show a⁻¹ * w⁻¹ * a * w * a * w⁻¹ * a =
        a⁻¹ * (w⁻¹ * (a * w * a * w⁻¹)) * a by group, trace_inv_mul_mul, trace_mul_comm',
      trace_mul_inv, inv_mul_cancel_right, trace_mul_inv,
      show a * w * a * w = a * w * (a * w) by group]
  rw [hF, wordE, inv_mul_cancel_right, hK, trace_mul_comm' (a * w) a, ← mul_assoc, h3,
    show a * w * (a * w) = a * w * (a * w * 1) by group, trace_mul_self_mul]
  simp [Matrix.trace_one]
  ring

private theorem trace_wordF_mul_aux :
    (wordF a w * w * (a * w)).1.trace =
      (a.1.trace * (a * w).1.trace - w.1.trace) * ((a * w * a⁻¹ * w⁻¹).1.trace - 1) := by
  obtain ⟨h1, -, -, -, -⟩ := base_traces a w
  have hA : (a⁻¹ * w⁻¹ * a * w * (a * w)).1.trace =
      (a * w).1.trace * ((a * w * a⁻¹ * w⁻¹).1.trace - 1) := by
    rw [show a⁻¹ * w⁻¹ * a * w * (a * w) = a⁻¹ * w⁻¹ * (a * w * (a * w)) by group,
      trace_mul_comm', mul_assoc (a * w), trace_mul_self_mul,
      show a * w * (a⁻¹ * w⁻¹) = a * w * a⁻¹ * w⁻¹ by group,
      show a⁻¹ * w⁻¹ = (w * a)⁻¹ by group, trace_inv_eq, h1]
    ring
  have hB : (a⁻¹ * w⁻¹ * a * w * w).1.trace = w.1.trace * ((a * w * a⁻¹ * w⁻¹).1.trace - 1) := by
    rw [show a⁻¹ * w⁻¹ * a * w * w =
        (w * w)⁻¹ * (w * (w * (a⁻¹ * w⁻¹ * a))) * (w * w) by group,
      trace_inv_mul_mul, trace_mul_self_mul, trace_inv_mul_mul, trace_inv_eq,
      show w * (a⁻¹ * w⁻¹ * a) = a⁻¹ * (a * w * a⁻¹ * w⁻¹) * a by group, trace_inv_mul_mul]
    ring
  rw [wordF, show a⁻¹ * w⁻¹ * a * w * a * w⁻¹ * w * (a * w) =
      a⁻¹ * w⁻¹ * a * w * (a * (a * w)) by group, trace_mul_comm',
    show a * (a * w) * (a⁻¹ * w⁻¹ * a * w) = a * (a * (w * (a⁻¹ * w⁻¹ * a * w))) by group,
    trace_mul_self_mul, show a * (w * (a⁻¹ * w⁻¹ * a * w)) = a * w * (a⁻¹ * w⁻¹ * a * w) by group,
    trace_mul_comm', hA, trace_mul_comm' w, hB]
  ring

private theorem trace_mul_wordE_mul_aw :
    (w * wordE a w * (a * w)).1.trace =
        a.1.trace * (w.1.trace * (a * w).1.trace - a.1.trace) - (a * w).1.trace ^ 2 + 2 := by
  rw [wordE, show w * (a * w * a⁻¹ * w⁻¹ * a⁻¹) * (a * w) = w * a * w * a⁻¹ by group]
  exact (base_traces a w).2.2.2.2

private theorem trace_wordE_mul_aw : (wordE a w * (a * w)).1.trace = w.1.trace := by
  rw [wordE, show a * w * a⁻¹ * w⁻¹ * a⁻¹ * (a * w) = (a⁻¹)⁻¹ * w * a⁻¹ by group,
    trace_inv_mul_mul]

private theorem trace_wordF_mul_aw :
    (wordF a w * (a * w)).1.trace = w.1.trace * (wordF a w * w * (a * w)).1.trace -
      (((a * w).1.trace ^ 2 - 1) * (a * w * a⁻¹ * w⁻¹).1.trace - (a * w).1.trace ^ 2) := by
  obtain ⟨h1, -, -, -, -⟩ := base_traces a w
  set g := a * w with hg
  have key := trace_mul_inv (wordF a w * w * g) (g⁻¹ * w * g)
  rw [trace_inv_mul_mul, show wordF a w * w * g * (g⁻¹ * w * g)⁻¹ = wordF a w * g by group] at key
  rw [key, show wordF a w * w * g * (g⁻¹ * w * g) = a⁻¹ * w⁻¹ * (g * (g * g)) by
      rw [wordF, hg]; group, trace_mul_comm' (a⁻¹ * w⁻¹), mul_assoc g, mul_assoc g g,
          trace_mul_self_mul,
    trace_mul_self_mul, show g * (a⁻¹ * w⁻¹) = g * a⁻¹ * w⁻¹ by group,
    show a⁻¹ * w⁻¹ = (w * a)⁻¹ by group, trace_inv_eq, h1]
  ring

variable (n : ℤ)

/-- The difference of the two sides of the relation, read against `h`, is linear in two consecutive
Chebyshev values. -/
theorem trace_relation_mul (h : SL(2, R)) :
    (w ^ n * wordE a w * h).1.trace - (wordF a w * w ^ n * h).1.trace =
      (Chebyshev.S R (n - 1)).eval (w.1.trace) *
          ((w * wordE a w * h).1.trace - (wordF a w * w * h).1.trace) -
        (Chebyshev.S R (n - 2)).eval (w.1.trace) * ((wordE a w * h).1.trace -
            (wordF a w * h).1.trace) := by
  have h₁ := trace_zpow_mul w (wordE a w * h) n
  have h₂ := trace_zpow_mul w (h * wordF a w) n
  rw [← mul_assoc, ← mul_assoc] at h₁
  rw [trace_mul_comm' (w ^ n), mul_assoc h, trace_mul_comm' h (wordF a w * w ^ n),
    trace_mul_comm' w, mul_assoc h, trace_mul_comm' h (wordF a w * w),
    trace_mul_comm' h (wordF a w)] at h₂
  linear_combination h₁ - h₂

/-- The trace of the difference of the two sides of the relation, against the neutral element. -/
theorem trace_relation :
    (w ^ n * wordE a w).1.trace - (wordF a w * w ^ n).1.trace =
      -surfacePoly (a.1.trace) (w.1.trace) ((a * w).1.trace) *
        ((Chebyshev.S R (n - 1)).eval (w.1.trace) + (Chebyshev.S R (n - 2)).eval (w.1.trace)) := by
  have h := trace_relation_mul a w n 1
  simp only [mul_one] at h
  rw [trace_mul_comm' w] at h
  linear_combination h + (Chebyshev.S R (n - 1)).eval (w.1.trace) * trace_wordE_mul_sub a w -
    (Chebyshev.S R (n - 2)).eval (w.1.trace) * trace_wordE_sub a w

/-- The trace of the difference of the two sides of the relation, against `w`. -/
theorem trace_relation_mul_w :
    (w ^ n * wordE a w * w).1.trace - (wordF a w * w ^ n * w).1.trace =
      -surfacePoly (a.1.trace) (w.1.trace) ((a * w).1.trace) *
        ((Chebyshev.S R n).eval (w.1.trace) + (Chebyshev.S R (n - 1)).eval (w.1.trace)) := by
  have h := trace_relation a w (n + 1)
  rw [add_sub_cancel_right, show n + 1 - 2 = n - 1 by ring] at h
  rw [← h, trace_mul_comm' (w ^ n * wordE a w), ← mul_assoc, mul_assoc (wordF a w),
    mul_self_zpow, ← zpow_add_one]

/-- The trace of the difference of the two sides of the relation, against `a`: the second trace
equation. -/
theorem trace_relation_mul_a :
    (w ^ n * wordE a w * a).1.trace - (wordF a w * w ^ n * a).1.trace =
      relationPoly n (a.1.trace) (w.1.trace) ((a * w).1.trace) := by
  rw [trace_relation_mul, trace_mul_wordE_mul_sub, trace_wordE_mul_sub', relationPoly,
    relationForm]
  ring

/-- The trace of the difference of the two sides of the relation, against `a w`. -/
theorem trace_relation_mul_aw :
    (w ^ n * wordE a w * (a * w)).1.trace - (wordF a w * w ^ n * (a * w)).1.trace =
      (w.1.trace - 1) * relationPoly n (a.1.trace) (w.1.trace) ((a * w).1.trace) +
        surfacePoly (a.1.trace) (w.1.trace) ((a * w).1.trace) *
          ((a.1.trace * w.1.trace - (a * w).1.trace) * (Chebyshev.S R (n - 2)).eval (w.1.trace) -
            a.1.trace * (Chebyshev.S R (n - 1)).eval (w.1.trace)) := by
  obtain ⟨-, -, -, hK, -⟩ := base_traces a w
  rw [trace_relation_mul, trace_mul_wordE_mul_aw, trace_wordE_mul_aw, trace_wordF_mul_aw,
    trace_wordF_mul_aux, hK, relationPoly, relationForm, surfacePoly]
  ring

end Canon.PretzelTwoThree
