import Canon.RingTheory.DeltaRing.Basic
import Canon.RingTheory.DeltaRing.Basic.Sanity

namespace NT.Witnesses.RingTheory.DeltaRing.Basic

open DeltaStructure

/-- The δ-ring `ℤ` at `p = 2`: the δ-structure `δ(x) = (x - x^2)/2`, with Frobenius `id`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Example 2.6. -/
noncomputable def intDeltaTwo : DeltaStructure 2 ℤ :=
  DeltaStructure.intDelta 2

/-- On `intDeltaTwo`, `δ(x) = (x - x^2)/2`; e.g. `δ(2) = -1`. -/
theorem intDeltaTwo_delta (x : ℤ) : intDeltaTwo.delta x = (x - x ^ 2) / 2 := by
  have h := frobenius_int 2 intDeltaTwo x
  have h' : x ^ 2 + 2 * intDeltaTwo.delta x = x := h
  rw [show x - x ^ 2 = 2 * intDeltaTwo.delta x by linear_combination -h']
  simp

/-- Evaluation at `1` commutes with `δ` from `ℤ[X]` (with `φ(X) = X^p`) to `ℤ`. -/
theorem eval_one_delta (p : ℕ) [hp : Fact p.Prime] (f : Polynomial ℤ) :
    Polynomial.eval 1 ((polyDelta p).delta f) = (intDelta p).delta (Polynomial.eval 1 f) := by
  refine sub_eq_zero.1 (int_torsionFree p _ ?_)
  have hpoly : (polyDelta p).frobenius f = Polynomial.expand ℤ p f := by
    rw [polyDelta, frobenius_ofFrobeniusLift]; rfl
  have hpoly' : f ^ p + p * (polyDelta p).delta f = Polynomial.expand ℤ p f := hpoly
  have hint : (Polynomial.eval 1 f) ^ p + p * (intDelta p).delta (Polynomial.eval 1 f) =
      Polynomial.eval 1 f := frobenius_int p (intDelta p) _
  have hev := congrArg (Polynomial.eval 1) hpoly'
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_natCast, Polynomial.expand_eval, one_pow] at hev
  rw [mul_sub]
  linear_combination hev - hint

/-- The δ-ring map `ℤ[X] → ℤ`, `X ↦ 1`, at `p = 2`, where `ℤ[X]` carries the δ-structure
with `φ(f) = f(X^2)` (so `δ(X) = 0`) and `ℤ` its unique δ-structure; it sends the rank-one
element `X` to the rank-one element `1`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Definition 2.1. -/
noncomputable def evalOneHom : (polyDelta 2).Hom intDeltaTwo :=
  { Polynomial.evalRingHom 1 with
    map_delta' := fun f => eval_one_delta 2 f }

/-- `evalOneHom` sends `X` to `1`. -/
theorem evalOneHom_X : evalOneHom.toRingHom Polynomial.X = 1 := by
  simp [evalOneHom]

end NT.Witnesses.RingTheory.DeltaRing.Basic
