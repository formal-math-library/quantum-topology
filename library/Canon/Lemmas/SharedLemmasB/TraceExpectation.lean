import Canon.Lemmas.Subfactor.TowerOfTracialData

/-!
# The trace-preserving conditional expectation: the two definitions agree

The conditional expectation of a von Neumann algebra with a trace onto a smaller one is defined
twice: `TracialData.expect` is a function, and `Subfactor.IsTraceExpectation` is the condition on a
function of being that expectation.  For the von Neumann algebra of a star-subalgebra the functions
that satisfy the condition are those which agree with `TracialData.expect`, on the larger algebra.

## Main results

* `SharedLemmasB.TraceExpectation.isTraceExpectation_iff`: the two definitions agree.
-/

open TracialData
open scoped InnerProductSpace

namespace SharedLemmasB.TraceExpectation

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  {D : TracialData H₀} {A : StarSubalgebra ℂ D.alg}
  {R : StarSubalgebra ℂ (D.Space →L[ℂ] D.Space)}
  {E : (D.Space →L[ℂ] D.Space) → (D.Space →L[ℂ] D.Space)}

/-- **The conditional expectations that preserve the trace are those that agree with
`TracialData.expect`.**  The larger algebra `R` may be any star-subalgebra between the von Neumann
algebra of `A` and the whole von Neumann algebra. -/
theorem isTraceExpectation_iff (hA : (D.subAlg A).toStarSubalgebra ≤ R)
    (hR : R ≤ D.vnAlg.toStarSubalgebra) :
    Subfactor.IsTraceExpectation D.vecTr (D.subAlg A).toStarSubalgebra R E ↔
      ∀ x ∈ R, E x = D.expect A x := by
  have hτ := D.isTrace_vnAlg
  have hle := subAlg_le_vnAlg (D := D) A
  constructor
  · intro h x hx
    obtain ⟨hm, he⟩ := h.apply_mem x hx
    refine (hτ.traceExpectation_eq hle (hR hx) hm fun a ha => ?_).symm
    exact (h.tr_mul_comm _ (hA hm) _ (hA ha)).trans
      ((he a ha).trans (h.tr_mul_comm _ (hA ha) _ hx))
  · intro h
    refine ⟨hA, fun x hx => ?_, fun a ha b hb => hτ.mul_comm (hR ha) (hR hb), fun y hy hy0 =>
      ⟨‖y D.Ω‖ ^ 2, pow_pos (norm_pos_iff.2 fun h0 => hy0 (D.eq_zero_of_apply_Ω_eq_zero (hR hy) h0))
        2, inner_Ω_star_mul_self y⟩⟩
    rw [h x hx]
    have hm := hτ.traceExpectation_mem hle (hR hx)
    exact ⟨hm, fun z hz => (hτ.mul_comm (hle hz) (hle hm)).trans
      ((hτ.traceExpectation_mul hle (hR hx) hz).trans (hτ.mul_comm (hR hx) (hle hz)))⟩

end SharedLemmasB.TraceExpectation
