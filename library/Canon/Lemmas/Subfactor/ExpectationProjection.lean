/-
The conditional expectation of a von Neumann algebra with a trace is an orthogonal projection.
-/
import Canon.Lemmas.Subfactor.ConditionalExpectation
import Canon.Lemmas.Subfactor.TraceExpectation

/-!
# The conditional expectation as an orthogonal projection

Let `τ` be a trace of the von Neumann algebra `M`, and `N` a von Neumann subalgebra.  The inner
product `τ (a* x)` of `M` makes `M` a dense part of the Hilbert space `L²(M)`, and `N` one of the
closed subspace `L²(N)`.  The conditional expectation of `M` onto `N` is the restriction of the
orthogonal projection to this subspace.

## Main results

* `Subfactor.isConditionalExpectation_iff_projection`: there is exactly one conditional expectation,
  the orthogonal projection.
-/

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- **The conditional expectation is the orthogonal projection of `L²(M)` to `L²(N)`.**  There is
one, and `E` is the conditional expectation exactly when it sends each `x` in `M` to an element of
`N` with the same inner products `τ (a* x)` with the elements `a` of `N`; so it is unique on `M`. -/
theorem isConditionalExpectation_iff_projection (hτ : M.IsTrace τ) (hNM : N ≤ M) :
    (∃ E, IsConditionalExpectation N M τ E) ∧ ∀ E, IsConditionalExpectation N M τ E ↔
      ∀ x ∈ M, E x ∈ N ∧ ∀ a ∈ N, τ (star a * E x) = τ (star a * x) := by
  have hF : IsConditionalExpectation N M τ (N.traceExpectation τ) :=
    (hτ.isExpectation_traceExpectation hNM).isConditionalExpectation hτ fun _ hx =>
      hτ.traceExpectation_trace hNM hx
  refine ⟨⟨_, hF⟩, fun E => ⟨fun hE x hx => ⟨hE.isExpectation.map_mem hx, fun a ha => ?_⟩,
    fun h => ?_⟩⟩
  · rw [← hE.isExpectation.map_mul_left (star_mem ha) hx,
      hE.map_eq (mul_mem (hNM (star_mem ha)) hx)]
  have hc := hF.isFaithfulTracialState
  have he : ∀ x ∈ M, N.traceExpectation τ x = E x := fun x hx =>
    hτ.traceExpectation_eq hNM hx (h x hx).1 fun a ha => by
      have := (h x hx).2 (star a) (star_mem ha)
      rwa [star_star, hc.mul_comm (hNM ha) (hNM (h x hx).1), hc.mul_comm (hNM ha) hx] at this
  obtain ⟨-, ⟨-, -, h₁, h₂, h₃, h₄, h₅⟩, h₆⟩ := hF
  refine ⟨hc, ⟨hNM, fun x hx => (h x hx).1, fun x hx y hy => ?_, fun c x hx => ?_,
    fun x hx h0 => he x hx ▸ h₃ x hx h0, fun a ha x hx b hb => ?_,
    fun a ha => he a (hNM ha) ▸ h₅ a ha⟩, fun x hx => he x hx ▸ h₆ x hx⟩
  · rw [← he _ (add_mem hx hy), ← he x hx, ← he y hy, h₁ x hx y hy]
  · rw [← he _ (smul_mem_vonNeumann M c hx), ← he x hx, h₂ c x hx]
  · rw [← he _ (mul_mem (mul_mem (hNM ha) hx) (hNM hb)), ← he x hx, h₄ a ha x hx b hb]

end Subfactor
