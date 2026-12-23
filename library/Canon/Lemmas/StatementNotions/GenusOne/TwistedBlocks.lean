/-
Torsion in the twisted cocentre of an algebra is seen on its blocks.
-/
import Canon.Lemmas.StatementNotions.GenusOne.Trace
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Twisted commutators of an algebra with blocks

An automorphism of an algebra permutes its central idempotents. An element is a sum of twisted
commutators if this holds on each block that the automorphism fixes.

## Main results

* `StatementNotions.GenusOne.mem_twistedCommutators_of_blocks`
-/

namespace StatementNotions.GenusOne

variable {S F : Type*} [CommRing S] [Ring F] [Algebra S F]

/-- An element of a block is a sum of twisted commutators if its image in the quotient is. -/
private theorem mul_mem_twistedCommutators {e : F} (he : ∀ a, e * a = a * e) {θ : F →+* F}
    {A : Type*} [Ring A] [Algebra S A] (p : F →ₐ[S] A) (hp : Function.Surjective p)
    (hpe : ∀ a, p a = 0 → e * a = 0) (θ' : A →+* A) (hθ : ∀ a, θ' (p a) = p (θ a)) {m : F}
    (hm : p m ∈ twistedCommutators S θ') : e * m ∈ twistedCommutators S θ := by
  have h : twistedCommutators S θ' ≤
      ((twistedCommutators S θ).comap (LinearMap.mulLeft S e)).map p.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨a, c⟩, rfl⟩
    obtain ⟨α, rfl⟩ := hp a
    obtain ⟨γ, rfl⟩ := hp c
    refine ⟨θ α * γ - γ * α, Submodule.subset_span ⟨(α, e * γ), ?_⟩, by simp [hθ]⟩
    simp only [LinearMap.mulLeft_apply, mul_sub, ← mul_assoc, he (θ α)]
  obtain ⟨x, hx, hxm⟩ := h hm
  have h' := hpe (m - x) (by rw [map_sub, sub_eq_zero]; exact hxm.symm)
  rw [mul_sub, sub_eq_zero] at h'
  exact h' ▸ hx

/-- **Torsion in the twisted cocentre is seen on the blocks** that the automorphism fixes. -/
theorem mem_twistedCommutators_of_blocks {β : Type*} [Fintype β] {e : β → F}
    (he : ∀ b a, e b * a = a * e b) (he₁ : ∑ b, e b = 1)
    (he₂ : ∀ b b', e b * e b' = open Classical in if b = b' then e b else 0) {θ : F →+* F}
    {v : β → β} (hv : ∀ b, θ (e b) = e (v b)) {A : β → Type*} [∀ b, Ring (A b)]
    [∀ b, Algebra S (A b)] (p : ∀ b, F →ₐ[S] A b) (hp : ∀ b, Function.Surjective (p b))
    (hpe : ∀ b a, p b a = 0 ↔ e b * a = 0) (θ' : ∀ b, A b →+* A b)
    (hθ : ∀ b, v b = b → ∀ a, θ' b (p b a) = p b (θ a)) {s : S}
    (hs : ∀ b, v b = b → ∀ m, s • m ∈ twistedCommutators S (θ' b) →
      m ∈ twistedCommutators S (θ' b)) {m : F} (hm : s • m ∈ twistedCommutators S θ) :
    m ∈ twistedCommutators S θ := by
  rw [← one_mul m, ← he₁, Finset.sum_mul]
  refine Submodule.sum_mem _ fun b _ => ?_
  by_cases hb : v b = b
  · refine mul_mem_twistedCommutators (he b) (p b) (hp b) (fun a => (hpe b a).1) (θ' b) (hθ b hb)
      (hs b hb _ ?_)
    have h : twistedCommutators S θ ≤ (twistedCommutators S (θ' b)).comap (p b).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨a, c⟩, rfl⟩
      exact Submodule.subset_span ⟨(p b a, p b c), by simp [hθ b hb]⟩
    simpa using h hm
  · rw [← neg_mem_iff]
    refine Submodule.subset_span ⟨(e b, e b * m), ?_⟩
    simp only [hv, ← mul_assoc, he₂, if_neg hb, zero_mul, zero_sub]
    rw [mul_assoc, ← he b m, ← mul_assoc, he₂, if_pos rfl]

end StatementNotions.GenusOne
