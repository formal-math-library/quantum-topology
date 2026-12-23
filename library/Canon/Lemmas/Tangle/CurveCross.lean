/-
A crossing of the diagram of a tangle, read from two curves over the height inside the tangle.
-/
import Canon.Lemmas.Tangle.CarrierJets
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.MorseWord

/-!
# A crossing from two curves over the height

A curve `z ↦ γ z` at the height `z` which stays in the image of a tangle near `z₁` determines
the point of the tangle at `γ z₁` with its velocity up to a nonzero factor: the velocity is not
horizontal, and its slopes are those of `γ` (`TangleB.exists_mem_jets_of_curve_over_height`).
Two such curves which meet over one point of the plane, with different slopes and at different
depths, and which are the only points of the tangle over this point, give a crossing of the
diagram (`TangleB.exists_isCross_of_curves`).
-/

open Set Filter
open scoped Topology

namespace TangleB

variable {a c : ℕ}

/-- The vertical velocity of a curve which is at the height `z` at the parameter `z` is one. -/
theorem deriv_snd_snd_of_height_eq {γ : ℝ → ℝ × ℝ × ℝ} {z₁ : ℝ} (h : ∀ z, (γ z).2.2 = z)
    (hd : DifferentiableAt ℝ γ z₁) : (deriv γ z₁).2.2 = 1 := by
  have h1 : HasDerivAt (fun z => (γ z).2.2) (deriv γ z₁).2.2 z₁ :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      |>.comp_hasDerivAt z₁ hd.hasDerivAt
  have h2 : (fun z => (γ z).2.2) = id := funext h
  rw [h2] at h1
  exact h1.unique (hasDerivAt_id z₁)

/-- **The point of a tangle on a curve over the height.**  A curve which is at the height `z` at
the parameter `z` and stays in the image of the tangle near `z₁` passes at `z₁` through a point
of the tangle whose velocity is not horizontal and has the slopes of the curve. -/
theorem exists_mem_jets_of_curve_over_height (T : TangleB a c) {γ : ℝ → ℝ × ℝ × ℝ} {z₁ : ℝ}
    (h : ∀ z, (γ z).2.2 = z) (hd : DifferentiableAt ℝ γ z₁)
    (hm : ∀ᶠ z in 𝓝 z₁, γ z ∈ T.carrier) :
    ∃ j ∈ T.jets, j.1 = γ z₁ ∧ j.2.2.2 ≠ 0 ∧ j.2.1 / j.2.2.2 = (deriv γ z₁).1 ∧
      j.2.2.1 / j.2.2.2 = (deriv γ z₁).2.1 := by
  obtain ⟨l, v, hv, hl⟩ := T.exists_mem_jets_of_eventually_mem_carrier hd hm
  have h1 : l * v.2.2 = 1 := by
    have := deriv_snd_snd_of_height_eq h hd
    rw [hl] at this
    exact this
  have hl0 : l ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hv0 : v.2.2 ≠ 0 := right_ne_zero_of_mul_eq_one h1
  refine ⟨(γ z₁, v), hv, rfl, hv0, ?_, ?_⟩
  · rw [hl]
    show v.1 / v.2.2 = l * v.1
    rw [div_eq_iff hv0, mul_assoc, mul_comm v.1, ← mul_assoc, h1, one_mul]
  · rw [hl]
    show v.2.1 / v.2.2 = l * v.2.1
    rw [div_eq_iff hv0, mul_assoc, mul_comm v.2.1, ← mul_assoc, h1, one_mul]

/-- **A crossing from two curves over the height.**  Let `γ₀` and `γ₁` be at the height `z` at
the parameter `z` and stay in the image of the tangle near `z₁`.  If they are over the same
point of the plane at `z₁`, the first one behind the second and with the larger slope
`dx / dz`, and if no other point of the tangle lies over this point of the plane, then it is a
crossing of the diagram whose first branch, the one of `γ₀`, is behind. -/
theorem exists_isCross_of_curves (T : TangleB a c) {γ₀ γ₁ : ℝ → ℝ × ℝ × ℝ} {z₁ : ℝ}
    (h₀ : ∀ z, (γ₀ z).2.2 = z) (h₁ : ∀ z, (γ₁ z).2.2 = z) (hd₀ : DifferentiableAt ℝ γ₀ z₁)
    (hd₁ : DifferentiableAt ℝ γ₁ z₁) (hm₀ : ∀ᶠ z in 𝓝 z₁, γ₀ z ∈ T.carrier)
    (hm₁ : ∀ᶠ z in 𝓝 z₁, γ₁ z ∈ T.carrier) (hx : (γ₀ z₁).1 = (γ₁ z₁).1)
    (hy : (γ₁ z₁).2.1 < (γ₀ z₁).2.1) (hs : (deriv γ₁ z₁).1 < (deriv γ₀ z₁).1)
    (honly : ∀ p ∈ T.carrier, p.1 = (γ₀ z₁).1 → p.2.2 = z₁ → p = γ₀ z₁ ∨ p = γ₁ z₁) :
    ∃ s t, T.IsCross ((γ₀ z₁).1, z₁) false s t := by
  obtain ⟨j, hj, e, hz, hsl, -⟩ := T.exists_mem_jets_of_curve_over_height h₀ hd₀ hm₀
  obtain ⟨j', hj', e', hz', hsl', -⟩ := T.exists_mem_jets_of_curve_over_height h₁ hd₁ hm₁
  refine ⟨decide (j.2.2.2 < 0), decide (j'.2.2.2 < 0), j, hj, j', hj', ?_, ?_, ?_, ?_, hz, hz',
    ?_, ?_, by simp, by simp⟩
  · rw [e]
    exact Prod.ext rfl (h₀ z₁)
  · rw [e']
    exact Prod.ext hx.symm (h₁ z₁)
  · rw [e, e']
    exact hy.ne'
  · intro j'' hj'' hp
    have hc : j''.1 ∈ T.carrier := by
      rw [carrier_eq_image_jets]
      exact ⟨j'', hj'', rfl⟩
    rw [e, e']
    exact honly _ hc (Prod.ext_iff.1 hp).1 (Prod.ext_iff.1 hp).2
  · rw [hsl, hsl']
    exact hs
  · rw [e, e']
    simp only [Bool.false_eq_true, false_iff, not_lt]
    exact hy.le

end TangleB
