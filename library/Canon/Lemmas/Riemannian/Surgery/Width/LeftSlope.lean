/-
Increments of functions with upward jumps excluded and a bound on left difference quotients.
-/
import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Increments from left difference quotients

A min-max value that is taken along a decreasing parameter is Lipschitz from above but may drop
anywhere.  If arbitrarily short left difference quotients are at most `r` at every time, its
increments are at most `r` times the elapsed time.  Unlike a statement about derivatives, this
needs no almost everywhere differentiability.

## Main results

* `Riemannian.Width.sub_le_of_frequently_left_slope_le`: the increment bound.
-/

open Set Filter
open scoped Topology

namespace Riemannian.Width

/-- If `f` grows at most at the rate `C` and at every time of `(a, b]` has arbitrarily short left
difference quotients at most `r`, then `f b - f a ≤ r (b - a)`. -/
theorem sub_le_of_frequently_left_slope_le {f : ℝ → ℝ} {a b C r : ℝ} (hab : a ≤ b)
    (hC : AntitoneOn (fun t => f t - C * t) (Icc a b))
    (hr : ∀ t ∈ Ioc a b, ∃ᶠ s in 𝓝[<] t, f t - f s ≤ r * (t - s)) :
    f b - f a ≤ r * (b - a) := by
  set S := {t | t ∈ Icc a b ∧ f b - f t ≤ r * (b - t)} with hS
  have hne : S.Nonempty := ⟨b, right_mem_Icc.2 hab, by simp⟩
  have hbdd : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
  set τ := sInf S with hτ
  have hτmem : τ ∈ Icc a b :=
    ⟨le_csInf hne fun t ht => ht.1.1, csInf_le hbdd ⟨right_mem_Icc.2 hab, by simp⟩⟩
  have hτS : τ ∈ S := by
    refine ⟨hτmem, le_of_forall_pos_le_add fun ε hε => ?_⟩
    have hd : 0 < |C - r| + 1 := by positivity
    obtain ⟨t, ht, htτ⟩ := exists_lt_of_csInf_lt hne
      (show sInf S < τ + ε / (|C - r| + 1) by
        rw [← hτ]; linarith [div_pos hε hd])
    have hτt : τ ≤ t := csInf_le hbdd ht
    have hmono := hC hτmem ht.1 hτt
    have h1 : (C - r) * (t - τ) ≤ ε :=
      calc (C - r) * (t - τ) ≤ (|C - r| + 1) * (t - τ) :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self (C - r)]) (by linarith)
        _ ≤ (|C - r| + 1) * (ε / (|C - r| + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) hd.le
        _ = ε := mul_div_cancel₀ _ hd.ne'
    linarith [ht.2]
  rcases eq_or_lt_of_le hτmem.1 with h | h
  · rw [← h] at hτS
    exact hτS.2
  obtain ⟨s, hs, hsa, hsτ⟩ := ((hr τ ⟨h, hτmem.2⟩).and_eventually
    ((eventually_ge_nhds h).filter_mono nhdsWithin_le_nhds |>.and
      eventually_mem_nhdsWithin)).exists
  have hsτ' : s < τ := hsτ
  have : s ∈ S := ⟨⟨hsa, by linarith [hτmem.2]⟩, by nlinarith [hτS.2]⟩
  linarith [csInf_le hbdd this]

end Riemannian.Width
