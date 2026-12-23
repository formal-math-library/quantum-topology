/-
The differential inequality of finite extinction.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The differential inequality of finite extinction

The width `W` of a flow with surgery is a function of time that may only drop at the surgeries and
whose upper right derivative is at most `-4π + 3 W / (4 (t + C))`.  Such a function becomes
negative in finite time; as a width is non-negative, the flow is extinct by then.

## Main results

* `Riemannian.Extinction.le_of_forward_bound`: comparison with a strict supersolution, for a
  function that may drop.
* `Riemannian.Extinction.exists_barrier`: a supersolution that becomes negative.
* `Riemannian.Extinction.exists_neg_of_width_inequality`: the width becomes negative.
-/

open Set Filter
open scoped Topology

namespace Riemannian.Extinction

/-- **Comparison for functions that may drop.**  Let `f` exceed no limit from the left, and let
its upper right derivative be at most `B t (f t)`.  If `φ` is differentiable with
`B t (φ t) < φ' t` and `f a ≤ φ a`, then `f ≤ φ` from `a` on. -/
theorem le_of_forward_bound {f φ φ' : ℝ → ℝ} {B : ℝ → ℝ → ℝ} {a b : ℝ}
    (hleft : ∀ t ∈ Ioc a b, ∀ ε > 0, ∃ᶠ s in 𝓝[<] t, f t ≤ f s + ε)
    (hright : ∀ t ∈ Ico a b, ∀ r > B t (f t), ∀ᶠ s in 𝓝[>] t, slope f t s ≤ r)
    (hφ : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t) (hsuper : ∀ t ∈ Ico a b, B t (φ t) < φ' t)
    (ha : f a ≤ φ a) : ∀ t ∈ Icc a b, f t ≤ φ t := by
  intro t ht
  by_contra hne
  set S := {u | u ∈ Icc a t ∧ ∀ s ∈ Icc a u, f s ≤ φ s} with hS
  have haS : a ∈ S := ⟨left_mem_Icc.2 ht.1, fun s hs => by
    rw [le_antisymm hs.2 hs.1]
    exact ha⟩
  have hbdd : BddAbove S := ⟨t, fun u hu => hu.1.2⟩
  set τ := sSup S with hτ
  have haτ : a ≤ τ := le_csSup hbdd haS
  have hτt : τ ≤ t := csSup_le ⟨a, haS⟩ fun u hu => hu.1.2
  have hτb : τ ∈ Icc a b := ⟨haτ, hτt.trans ht.2⟩
  have hlt : ∀ s ∈ Ico a τ, f s ≤ φ s := fun s hs => by
    obtain ⟨u, hu, hsu⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ hs.2
    exact hu.2 s ⟨hs.1, hsu.le⟩
  have hfτ : f τ ≤ φ τ := by
    rcases eq_or_lt_of_le haτ with h | h
    · rw [← h]
      exact ha
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev : ∀ᶠ s in 𝓝[<] τ, a ≤ s ∧ φ s ≤ φ τ + ε / 2 := by
      refine ((eventually_ge_nhds h).filter_mono nhdsWithin_le_nhds).and ?_
      exact ((hφ τ hτb).continuousAt.eventually
        (eventually_le_nhds (by linarith : φ τ < φ τ + ε / 2))).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hs, ⟨hsa, hsφ⟩, hsτ⟩ :=
      ((hleft τ ⟨h, hτb.2⟩ (ε / 2) (by linarith)).and_eventually
        (hev.and eventually_mem_nhdsWithin)).exists
    linarith [hlt s ⟨hsa, hsτ⟩]
  have hτlt : τ < t := by
    rcases eq_or_lt_of_le hτt with h | h
    · exact absurd (h ▸ hfτ) hne
    · exact h
  have hτI : τ ∈ Ico a b := ⟨haτ, hτlt.trans_le ht.2⟩
  have hev : ∀ᶠ s in 𝓝[>] τ, f s ≤ φ s := by
    rcases lt_or_eq_of_le hfτ with h | h
    · set r := max (B τ (f τ)) 0 + 1 with hr
      have hr0 : 0 < r := by positivity
      have hBr : B τ (f τ) < r := by linarith [le_max_left (B τ (f τ)) 0]
      have h1 : ∀ᶠ s in 𝓝[>] τ, f τ + r * (s - τ) < φ s := by
        have hc : ContinuousAt (fun s => φ s - (f τ + r * (s - τ))) τ :=
          (hφ τ hτb).continuousAt.sub (by fun_prop)
        have := hc.eventually (eventually_gt_nhds (show (0 : ℝ) < φ τ - (f τ + r * (τ - τ)) by
          rw [sub_self, mul_zero, add_zero]; linarith))
        exact (this.mono fun s hs => by linarith).filter_mono nhdsWithin_le_nhds
      filter_upwards [hright τ hτI r hBr, h1, eventually_mem_nhdsWithin] with s hs1 hs2 hs3
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hs3)] at hs1
      linarith
    · have hB : B τ (f τ) < φ' τ := h ▸ hsuper τ hτI
      set r := (B τ (f τ) + φ' τ) / 2 with hr
      have h1 : ∀ᶠ s in 𝓝[>] τ, r < slope φ τ s :=
        ((hasDerivAt_iff_tendsto_slope.1 (hφ τ hτb)).mono_left
          (nhdsWithin_mono _ fun s hs => ne_of_gt hs)).eventually
            (eventually_gt_nhds (by linarith))
      filter_upwards [hright τ hτI r (by linarith), h1, eventually_mem_nhdsWithin]
        with s hs1 hs2 hs3
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hs3)] at hs1
      rw [slope_def_field, lt_div_iff₀ (sub_pos.2 hs3)] at hs2
      linarith
  obtain ⟨c, hc, hcs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  set u := min c t with hu
  have huτ : τ < u := lt_min hc hτlt
  have huS : u ∈ S := by
    refine ⟨⟨haτ.trans huτ.le, min_le_right c t⟩, fun s hs => ?_⟩
    rcases lt_trichotomy s τ with h | h | h
    · exact hlt s ⟨hs.1, h⟩
    · rw [h]
      exact hfτ
    · exact hcs ⟨h, hs.2.trans (min_le_left c t)⟩
  exact absurd (le_csSup hbdd huS) (not_le.2 huτ)

/-- **The barrier.**  Above any value at time `0` there is a supersolution of
`w' = -4π + 3 w / (4 (t + C))`, `C > 0`, that is negative at some time. -/
theorem exists_barrier {C : ℝ} (hC : 0 < C) (W₀ : ℝ) :
    ∃ b ≥ 0, ∃ φ φ' : ℝ → ℝ, W₀ ≤ φ 0 ∧ φ b < 0 ∧ ∀ t ≥ 0,
      HasDerivAt φ (φ' t) t ∧ -4 * Real.pi + 3 / (4 * (t + C)) * φ t < φ' t := by
  have hpi := Real.pi_pos
  have hC4 : 0 < C ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hC _
  set A := (|W₀| + 15 * Real.pi * C) / C ^ (3 / 4 : ℝ) with hA
  have hA0 : 0 ≤ A := by positivity
  -- the supersolution and a time at which it is negative
  set φ : ℝ → ℝ := fun t => A * (t + C) ^ (3 / 4 : ℝ) - 15 * Real.pi * (t + C) with hφdef
  set b := (A / (15 * Real.pi) + 1) ^ (4 : ℕ) with hb
  have hb0 : 0 ≤ b := by positivity
  refine ⟨b, hb0, φ, fun t => 3 / (4 * (t + C)) * φ t - 15 / 4 * Real.pi, ?_, ?_,
    fun t ht => ⟨?_, by linarith⟩⟩
  rotate_left 2
  · have hx : 0 < t + C := by linarith
    have h1 := (((hasDerivAt_id t).add_const C).rpow_const (p := (3 / 4 : ℝ))
      (Or.inl hx.ne')).const_mul A
    have h2 := ((hasDerivAt_id t).add_const C).const_mul (15 * Real.pi)
    refine HasDerivAt.congr_deriv (h1.sub h2) ?_
    simp only [id, one_mul, hφdef]
    rw [Real.rpow_sub hx, Real.rpow_one]
    field_simp
    ring
  · simp only [hφdef, zero_add]
    rw [hA, div_mul_cancel₀ _ hC4.ne']
    linarith [le_abs_self W₀]
  · have hx : 0 < b + C := by linarith
    set y := (b + C) ^ (1 / 4 : ℝ) with hy
    have hy0 : 0 < y := Real.rpow_pos_of_pos hx _
    have h4 : y ^ (4 : ℕ) = b + C := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    have h3 : (b + C) ^ (3 / 4 : ℝ) = y ^ (3 : ℕ) := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    have hyA : A < 15 * Real.pi * y := by
      have h5 : (A / (15 * Real.pi) + 1) ^ (4 : ℕ) < y ^ (4 : ℕ) := by
        rw [h4, hb]
        linarith
      have h6 := lt_of_pow_lt_pow_left₀ 4 hy0.le h5
      have h7 : A / (15 * Real.pi) < y := by linarith
      rwa [div_lt_iff₀ (by positivity), mul_comm] at h7
    simp only [hφdef, h3]
    nlinarith [h4, pow_pos hy0 3]

/-- **Finite extinction of the width.**  A function that may only drop and whose upper right
derivative is at most `-4π + 3 W / (4 (t + C))`, with `C > 0`, is negative at some time. -/
theorem exists_neg_of_width_inequality {W : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hleft : ∀ t > 0, ∀ ε > 0, ∃ᶠ s in 𝓝[<] t, W t ≤ W s + ε)
    (hright : ∀ t ≥ 0, ∀ r > -4 * Real.pi + 3 / (4 * (t + C)) * W t,
      ∀ᶠ s in 𝓝[>] t, slope W t s ≤ r) :
    ∃ t ≥ 0, W t < 0 := by
  obtain ⟨b, hb, φ, φ', h0, hneg, hφ⟩ := exists_barrier hC (W 0)
  exact ⟨b, hb, (le_of_forward_bound (φ := φ) (φ' := φ')
    (B := fun t w => -4 * Real.pi + 3 / (4 * (t + C)) * w) (fun t ht => hleft t ht.1)
    (fun t ht => hright t ht.1) (fun t ht => (hφ t ht.1).1) (fun t ht => (hφ t ht.1).2) h0 b
    (right_mem_Icc.2 hb)).trans_lt hneg⟩

end Riemannian.Extinction
