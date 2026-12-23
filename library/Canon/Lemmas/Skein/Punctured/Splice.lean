/-
Replacing an arc of a curve of the plane which closes up modulo a translation.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Replacing an arc of a periodic curve

Let `c` be a curve of the plane which advances by the vector `u` in one turn,
`c (s + 1) = c s + u`.  `Skein.Punctured.splice c v s₁ s₂ u` replaces the arc of `c` over the
window `[s₁, s₂]`, shorter than a turn, and its translates by the arc of `v` over the window and
its translates.  If `v` agrees with `c` near the ends of the window, the new curve is smooth,
advances by `u` in one turn, agrees with `v` near the window and with `c` near every parameter
off the translates of the window.

## Main results

* `Skein.Punctured.splice_add_intCast`: the spliced curve advances by `k • u` in `k` turns.
* `Skein.Punctured.eventuallyEq_splice_of_mem`,
  `Skein.Punctured.eventuallyEq_splice_of_forall_notMem`: the spliced curve near the window and
  off its translates.
* `Skein.Punctured.contDiff_splice`: the spliced curve is smooth.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Skein.Punctured

variable {c v : ℝ → ℝ × ℝ} {s₁ s₂ : ℝ} {u : ℝ × ℝ}

/-- The curve `c`, advancing by `u` in one turn, with its arcs over the window `[s₁, s₂]` and its
translates by the integers replaced by the arc of `v` over the window and its translates by the
multiples of `u`. -/
def splice (c v : ℝ → ℝ × ℝ) (s₁ s₂ : ℝ) (u : ℝ × ℝ) (s : ℝ) : ℝ × ℝ :=
  if s - ⌊s - s₁⌋ ≤ s₂ then v (s - ⌊s - s₁⌋) + (⌊s - s₁⌋ : ℝ) • u else c s

/-- The spliced curve advances by `u` in one turn. -/
theorem splice_add_one (hc : ∀ s, c (s + 1) = c s + u) (s : ℝ) :
    splice c v s₁ s₂ u (s + 1) = splice c v s₁ s₂ u s + u := by
  have h1 : ⌊s + 1 - s₁⌋ = ⌊s - s₁⌋ + 1 := by
    rw [show s + 1 - s₁ = s - s₁ + 1 by ring, Int.floor_add_one]
  have h2 : s + 1 - ((⌊s - s₁⌋ + 1 : ℤ) : ℝ) = s - (⌊s - s₁⌋ : ℝ) := by
    push_cast
    ring
  unfold splice
  rw [h1, h2]
  split_ifs
  · rw [Int.cast_add, Int.cast_one, add_smul, one_smul, add_assoc]
  · exact hc s

/-- The spliced curve advances by `k • u` in `k` turns. -/
theorem splice_add_intCast (hc : ∀ s, c (s + 1) = c s + u) (s : ℝ) (k : ℤ) :
    splice c v s₁ s₂ u (s + k) = splice c v s₁ s₂ u s + (k : ℝ) • u := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, splice_add_one hc, ih, add_smul, one_smul,
      add_assoc]
  | pred n ih =>
    have h := splice_add_one (v := v) (s₁ := s₁) (s₂ := s₂) hc (s + ((-(n : ℤ) - 1 : ℤ) : ℝ))
    have h2 : s + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = s + ((-(n : ℤ) : ℤ) : ℝ) := by
      push_cast
      ring
    rw [h2, ih] at h
    rw [eq_sub_of_add_eq h.symm, Int.cast_sub, Int.cast_one, sub_smul, one_smul, add_sub_assoc]

/-- On the parameters less than a turn away from both ends of the window the spliced curve is
the new arc over the window and the old curve off the window. -/
theorem splice_of_mem_Ioo (h12 : s₁ < s₂) {s : ℝ} (hs : s ∈ Ioo (s₂ - 1) (s₁ + 1)) :
    splice c v s₁ s₂ u s = if s ∈ Icc s₁ s₂ then v s else c s := by
  unfold splice
  by_cases h : s₁ ≤ s
  · have h0 : ⌊s - s₁⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith [hs.2]⟩
    rw [h0, Int.cast_zero, sub_zero, zero_smul, add_zero]
    exact if_congr ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩ rfl rfl
  · have h0 : ⌊s - s₁⌋ = -1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith [hs.1], by push_cast; linarith⟩
    rw [h0, if_neg (by push_cast; linarith [hs.1]), if_neg fun h' => h h'.1]

/-- Near the parameters of the window the spliced curve is the new arc. -/
theorem eventuallyEq_splice_of_mem (h12 : s₁ < s₂) (h21 : s₂ < s₁ + 1) (h₁ : v =ᶠ[𝓝 s₁] c)
    (h₂ : v =ᶠ[𝓝 s₂] c) {s : ℝ} (hs : s ∈ Icc s₁ s₂) : splice c v s₁ s₂ u =ᶠ[𝓝 s] v := by
  have hev : ∀ᶠ s' in 𝓝 s, s' ∈ Icc s₁ s₂ ∨ v s' = c s' := by
    rcases eq_or_lt_of_le hs.1 with rfl | h1
    · exact h₁.mono fun s' h => Or.inr h
    · rcases eq_or_lt_of_le hs.2 with rfl | h2
      · exact h₂.mono fun s' h => Or.inr h
      · exact mem_of_superset (Ioo_mem_nhds h1 h2) fun s' h => Or.inl (Ioo_subset_Icc_self h)
  filter_upwards [Ioo_mem_nhds (by linarith [hs.1] : s₂ - 1 < s) (by linarith [hs.2] : s < s₁ + 1),
    hev] with s' hs' hs''
  rw [splice_of_mem_Ioo h12 hs']
  split_ifs with h
  · rfl
  · exact (hs''.resolve_left h).symm

/-- Near the parameters off the translates of the window the spliced curve is the old curve. -/
theorem eventuallyEq_splice_of_forall_notMem (h12 : s₁ < s₂) (h21 : s₂ < s₁ + 1) {s : ℝ}
    (hs : ∀ k : ℤ, s - k ∉ Icc s₁ s₂) : splice c v s₁ s₂ u =ᶠ[𝓝 s] c := by
  -- the window is shorter than a turn: the parameter lies in a gap between two translates
  have h0 : s₂ + ⌊s - s₁⌋ < s₁ + 1 + ⌊s - s₁⌋ := add_lt_add_left h21 _
  have h1 : (⌊s - s₁⌋ : ℝ) ≤ s - s₁ := Int.floor_le _
  have h2 : s - s₁ < ⌊s - s₁⌋ + 1 := Int.lt_floor_add_one _
  have h3 : s₂ < s - ⌊s - s₁⌋ := by
    by_contra h
    exact hs ⌊s - s₁⌋ ⟨by linarith, not_lt.1 h⟩
  filter_upwards [Ioo_mem_nhds (by linarith : s₂ + ⌊s - s₁⌋ < s)
    (by linarith : s < s₁ + 1 + ⌊s - s₁⌋)] with s' hs'
  have h4 : ⌊s' - s₁⌋ = ⌊s - s₁⌋ :=
    Int.floor_eq_iff.2 ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  unfold splice
  rw [h4, if_neg (by linarith [hs'.1])]

/-- The spliced curve is smooth, if the new arc agrees with the old curve near the ends of the
window. -/
theorem contDiff_splice (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v)
    (hper : ∀ s, c (s + 1) = c s + u) (h12 : s₁ < s₂) (h21 : s₂ < s₁ + 1) (h₁ : v =ᶠ[𝓝 s₁] c)
    (h₂ : v =ᶠ[𝓝 s₂] c) : ContDiff ℝ ∞ (splice c v s₁ s₂ u) := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  by_cases h : ∃ k : ℤ, s - k ∈ Icc s₁ s₂
  · -- near a translate of the window the spliced curve is a translate of the new arc
    obtain ⟨k, hk⟩ := h
    have hφ : Tendsto (fun s' : ℝ => s' - k) (𝓝 s) (𝓝 (s - k)) :=
      (continuous_id.sub continuous_const).continuousAt
    have hsm : ContDiffAt ℝ ∞ (fun s' : ℝ => v (s' - k) + (k : ℝ) • u) s :=
      ((hv.comp (contDiff_id.sub contDiff_const)).add contDiff_const).contDiffAt
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [(eventuallyEq_splice_of_mem (u := u) h12 h21 h₁ h₂ hk).comp_tendsto hφ]
      with s' hs'
    have h3 : splice c v s₁ s₂ u (s' - k + k) =
        splice c v s₁ s₂ u (s' - k) + (k : ℝ) • u := splice_add_intCast hper _ k
    rw [sub_add_cancel] at h3
    rw [h3]
    exact congrArg (· + (k : ℝ) • u) hs'
  · -- off the translates of the window it is the old curve
    exact hc.contDiffAt.congr_of_eventuallyEq
      (eventuallyEq_splice_of_forall_notMem h12 h21 (not_exists.1 h))

end Skein.Punctured
