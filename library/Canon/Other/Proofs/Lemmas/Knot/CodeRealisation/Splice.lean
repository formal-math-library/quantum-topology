import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Splicing curve pieces along the integers

Curve pieces indexed by the integers, each of which agrees near its end with the next one near its
start, splice to one smooth curve on the line.
-/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace Canon.CodeRealisation

variable {E : Type*}

/-- The curve that runs through the piece `p k` on the interval from `k` to `k + 1`. -/
def spliced (p : ℤ → ℝ → E) (s : ℝ) : E := p ⌊s⌋ (s - ⌊s⌋)

variable {p : ℤ → ℝ → E}

/-- At an integer the spliced curve starts a piece. -/
theorem spliced_intCast (k : ℤ) : spliced p k = p k 0 := by simp [spliced]

/-- Periodic pieces splice to a periodic curve. -/
theorem spliced_add_intCast {m : ℤ} (hm : ∀ k, p (k + m) = p k) (s : ℝ) :
    spliced p (s + m) = spliced p s := by
  simp [spliced, hm]

/-- Near every point the spliced curve is one of the pieces. -/
theorem spliced_eventuallyEq (hp : ∀ k, ∀ᶠ u in 𝓝 (1 : ℝ), p k u = p (k + 1) (u - 1)) (s : ℝ) :
    spliced p =ᶠ[𝓝 s] fun u => p ⌊s⌋ (u - ⌊s⌋) := by
  rcases eq_or_lt_of_le (Int.floor_le s) with h | h
  · have hc : Tendsto (fun u : ℝ => u - ⌊s⌋ + 1) (𝓝 s) (𝓝 1) := by
      simpa [sub_eq_zero.2 h.symm] using
        ((continuous_id.sub continuous_const).add continuous_const).tendsto s
          (f := fun u : ℝ => u - ⌊s⌋ + 1)
    filter_upwards [hc.eventually (hp (⌊s⌋ - 1)),
      Ioo_mem_nhds (show s - 1 < s by linarith) (show s < s + 1 by linarith)] with u hu hI
    rcases le_or_gt s u with hsu | hsu
    · have : ⌊u⌋ = ⌊s⌋ := Int.floor_eq_iff.2 ⟨h.le.trans hsu, by linarith [hI.2]⟩
      simp [spliced, this]
    · have : ⌊u⌋ = ⌊s⌋ - 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith [hI.1], by push_cast; linarith⟩
      simp only [spliced, this]
      rw [show u - ((⌊s⌋ - 1 : ℤ) : ℝ) = u - ⌊s⌋ + 1 by push_cast; ring, hu]
      simp
  · filter_upwards [Ioo_mem_nhds h (Int.lt_floor_add_one s)] with u hu
    have : ⌊u⌋ = ⌊s⌋ := Int.floor_eq_iff.2 ⟨hu.1.le, hu.2⟩
    simp [spliced, this]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A spliced curve is smooth. -/
theorem contDiff_spliced (hd : ∀ k, ContDiff ℝ ∞ (p k))
    (hp : ∀ k, ∀ᶠ u in 𝓝 (1 : ℝ), p k u = p (k + 1) (u - 1)) : ContDiff ℝ ∞ (spliced p) :=
  contDiff_iff_contDiffAt.2 fun s =>
    ((ContDiff.comp (hd _) (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq
      (spliced_eventuallyEq hp s)

/-- The velocity of a spliced curve is that of its piece. -/
theorem hasDerivAt_spliced (hd : ∀ k, ContDiff ℝ ∞ (p k))
    (hp : ∀ k, ∀ᶠ u in 𝓝 (1 : ℝ), p k u = p (k + 1) (u - 1)) (s : ℝ) :
    HasDerivAt (spliced p) (deriv (p ⌊s⌋) (s - ⌊s⌋)) s :=
  (HasDerivAt.comp_sub_const s (⌊s⌋ : ℝ)
    (((hd ⌊s⌋).differentiable (by simp)) _).hasDerivAt).congr_of_eventuallyEq
      (spliced_eventuallyEq hp s)

end Canon.CodeRealisation
