/-
The core of the second strand of the curl of the corner model passes under itself.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlStripTwo

/-!
# The crossing of the second strand of the curl

The second strand `Skein.KCF.curlStrandTwo` of the `0`-smoothing of the new crossing of the corner
model makes one full turn around that crossing: seen from above, its core meets itself once,
where the finger passes under the sag.  This file states this for the strand with the clock of
its cell, from the plan of the strand `Skein.KCF.cornerZeroTwo` with the clock of its middle
piece (`Skein.KCF.cornerZeroTwo_plan_lt`).

## Main statement

* `Skein.KCF.curlStrandTwo_cross`: where the plan of the core meets itself, the later passage is
  strictly below the earlier one.
-/

open Set

noncomputable section

namespace Skein.KCF

/-- **The crossing of the second strand of the curl.**  Where the plan of the core of the strand
meets itself, the later passage is strictly below the earlier one: the strand passes under
itself. -/
theorem curlStrandTwo_cross {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc (-3 : ℝ) 3) (h₂ : t₂ ∈ Icc (-3 : ℝ) 3)
    (h : t₁ < t₂)
    (e0 : curlStrandTwo (t₁, 0) 0 = curlStrandTwo (t₂, 0) 0)
    (e1 : curlStrandTwo (t₁, 0) 1 = curlStrandTwo (t₂, 0) 1) :
    curlStrandTwo (t₂, 0) 2 < curlStrandTwo (t₁, 0) 2 := by
  have hc : ∀ t ∈ Icc (-3 : ℝ) 3,
      cornerClock 4 (1695 / 4) t ∈ Icc (-(1695 / 4) : ℝ) (1695 / 4) := fun t ht => by
    rw [← cornerClock_image (lam := 4) (ρ := 1695 / 4) (by norm_num) (by norm_num)]
    exact mem_image_of_mem _ ht
  exact cornerZeroTwo_plan_lt (q := (cornerClock 4 (1695 / 4) t₁, 0))
    (q' := (cornerClock 4 (1695 / 4) t₂, 0)) ⟨hc t₁ h₁, by norm_num⟩ ⟨hc t₂ h₂, by norm_num⟩
    e0 e1 (strictMono_cornerClock (by norm_num) (by norm_num) h)

end Skein.KCF
