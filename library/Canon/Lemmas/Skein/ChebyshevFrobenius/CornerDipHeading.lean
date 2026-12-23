/-
The heading of the cores of the two dips of the corner model.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerDips

/-!
# The heading of the cores of the two dips

The core of the finger of the corner model advances east with the constant speed `1/20`
(`Skein.KCF.deriv_cornerFinger_core_zero`).  Sideways it moves south while the finger goes down,
up to the middle of the dip, and north afterwards.  Likewise the core of the sag, which advances
north, moves west while the sag goes down and east afterwards.

## Main statements

* `Skein.KCF.antitoneOn_cornerDip`, `Skein.KCF.monotoneOn_cornerDip`: the depth of the dips
  decreases up to the middle of the dips and increases afterwards.
* `Skein.KCF.deriv_cornerFinger_core_one_nonpos`,
  `Skein.KCF.deriv_cornerFinger_core_one_nonneg`: the sideways velocity of the core of the
  finger.
* `Skein.KCF.deriv_cornerSag_core_zero_nonpos`, `Skein.KCF.deriv_cornerSag_core_zero_nonneg`:
  the sideways velocity of the core of the sag.
-/

open scoped Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

/-- The depth of the dips decreases up to the end of their bottom. -/
theorem antitoneOn_cornerDip : AntitoneOn cornerDip (Iic (3 / 2)) := by
  intro a ha b hb hab
  rcases le_or_gt b 0 with h | h
  · unfold cornerDip
    have h1 : Real.smoothTransition ((4 - a * a) * (4 / 7)) ≤
        Real.smoothTransition ((4 - b * b) * (4 / 7)) :=
      Real.smoothTransition.monotone (by
        nlinarith [mul_nonneg (sub_nonneg.2 hab) (show 0 ≤ -(a + b) by linarith)])
    linarith
  · rw [cornerDip_of_abs_le (abs_le.2 ⟨by linarith, hb⟩)]
    exact neg_le_cornerDip a

/-- The depth of the dips increases from the beginning of their bottom on. -/
theorem monotoneOn_cornerDip : MonotoneOn cornerDip (Ici (-(3 / 2))) := by
  intro a ha b hb hab
  rcases le_or_gt 0 a with h | h
  · unfold cornerDip
    have h1 : Real.smoothTransition ((4 - b * b) * (4 / 7)) ≤
        Real.smoothTransition ((4 - a * a) * (4 / 7)) :=
      Real.smoothTransition.monotone (by
        nlinarith [mul_nonneg (sub_nonneg.2 hab) (show 0 ≤ a + b by linarith)])
    linarith
  · rw [cornerDip_of_abs_le (abs_le.2 ⟨ha, by linarith⟩)]
    exact neg_le_cornerDip b

/-- The second coordinate of the core of the finger. -/
theorem cornerFinger_core_one (τ : ℝ) :
    cornerFinger (τ, 0) 1 = -(14 / 5) * (1 - step (-2) (-(3 / 2)) (cornerDip τ)) := by
  simp only [cornerFinger_apply_one, zero_div, mul_zero, add_zero]

/-- The first coordinate of the core of the sag. -/
theorem cornerSag_core_zero (τ : ℝ) :
    cornerSag (τ, 0) 0 = -(14 / 5) * (1 - step (-2) (-1) (cornerDip τ)) := by
  simp only [cornerSag_apply_zero, zero_div, mul_zero, add_zero]
  ring

/-- While the finger goes down, its core does not move north. -/
theorem deriv_cornerFinger_core_one_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv (fun τ => cornerFinger (τ, 0) 1) t ≤ 0 := by
  have hanti : AntitoneOn (fun τ : ℝ => cornerFinger (τ, 0) 1) (Iic (3 / 2)) := by
    intro a ha b hb hab
    show cornerFinger (b, 0) 1 ≤ cornerFinger (a, 0) 1
    rw [cornerFinger_core_one, cornerFinger_core_one]
    have := monotone_step (a := -2) (b := -(3 / 2)) (by norm_num)
      (antitoneOn_cornerDip ha hb hab)
    linarith
  rw [← derivWithin_of_mem_nhds (Iic_mem_nhds (show t < 3 / 2 by linarith))]
  exact hanti.derivWithin_nonpos

/-- While the finger comes up again, its core does not move south. -/
theorem deriv_cornerFinger_core_one_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ deriv (fun τ => cornerFinger (τ, 0) 1) t := by
  have hmono : MonotoneOn (fun τ : ℝ => cornerFinger (τ, 0) 1) (Ici (-(3 / 2))) := by
    intro a ha b hb hab
    show cornerFinger (a, 0) 1 ≤ cornerFinger (b, 0) 1
    rw [cornerFinger_core_one, cornerFinger_core_one]
    have := monotone_step (a := -2) (b := -(3 / 2)) (by norm_num)
      (monotoneOn_cornerDip ha hb hab)
    linarith
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds (show -(3 / 2) < t by linarith))]
  exact hmono.derivWithin_nonneg

/-- While the sag goes down, its core does not move east. -/
theorem deriv_cornerSag_core_zero_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv (fun τ => cornerSag (τ, 0) 0) t ≤ 0 := by
  have hanti : AntitoneOn (fun τ : ℝ => cornerSag (τ, 0) 0) (Iic (3 / 2)) := by
    intro a ha b hb hab
    show cornerSag (b, 0) 0 ≤ cornerSag (a, 0) 0
    rw [cornerSag_core_zero, cornerSag_core_zero]
    have := monotone_step (a := -2) (b := -1) (by norm_num) (antitoneOn_cornerDip ha hb hab)
    linarith
  rw [← derivWithin_of_mem_nhds (Iic_mem_nhds (show t < 3 / 2 by linarith))]
  exact hanti.derivWithin_nonpos

/-- While the sag comes up again, its core does not move west. -/
theorem deriv_cornerSag_core_zero_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ deriv (fun τ => cornerSag (τ, 0) 0) t := by
  have hmono : MonotoneOn (fun τ : ℝ => cornerSag (τ, 0) 0) (Ici (-(3 / 2))) := by
    intro a ha b hb hab
    show cornerSag (a, 0) 0 ≤ cornerSag (b, 0) 0
    rw [cornerSag_core_zero, cornerSag_core_zero]
    have := monotone_step (a := -2) (b := -1) (by norm_num) (monotoneOn_cornerDip ha hb hab)
    linarith
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds (show -(3 / 2) < t by linarith))]
  exact hmono.derivWithin_nonneg

end Skein.KCF
