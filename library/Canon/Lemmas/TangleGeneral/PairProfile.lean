import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Heights with one pair of critical points

A function on an interval about `0` is a pair profile in a gap when its derivative decreases
before `0` and increases after it, with positive third derivative at `0`, is positive somewhere on
each side, the values before `0` stay below the gap's upper end and those after `0` above its
lower end, and it leaves through the two outer levels. Its sign at `0` decides between no critical
point, a degenerate one and two nondegenerate ones with values in the gap. Pair profiles form a
convex set which is closed under adding increasing linear functions.

## Main definitions

* `TangleGeneral.IsPairProfile`: the conditions.

## Main results

* `TangleGeneral.IsPairProfile.deriv_pos_of_pos`, `eq_zero_of_deriv_eq_zero`,
  `exists_deriv_eq_zero_of_neg`: the three cases.
* `TangleGeneral.IsPairProfile.deriv_pos_of_le`, `deriv_pos_of_ge`: outside the gap it increases.
* `TangleGeneral.IsPairProfile.convexCombination`, `tilt`: the deformations.
-/

open Set
open scoped ContDiff

noncomputable section

namespace TangleGeneral

/-- A height on the interval `D` with at most one pair of critical points, whose values lie in
the gap `(lo, hi)`, running from `bot` to `top`. -/
structure IsPairProfile (D : Set ℝ) (bot lo hi top : ℝ) (h : ℝ → ℝ) : Prop where
  /-- The height is smooth. -/
  smooth : ContDiffOn ℝ ∞ h D
  /-- The slope decreases before `0`. -/
  second_neg : ∀ v ∈ D, v < 0 → deriv (deriv h) v < 0
  /-- The slope increases after `0`. -/
  second_pos : ∀ v ∈ D, 0 < v → 0 < deriv (deriv h) v
  /-- The least slope is nondegenerate. -/
  third_pos : 0 < deriv (deriv (deriv h)) 0
  /-- The height rises somewhere before `0`. -/
  rise_left : ∃ a ∈ D, a < 0 ∧ 0 < deriv h a
  /-- The height rises somewhere after `0`. -/
  rise_right : ∃ b ∈ D, 0 < b ∧ 0 < deriv h b
  /-- Before `0` the height is below the gap's upper end. -/
  below : ∀ v ∈ D, v ≤ 0 → h v < hi
  /-- After `0` it is above the gap's lower end. -/
  above : ∀ v ∈ D, 0 ≤ v → lo < h v
  /-- It comes from the bottom level. -/
  exit_bot : ∀ y, bot < y → ∃ a ∈ D, ∀ v ∈ D, v ≤ a → h v < y
  /-- It goes to the top level. -/
  exit_top : ∀ y, y < top → ∃ b ∈ D, ∀ v ∈ D, b ≤ v → y < h v

section Derivatives

variable {D : Set ℝ} (hD : IsOpen D) {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f D)
  (hg : ContDiffOn ℝ ∞ g D)
include hD hf

/-- A smooth function on an open set has its derivative. -/
theorem hasDerivAt_deriv_of_mem {v : ℝ} (hv : v ∈ D) : HasDerivAt f (deriv f v) v :=
  (hf.differentiableOn (by simp)).hasDerivAt (hD.mem_nhds hv)

include hg in
/-- Derivatives of linear combinations on an open set. -/
theorem deriv_linearCombination (a b : ℝ) {u : ℝ → ℝ}
    (hu : EqOn u (fun v ↦ a * f v + b * g v) D) :
    EqOn (deriv u) (fun v ↦ a * deriv f v + b * deriv g v) D := fun _ hv ↦
  ((((hasDerivAt_deriv_of_mem hD hf hv).const_mul a).add
    ((hasDerivAt_deriv_of_mem hD hg hv).const_mul b)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hD.mem_nhds hv) hu)).deriv

end Derivatives

namespace IsPairProfile

variable {D : Set ℝ} {bot lo hi top : ℝ} {h : ℝ → ℝ}

section Shape

variable (hh : IsPairProfile D bot lo hi top h) (hD : IsOpen D) (hc : D.OrdConnected)
  (h0 : (0 : ℝ) ∈ D)
include hh hD hc h0

omit h0 in
/-- Before `0` the slope decreases. -/
theorem strictAntiOn_deriv : StrictAntiOn (deriv h) (D ∩ Iic 0) :=
  strictAntiOn_of_deriv_neg (hc.inter ordConnected_Iic).convex
    ((hh.smooth.deriv_of_isOpen hD (m := ∞) le_rfl).continuousOn.mono inter_subset_left)
    fun v hv ↦ by
      rw [interior_inter, hD.interior_eq, interior_Iic] at hv
      exact hh.second_neg v hv.1 hv.2

omit h0 in
/-- After `0` the slope increases. -/
theorem strictMonoOn_deriv : StrictMonoOn (deriv h) (D ∩ Ici 0) :=
  strictMonoOn_of_deriv_pos (hc.inter ordConnected_Ici).convex
    ((hh.smooth.deriv_of_isOpen hD (m := ∞) le_rfl).continuousOn.mono inter_subset_left)
    fun v hv ↦ by
      rw [interior_inter, hD.interior_eq, interior_Ici] at hv
      exact hh.second_pos v hv.1 hv.2

/-- The slope is least at `0`, and there alone. -/
theorem deriv_zero_lt {v : ℝ} (hv : v ∈ D) (hv0 : v ≠ 0) : deriv h 0 < deriv h v := by
  rcases hv0.lt_or_gt with h' | h'
  · exact hh.strictAntiOn_deriv hD hc ⟨hv, h'.le⟩ ⟨h0, mem_Iic.2 le_rfl⟩ h'
  · exact hh.strictMonoOn_deriv hD hc ⟨h0, mem_Ici.2 le_rfl⟩ ⟨hv, h'.le⟩ h'

/-- A positive least slope leaves no critical point. -/
theorem deriv_pos_of_pos (hpos : 0 < deriv h 0) {v : ℝ} (hv : v ∈ D) : 0 < deriv h v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · exact hpos
  · exact hpos.trans (hh.deriv_zero_lt hD hc h0 hv hv0)

/-- A least slope which is zero leaves one critical point. -/
theorem eq_zero_of_deriv_eq_zero (hz : deriv h 0 = 0) {v : ℝ} (hv : v ∈ D)
    (hd : deriv h v = 0) : v = 0 := by
  by_contra hv0
  have := hh.deriv_zero_lt hD hc h0 hv hv0
  linarith

omit h0 in
/-- There is at most one critical point before `0`. -/
theorem eq_of_deriv_eq_left {u v : ℝ} (hu : u ∈ D) (hu0 : u ≤ 0) (hv : v ∈ D) (hv0 : v ≤ 0)
    (e : deriv h u = deriv h v) : u = v :=
  (hh.strictAntiOn_deriv hD hc).injOn ⟨hu, hu0⟩ ⟨hv, hv0⟩ e

omit h0 in
/-- There is at most one critical point after `0`. -/
theorem eq_of_deriv_eq_right {u v : ℝ} (hu : u ∈ D) (hu0 : 0 ≤ u) (hv : v ∈ D) (hv0 : 0 ≤ v)
    (e : deriv h u = deriv h v) : u = v :=
  (hh.strictMonoOn_deriv hD hc).injOn ⟨hu, hu0⟩ ⟨hv, hv0⟩ e

/-- A negative least slope gives a critical point on each side. -/
theorem exists_deriv_eq_zero_of_neg (hneg : deriv h 0 < 0) :
    (∃ u ∈ D, u < 0 ∧ deriv h u = 0) ∧ ∃ w ∈ D, 0 < w ∧ deriv h w = 0 := by
  have hcont := (hh.smooth.deriv_of_isOpen hD (m := ∞) le_rfl).continuousOn
  constructor
  · obtain ⟨a, ha, ha0, hpos⟩ := hh.rise_left
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Ioo' ha0.le (hcont.mono (hc.out ha h0))
      (⟨hneg, hpos⟩ : (0 : ℝ) ∈ Ioo (deriv h 0) (deriv h a))
    exact ⟨u, hc.out ha h0 ⟨hu.1.le, hu.2.le⟩, hu.2, hu'⟩
  · obtain ⟨b, hb, hb0, hpos⟩ := hh.rise_right
    obtain ⟨w, hw, hw'⟩ := intermediate_value_Ioo hb0.le (hcont.mono (hc.out h0 hb))
      (⟨hneg, hpos⟩ : (0 : ℝ) ∈ Ioo (deriv h 0) (deriv h b))
    exact ⟨w, hc.out h0 hb ⟨hw.1.le, hw.2.le⟩, hw.1, hw'⟩

/-- Where the height is at or above the gap it increases. -/
theorem deriv_pos_of_ge {v : ℝ} (hv : v ∈ D) (hge : hi ≤ h v) : 0 < deriv h v := by
  have hv0 : 0 < v := lt_of_not_ge fun h' ↦ (hh.below v hv h').not_ge hge
  by_contra hd
  rw [not_lt] at hd
  have hanti : AntitoneOn h (Icc 0 v) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 v)
      (hh.smooth.continuousOn.mono (hc.out h0 hv))
      (fun u hu ↦ ((hasDerivAt_deriv_of_mem hD hh.smooth
        (hc.out h0 hv (interior_subset hu))).differentiableAt).differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    exact ((hh.strictMonoOn_deriv hD hc ⟨hc.out h0 hv ⟨hu.1.le, hu.2.le⟩, hu.1.le⟩
      ⟨hv, hv0.le⟩ hu.2).le).trans hd
  have := hanti (left_mem_Icc.2 hv0.le) (right_mem_Icc.2 hv0.le) hv0.le
  linarith [hh.below 0 h0 le_rfl]

/-- Where the height is at or below the gap it increases. -/
theorem deriv_pos_of_le {v : ℝ} (hv : v ∈ D) (hle : h v ≤ lo) : 0 < deriv h v := by
  have hv0 : v < 0 := lt_of_not_ge fun h' ↦ (hh.above v hv h').not_ge hle
  by_contra hd
  rw [not_lt] at hd
  have hanti : AntitoneOn h (Icc v 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc v 0)
      (hh.smooth.continuousOn.mono (hc.out hv h0))
      (fun u hu ↦ ((hasDerivAt_deriv_of_mem hD hh.smooth
        (hc.out hv h0 (interior_subset hu))).differentiableAt).differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    exact ((hh.strictAntiOn_deriv hD hc ⟨hv, hv0.le⟩
      ⟨hc.out hv h0 ⟨hu.1.le, hu.2.le⟩, hu.2.le⟩ hu.1).le).trans hd
  have := hanti (left_mem_Icc.2 hv0.le) (right_mem_Icc.2 hv0.le) hv0.le
  linarith [hh.above 0 h0 le_rfl]

end Shape

/-- **Pair profiles form a convex set.** -/
theorem convexCombination {f g : ℝ → ℝ} (hf : IsPairProfile D bot lo hi top f)
    (hg : IsPairProfile D bot lo hi top g) (hD : IsOpen D) (hc : D.OrdConnected)
    (h0 : (0 : ℝ) ∈ D) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsPairProfile D bot lo hi top fun v ↦ a * f v + b * g v := by
  have mix : ∀ {x x' y : ℝ}, x < y → x' < y → a * x + b * x' < y := fun hx hx' ↦
    (Convex.combo_le_max _ _ ha hb hab).trans_lt (max_lt hx hx')
  have mix' : ∀ {x x' y : ℝ}, y < x → y < x' → y < a * x + b * x' := fun hx hx' ↦
    (lt_min hx hx').trans_le (Convex.min_le_combo _ _ ha hb hab)
  have d₁ := deriv_linearCombination hD hf.smooth hg.smooth a b
    (u := fun v ↦ a * f v + b * g v) (eqOn_refl _ _)
  have d₂ := deriv_linearCombination hD (hf.smooth.deriv_of_isOpen hD (m := ∞) le_rfl)
    (hg.smooth.deriv_of_isOpen hD (m := ∞) le_rfl) a b d₁
  have d₃ := deriv_linearCombination hD
    ((hf.smooth.deriv_of_isOpen hD (m := ∞) le_rfl).deriv_of_isOpen hD (m := ∞) le_rfl)
    ((hg.smooth.deriv_of_isOpen hD (m := ∞) le_rfl).deriv_of_isOpen hD (m := ∞) le_rfl) a b d₂
  obtain ⟨a₁, ha₁, ha₁0, hfa⟩ := hf.rise_left
  obtain ⟨a₂, ha₂, ha₂0, hga⟩ := hg.rise_left
  obtain ⟨b₁, hb₁, hb₁0, hfb⟩ := hf.rise_right
  obtain ⟨b₂, hb₂, hb₂0, hgb⟩ := hg.rise_right
  have hmin : min a₁ a₂ ∈ D := min_rec' (fun z ↦ z ∈ D) ha₁ ha₂
  have hmax : max b₁ b₂ ∈ D := max_rec' (fun z ↦ z ∈ D) hb₁ hb₂
  refine
    { smooth := (contDiffOn_const.mul hf.smooth).add (contDiffOn_const.mul hg.smooth)
      second_neg := fun v hv hv0 ↦ by
        rw [d₂ hv]; exact mix (hf.second_neg v hv hv0) (hg.second_neg v hv hv0)
      second_pos := fun v hv hv0 ↦ by
        rw [d₂ hv]; exact mix' (hf.second_pos v hv hv0) (hg.second_pos v hv hv0)
      third_pos := by rw [d₃ h0]; exact mix' hf.third_pos hg.third_pos
      rise_left := ⟨_, hmin, (min_le_left _ _).trans_lt ha₁0, ?_⟩
      rise_right := ⟨_, hmax, hb₁0.trans_le (le_max_left _ _), ?_⟩
      below := fun v hv hv0 ↦ mix (hf.below v hv hv0) (hg.below v hv hv0)
      above := fun v hv hv0 ↦ mix' (hf.above v hv hv0) (hg.above v hv hv0)
      exit_bot := fun y hy ↦ ?_
      exit_top := fun y hy ↦ ?_ }
  · rw [d₁ hmin]
    refine mix' (hfa.trans_le ?_) (hga.trans_le ?_)
    · exact (hf.strictAntiOn_deriv hD hc).antitoneOn
        ⟨hmin, (min_le_left _ _).trans ha₁0.le⟩ ⟨ha₁, ha₁0.le⟩ (min_le_left _ _)
    · exact (hg.strictAntiOn_deriv hD hc).antitoneOn
        ⟨hmin, (min_le_right _ _).trans ha₂0.le⟩ ⟨ha₂, ha₂0.le⟩ (min_le_right _ _)
  · rw [d₁ hmax]
    refine mix' (hfb.trans_le ?_) (hgb.trans_le ?_)
    · exact (hf.strictMonoOn_deriv hD hc).monotoneOn
        ⟨hb₁, hb₁0.le⟩ ⟨hmax, hb₁0.le.trans (le_max_left _ _)⟩ (le_max_left _ _)
    · exact (hg.strictMonoOn_deriv hD hc).monotoneOn
        ⟨hb₂, hb₂0.le⟩ ⟨hmax, hb₂0.le.trans (le_max_right _ _)⟩ (le_max_right _ _)
  · obtain ⟨u, hu, hfu⟩ := hf.exit_bot y hy
    obtain ⟨w, hw, hgw⟩ := hg.exit_bot y hy
    exact ⟨min u w, min_rec' (fun z ↦ z ∈ D) hu hw, fun v hv hle ↦
      mix (hfu v hv (hle.trans (min_le_left _ _))) (hgw v hv (hle.trans (min_le_right _ _)))⟩
  · obtain ⟨u, hu, hfu⟩ := hf.exit_top y hy
    obtain ⟨w, hw, hgw⟩ := hg.exit_top y hy
    exact ⟨max u w, max_rec' (fun z ↦ z ∈ D) hu hw, fun v hv hle ↦
      mix' (hfu v hv ((le_max_left _ _).trans hle)) (hgw v hv ((le_max_right _ _).trans hle))⟩

/-- **Tilting upwards keeps pair profiles.** -/
theorem tilt (hh : IsPairProfile D bot lo hi top h) (hD : IsOpen D) (h0 : (0 : ℝ) ∈ D)
    {τ : ℝ} (hτ : 0 ≤ τ) : IsPairProfile D bot lo hi top fun v ↦ h v + τ * v := by
  have d₁ : EqOn (deriv fun v ↦ h v + τ * v) (fun v ↦ deriv h v + τ) D := fun v hv ↦ by
    simpa using ((hasDerivAt_deriv_of_mem hD hh.smooth hv).fun_add
      ((hasDerivAt_id' v).const_mul τ)).deriv
  have d₂ : EqOn (deriv (deriv fun v ↦ h v + τ * v)) (deriv (deriv h)) D := fun v hv ↦
    (((hasDerivAt_deriv_of_mem hD (hh.smooth.deriv_of_isOpen hD (m := ∞) le_rfl) hv).add_const
      τ).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hD.mem_nhds hv) d₁)).deriv
  have d₃ : deriv (deriv (deriv fun v ↦ h v + τ * v)) 0 = deriv (deriv (deriv h)) 0 :=
    (Filter.eventuallyEq_of_mem (hD.mem_nhds h0) d₂).deriv_eq
  obtain ⟨a, ha, ha0, hpa⟩ := hh.rise_left
  obtain ⟨b, hb, hb0, hpb⟩ := hh.rise_right
  exact
    { smooth := hh.smooth.add (contDiffOn_const.mul contDiffOn_id)
      second_neg := fun v hv hv0 ↦ d₂ hv ▸ hh.second_neg v hv hv0
      second_pos := fun v hv hv0 ↦ d₂ hv ▸ hh.second_pos v hv hv0
      third_pos := d₃ ▸ hh.third_pos
      rise_left := ⟨a, ha, ha0, by rw [d₁ ha]; exact add_pos_of_pos_of_nonneg hpa hτ⟩
      rise_right := ⟨b, hb, hb0, by rw [d₁ hb]; exact add_pos_of_pos_of_nonneg hpb hτ⟩
      below := fun v hv hv0 ↦ (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos hτ hv0)).trans_lt (hh.below v hv hv0)
      above := fun v hv hv0 ↦ (hh.above v hv hv0).trans_le
        (le_add_of_nonneg_right (mul_nonneg hτ hv0))
      exit_bot := fun y hy ↦ by
        obtain ⟨u, hu, hu'⟩ := hh.exit_bot y hy
        exact ⟨min u 0, min_rec' (fun z ↦ z ∈ D) hu h0, fun v hv hle ↦
          (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hτ
            (hle.trans (min_le_right _ _)))).trans_lt (hu' v hv (hle.trans (min_le_left _ _)))⟩
      exit_top := fun y hy ↦ by
        obtain ⟨u, hu, hu'⟩ := hh.exit_top y hy
        exact ⟨max u 0, max_rec' (fun z ↦ z ∈ D) hu h0, fun v hv hle ↦
          (hu' v hv ((le_max_left _ _).trans hle)).trans_le
            (le_add_of_nonneg_right (mul_nonneg hτ ((le_max_right _ _).trans hle)))⟩ }

end IsPairProfile

end TangleGeneral
