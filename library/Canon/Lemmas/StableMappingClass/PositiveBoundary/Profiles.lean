import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial profiles of the surgery on a disc

The heights of the sheets of the surgery are functions of the squared radius `σ`.  On the disc the
main sheet dips to `-∞` at a growing radius `ρ` up to `2`; a trough over `(1, 3)` comes down from
`+∞` and splits at `2` into two cylinders; the inner one is joined to the main sheet, which then
rises to `+∞` at `1`.  No profile has a maximum inside its domain.

## Main definitions

* `StableMappingClass.PositiveBoundary.Profile.dip`, `trough`, `join`.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace StableMappingClass.PositiveBoundary.Profile

/-- The clamping of a real number to the unit interval. -/
def clamp (x : ℝ) : ℝ := max 0 (min 1 x)

/-- The cutoff of the dip: one up to `2`, zero from `3`. -/
def cut (σ : ℝ) : ℝ := Real.smoothTransition (3 - σ)

/-- The cutoff of flattening: one up to `3`, zero from `4`. -/
def flat (σ : ℝ) : ℝ := Real.smoothTransition (4 - σ)

/-- The spike: falls from `+∞` at `1` to zero from `2` on. -/
def spike (σ : ℝ) : ℝ := Real.smoothTransition (2 - σ) / (σ - 1)

/-- The symmetric well with poles at `1` and `3`. -/
def well (σ : ℝ) : ℝ := 2 / (1 - (σ - 2) ^ 2)

/-- The profile of the main sheet while it dips. -/
def dip (θ ρ σ : ℝ) : ℝ := θ * cut σ / (σ - ρ) ^ 2

/-- The profile of the trough at stage `b`: from `+∞` at `0` to two cylinders at `1`. -/
def trough (b σ : ℝ) : ℝ := (1 - b) / b + well σ - b / (1 - b + (σ - 2) ^ 2)

/-- The profile of the main sheet and the inner cylinder while they are joined. -/
def join (c k σ : ℝ) : ℝ :=
  (if σ < 2 then (1 - c) * well σ + c * spike σ else spike σ) -
    (1 - k) * cut σ / (k + (σ - 2) ^ 2)

/-- Clamping is continuous. -/
theorem continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Clamped values lie in the unit interval. -/
theorem clamp_mem (x : ℝ) : clamp x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Clamping a number at most zero gives zero. -/
theorem clamp_of_nonpos {x : ℝ} (h : x ≤ 0) : clamp x = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

/-- Clamping a number at least one gives one. -/
theorem clamp_of_one_le {x : ℝ} (h : 1 ≤ x) : clamp x = 1 := by
  rw [clamp, min_eq_left h, max_eq_right zero_le_one]

/-- The dip cutoff is smooth. -/
theorem contDiff_cut : ContDiff ℝ ∞ cut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- The flattening cutoff is smooth. -/
theorem contDiff_flat : ContDiff ℝ ∞ flat :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- The spike is smooth off `1`. -/
theorem contDiffAt_spike {σ : ℝ} (h : σ ≠ 1) : ContDiffAt ℝ ∞ spike σ :=
  ((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).contDiffAt).div
    (contDiffAt_id.sub contDiffAt_const) (sub_ne_zero.2 h)

/-- The well is smooth between its poles. -/
theorem contDiffAt_well {σ : ℝ} (h : 1 < σ) (h' : σ < 3) : ContDiffAt ℝ ∞ well σ :=
  contDiffAt_const.div (contDiffAt_const.sub ((contDiffAt_id.sub contDiffAt_const).pow 2))
    (ne_of_gt (by nlinarith))

/-- The dip cutoff decreases. -/
theorem antitone_cut : Antitone cut := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

/-- Up to `2` the dip cutoff is one. -/
theorem cut_of_le {σ : ℝ} (h : σ ≤ 2) : cut σ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- From `3` on the dip cutoff is zero. -/
theorem cut_of_ge {σ : ℝ} (h : 3 ≤ σ) : cut σ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The dip cutoff is nonnegative. -/
theorem cut_nonneg (σ : ℝ) : 0 ≤ cut σ := Real.smoothTransition.nonneg _

/-- Up to `3` flattening is complete. -/
theorem flat_of_le {σ : ℝ} (h : σ ≤ 3) : flat σ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- From `4` on nothing is flattened. -/
theorem flat_of_ge {σ : ℝ} (h : 4 ≤ σ) : flat σ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The flattening cutoff lies in the unit interval. -/
theorem flat_mem (σ : ℝ) : flat σ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- From `2` on the spike is zero. -/
theorem spike_of_ge {σ : ℝ} (h : 2 ≤ σ) : spike σ = 0 := by
  rw [spike, Real.smoothTransition.zero_of_nonpos (by linarith), zero_div]

/-- The spike is nonnegative beyond `1`. -/
theorem spike_nonneg {σ : ℝ} (h : 1 < σ) : 0 ≤ spike σ :=
  div_nonneg (Real.smoothTransition.nonneg _) (by linarith)

/-- The spike decreases beyond `1`. -/
theorem antitoneOn_spike : AntitoneOn spike (Ioi 1) := fun x hx y _ hxy => by
  refine div_le_div₀ (Real.smoothTransition.nonneg _) ?_ (sub_pos.2 hx) (by linarith)
  exact Real.smoothTransition.monotone (by linarith)

/-- The well increases away from `2`. -/
theorem well_le {x y : ℝ} (hy : (y - 2) ^ 2 < 1) (h : (x - 2) ^ 2 ≤ (y - 2) ^ 2) :
    well x ≤ well y :=
  div_le_div_of_nonneg_left zero_le_two (sub_pos.2 hy) (by linarith)

/-- The well is positive between its poles. -/
theorem well_pos {σ : ℝ} (h : 1 < σ) (h' : σ < 3) : 0 < well σ :=
  div_pos two_pos (by nlinarith)

/-- The dip is nonnegative. -/
theorem dip_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (ρ σ : ℝ) : 0 ≤ dip θ ρ σ :=
  div_nonneg (mul_nonneg hθ (cut_nonneg σ)) (sq_nonneg _)

/-- The dip is deepest inside. -/
theorem dip_le {θ ρ x y : ℝ} (hθ : 0 ≤ θ) (hx : ρ < x) (h : x ≤ y) : dip θ ρ y ≤ dip θ ρ x :=
  div_le_div₀ (mul_nonneg hθ (cut_nonneg x)) (mul_le_mul_of_nonneg_left (antitone_cut h) hθ)
    (pow_pos (sub_pos.2 hx) 2) (pow_le_pow_left₀ (by linarith) (by linarith) 2)

/-- The trough rises away from `2`. -/
theorem trough_le {b x y : ℝ} (hb : 0 ≤ b) (hden : 0 < 1 - b + (x - 2) ^ 2)
    (hy : (y - 2) ^ 2 < 1) (h : (x - 2) ^ 2 ≤ (y - 2) ^ 2) : trough b x ≤ trough b y := by
  have := well_le hy h
  have : b / (1 - b + (y - 2) ^ 2) ≤ b / (1 - b + (x - 2) ^ 2) :=
    div_le_div_of_nonneg_left hb hden (by linarith)
  simp only [trough]
  linarith

/-- From `2` on joining leaves only the dip. -/
theorem join_of_ge {c k σ : ℝ} (h : 2 ≤ σ) :
    join c k σ = -((1 - k) * cut σ / (k + (σ - 2) ^ 2)) := by
  rw [join, if_neg (not_lt.2 h), spike_of_ge h, zero_sub]

/-- From `2` on the joined profile is at most zero. -/
theorem join_nonpos {c k σ : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) (hσ : 2 ≤ σ) : join c k σ ≤ 0 := by
  rw [join_of_ge hσ, neg_nonpos]
  exact div_nonneg (mul_nonneg (sub_nonneg.2 hk.2) (cut_nonneg σ))
    (add_nonneg hk.1 (sq_nonneg _))

/-- Beyond `2` the joined profile rises. -/
theorem join_le_of_ge {c k x y : ℝ} (hk : k ≤ 1) (hden : 0 < k + (x - 2) ^ 2) (hx : 2 ≤ x)
    (h : x ≤ y) : join c k x ≤ join c k y := by
  rw [join_of_ge hx, join_of_ge (hx.trans h)]
  refine neg_le_neg (div_le_div₀ (mul_nonneg (by linarith) (cut_nonneg _))
    (mul_le_mul_of_nonneg_left (antitone_cut h) (by linarith)) hden ?_)
  nlinarith

/-- Up to `2` the joined profile falls. -/
theorem join_le_of_le {c k x y : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hc' : 0 < k → c = 1)
    (hk : k ∈ Icc (0 : ℝ) 1) (hden : 0 < k + (y - 2) ^ 2) (hx : 1 < x) (h : x ≤ y) (hy : y ≤ 2) :
    join c k y ≤ join c k x := by
  have hd : (1 - k) * cut x / (k + (x - 2) ^ 2) ≤ (1 - k) * cut y / (k + (y - 2) ^ 2) := by
    rw [cut_of_le (h.trans hy), cut_of_le hy]
    exact div_le_div_of_nonneg_left (mul_nonneg (by linarith [hk.2]) zero_le_one) hden
      (by nlinarith)
  have hs : spike y ≤ spike x := antitoneOn_spike hx (hx.trans_le h) h
  rcases hy.lt_or_eq with hy' | rfl
  · simp only [join, if_pos hy', if_pos (h.trans_lt hy')]
    have hw : well y ≤ well x := well_le (by nlinarith) (by nlinarith)
    have := mul_le_mul_of_nonneg_left hw (sub_nonneg.2 hc.2)
    have := mul_le_mul_of_nonneg_left hs hc.1
    linarith
  · have hk0 : 0 < k := by
      simp only [sub_self] at hden
      linarith
    simp only [join, hc' hk0, sub_self, zero_mul, zero_add, one_mul, ite_self]
    linarith

/-- Up to `2` the joined profile is above the pit. -/
theorem spike_le_join {c k σ : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hσ : 1 < σ) (hσ' : σ < 2) :
    min (well σ) (spike σ) - (1 - k) / (k + (σ - 2) ^ 2) ≤ join c k σ := by
  rw [join, if_pos hσ', cut_of_le hσ'.le, mul_one]
  have := min_le_left (well σ) (spike σ)
  have := min_le_right (well σ) (spike σ)
  nlinarith [hc.1, hc.2]

/-- At the inner end of `(1, 3)` the well and the spike tend to infinity. -/
theorem tendsto_min_well_spike :
    Tendsto (fun σ => min (well σ) (spike σ)) (𝓝[>] (1 : ℝ)) atTop := by
  have h₀ : Tendsto (fun σ : ℝ => σ - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
        ⟨((continuous_id.sub continuous_const).tendsto' 1 0 (sub_self _)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun σ (hσ : 1 < σ) =>
          show 0 < σ - 1 from sub_pos.2 hσ⟩
  have h : Tendsto (fun σ : ℝ => 1 / 2 * (σ - 1)⁻¹) (𝓝[>] (1 : ℝ)) atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp h₀)
  refine tendsto_atTop_mono' _ ?_ h
  have hev : ∀ᶠ σ in 𝓝[>] (1 : ℝ), 1 < σ ∧ σ < 2 ∧ 1 / 2 < Real.smoothTransition (2 - σ) :=
    (eventually_nhdsWithin_of_forall fun σ hσ => hσ).and (eventually_nhdsWithin_of_eventually_nhds
      ((gt_mem_nhds (by norm_num)).and ((Real.smoothTransition.continuous.comp
        (continuous_const.sub continuous_id)).continuousAt.eventually (lt_mem_nhds (by
          simp [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - 1 by norm_num)]
          norm_num)))))
  filter_upwards [hev] with σ hσ
  obtain ⟨h₁, h₂, h₃⟩ := hσ
  refine le_min ?_ ?_
  · rw [well, ← div_eq_mul_inv, div_le_div_iff₀ (sub_pos.2 h₁) (by nlinarith)]
    nlinarith
  · rw [spike, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right h₃.le (sub_pos.2 h₁).le

end StableMappingClass.PositiveBoundary.Profile
