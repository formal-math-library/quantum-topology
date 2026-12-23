/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.ArmChart
import Canon.Lemmas.Surface.StandardModel

/-!
# The plus chart of the standard surface

The standard surface of genus `g ≥ 2` is `z² = profile g x y`.  Between the holes `0` and `1`
lie the neck (the strip `|x - x₀| < 1 / (3 g)`, `x₀ = -1 + 2 / g`, which crosses the whole
surface) and the bridge (the strip `|y| < 1 / (6 g)`, `|x - x₀| < 1 / g`, which joins the two
holes).  This file constructs one chart `plusChart g` of three-space on the union of the two
slabs over these strips in which the function `defect g` cutting out the surface becomes a
positive weight times `X² + Y² + w² - 4`: in the chart the surface is the round sphere of radius
`2`, the neck is the band `|X| < 1 / (3 g)` and the bridge the band `|Y| < 1 / (6 g)`.  Rotations
about the `X`-axis and about the `Y`-axis then give the two disc twists of a neighbourhood of the
handlebody, and both preserve the function `defect g / plusWeight g` exactly.

## Main definitions and statements

* `Surface.StandardModel.neckArm`, `Surface.StandardModel.bridgeArm`: the neck and the bridge as
  arms (`QuantumRep.InfiniteImage.Arm`).
* `Surface.StandardModel.plusChart`, `plusChartSymm`, `plusWeight`, `neckSlab`, `bridgeSlab`,
  `neckImage`, `bridgeImage`.
* `contDiffOn_plusChart`, `injOn_plusChart`, `image_plusChart_neckSlab`,
  `image_plusChart_bridgeSlab`, `contDiffOn_plusChartSymm`: the chart is a diffeomorphism from
  the union of the slabs onto the union of their images.
* `defect_eq_plusWeight_mul`: `defect g q = plusWeight g q * (X² + Y² + w² - 4)`.
-/

open scoped ContDiff Topology

open Set QuantumRep.InfiniteImage

noncomputable section

namespace Surface.StandardModel

/-- The first coordinate `x₀ = -1 + 2 / g` of the midpoint between the holes `0` and `1`. -/
def neckCentre (g : ℕ) : ℝ := -1 + 2 / g

/-- For `g ≥ 2` the number `1 / g` lies in `(0, 1 / 2]`. -/
theorem one_div_nat_mem {g : ℕ} (hg : 2 ≤ g) : 0 < (1 : ℝ) / g ∧ (1 : ℝ) / g ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have h0 : (0 : ℝ) < g := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ h0 (by norm_num)]
  linarith

/-- On the neck strip `1 - u²` is larger than `(1 / (3 g))²`. -/
theorem neck_sq_lt {δ u : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hu : u ∈ Ioo (-1 + 2 * δ - δ / 3) (-1 + 2 * δ + δ / 3)) : (δ / 3) ^ 2 < 1 - u ^ 2 := by
  obtain ⟨h1, h2⟩ := hu
  have h3 : 0 < (1 + u - 5 / 3 * δ) * (1 - u - 5 / 6) := mul_pos (by linarith) (by linarith)
  have h4 : 0 < δ * (1 - u - 5 / 6) := mul_pos hδ (by linarith)
  nlinarith

/-- On the neck strip every hole factor is positive. -/
theorem neck_hole_pos {δ u v : ℝ} (hδ : 0 < δ)
    (hu : u ∈ Ioo (-1 + 2 * δ - δ / 3) (-1 + 2 * δ + δ / 3)) (i : ℕ) :
    0 < (u - (-1 + (2 * (i : ℝ) + 1) * δ)) ^ 2 + v ^ 2 - (δ / 3) ^ 2 := by
  obtain ⟨h1, h2⟩ := hu
  have hv := sq_nonneg v
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    have h3 : 2 / 3 * δ < u - (-1 + (2 * ((0 : ℕ) : ℝ) + 1) * δ) := by
      push_cast
      linarith
    nlinarith
  · have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have h3 : 2 / 3 * δ < (-1 + (2 * (i : ℝ) + 1) * δ) - u := by nlinarith
    nlinarith

/-- The neck strip in terms of `δ = 1 / g`. -/
theorem mem_neck_iff {g : ℕ} {u : ℝ} :
    u ∈ Ioo (neckCentre g - 1 / (3 * g)) (neckCentre g + 1 / (3 * g)) ↔
      u ∈ Ioo (-1 + 2 * ((1 : ℝ) / g) - (1 : ℝ) / g / 3)
        (-1 + 2 * ((1 : ℝ) / g) + (1 : ℝ) / g / 3) := by
  have e1 : neckCentre g - 1 / (3 * g) = -1 + 2 * ((1 : ℝ) / g) - (1 : ℝ) / g / 3 := by
    rw [neckCentre]
    ring
  have e2 : neckCentre g + 1 / (3 * g) = -1 + 2 * ((1 : ℝ) / g) + (1 : ℝ) / g / 3 := by
    rw [neckCentre]
    ring
  rw [e1, e2]

/-- On the neck strip `1 - u²` is positive. -/
theorem neck_one_sub_sq_pos {g : ℕ} (hg : 2 ≤ g) {u : ℝ}
    (hu : u ∈ Ioo (neckCentre g - 1 / (3 * g)) (neckCentre g + 1 / (3 * g))) :
    ((1 : ℝ) / (3 * g)) ^ 2 < 1 - u ^ 2 := by
  have h := neck_sq_lt (one_div_nat_mem hg).1 (one_div_nat_mem hg).2 (mem_neck_iff.1 hu)
  have e : (1 : ℝ) / (3 * g) = (1 : ℝ) / g / 3 := by ring
  rw [e]
  exact h

/-- On the neck strip `4 - (u - x₀)²` is at least `1`. -/
theorem neck_one_le {g : ℕ} (hg : 2 ≤ g) {u : ℝ}
    (hu : u ∈ Ioo (neckCentre g - 1 / (3 * g)) (neckCentre g + 1 / (3 * g))) :
    1 ≤ 4 - (u - neckCentre g) ^ 2 := by
  obtain ⟨h0, h1⟩ := one_div_nat_mem hg
  have e : (1 : ℝ) / (3 * g) = (1 : ℝ) / g / 3 := by ring
  rw [e] at hu
  obtain ⟨h2, h3⟩ := hu
  have h4 : |u - neckCentre g| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have h5 : (u - neckCentre g) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) h4
  linarith

/-- **The neck as an arm**: over the strip `|x - x₀| < 1 / (3 g)`, `|y| < m` the profile is
`(1 - x² - y²)` times the product of the hole factors, which is positive there.  The chart of
this arm stretches the width `√(1 - x²)` of the surface to `√(4 - (x - x₀)²)`. -/
def neckArm (g : ℕ) (hg : 2 ≤ g) (m : ℝ) (hm : 1 < m) : Arm where
  lo := neckCentre g - 1 / (3 * g)
  hi := neckCentre g + 1 / (3 * g)
  vmax := m
  v₂ := 1 / (3 * g)
  half u := √(1 - u ^ 2)
  gap u := √(4 - (u - neckCentre g) ^ 2) - √(1 - u ^ 2)
  step := armStep (1 / (6 * g)) (1 / (3 * g))
  factor u v := ∏ i : Fin g, hole g i u v
  fn u v := profile g u v
  v₂_lt_half u hu := by
    have h := neck_one_sub_sq_pos hg hu
    exact Real.lt_sqrt_of_sq_lt h
  half_lt_vmax u hu := by
    have h1 : √(1 - u ^ 2) ≤ √1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
    rw [Real.sqrt_one] at h1
    linarith
  gap_nonneg u hu := by
    have h1 : √(1 - u ^ 2) ≤ √(4 - (u - neckCentre g) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u, neck_one_le hg hu])
    linarith
  contDiffOn_half := by
    refine ContDiffOn.sqrt (by fun_prop) fun u hu => ?_
    have h := neck_one_sub_sq_pos hg hu
    have h2 : (0 : ℝ) ≤ ((1 : ℝ) / (3 * g)) ^ 2 := sq_nonneg _
    linarith
  contDiffOn_gap := by
    refine ContDiffOn.sub (ContDiffOn.sqrt (by fun_prop) fun u hu => ?_)
      (ContDiffOn.sqrt (by fun_prop) fun u hu => ?_)
    · have h := neck_one_le hg hu
      linarith
    · have h := neck_one_sub_sq_pos hg hu
      have h2 : (0 : ℝ) ≤ ((1 : ℝ) / (3 * g)) ^ 2 := sq_nonneg _
      linarith
  contDiff_step := contDiff_armStep _ _
  monotone_step := by
    obtain ⟨h0, -⟩ := one_div_nat_mem hg
    refine monotone_armStep ?_
    have e1 : (1 : ℝ) / (6 * g) = (1 : ℝ) / g / 6 := by ring
    have e2 : (1 : ℝ) / (3 * g) = (1 : ℝ) / g / 3 := by ring
    rw [e1, e2]
    linarith
  step_of_ge v hv := by
    obtain ⟨h0, -⟩ := one_div_nat_mem hg
    have e1 : (1 : ℝ) / (6 * g) = (1 : ℝ) / g / 6 := by ring
    have e2 : (1 : ℝ) / (3 * g) = (1 : ℝ) / g / 3 := by ring
    exact armStep_of_ge (by rw [e1]; linarith) (by rw [e1, e2]; linarith) hv
  step_of_le v hv := by
    obtain ⟨h0, -⟩ := one_div_nat_mem hg
    have e1 : (1 : ℝ) / (6 * g) = (1 : ℝ) / g / 6 := by ring
    have e2 : (1 : ℝ) / (3 * g) = (1 : ℝ) / g / 3 := by ring
    exact armStep_of_le (by rw [e1]; linarith) (by rw [e1, e2]; linarith) hv
  contDiffOn_factor := by
    unfold hole
    exact ContDiff.contDiffOn (by fun_prop)
  factor_pos u hu v _ := by
    refine Finset.prod_pos fun i _ => ?_
    have h := neck_hole_pos (v := v) (one_div_nat_mem hg).1 (mem_neck_iff.1 hu) i
    have e : hole g i u v =
        (u - (-1 + (2 * ((i : ℕ) : ℝ) + 1) * ((1 : ℝ) / g))) ^ 2 + v ^ 2 -
          ((1 : ℝ) / g / 3) ^ 2 := by
      rw [hole]
      ring
    rw [e]
    exact h
  fn_eq u hu v _ := by
    have h := neck_one_sub_sq_pos hg hu
    have h2 : (0 : ℝ) ≤ ((1 : ℝ) / (3 * g)) ^ 2 := sq_nonneg _
    rw [profile_eq, Real.sq_sqrt (by linarith)]

/-- A product over `Fin g`, `g ≥ 2`, split into the factors `0`, `1` and the others. -/
theorem prod_fin_eq_mul {g : ℕ} (hg : 2 ≤ g) (f : Fin g → ℝ) :
    ∏ i, f i = f ⟨0, by omega⟩ * f ⟨1, by omega⟩ *
      ∏ i ∈ Finset.univ.filter (fun i : Fin g => 2 ≤ (i : ℕ)), f i := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin g => 2 ≤ (i : ℕ))]
  have h : Finset.univ.filter (fun i : Fin g => ¬ 2 ≤ (i : ℕ)) =
      {(⟨0, by omega⟩ : Fin g), (⟨1, by omega⟩ : Fin g)} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [h, Finset.prod_pair (by simp [Fin.ext_iff])]
  ring

/-- On the bridge strip the radicand of `s = √((1 / (3 g))² - u²)` is positive and `s` is
between `δ / 4` and `δ / 3`, where `δ = 1 / g`. -/
theorem bridge_sqrt_bounds {δ u : ℝ} (hδ : 0 < δ) (hu : u ∈ Ioo (-(δ / 6)) (δ / 6)) :
    0 < (δ / 3) ^ 2 - u ^ 2 ∧ δ / 4 < √((δ / 3) ^ 2 - u ^ 2) ∧
      √((δ / 3) ^ 2 - u ^ 2) ≤ δ / 3 := by
  obtain ⟨h1, h2⟩ := hu
  have h3 : u ^ 2 < (δ / 6) ^ 2 := by nlinarith
  refine ⟨by nlinarith, ?_, ?_⟩
  · exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  · rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg u]

/-- On the bridge strip the first coordinate `x₀ + v` has absolute value less than `1 - δ`. -/
theorem bridge_one_sub_pos {δ u v : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hu : u ∈ Ioo (-(δ / 6)) (δ / 6)) (hv : v ∈ Ioo (-δ) δ) :
    0 < 1 - (-1 + 2 * δ + v) ^ 2 - u ^ 2 := by
  obtain ⟨h1, h2⟩ := hu
  obtain ⟨h3, h4⟩ := hv
  have h5 : u ^ 2 < (δ / 6) ^ 2 := by nlinarith
  have h6 : 0 < (1 - δ - (-1 + 2 * δ + v)) * (1 - δ + (-1 + 2 * δ + v)) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

/-- On the bridge strip the factors of the holes `i ≥ 2` are positive. -/
theorem bridge_hole_pos {δ u v : ℝ} (hδ : 0 < δ) (hv : v ∈ Ioo (-δ) δ) {i : ℕ} (hi : 2 ≤ i) :
    0 < (-1 + 2 * δ + v - (-1 + (2 * (i : ℝ) + 1) * δ)) ^ 2 + u ^ 2 - (δ / 3) ^ 2 := by
  obtain ⟨h3, h4⟩ := hv
  have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have h5 : 2 * δ < (-1 + (2 * (i : ℝ) + 1) * δ) - (-1 + 2 * δ + v) := by nlinarith
  nlinarith [sq_nonneg u]

/-- The square root `s (u) = √((1 / (3 g))² - u²)`: half of the width of the holes `0` and `1`
at height `u`. -/
def bridgeRoot (g : ℕ) (u : ℝ) : ℝ := √((1 / (3 * (g : ℝ))) ^ 2 - u ^ 2)

/-- The bridge strip in terms of `δ = 1 / g`. -/
theorem mem_bridge_iff {g : ℕ} {u : ℝ} :
    u ∈ Ioo (-(1 / (6 * (g : ℝ)))) (1 / (6 * (g : ℝ))) ↔
      u ∈ Ioo (-((1 : ℝ) / g / 6)) ((1 : ℝ) / g / 6) := by
  have e : (1 : ℝ) / (6 * g) = (1 : ℝ) / g / 6 := by ring
  rw [e]

/-- Bounds for `bridgeRoot` on the bridge strip. -/
theorem bridgeRoot_bounds {g : ℕ} (hg : 2 ≤ g) {u : ℝ}
    (hu : u ∈ Ioo (-(1 / (6 * (g : ℝ)))) (1 / (6 * (g : ℝ)))) :
    0 < (1 / (3 * (g : ℝ))) ^ 2 - u ^ 2 ∧ (1 : ℝ) / g / 4 < bridgeRoot g u ∧
      bridgeRoot g u ≤ (1 : ℝ) / g / 3 := by
  have h := bridge_sqrt_bounds (one_div_nat_mem hg).1 (mem_bridge_iff.1 hu)
  have e : (1 : ℝ) / (3 * g) = (1 : ℝ) / g / 3 := by ring
  rw [bridgeRoot, e]
  exact h

/-- `bridgeRoot` is smooth on the bridge strip. -/
theorem contDiffOn_bridgeRoot {g : ℕ} (hg : 2 ≤ g) :
    ContDiffOn ℝ ∞ (bridgeRoot g) (Ioo (-(1 / (6 * (g : ℝ)))) (1 / (6 * (g : ℝ)))) :=
  ContDiffOn.sqrt (by fun_prop) fun _ hu => (bridgeRoot_bounds hg hu).1.ne'

/-- **The bridge as an arm**, with the axis coordinate `u = y` and the fibre coordinate
`v = x - x₀`: over the strip `|y| < 1 / (6 g)`, `|x - x₀| < 1 / g` the profile is
`(R² - (x - x₀)²)` times a positive factor, where `R = 1 / g - √((1 / (3 g))² - y²)` is the
half-width of the bridge at height `y`.  The chart of this arm stretches the half-width `R` to
`√(4 - y²)`. -/
def bridgeArm (g : ℕ) (hg : 2 ≤ g) : Arm where
  lo := -(1 / (6 * (g : ℝ)))
  hi := 1 / (6 * (g : ℝ))
  vmax := 1 / g
  v₂ := 1 / (2 * g)
  half u := 1 / g - bridgeRoot g u
  gap u := √(4 - u ^ 2) - (1 / g - bridgeRoot g u)
  step := armStep (1 / (3 * g)) (1 / (2 * g))
  factor u v := (1 - (neckCentre g + v) ^ 2 - u ^ 2) * (v + 1 / g + bridgeRoot g u) *
    (1 / g + bridgeRoot g u - v) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin g => 2 ≤ (i : ℕ)), hole g i (neckCentre g + v) u
  fn u v := profile g (neckCentre g + v) u
  v₂_lt_half u hu := by
    obtain ⟨h0, -⟩ := one_div_nat_mem hg
    obtain ⟨-, -, h3⟩ := bridgeRoot_bounds hg hu
    have e : (1 : ℝ) / (2 * g) = (1 : ℝ) / g / 2 := by ring
    rw [e]
    linarith
  half_lt_vmax u hu := by
    obtain ⟨h0, -⟩ := one_div_nat_mem hg
    obtain ⟨-, h2, -⟩ := bridgeRoot_bounds hg hu
    linarith
  gap_nonneg u hu := by
    obtain ⟨h0, h1⟩ := one_div_nat_mem hg
    obtain ⟨-, h2, -⟩ := bridgeRoot_bounds hg hu
    have hu' := mem_bridge_iff.1 hu
    have h3 : u ^ 2 ≤ 1 := by
      have : |u| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hu'.1, hu'.2]
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) this
    have h4 : (1 : ℝ) ≤ √(4 - u ^ 2) := by
      rw [Real.le_sqrt' (by norm_num)]
      linarith
    linarith
  contDiffOn_half := contDiffOn_const.sub (contDiffOn_bridgeRoot hg)
  contDiffOn_gap := by
    refine ContDiffOn.sub (ContDiffOn.sqrt (by fun_prop) fun u hu => ?_)
      (contDiffOn_const.sub (contDiffOn_bridgeRoot hg))
    obtain ⟨h0, h1⟩ := one_div_nat_mem hg
    have hu' := mem_bridge_iff.1 hu
    have h3 : u ^ 2 ≤ 1 := by
      have : |u| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hu'.1, hu'.2]
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) this
    linarith
  contDiff_step := contDiff_armStep _ _
  monotone_step := by
    obtain ⟨h0, -⟩ := one_div_nat_mem hg
    refine monotone_armStep ?_
    have e1 : (1 : ℝ) / (3 * g) = (1 : ℝ) / g / 3 := by ring
    have e2 : (1 : ℝ) / (2 * g) = (1 : ℝ) / g / 2 := by ring
    rw [e1, e2]
    linarith
  step_of_ge v hv := by
    obtain ⟨h0, -⟩ := one_div_nat_mem hg
    have e1 : (1 : ℝ) / (3 * g) = (1 : ℝ) / g / 3 := by ring
    have e2 : (1 : ℝ) / (2 * g) = (1 : ℝ) / g / 2 := by ring
    exact armStep_of_ge (by rw [e1]; linarith) (by rw [e1, e2]; linarith) hv
  step_of_le v hv := by
    obtain ⟨h0, -⟩ := one_div_nat_mem hg
    have e1 : (1 : ℝ) / (3 * g) = (1 : ℝ) / g / 3 := by ring
    have e2 : (1 : ℝ) / (2 * g) = (1 : ℝ) / g / 2 := by ring
    exact armStep_of_le (by rw [e1]; linarith) (by rw [e1, e2]; linarith) hv
  contDiffOn_factor := by
    have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => bridgeRoot g p.1)
        (Ioo (-(1 / (6 * (g : ℝ)))) (1 / (6 * (g : ℝ))) ×ˢ Ioo (-((1 : ℝ) / g)) (1 / g)) :=
      (contDiffOn_bridgeRoot hg).comp contDiffOn_fst fun p hp => hp.1
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 1 - (neckCentre g + p.2) ^ 2 - p.1 ^ 2) := by
      fun_prop
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.2 + (1 : ℝ) / g) := by fun_prop
    have h3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (1 : ℝ) / g) := contDiff_const
    have h4 : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
        ∏ i ∈ Finset.univ.filter (fun i : Fin g => 2 ≤ (i : ℕ)),
          hole g i (neckCentre g + p.2) p.1) := by
      unfold hole
      fun_prop
    exact ((h1.contDiffOn.mul (h2.contDiffOn.add hs)).mul
      ((h3.contDiffOn.add hs).sub contDiffOn_snd)).mul h4.contDiffOn
  factor_pos u hu v hv := by
    obtain ⟨h0, h1⟩ := one_div_nat_mem hg
    obtain ⟨-, h2, -⟩ := bridgeRoot_bounds hg hu
    have hc : neckCentre g = -1 + 2 * ((1 : ℝ) / g) := by
      rw [neckCentre]
      ring
    refine mul_pos (mul_pos (mul_pos ?_ ?_) ?_) (Finset.prod_pos fun i hi => ?_)
    · rw [hc]
      exact bridge_one_sub_pos h0 h1 (mem_bridge_iff.1 hu) hv
    · linarith [hv.1]
    · linarith [hv.2]
    · have hi2 : 2 ≤ (i : ℕ) := (Finset.mem_filter.1 hi).2
      have h := bridge_hole_pos (u := u) h0 hv hi2
      have e : hole g i (neckCentre g + v) u =
          (-1 + 2 * ((1 : ℝ) / g) + v - (-1 + (2 * ((i : ℕ) : ℝ) + 1) * ((1 : ℝ) / g))) ^ 2 +
            u ^ 2 - ((1 : ℝ) / g / 3) ^ 2 := by
        rw [hole, hc]
        ring
      rw [e]
      exact h
  fn_eq u hu v hv := by
    obtain ⟨h1, -, -⟩ := bridgeRoot_bounds hg hu
    have hs : bridgeRoot g u ^ 2 = (1 / (3 * (g : ℝ))) ^ 2 - u ^ 2 := Real.sq_sqrt h1.le
    have h0 : hole g ⟨0, by omega⟩ (neckCentre g + v) u =
        (v + 1 / g) ^ 2 + u ^ 2 - (1 / (3 * (g : ℝ))) ^ 2 := by
      rw [hole, neckCentre]
      simp only [Nat.cast_zero]
      ring
    have h1' : hole g ⟨1, by omega⟩ (neckCentre g + v) u =
        (v - 1 / g) ^ 2 + u ^ 2 - (1 / (3 * (g : ℝ))) ^ 2 := by
      rw [hole, neckCentre]
      simp only [Nat.cast_one]
      ring
    rw [profile_eq, prod_fin_eq_mul hg, h0, h1']
    linear_combination ((1 - (neckCentre g + v) ^ 2 - u ^ 2) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin g => 2 ≤ (i : ℕ)),
        hole g i (neckCentre g + v) u) *
      ((v + 1 / g) ^ 2 + (v - 1 / g) ^ 2 - bridgeRoot g u ^ 2 - (1 / (3 * (g : ℝ))) ^ 2 +
        u ^ 2)) * hs

/-- The chart of the neck arm does not depend on the bound `m` of the fibre coordinate. -/
theorem neckArm_chart (g : ℕ) (hg : 2 ≤ g) (m : ℝ) (hm : 1 < m) :
    (neckArm g hg m hm).chart = (neckArm g hg 2 one_lt_two).chart := rfl

/-- The weight of the neck arm does not depend on the bound `m` of the fibre coordinate. -/
theorem neckArm_weight (g : ℕ) (hg : 2 ≤ g) (m : ℝ) (hm : 1 < m) :
    (neckArm g hg m hm).weight = (neckArm g hg 2 one_lt_two).weight := rfl

/-- The square of the radius of the neck arm in the chart. -/
theorem neckArm_radius_sq {g : ℕ} (hg : 2 ≤ g) {m : ℝ} (hm : 1 < m) {u : ℝ}
    (hu : u ∈ Ioo (neckCentre g - 1 / (3 * g)) (neckCentre g + 1 / (3 * g))) :
    (neckArm g hg m hm).radius u ^ 2 = 4 - (u - neckCentre g) ^ 2 := by
  have h := neck_one_le hg hu
  change (√(1 - u ^ 2) + (√(4 - (u - neckCentre g) ^ 2) - √(1 - u ^ 2))) ^ 2 = _
  rw [add_sub_cancel, Real.sq_sqrt (by linarith)]

/-- The square of the radius of the bridge arm in the chart. -/
theorem bridgeArm_radius_sq {g : ℕ} (hg : 2 ≤ g) {u : ℝ}
    (hu : u ∈ Ioo (-(1 / (6 * (g : ℝ)))) (1 / (6 * (g : ℝ)))) :
    (bridgeArm g hg).radius u ^ 2 = 4 - u ^ 2 := by
  obtain ⟨h0, h1⟩ := one_div_nat_mem hg
  have hu' := mem_bridge_iff.1 hu
  have h3 : u ^ 2 ≤ 1 := by
    have : |u| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hu'.1, hu'.2]
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) this
  change (1 / (g : ℝ) - bridgeRoot g u + (√(4 - u ^ 2) - (1 / (g : ℝ) - bridgeRoot g u))) ^ 2 = _
  rw [add_sub_cancel, Real.sq_sqrt (by linarith)]

/-- The slab of three-space over the neck strip `|x - x₀| < 1 / (3 g)`. -/
def neckSlab (g : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | |q 0 - neckCentre g| < 1 / (3 * g)}

/-- The slab of three-space over the bridge strip `|y| < 1 / (6 g)`, `|x - x₀| < 1 / g`. -/
def bridgeSlab (g : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | |q 1| < 1 / (6 * g) ∧ |q 0 - neckCentre g| < 1 / g}

/-- The image of the neck slab in the plus chart: the slab `|X| < 1 / (3 g)`. -/
def neckImage (g : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) := {p | |p 0| < 1 / (3 * g)}

/-- The image of the bridge slab in the plus chart. -/
def bridgeImage (g : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 1| < 1 / (6 * g) ∧ |p 0| < √(4 - p 1 ^ 2) + √((1 / (3 * (g : ℝ))) ^ 2 - p 1 ^ 2)}

/-- The linear map of three-space which exchanges the first two coordinates. -/
def swapCoords : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p 1, p 0, p 2]
      map_add' := fun p q => by
        ext i
        fin_cases i <;> rfl
      map_smul' := fun c p => by
        ext i
        fin_cases i <;> rfl
      invFun := fun p => !₂[p 1, p 0, p 2]
      left_inv := fun p => by
        ext i
        fin_cases i <;> rfl
      right_inv := fun p => by
        ext i
        fin_cases i <;> rfl }

/-- The coordinates of the image of a point under the exchange of the first two coordinates. -/
theorem swapCoords_apply (p : EuclideanSpace ℝ (Fin 3)) : swapCoords p = !₂[p 1, p 0, p 2] := rfl

/-- The exchange of the first two coordinates is an involution. -/
theorem swapCoords_swapCoords (p : EuclideanSpace ℝ (Fin 3)) : swapCoords (swapCoords p) = p := by
  ext i
  fin_cases i <;> rfl

/-- The coordinates `(y, x - x₀, z)` of the bridge arm. -/
def toBridge (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 1, q 0 - neckCentre g, q 2]

/-- The bridge coordinates are the exchange of the first two coordinates followed by a
translation. -/
theorem toBridge_eq (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    toBridge g q = swapCoords q - !₂[0, neckCentre g, 0] := by
  ext i
  fin_cases i
  · change q 1 = q 1 - 0
    rw [sub_zero]
  · rfl
  · change q 2 = q 2 - 0
    rw [sub_zero]

/-- **The plus chart** of the standard surface of genus `g ≥ 2`: on the neck slab it is the chart
of the neck arm, shifted so that the midpoint between the holes `0` and `1` goes to the origin;
elsewhere (in particular on the rest of the bridge slab) it is the chart of the bridge arm in the
coordinates `(y, x - x₀, z)`, with the first two coordinates exchanged back.  (For `g < 2` it is
the identity.) -/
def plusChart (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if hg : 2 ≤ g then
    if |q 0 - neckCentre g| < 1 / (3 * g) then
      (neckArm g hg 2 one_lt_two).chart q - !₂[neckCentre g, 0, 0]
    else swapCoords ((bridgeArm g hg).chart (toBridge g q))
  else q

/-- **The weight of the plus chart**: the function `W` with
`defect g = W * (X² + Y² + w² - 4)` in the chart coordinates.  (For `g < 2` it is `1`.) -/
def plusWeight (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if hg : 2 ≤ g then
    if |q 0 - neckCentre g| < 1 / (3 * g) then (neckArm g hg 2 one_lt_two).weight (q 0) (q 1)
    else (bridgeArm g hg).weight (q 1) (q 0 - neckCentre g)
  else 1

/-- The inverse of the plus chart. -/
def plusChartSymm (g : ℕ) : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  Function.invFunOn (plusChart g) (neckSlab g ∪ bridgeSlab g)

/-- A point of the neck slab lies in the domain of the chart of the neck arm with a large
enough bound of the fibre coordinate. -/
theorem mem_neckArm_dom {g : ℕ} (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckSlab g) {m : ℝ} (hm : 1 < m) (hqm : |q 1| < m) :
    q ∈ (neckArm g hg m hm).dom := by
  have h := abs_lt.1 (show |q 0 - neckCentre g| < 1 / (3 * (g : ℝ)) from hq)
  refine ⟨⟨?_, ?_⟩, abs_lt.1 hqm⟩
  · change neckCentre g - 1 / (3 * (g : ℝ)) < q 0
    linarith [h.1]
  · change q 0 < neckCentre g + 1 / (3 * (g : ℝ))
    linarith [h.2]

/-- The domain of the chart of the neck arm lies in the neck slab. -/
theorem neckArm_dom_subset {g : ℕ} (hg : 2 ≤ g) {m : ℝ} (hm : 1 < m) :
    (neckArm g hg m hm).dom ⊆ neckSlab g := by
  intro q hq
  have h1 : neckCentre g - 1 / (3 * (g : ℝ)) < q 0 := hq.1.1
  have h2 : q 0 < neckCentre g + 1 / (3 * (g : ℝ)) := hq.1.2
  change |q 0 - neckCentre g| < 1 / (3 * (g : ℝ))
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The bridge coordinates map the bridge slab onto the domain of the chart of the bridge
arm. -/
theorem toBridge_mem_dom_iff {g : ℕ} (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)} :
    toBridge g q ∈ (bridgeArm g hg).dom ↔ q ∈ bridgeSlab g := by
  change (q 1 ∈ Ioo (-(1 / (6 * (g : ℝ)))) (1 / (6 * (g : ℝ))) ∧
    q 0 - neckCentre g ∈ Ioo (-(1 / (g : ℝ))) (1 / (g : ℝ))) ↔ _
  change _ ↔ |q 1| < 1 / (6 * (g : ℝ)) ∧ |q 0 - neckCentre g| < 1 / (g : ℝ)
  rw [abs_lt, abs_lt]
  rfl

/-- The neck slab is open. -/
theorem isOpen_neckSlab (g : ℕ) : IsOpen (neckSlab g) :=
  isOpen_lt (continuous_abs.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.sub continuous_const)) continuous_const

/-- The bridge slab is open. -/
theorem isOpen_bridgeSlab (g : ℕ) : IsOpen (bridgeSlab g) :=
  (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)
    continuous_const).inter
  (isOpen_lt (continuous_abs.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.sub continuous_const)) continuous_const)

/-- The plus chart on the neck slab. -/
theorem plusChart_of_mem_neckSlab {g : ℕ} (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckSlab g) :
    plusChart g q = (neckArm g hg 2 one_lt_two).chart q - !₂[neckCentre g, 0, 0] := by
  rw [plusChart, dif_pos hg,
    if_pos (show |q 0 - neckCentre g| < 1 / (3 * (g : ℝ)) from hq)]

/-- The weight of the plus chart on the neck slab. -/
theorem plusWeight_of_mem_neckSlab {g : ℕ} (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckSlab g) :
    plusWeight g q = (neckArm g hg 2 one_lt_two).weight (q 0) (q 1) := by
  rw [plusWeight, dif_pos hg,
    if_pos (show |q 0 - neckCentre g| < 1 / (3 * (g : ℝ)) from hq)]

/-- On the neck strip, for `|y| ≤ 1 / (6 g)`, the chart of the neck arm does not move the fibre
coordinate. -/
theorem neckArm_fibre_of_abs_le {g : ℕ} (hg : 2 ≤ g) {m : ℝ} (hm : 1 < m) (x : ℝ) {y : ℝ}
    (hy : |y| ≤ 1 / (6 * (g : ℝ))) : (neckArm g hg m hm).fibre x y = y := by
  obtain ⟨h0, -⟩ := one_div_nat_mem hg
  have e1 : (1 : ℝ) / (6 * g) = (1 : ℝ) / g / 6 := by ring
  have e2 : (1 : ℝ) / (3 * g) = (1 : ℝ) / g / 3 := by ring
  change y + (neckArm g hg m hm).gap x * armStep (1 / (6 * (g : ℝ))) (1 / (3 * (g : ℝ))) y = y
  rw [armStep_of_abs_le (by rw [e1, e2]; linarith) hy, mul_zero, add_zero]

/-- On the bridge strip, for `|x - x₀| ≤ 1 / (3 g)`, the chart of the bridge arm does not move
the fibre coordinate. -/
theorem bridgeArm_fibre_of_abs_le {g : ℕ} (hg : 2 ≤ g) (y : ℝ) {t : ℝ}
    (ht : |t| ≤ 1 / (3 * (g : ℝ))) : (bridgeArm g hg).fibre y t = t := by
  obtain ⟨h0, -⟩ := one_div_nat_mem hg
  have e1 : (1 : ℝ) / (3 * g) = (1 : ℝ) / g / 3 := by ring
  have e2 : (1 : ℝ) / (2 * g) = (1 : ℝ) / g / 2 := by ring
  change t + (bridgeArm g hg).gap y * armStep (1 / (3 * (g : ℝ))) (1 / (2 * (g : ℝ))) t = t
  rw [armStep_of_abs_le (by rw [e1, e2]; linarith) ht, mul_zero, add_zero]

/-- **The two arms agree on the rectangle**: over `|x - x₀| < 1 / (3 g)`, `|y| < 1 / (6 g)` the
weights of the neck arm and of the bridge arm coincide. -/
theorem neckArm_weight_eq_bridgeArm_weight {g : ℕ} (hg : 2 ≤ g) {x y : ℝ}
    (hx : |x - neckCentre g| < 1 / (3 * (g : ℝ))) (hy : |y| < 1 / (6 * (g : ℝ))) :
    (neckArm g hg 2 one_lt_two).weight x y = (bridgeArm g hg).weight y (x - neckCentre g) := by
  obtain ⟨h0, h1⟩ := one_div_nat_mem hg
  have e1 : (1 : ℝ) / (6 * g) = (1 : ℝ) / g / 6 := by ring
  have e2 : (1 : ℝ) / (3 * g) = (1 : ℝ) / g / 3 := by ring
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  have hxI : x ∈ Ioo (neckCentre g - 1 / (3 * (g : ℝ))) (neckCentre g + 1 / (3 * (g : ℝ))) :=
    ⟨by linarith, by linarith⟩
  have hyI : y ∈ Ioo (-(1 / (6 * (g : ℝ)))) (1 / (6 * (g : ℝ))) := ⟨hy1, hy2⟩
  have hyA : y ∈ Ioo (-(2 : ℝ)) 2 := ⟨by rw [e1] at hy1; linarith, by rw [e1] at hy2; linarith⟩
  have htB : x - neckCentre g ∈ Ioo (-(1 / (g : ℝ))) (1 / (g : ℝ)) :=
    ⟨by rw [e2] at hx1; linarith, by rw [e2] at hx2; linarith⟩
  have hA := Arm.weight_mul (a := neckArm g hg 2 one_lt_two) hxI hyA
  have hB := Arm.weight_mul (a := bridgeArm g hg) hyI htB
  rw [neckArm_radius_sq hg one_lt_two hxI, neckArm_fibre_of_abs_le hg one_lt_two x hy.le] at hA
  rw [bridgeArm_radius_sq hg hyI, bridgeArm_fibre_of_abs_le hg y hx.le] at hB
  have hfn : (bridgeArm g hg).fn y (x - neckCentre g) = (neckArm g hg 2 one_lt_two).fn x y := by
    change profile g (neckCentre g + (x - neckCentre g)) y = profile g x y
    rw [add_sub_cancel]
  have hpos : 0 < 4 - (x - neckCentre g) ^ 2 - y ^ 2 := by
    have h3 : (x - neckCentre g) ^ 2 < 1 := by
      rw [← sq_abs]
      have : |x - neckCentre g| < 1 := by rw [e2] at hx; linarith
      exact pow_lt_one₀ (abs_nonneg _) this (by norm_num)
    have h4 : y ^ 2 < 1 := by
      rw [← sq_abs]
      have : |y| < 1 := by rw [e1] at hy; linarith
      exact pow_lt_one₀ (abs_nonneg _) this (by norm_num)
    linarith
  have h5 : (neckArm g hg 2 one_lt_two).weight x y * (4 - (x - neckCentre g) ^ 2 - y ^ 2) =
      (bridgeArm g hg).weight y (x - neckCentre g) * (4 - (x - neckCentre g) ^ 2 - y ^ 2) := by
    rw [hA, ← hfn, ← hB]
    ring
  exact mul_right_cancel₀ hpos.ne' h5

/-- The plus chart on the bridge slab. -/
theorem plusChart_of_mem_bridgeSlab {g : ℕ} (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ bridgeSlab g) :
    plusChart g q = swapCoords ((bridgeArm g hg).chart (toBridge g q)) := by
  rw [plusChart, dif_pos hg]
  split_ifs with h
  · have hq1 : |q 1| < 1 / (6 * (g : ℝ)) := hq.1
    ext i
    fin_cases i
    · change q 0 - neckCentre g = (bridgeArm g hg).fibre (q 1) (q 0 - neckCentre g)
      rw [bridgeArm_fibre_of_abs_le hg (q 1) h.le]
    · change (neckArm g hg 2 one_lt_two).fibre (q 0) (q 1) - 0 = q 1
      rw [neckArm_fibre_of_abs_le hg one_lt_two (q 0) hq1.le, sub_zero]
    · change q 2 / √((neckArm g hg 2 one_lt_two).weight (q 0) (q 1)) - 0 =
        q 2 / √((bridgeArm g hg).weight (q 1) (q 0 - neckCentre g))
      rw [neckArm_weight_eq_bridgeArm_weight hg h hq1, sub_zero]
  · rfl

/-- The weight of the plus chart on the bridge slab. -/
theorem plusWeight_of_mem_bridgeSlab {g : ℕ} (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ bridgeSlab g) :
    plusWeight g q = (bridgeArm g hg).weight (q 1) (q 0 - neckCentre g) := by
  rw [plusWeight, dif_pos hg]
  split_ifs with h
  · exact neckArm_weight_eq_bridgeArm_weight hg h hq.1
  · rfl

/-- The plus chart is smooth at the points of the neck slab. -/
theorem contDiffAt_plusChart_of_mem_neckSlab {g : ℕ} (hg : 2 ≤ g)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ neckSlab g) : ContDiffAt ℝ ∞ (plusChart g) q := by
  have hm : (1 : ℝ) < |q 1| + 2 := by linarith [abs_nonneg (q 1)]
  have hd := mem_neckArm_dom hg hq hm (by linarith)
  have h1 : ContDiffAt ℝ ∞ (neckArm g hg (|q 1| + 2) hm).chart q := Arm.contDiffAt_chart hd
  rw [neckArm_chart] at h1
  refine (h1.sub (contDiffAt_const (c := !₂[neckCentre g, 0, 0]))).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_neckSlab g).mem_nhds hq] with q' hq'
  exact plusChart_of_mem_neckSlab hg hq'

/-- The bridge coordinates are smooth. -/
theorem contDiff_toBridge (g : ℕ) : ContDiff ℝ ∞ (toBridge g) := by
  rw [funext (toBridge_eq g)]
  exact swapCoords.contDiff.sub contDiff_const

/-- The plus chart is smooth at the points of the bridge slab. -/
theorem contDiffAt_plusChart_of_mem_bridgeSlab {g : ℕ} (hg : 2 ≤ g)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ bridgeSlab g) : ContDiffAt ℝ ∞ (plusChart g) q := by
  have hd : toBridge g q ∈ (bridgeArm g hg).dom := (toBridge_mem_dom_iff hg).2 hq
  have h1 : ContDiffAt ℝ ∞ (bridgeArm g hg).chart (toBridge g q) := Arm.contDiffAt_chart hd
  have h3 : ContDiffAt ℝ ∞ (swapCoords ∘ (bridgeArm g hg).chart ∘ toBridge g) q :=
    swapCoords.contDiff.contDiffAt.comp q (h1.comp q (contDiff_toBridge g).contDiffAt)
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_bridgeSlab g).mem_nhds hq] with q' hq'
  exact plusChart_of_mem_bridgeSlab hg hq'

/-- **The plus chart is smooth** on the union of the neck slab and the bridge slab. -/
theorem contDiffOn_plusChart {g : ℕ} (hg : 2 ≤ g) :
    ContDiffOn ℝ ∞ (plusChart g) (neckSlab g ∪ bridgeSlab g) := by
  rintro q (hq | hq)
  · exact (contDiffAt_plusChart_of_mem_neckSlab hg hq).contDiffWithinAt
  · exact (contDiffAt_plusChart_of_mem_bridgeSlab hg hq).contDiffWithinAt

/-- On the neck slab the first coordinate of the plus chart is `x - x₀`. -/
theorem plusChart_apply_zero_of_mem_neckSlab {g : ℕ} (hg : 2 ≤ g)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ neckSlab g) :
    plusChart g q 0 = q 0 - neckCentre g := by
  rw [plusChart_of_mem_neckSlab hg hq]
  rfl

/-- On the bridge slab the second coordinate of the plus chart is `y`. -/
theorem plusChart_apply_one_of_mem_bridgeSlab {g : ℕ} (hg : 2 ≤ g)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ bridgeSlab g) : plusChart g q 1 = q 1 := by
  rw [plusChart_of_mem_bridgeSlab hg hq]
  rfl

/-- On the bridge slab the first coordinate of the plus chart is the fibre coordinate of the
chart of the bridge arm. -/
theorem plusChart_apply_zero_of_mem_bridgeSlab {g : ℕ} (hg : 2 ≤ g)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ bridgeSlab g) :
    plusChart g q 0 = (bridgeArm g hg).fibre (q 1) (q 0 - neckCentre g) := by
  rw [plusChart_of_mem_bridgeSlab hg hq]
  rfl

/-- On the bridge strip the chart of the bridge arm keeps the fibre coordinate outside
`(-1 / (3 g), 1 / (3 g))` outside this interval. -/
theorem bridgeArm_abs_fibre_ge {g : ℕ} (hg : 2 ≤ g) {y t : ℝ}
    (hy : y ∈ Ioo (-(1 / (6 * (g : ℝ)))) (1 / (6 * (g : ℝ)))) (ht : 1 / (3 * (g : ℝ)) ≤ |t|) :
    1 / (3 * (g : ℝ)) ≤ |(bridgeArm g hg).fibre y t| := by
  obtain ⟨h0, -⟩ := one_div_nat_mem hg
  have e2 : (1 : ℝ) / (3 * g) = (1 : ℝ) / g / 3 := by ring
  have hpos : (0 : ℝ) ≤ 1 / (3 * (g : ℝ)) := by rw [e2]; linarith
  have hmono : StrictMono ((bridgeArm g hg).fibre y) :=
    Arm.strictMono_fibre (a := bridgeArm g hg) hy
  have h1 : (bridgeArm g hg).fibre y (1 / (3 * (g : ℝ))) = 1 / (3 * (g : ℝ)) :=
    bridgeArm_fibre_of_abs_le hg y (by rw [abs_of_nonneg hpos])
  have h2 : (bridgeArm g hg).fibre y (-(1 / (3 * (g : ℝ)))) = -(1 / (3 * (g : ℝ))) :=
    bridgeArm_fibre_of_abs_le hg y (by rw [abs_neg, abs_of_nonneg hpos])
  rcases le_abs'.1 ht with h | h
  · have h3 := hmono.monotone h
    rw [h2] at h3
    rw [le_abs']
    exact Or.inl h3
  · have h3 := hmono.monotone h
    rw [h1] at h3
    rw [le_abs']
    exact Or.inr h3

/-- The plus chart separates the neck slab from the rest of the bridge slab. -/
theorem plusChart_ne_of_mem_neckSlab_of_notMem {g : ℕ} (hg : 2 ≤ g)
    {q q' : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ neckSlab g) (hq' : q' ∉ neckSlab g)
    (hb : q' ∈ bridgeSlab g) : plusChart g q ≠ plusChart g q' := by
  intro h
  have h0 : plusChart g q 0 = plusChart g q' 0 := by rw [h]
  rw [plusChart_apply_zero_of_mem_neckSlab hg hq,
    plusChart_apply_zero_of_mem_bridgeSlab hg hb] at h0
  have h1 : |q 0 - neckCentre g| < 1 / (3 * (g : ℝ)) := hq
  have h2 : 1 / (3 * (g : ℝ)) ≤ |q' 0 - neckCentre g| := not_lt.1 hq'
  have h3 := bridgeArm_abs_fibre_ge hg (abs_lt.1 hb.1) h2
  rw [← h0] at h3
  exact absurd h1 (not_lt.2 h3)

/-- The bridge coordinates are injective. -/
theorem toBridge_injective (g : ℕ) : Function.Injective (toBridge g) := by
  intro q q' h
  have h0 : toBridge g q 0 = toBridge g q' 0 := by rw [h]
  have h1 : toBridge g q 1 = toBridge g q' 1 := by rw [h]
  have h2 : toBridge g q 2 = toBridge g q' 2 := by rw [h]
  change q 1 = q' 1 at h0
  change q 0 - neckCentre g = q' 0 - neckCentre g at h1
  change q 2 = q' 2 at h2
  ext i
  fin_cases i
  · exact sub_left_injective h1
  · exact h0
  · exact h2

/-- **The plus chart is injective** on the union of the neck slab and the bridge slab. -/
theorem injOn_plusChart {g : ℕ} (hg : 2 ≤ g) :
    InjOn (plusChart g) (neckSlab g ∪ bridgeSlab g) := by
  intro q hq q' hq' h
  by_cases hn : q ∈ neckSlab g
  · by_cases hn' : q' ∈ neckSlab g
    · rw [plusChart_of_mem_neckSlab hg hn, plusChart_of_mem_neckSlab hg hn'] at h
      have h' := sub_left_injective h
      have hm : (1 : ℝ) < max |q 1| |q' 1| + 2 := by
        have := le_max_left |q 1| |q' 1|
        linarith [abs_nonneg (q 1)]
      have hd := mem_neckArm_dom hg hn hm (by linarith [le_max_left |q 1| |q' 1|])
      have hd' := mem_neckArm_dom hg hn' hm (by linarith [le_max_right |q 1| |q' 1|])
      exact Arm.injOn_chart hd hd' h'
    · exact absurd h (plusChart_ne_of_mem_neckSlab_of_notMem hg hn hn' (hq'.resolve_left hn'))
  · by_cases hn' : q' ∈ neckSlab g
    · exact absurd h.symm
        (plusChart_ne_of_mem_neckSlab_of_notMem hg hn' hn (hq.resolve_left hn))
    · have hb := hq.resolve_left hn
      have hb' := hq'.resolve_left hn'
      rw [plusChart_of_mem_bridgeSlab hg hb, plusChart_of_mem_bridgeSlab hg hb'] at h
      exact toBridge_injective g (Arm.injOn_chart ((toBridge_mem_dom_iff hg).2 hb)
        ((toBridge_mem_dom_iff hg).2 hb') (swapCoords.injective h))

/-- The derivative of the plus chart is invertible at the points of the two slabs. -/
theorem exists_hasFDerivAt_plusChart {g : ℕ} (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckSlab g ∪ bridgeSlab g) :
    ∃ f' : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (plusChart g)
        (f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) q := by
  rcases hq with hq | hq
  · have hm : (1 : ℝ) < |q 1| + 2 := by linarith [abs_nonneg (q 1)]
    obtain ⟨f', hf'⟩ := Arm.exists_hasFDerivAt_chart (mem_neckArm_dom hg hq hm (by linarith))
    rw [neckArm_chart] at hf'
    refine ⟨f', (hf'.sub_const !₂[neckCentre g, 0, 0]).congr_of_eventuallyEq ?_⟩
    filter_upwards [(isOpen_neckSlab g).mem_nhds hq] with q' hq'
    exact plusChart_of_mem_neckSlab hg hq'
  · obtain ⟨f', hf'⟩ := Arm.exists_hasFDerivAt_chart ((toBridge_mem_dom_iff hg).2 hq)
    refine ⟨(swapCoords.trans f').trans swapCoords, ?_⟩
    have h2 : HasFDerivAt (toBridge g)
        (swapCoords : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) q := by
      rw [funext (toBridge_eq g)]
      exact swapCoords.hasFDerivAt.sub_const _
    have h3 : HasFDerivAt (swapCoords ∘ (bridgeArm g hg).chart ∘ toBridge g)
        ((swapCoords : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
          ((f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
            (swapCoords : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))) q :=
      swapCoords.hasFDerivAt.comp q (hf'.comp q h2)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_bridgeSlab g).mem_nhds hq] with q' hq'
    exact plusChart_of_mem_bridgeSlab hg hq'

/-- **The plus chart maps the neck slab onto the slab `|X| < 1 / (3 g)`.** -/
theorem image_plusChart_neckSlab {g : ℕ} (hg : 2 ≤ g) :
    plusChart g '' neckSlab g = neckImage g := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    change |plusChart g q 0| < 1 / (3 * (g : ℝ))
    rw [plusChart_apply_zero_of_mem_neckSlab hg hq]
    exact hq
  · intro hp
    have hp0 : |p 0| < 1 / (3 * (g : ℝ)) := hp
    obtain ⟨hp1, hp2⟩ := abs_lt.1 hp0
    have hm : (1 : ℝ) < |p 1| + 2 := by linarith [abs_nonneg (p 1)]
    have hu : p 0 + neckCentre g ∈
        Ioo (neckCentre g - 1 / (3 * (g : ℝ))) (neckCentre g + 1 / (3 * (g : ℝ))) :=
      ⟨by linarith, by linarith⟩
    have himg : p + !₂[neckCentre g, 0, 0] ∈ (neckArm g hg (|p 1| + 2) hm).img := by
      refine ⟨hu, ?_⟩
      have hgap := (neckArm g hg (|p 1| + 2) hm).gap_nonneg _ hu
      change |p 1 + 0| < |p 1| + 2 + (neckArm g hg (|p 1| + 2) hm).gap (p 0 + neckCentre g)
      rw [add_zero]
      linarith
    rw [← Arm.image_chart] at himg
    obtain ⟨q, hq, hqp⟩ := himg
    have hqn := neckArm_dom_subset hg hm hq
    refine ⟨q, hqn, ?_⟩
    rw [plusChart_of_mem_neckSlab hg hqn, ← neckArm_chart g hg (|p 1| + 2) hm, hqp,
      add_sub_cancel_right]

/-- **The plus chart maps the bridge slab onto the set `bridgeImage g`.** -/
theorem image_plusChart_bridgeSlab {g : ℕ} (hg : 2 ≤ g) :
    plusChart g '' bridgeSlab g = bridgeImage g := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hd : toBridge g q ∈ (bridgeArm g hg).dom := (toBridge_mem_dom_iff hg).2 hq
    obtain ⟨h1, h2⟩ := Arm.chart_mem_img hd
    rw [plusChart_of_mem_bridgeSlab hg hq]
    refine ⟨hq.1, ?_⟩
    change |(bridgeArm g hg).chart (toBridge g q) 1| <
      √(4 - q 1 ^ 2) + bridgeRoot g (q 1)
    have h3 : (bridgeArm g hg).vmax + (bridgeArm g hg).gap ((bridgeArm g hg).chart (toBridge g q) 0)
        = √(4 - q 1 ^ 2) + bridgeRoot g (q 1) := by
      change 1 / (g : ℝ) + (√(4 - q 1 ^ 2) - (1 / (g : ℝ) - bridgeRoot g (q 1))) = _
      ring
    rw [← h3]
    exact h2
  · intro hp
    have hp1 : |p 1| < 1 / (6 * (g : ℝ)) := hp.1
    have himg : swapCoords p ∈ (bridgeArm g hg).img := by
      refine ⟨abs_lt.1 hp1, ?_⟩
      change |p 0| < 1 / (g : ℝ) + (√(4 - p 1 ^ 2) - (1 / (g : ℝ) - bridgeRoot g (p 1)))
      have h3 : 1 / (g : ℝ) + (√(4 - p 1 ^ 2) - (1 / (g : ℝ) - bridgeRoot g (p 1))) =
          √(4 - p 1 ^ 2) + bridgeRoot g (p 1) := by ring
      rw [h3]
      exact hp.2
    rw [← Arm.image_chart] at himg
    obtain ⟨q', hq', hqp⟩ := himg
    have htb : toBridge g !₂[q' 1 + neckCentre g, q' 0, q' 2] = q' := by
      ext i
      fin_cases i
      · rfl
      · change q' 1 + neckCentre g - neckCentre g = q' 1
        rw [add_sub_cancel_right]
      · rfl
    have hqb : (!₂[q' 1 + neckCentre g, q' 0, q' 2] : EuclideanSpace ℝ (Fin 3)) ∈ bridgeSlab g := by
      rw [← toBridge_mem_dom_iff hg, htb]
      exact hq'
    refine ⟨!₂[q' 1 + neckCentre g, q' 0, q' 2], hqb, ?_⟩
    rw [plusChart_of_mem_bridgeSlab hg hqb, htb, hqp, swapCoords_swapCoords]

/-- The plus chart maps the union of the two slabs onto the union of their images. -/
theorem image_plusChart {g : ℕ} (hg : 2 ≤ g) :
    plusChart g '' (neckSlab g ∪ bridgeSlab g) = neckImage g ∪ bridgeImage g := by
  rw [image_union, image_plusChart_neckSlab hg, image_plusChart_bridgeSlab hg]

/-- The image of the plus chart is open. -/
theorem isOpen_plusImage {g : ℕ} (hg : 2 ≤ g) : IsOpen (neckImage g ∪ bridgeImage g) := by
  rw [← image_plusChart hg]
  exact (isOpen_image_and_contDiffOn_invFunOn ((isOpen_neckSlab g).union (isOpen_bridgeSlab g))
    (contDiffOn_plusChart hg) (injOn_plusChart hg)
    fun _ hq => exists_hasFDerivAt_plusChart hg hq).1

/-- **The inverse of the plus chart is smooth** on the image of the chart. -/
theorem contDiffOn_plusChartSymm {g : ℕ} (hg : 2 ≤ g) :
    ContDiffOn ℝ ∞ (plusChartSymm g) (neckImage g ∪ bridgeImage g) := by
  rw [← image_plusChart hg]
  exact (isOpen_image_and_contDiffOn_invFunOn ((isOpen_neckSlab g).union (isOpen_bridgeSlab g))
    (contDiffOn_plusChart hg) (injOn_plusChart hg)
    fun _ hq => exists_hasFDerivAt_plusChart hg hq).2

/-- The inverse of the plus chart maps the image of the chart into the union of the slabs. -/
theorem plusChartSymm_mem {g : ℕ} (hg : 2 ≤ g) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ neckImage g ∪ bridgeImage g) : plusChartSymm g p ∈ neckSlab g ∪ bridgeSlab g := by
  rw [← image_plusChart hg] at hp
  exact Function.invFunOn_mem hp

/-- The plus chart after its inverse is the identity on the image of the chart. -/
theorem plusChart_plusChartSymm {g : ℕ} (hg : 2 ≤ g) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ neckImage g ∪ bridgeImage g) : plusChart g (plusChartSymm g p) = p := by
  rw [← image_plusChart hg] at hp
  exact Function.invFunOn_eq hp

/-- The plus chart maps the union of the slabs into the union of their images. -/
theorem plusChart_mem {g : ℕ} (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckSlab g ∪ bridgeSlab g) : plusChart g q ∈ neckImage g ∪ bridgeImage g := by
  rw [← image_plusChart hg]
  exact mem_image_of_mem _ hq

/-- The inverse of the plus chart after the chart is the identity on the union of the slabs. -/
theorem plusChartSymm_plusChart {g : ℕ} (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckSlab g ∪ bridgeSlab g) : plusChartSymm g (plusChart g q) = q :=
  injOn_plusChart hg (plusChartSymm_mem hg (plusChart_mem hg hq)) hq
    (plusChart_plusChartSymm hg (plusChart_mem hg hq))

/-- The inverse of the plus chart maps the slab `|X| < 1 / (3 g)` into the neck slab. -/
theorem plusChartSymm_mem_neckSlab {g : ℕ} (hg : 2 ≤ g) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ neckImage g) : plusChartSymm g p ∈ neckSlab g := by
  rw [← image_plusChart_neckSlab hg] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rw [plusChartSymm_plusChart hg (Or.inl hq)]
  exact hq

/-- The inverse of the plus chart maps the set `bridgeImage g` into the bridge slab. -/
theorem plusChartSymm_mem_bridgeSlab {g : ℕ} (hg : 2 ≤ g) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ bridgeImage g) : plusChartSymm g p ∈ bridgeSlab g := by
  rw [← image_plusChart_bridgeSlab hg] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rw [plusChartSymm_plusChart hg (Or.inr hq)]
  exact hq

/-- The weight of the plus chart is positive on the two slabs. -/
theorem plusWeight_pos {g : ℕ} (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckSlab g ∪ bridgeSlab g) : 0 < plusWeight g q := by
  rcases hq with hq | hq
  · have hm : (1 : ℝ) < |q 1| + 2 := by linarith [abs_nonneg (q 1)]
    have hd := mem_neckArm_dom hg hq hm (by linarith)
    rw [plusWeight_of_mem_neckSlab hg hq, ← neckArm_weight g hg (|q 1| + 2) hm]
    exact Arm.weight_pos hd.1 hd.2
  · have hd : toBridge g q ∈ (bridgeArm g hg).dom := (toBridge_mem_dom_iff hg).2 hq
    rw [plusWeight_of_mem_bridgeSlab hg hq]
    exact Arm.weight_pos hd.1 hd.2

/-- **The defining function of the standard surface in the plus chart.**  On the two slabs,
`defect g` is the positive weight `plusWeight g` times `X² + Y² + w² - 4`, where `(X, Y, w)` are
the coordinates of the plus chart: the surface is the round sphere of radius `2`, and the level
sets of `defect g / plusWeight g` are the concentric spheres. -/
theorem defect_eq_plusWeight_mul {g : ℕ} (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckSlab g ∪ bridgeSlab g) :
    defect g q = plusWeight g q *
      (plusChart g q 0 ^ 2 + plusChart g q 1 ^ 2 + plusChart g q 2 ^ 2 - 4) := by
  rcases hq with hq | hq
  · have hm : (1 : ℝ) < |q 1| + 2 := by linarith [abs_nonneg (q 1)]
    have hd := mem_neckArm_dom hg hq hm (by linarith)
    have h := Arm.sq_sub_fn_eq hd
    rw [Arm.chart_apply_zero, neckArm_radius_sq hg hm hd.1] at h
    rw [plusWeight_of_mem_neckSlab hg hq, plusChart_of_mem_neckSlab hg hq,
      ← neckArm_weight g hg (|q 1| + 2) hm, ← neckArm_chart g hg (|q 1| + 2) hm]
    change q 2 ^ 2 - profile g (q 0) (q 1) = (neckArm g hg (|q 1| + 2) hm).weight (q 0) (q 1) *
      ((q 0 - neckCentre g) ^ 2 + ((neckArm g hg (|q 1| + 2) hm).chart q 1 - 0) ^ 2 +
        ((neckArm g hg (|q 1| + 2) hm).chart q 2 - 0) ^ 2 - 4)
    rw [sub_zero, sub_zero]
    change q 2 ^ 2 - profile g (q 0) (q 1) = _ at h
    rw [h]
    ring
  · have hd : toBridge g q ∈ (bridgeArm g hg).dom := (toBridge_mem_dom_iff hg).2 hq
    have h := Arm.sq_sub_fn_eq hd
    rw [Arm.chart_apply_zero, bridgeArm_radius_sq hg hd.1] at h
    rw [plusWeight_of_mem_bridgeSlab hg hq, plusChart_of_mem_bridgeSlab hg hq]
    change q 2 ^ 2 - profile g (q 0) (q 1) =
      (bridgeArm g hg).weight (q 1) (q 0 - neckCentre g) *
      ((bridgeArm g hg).chart (toBridge g q) 1 ^ 2 + q 1 ^ 2 +
        (bridgeArm g hg).chart (toBridge g q) 2 ^ 2 - 4)
    change q 2 ^ 2 - profile g (neckCentre g + (q 0 - neckCentre g)) (q 1) =
      (bridgeArm g hg).weight (q 1) (q 0 - neckCentre g) *
      ((bridgeArm g hg).chart (toBridge g q) 1 ^ 2 + (bridgeArm g hg).chart (toBridge g q) 2 ^ 2 -
        (4 - q 1 ^ 2)) at h
    rw [add_sub_cancel] at h
    rw [h]
    ring

/-- The third coordinate of the plus chart is the height divided by the square root of the
weight. -/
theorem plusChart_apply_two {g : ℕ} (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckSlab g ∪ bridgeSlab g) : plusChart g q 2 = q 2 / √(plusWeight g q) := by
  rcases hq with hq | hq
  · rw [plusChart_of_mem_neckSlab hg hq, plusWeight_of_mem_neckSlab hg hq]
    change q 2 / √((neckArm g hg 2 one_lt_two).weight (q 0) (q 1)) - 0 = _
    rw [sub_zero]
  · rw [plusChart_of_mem_bridgeSlab hg hq, plusWeight_of_mem_bridgeSlab hg hq]
    rfl

/-- On the two slabs, a point lies on the standard surface exactly when its image in the plus
chart lies on the sphere of radius `2`. -/
theorem defect_eq_zero_iff {g : ℕ} (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckSlab g ∪ bridgeSlab g) :
    defect g q = 0 ↔ plusChart g q 0 ^ 2 + plusChart g q 1 ^ 2 + plusChart g q 2 ^ 2 = 4 := by
  rw [defect_eq_plusWeight_mul hg hq, mul_eq_zero, sub_eq_zero]
  exact or_iff_right (plusWeight_pos hg hq).ne'

/-- On the two slabs, the sublevel sets of `defect g / plusWeight g` are the preimages of the
balls about the origin in the plus chart. -/
theorem defect_lt_iff {g : ℕ} (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckSlab g ∪ bridgeSlab g) (ε : ℝ) :
    defect g q < ε * plusWeight g q ↔
      plusChart g q 0 ^ 2 + plusChart g q 1 ^ 2 + plusChart g q 2 ^ 2 < 4 + ε := by
  have hW := plusWeight_pos hg hq
  rw [defect_eq_plusWeight_mul hg hq, mul_comm ε, mul_lt_mul_iff_right₀ hW]
  constructor <;> intro h <;> linarith

/-- The amount `√(4 - (x - x₀)²) - √(1 - x²)` by which the plus chart widens the neck. -/
def neckGap (g : ℕ) (u : ℝ) : ℝ := √(4 - (u - neckCentre g) ^ 2) - √(1 - u ^ 2)

/-- The amount `√(4 - y²) - (1 / g - √((1 / (3 g))² - y²))` by which the plus chart widens the
bridge. -/
def bridgeGap (g : ℕ) (u : ℝ) : ℝ := √(4 - u ^ 2) - (1 / (g : ℝ) - bridgeRoot g u)

/-- On the neck slab the second coordinate of the plus chart is `y + c (x) * σ (y)`, with the
step `σ` which vanishes for `|y| ≤ 1 / (6 g)` and is `±1` for `|y| ≥ 1 / (3 g)`. -/
theorem plusChart_apply_one_of_mem_neckSlab {g : ℕ} (hg : 2 ≤ g)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ neckSlab g) :
    plusChart g q 1 =
      q 1 + neckGap g (q 0) * armStep (1 / (6 * (g : ℝ))) (1 / (3 * (g : ℝ))) (q 1) := by
  rw [plusChart_of_mem_neckSlab hg hq]
  change q 1 + neckGap g (q 0) * armStep (1 / (6 * (g : ℝ))) (1 / (3 * (g : ℝ))) (q 1) - 0 = _
  rw [sub_zero]

/-- On the bridge slab the first coordinate of the plus chart is
`(x - x₀) + d (y) * τ (x - x₀)`, with the step `τ` which vanishes for `|x - x₀| ≤ 1 / (3 g)` and
is `±1` for `|x - x₀| ≥ 1 / (2 g)`. -/
theorem plusChart_apply_zero_of_mem_bridgeSlab' {g : ℕ} (hg : 2 ≤ g)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ bridgeSlab g) :
    plusChart g q 0 = q 0 - neckCentre g + bridgeGap g (q 1) *
      armStep (1 / (3 * (g : ℝ))) (1 / (2 * (g : ℝ))) (q 0 - neckCentre g) := by
  rw [plusChart_of_mem_bridgeSlab hg hq]
  rfl

/-- The steps of the plus chart: the constants `1 / (6 g) < 1 / (3 g) < 1 / (2 g)`. -/
theorem step_constants {g : ℕ} (hg : 2 ≤ g) :
    (0 : ℝ) < 1 / (6 * (g : ℝ)) ∧ 1 / (6 * (g : ℝ)) < 1 / (3 * (g : ℝ)) ∧
      1 / (3 * (g : ℝ)) < 1 / (2 * (g : ℝ)) := by
  obtain ⟨h0, -⟩ := one_div_nat_mem hg
  have e1 : (1 : ℝ) / (6 * g) = (1 : ℝ) / g / 6 := by ring
  have e2 : (1 : ℝ) / (3 * g) = (1 : ℝ) / g / 3 := by ring
  have e3 : (1 : ℝ) / (2 * g) = (1 : ℝ) / g / 2 := by ring
  rw [e1, e2, e3]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- On the neck slab, for `|y| ≤ 1 / (6 g)`, the plus chart keeps `y`. -/
theorem plusChart_apply_one_of_abs_le {g : ℕ} (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckSlab g) (h : |q 1| ≤ 1 / (6 * (g : ℝ))) : plusChart g q 1 = q 1 := by
  obtain ⟨-, h1, -⟩ := step_constants hg
  rw [plusChart_apply_one_of_mem_neckSlab hg hq, armStep_of_abs_le h1 h, mul_zero, add_zero]

/-- On the bridge slab, to the right of `x - x₀ = 1 / (2 g)`, the plus chart translates `x - x₀`
by `d (y)`. -/
theorem plusChart_apply_zero_of_le {g : ℕ} (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ bridgeSlab g) (h : 1 / (2 * (g : ℝ)) ≤ q 0 - neckCentre g) :
    plusChart g q 0 = q 0 - neckCentre g + bridgeGap g (q 1) := by
  obtain ⟨h0, h1, h2⟩ := step_constants hg
  rw [plusChart_apply_zero_of_mem_bridgeSlab' hg hq, armStep_of_ge (by linarith) h2 h, mul_one]

/-- On the bridge slab, to the left of `x - x₀ = -1 / (2 g)`, the plus chart translates
`x - x₀` by `-d (y)`. -/
theorem plusChart_apply_zero_of_ge {g : ℕ} (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ bridgeSlab g) (h : q 0 - neckCentre g ≤ -(1 / (2 * (g : ℝ)))) :
    plusChart g q 0 = q 0 - neckCentre g - bridgeGap g (q 1) := by
  obtain ⟨h0, h1, h2⟩ := step_constants hg
  rw [plusChart_apply_zero_of_mem_bridgeSlab' hg hq, armStep_of_le (by linarith) h2 h]
  ring

/-- Conjugating a linear map of three-space by the exchange of the first two coordinates does
not change the determinant of its matrix in the standard basis. -/
theorem det_swapCoords_conj
    (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun j =>
      swapCoords (D (swapCoords (EuclideanSpace.single j (1 : ℝ))))) =
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun j =>
      D (EuclideanSpace.single j (1 : ℝ)) := by
  have hs0 : swapCoords (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [swapCoords_apply]
  have hs1 : swapCoords (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [swapCoords_apply]
  have hs2 : swapCoords (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [swapCoords_apply]
  rw [Module.Basis.det_apply, Module.Basis.det_apply, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, hs0, hs1, hs2]
  change D (EuclideanSpace.single 1 1) 1 * D (EuclideanSpace.single 0 1) 0 *
      D (EuclideanSpace.single 2 1) 2 -
      D (EuclideanSpace.single 1 1) 1 * D (EuclideanSpace.single 2 1) 0 *
        D (EuclideanSpace.single 0 1) 2 -
      D (EuclideanSpace.single 0 1) 1 * D (EuclideanSpace.single 1 1) 0 *
        D (EuclideanSpace.single 2 1) 2 +
      D (EuclideanSpace.single 0 1) 1 * D (EuclideanSpace.single 2 1) 0 *
        D (EuclideanSpace.single 1 1) 2 +
      D (EuclideanSpace.single 2 1) 1 * D (EuclideanSpace.single 1 1) 0 *
        D (EuclideanSpace.single 0 1) 2 -
      D (EuclideanSpace.single 2 1) 1 * D (EuclideanSpace.single 0 1) 0 *
        D (EuclideanSpace.single 1 1) 2 = _
  ring

/-- **The plus chart preserves the orientation**: the determinant of its derivative in the
standard basis is positive at every point of the two slabs. -/
theorem det_fderiv_plusChart_pos {g : ℕ} (hg : 2 ≤ g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckSlab g ∪ bridgeSlab g) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ (plusChart g) q (EuclideanSpace.single j (1 : ℝ)) := by
  rcases hq with hq | hq
  · have hm : (1 : ℝ) < |q 1| + 2 := by linarith [abs_nonneg (q 1)]
    have hd := mem_neckArm_dom hg hq hm (by linarith)
    have hev : plusChart g =ᶠ[𝓝 q] fun q' => (neckArm g hg (|q 1| + 2) hm).chart q' -
        !₂[neckCentre g, 0, 0] := by
      filter_upwards [(isOpen_neckSlab g).mem_nhds hq] with q' hq'
      exact plusChart_of_mem_neckSlab hg hq'
    rw [hev.fderiv_eq, fderiv_sub_const]
    exact Arm.det_fderiv_chart_pos hd
  · have hd : toBridge g q ∈ (bridgeArm g hg).dom := (toBridge_mem_dom_iff hg).2 hq
    have hD : HasFDerivAt (bridgeArm g hg).chart
        (fderiv ℝ (bridgeArm g hg).chart (toBridge g q)) (toBridge g q) :=
      ((Arm.contDiffAt_chart hd).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (toBridge g)
        (swapCoords : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) q := by
      rw [funext (toBridge_eq g)]
      exact swapCoords.hasFDerivAt.sub_const _
    have h3 : HasFDerivAt (swapCoords ∘ (bridgeArm g hg).chart ∘ toBridge g)
        ((swapCoords : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
          ((fderiv ℝ (bridgeArm g hg).chart (toBridge g q)).comp
            (swapCoords : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))) q :=
      swapCoords.hasFDerivAt.comp q (hD.comp q h2)
    have hev : plusChart g =ᶠ[𝓝 q] swapCoords ∘ (bridgeArm g hg).chart ∘ toBridge g := by
      filter_upwards [(isOpen_bridgeSlab g).mem_nhds hq] with q' hq'
      exact plusChart_of_mem_bridgeSlab hg hq'
    rw [hev.fderiv_eq, h3.fderiv]
    have h4 := det_swapCoords_conj (fderiv ℝ (bridgeArm g hg).chart (toBridge g q))
    have h5 := Arm.det_fderiv_chart_pos hd
    rw [← h4] at h5
    exact h5

end Surface.StandardModel
