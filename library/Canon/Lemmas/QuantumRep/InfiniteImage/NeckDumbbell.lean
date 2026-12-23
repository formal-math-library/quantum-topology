/-
The dumbbell of the neck: a band round the holes `0` and `1` of the standard surface with two
straight strips across the neck.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeOvals
import Canon.Lemmas.QuantumRep.InfiniteImage.LoopAnnuli
import Canon.Lemmas.QuantumRep.InfiniteImage.NeckPassage

/-!
# The dumbbell of the neck

For `g ≥ 2` let `x₀` be the point half-way between the centres `x₀ ∓ 3ρ` of the holes `0` and
`1` of the standard surface of genus `g`, where `ρ = 1 / (3 g)` is the radius of the holes, and
let `ζ = (z - x₀)² - (3ρ)²` be the two-centre coordinate.  This file constructs a band of the
plane which runs once round the two holes and crosses the neck between them, the strip
`|x - x₀| ≤ 1 / (5 g)`, in the two straight horizontal strips
`||y| - 1 / (20 g)| ≤ 1 / (1600 g)`:

* the band is given in the loop chart `Skein.TwoCentre.loopChart` about the two centres (the
  coordinate `ζ` in polar form, with the angle halved) by a radius which increases across the
  band;
* at the angles of `ζ` near `π` the radius is the radius `Skein.TwoCentre.horizRadius` of a
  horizontal line, further away the radius `Skein.TwoCentre.vertRadius` of the first crossing
  with a vertical line at a distance about `ρ` from `x₀`, and at the remaining angles it is a
  constant; two cut-off functions of the angle join the three.

## Main definitions

* `Surface.StandardModel.neckLevel`: the radius of the curve of a given level, a function of
  the angle of `ζ`.
* `Surface.StandardModel.neckInner`, `Surface.StandardModel.neckOuter`: the radii of the two
  edges.
* `Surface.StandardModel.dumbbellBand`: the band.
* `Surface.StandardModel.neckDumbbell`: the set it sweeps out.

## Main statements

* `Surface.StandardModel.isBandFamily_dumbbellBand`: the band is a family of bands.
* `Surface.StandardModel.mem_neckDumbbell_iff`: the dumbbell in the coordinates of the oval
  charts.
* `Surface.StandardModel.dumbbellBand_eq_of_im_eq`: the points of the straight strips, with
  their parameters.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.TwoCentre

variable {g : ℕ}

/-! ### The cut-offs -/

/-- A cut-off, a function of the angle `2πs`: it is `1` where `1 + cos (2πs) ≤ a` and `0` where
`1 + cos (2πs) ≥ b`. -/
def neckCut (a b s : ℝ) : ℝ :=
  Real.smoothTransition ((b - (1 + Real.cos (2 * Real.pi * s))) / (b - a))

/-- The cut-offs are smooth. -/
theorem contDiff_neckCut (a b : ℝ) : ContDiff ℝ ∞ (neckCut a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_const.add
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))).div_const _)

/-- The cut-offs are functions of the angle. -/
theorem neckCut_add_one (a b s : ℝ) : neckCut a b (s + 1) = neckCut a b s := by
  unfold neckCut
  rw [mul_add, mul_one, Real.cos_add_two_pi]

/-- The cut-offs are not negative. -/
theorem neckCut_nonneg (a b s : ℝ) : 0 ≤ neckCut a b s := Real.smoothTransition.nonneg _

/-- The cut-offs are at most `1`. -/
theorem neckCut_le_one (a b s : ℝ) : neckCut a b s ≤ 1 := Real.smoothTransition.le_one _

/-- The cut-off is `1` where `1 + cos (2πs) ≤ a`. -/
theorem neckCut_of_le {a b s : ℝ} (hab : a < b) (h : 1 + Real.cos (2 * Real.pi * s) ≤ a) :
    neckCut a b s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (sub_pos.2 hab)]
  linarith

/-- The cut-off vanishes where `1 + cos (2πs) ≥ b`. -/
theorem neckCut_of_ge {a b s : ℝ} (hab : a < b) (h : b ≤ 1 + Real.cos (2 * Real.pi * s)) :
    neckCut a b s = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hab).le)

/-- Where the cut-off does not vanish, `1 + cos (2πs) < b`. -/
theorem lt_of_neckCut_ne_zero {a b s : ℝ} (hab : a < b) (h : neckCut a b s ≠ 0) :
    1 + Real.cos (2 * Real.pi * s) < b :=
  not_le.1 fun h' => h (neckCut_of_ge hab h')

/-! ### The radii of the lines near the angle `π` -/

section Angles

variable {ρ δ θ : ℝ}

/-- Near the angle `π` the sine is small. -/
theorem sin_sq_lt_of_one_add_cos_lt {ε : ℝ} (h : 1 + Real.cos θ < ε) :
    Real.sin θ ^ 2 < 2 * ε := by
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.neg_one_le_cos θ
  have h3 := Real.cos_le_one θ
  nlinarith

/-- At the angles with `1 + cos θ < 1/20` the rays of the two-centre coordinate point to the
left and meet the vertical lines at the distances `δ ρ ≥ 49/50 ρ` from the midpoint. -/
theorem cos_neg_and_sq_mul_sin_sq_lt_of_lt (hρ : 0 < ρ) (hc : 1 + Real.cos θ < 1 / 20)
    (hδ : 49 / 50 ≤ δ) :
    Real.cos θ < 0 ∧ (3 * ρ) ^ 2 * Real.sin θ ^ 2 < (δ * ρ) ^ 2 := by
  have h3 := sin_sq_lt_of_one_add_cos_lt hc
  refine ⟨by linarith, ?_⟩
  have h4 : (49 / 50 : ℝ) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by norm_num) hδ 2
  have h5 : 0 < ρ ^ 2 := by positivity
  have h6 := mul_lt_mul_of_pos_left h3 h5
  have h7 := mul_le_mul_of_nonneg_right h4 h5.le
  calc (3 * ρ) ^ 2 * Real.sin θ ^ 2 = 9 * (ρ ^ 2 * Real.sin θ ^ 2) := by ring
    _ < (49 / 50 : ℝ) ^ 2 * ρ ^ 2 := by linarith
    _ ≤ δ ^ 2 * ρ ^ 2 := h7
    _ = (δ * ρ) ^ 2 := by ring

/-- A lower bound of the radius of the first crossing with the vertical lines at the distances
`δ ρ` about `ρ`, near the angle `π`. -/
theorem lt_vertRadius_of_lt (hρ : 0 < ρ) (hc : 1 + Real.cos θ < 1 / 20) (hδ : 49 / 50 ≤ δ)
    (hδ' : δ ≤ 51 / 50) : 15 / 2 * ρ ^ 2 < vertRadius (3 * ρ) (δ * ρ) θ := by
  obtain ⟨h1, -⟩ := cos_neg_and_sq_mul_sin_sq_lt_of_lt hρ hc hδ
  have h2 : 0 < δ * ρ := mul_pos (by linarith) hρ
  have h3 : δ * ρ < 3 * ρ := by nlinarith
  have h4 := sub_sq_le_vertRadius h2 h3 h1
  have h5 : (δ * ρ) ^ 2 ≤ (51 / 50 * ρ) ^ 2 :=
    pow_le_pow_left₀ h2.le (by nlinarith) 2
  nlinarith

/-- An upper bound of the radius of the first crossing with the vertical lines, near the angle
`π`. -/
theorem vertRadius_le_of_lt (hρ : 0 < ρ) (hc : 1 + Real.cos θ < 1 / 20) (hδ : 49 / 50 ≤ δ) :
    vertRadius (3 * ρ) (δ * ρ) θ ≤ 18 * ρ ^ 2 := by
  obtain ⟨h1, h2⟩ := cos_neg_and_sq_mul_sin_sq_lt_of_lt hρ hc hδ
  have h3 := vertRadius_le_neg_mul_cos (mul_pos (by linarith) hρ) h1 h2.le
  have h4 := Real.neg_one_le_cos θ
  nlinarith [sq_nonneg ρ]

/-- A lower bound of the radius of the horizontal lines at the distances `η ρ` about
`3/20 ρ` from the real axis, near the angle `π`. -/
theorem lt_horizRadius_of_lt (hρ : 0 < ρ) (hc : 1 + Real.cos θ < 1 / 2000) {η : ℝ}
    (hη : 7 / 50 ≤ η) : 15 / 2 * ρ ^ 2 < horizRadius (3 * ρ) (η * ρ) θ := by
  have h0 : 0 < η * ρ := mul_pos (by linarith) hρ
  have h1 : η * ρ ≤ √((η * ρ) ^ 2 + (3 * ρ) ^ 2 * Real.sin θ ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
  have h3 := sin_sq_lt_of_one_add_cos_lt hc
  have h2 : √((η * ρ) ^ 2 + (3 * ρ) ^ 2 * Real.sin θ ^ 2) ≤ η * ρ + 3 / 100 * ρ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h4 : (3 * ρ) ^ 2 * Real.sin θ ^ 2 ≤ 9 / 1000 * ρ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h3.le (sq_nonneg (3 * ρ))
      nlinarith
    nlinarith [mul_pos hρ hρ]
  have h5 := Real.neg_one_le_cos θ
  have hD : 0 < √((η * ρ) ^ 2 + (3 * ρ) ^ 2 * Real.sin θ ^ 2) - η * ρ * Real.cos θ := by
    nlinarith
  rw [horizRadius, lt_div_iff₀ hD]
  have h6 : √((η * ρ) ^ 2 + (3 * ρ) ^ 2 * Real.sin θ ^ 2) - η * ρ * Real.cos θ ≤
      2 * (η * ρ) + 3 / 100 * ρ := by nlinarith
  have h7 : 0 < ρ ^ 2 := by positivity
  have h8 : 0 < ρ ^ 3 := by positivity
  have h9 : 0 ≤ (η * ρ) ^ 3 := by positivity
  calc 15 / 2 * ρ ^ 2 *
        (√((η * ρ) ^ 2 + (3 * ρ) ^ 2 * Real.sin θ ^ 2) - η * ρ * Real.cos θ)
      ≤ 15 / 2 * ρ ^ 2 * (2 * (η * ρ) + 3 / 100 * ρ) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ < 2 * (η * ρ) * ((η * ρ) ^ 2 + (3 * ρ) ^ 2) := by nlinarith

/-- An upper bound of the radius of the horizontal lines at the distances `η ρ ≤ ρ / 5` from
the real axis, near the angle `π`. -/
theorem horizRadius_le_of_lt (hρ : 0 < ρ) (hc : 1 + Real.cos θ < 1 / 2000) {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 5) : horizRadius (3 * ρ) (η * ρ) θ ≤ 10 * ρ ^ 2 := by
  have h0 : 0 < η * ρ := mul_pos hη hρ
  have h1 : η * ρ ≤ √((η * ρ) ^ 2 + (3 * ρ) ^ 2 * Real.sin θ ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
  have h2 : η * ρ * (2 - 1 / 2000) ≤
      √((η * ρ) ^ 2 + (3 * ρ) ^ 2 * Real.sin θ ^ 2) - η * ρ * Real.cos θ := by nlinarith
  have hD : 0 < √((η * ρ) ^ 2 + (3 * ρ) ^ 2 * Real.sin θ ^ 2) - η * ρ * Real.cos θ := by
    nlinarith
  rw [horizRadius, div_le_iff₀ hD]
  have h3 : η ^ 2 ≤ 1 / 25 := by nlinarith
  have h4 : 0 < ρ ^ 2 := by positivity
  calc 2 * (η * ρ) * ((η * ρ) ^ 2 + (3 * ρ) ^ 2)
      = η * ρ * ρ ^ 2 * (2 * η ^ 2 + 18) := by ring
    _ ≤ η * ρ * ρ ^ 2 * (10 * (2 - 1 / 2000)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 10 * ρ ^ 2 * (η * ρ * (2 - 1 / 2000)) := by ring
    _ ≤ 10 * ρ ^ 2 *
        (√((η * ρ) ^ 2 + (3 * ρ) ^ 2 * Real.sin θ ^ 2) - η * ρ * Real.cos θ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The cut-off of the walls times the radius of the first crossing with vertical lines at the
distances `D x ρ ≥ 49/50 ρ` is a smooth function. -/
theorem contDiff_neckCut_mul_vertRadius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hρ : 0 < ρ) {σ D : E → ℝ} (hσ : ContDiff ℝ ∞ σ) (hD : ContDiff ℝ ∞ D)
    (hD' : ∀ x, 49 / 50 ≤ D x) :
    ContDiff ℝ ∞ fun x =>
      neckCut (1 / 40) (1 / 25) (σ x) * vertRadius (3 * ρ) (D x * ρ) (2 * Real.pi * σ x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 1 + Real.cos (2 * Real.pi * σ x) < 1 / 20
  · obtain ⟨h1, h2⟩ := cos_neg_and_sq_mul_sin_sq_lt_of_lt hρ hx (hD' x)
    have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => vertRadius (3 * ρ) p.1 p.2)
        (D x * ρ, 2 * Real.pi * σ x) :=
      contDiffAt_vertRadius (mul_pos (lt_of_lt_of_le (by norm_num) (hD' x)) hρ) h1 h2
    have h4 : ContDiffAt ℝ ∞ (fun y => (D y * ρ, 2 * Real.pi * σ y)) x :=
      ((hD.mul contDiff_const).prodMk (contDiff_const.mul hσ)).contDiffAt
    have h5 : ContDiffAt ℝ ∞ ((fun p : ℝ × ℝ => vertRadius (3 * ρ) p.1 p.2) ∘
        fun y => (D y * ρ, 2 * Real.pi * σ y)) x := h3.comp x h4
    exact ((contDiff_neckCut _ _).comp hσ).contDiffAt.mul h5
  · have hc : ContinuousAt (fun y => 1 + Real.cos (2 * Real.pi * σ y)) x :=
      (continuous_const.add (Real.continuous_cos.comp
        (continuous_const.mul hσ.continuous))).continuousAt
    have hev : (fun y => neckCut (1 / 40) (1 / 25) (σ y) *
        vertRadius (3 * ρ) (D y * ρ) (2 * Real.pi * σ y)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hc.eventually (lt_mem_nhds
        (show (1 / 25 : ℝ) < 1 + Real.cos (2 * Real.pi * σ x) by linarith))] with y hy
      rw [neckCut_of_ge (by norm_num) hy.le, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- The cut-off of the strips times the radius of the horizontal lines at the distances
`Y x ρ > 0` is a smooth function. -/
theorem contDiff_neckCut_mul_horizRadius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hρ : 0 < ρ) {σ Y : E → ℝ} (hσ : ContDiff ℝ ∞ σ) (hY : ContDiff ℝ ∞ Y)
    (hY' : ∀ x, 0 < Y x) :
    ContDiff ℝ ∞ fun x =>
      neckCut (1 / 4000) (1 / 2000) (σ x) *
        horizRadius (3 * ρ) (Y x * ρ) (2 * Real.pi * σ x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 1 + Real.cos (2 * Real.pi * σ x) < 1
  · have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ Real.cos p.2 < 1} :=
      (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt (Real.continuous_cos.comp continuous_snd) continuous_const)
    have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => horizRadius (3 * ρ) p.1 p.2)
        (Y x * ρ, 2 * Real.pi * σ x) :=
      (contDiffOn_horizRadius (3 * ρ)).contDiffAt
        (hopen.mem_nhds ⟨mul_pos (hY' x) hρ, by linarith⟩)
    have h4 : ContDiffAt ℝ ∞ (fun y => (Y y * ρ, 2 * Real.pi * σ y)) x :=
      ((hY.mul contDiff_const).prodMk (contDiff_const.mul hσ)).contDiffAt
    have h5 : ContDiffAt ℝ ∞ ((fun p : ℝ × ℝ => horizRadius (3 * ρ) p.1 p.2) ∘
        fun y => (Y y * ρ, 2 * Real.pi * σ y)) x := h3.comp x h4
    exact ((contDiff_neckCut _ _).comp hσ).contDiffAt.mul h5
  · have hc : ContinuousAt (fun y => 1 + Real.cos (2 * Real.pi * σ y)) x :=
      (continuous_const.add (Real.continuous_cos.comp
        (continuous_const.mul hσ.continuous))).continuousAt
    have hev : (fun y => neckCut (1 / 4000) (1 / 2000) (σ y) *
        horizRadius (3 * ρ) (Y y * ρ) (2 * Real.pi * σ y)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hc.eventually (lt_mem_nhds
        (show (1 / 2000 : ℝ) < 1 + Real.cos (2 * Real.pi * σ x) by linarith))] with y hy
      rw [neckCut_of_ge (by norm_num) hy.le, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

end Angles

/-! ### The radii of the levels -/

/-- The radius, in the two-centre coordinate `ζ = (z - x₀)² - (3ρ)²`, of the curve of the level
`l` of the dumbbell at the angle `2πs` of `ζ`: near the angle `π` the radius of the horizontal
lines at the distance `(3/20 + 3/1600 l) ρ` from the axis of the holes, further away the radius
of the first crossing with the vertical lines at the distance `(1 - l/100) ρ` from `x₀`, and
`(15 + l) ρ²` at the remaining angles. -/
def neckLevel (g : ℕ) (s l : ℝ) : ℝ :=
  (1 - neckCut (1 / 40) (1 / 25) s) * ((15 + l) * holeRadius g ^ 2) +
    neckCut (1 / 40) (1 / 25) s *
      ((1 - neckCut (1 / 4000) (1 / 2000) s) *
          vertRadius (3 * holeRadius g) ((1 - l / 100) * holeRadius g) (2 * Real.pi * s) +
        neckCut (1 / 4000) (1 / 2000) s *
          horizRadius (3 * holeRadius g) ((3 / 20 + 3 / 1600 * l) * holeRadius g)
            (2 * Real.pi * s))

/-- The radii of the levels are functions of the angle. -/
theorem neckLevel_add_one (g : ℕ) (s l : ℝ) : neckLevel g (s + 1) l = neckLevel g s l := by
  have h : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi := by ring
  simp only [neckLevel, neckCut_add_one, h, vertRadius_add_two_pi, horizRadius_add_two_pi]

/-- Near the angle `π` the curves of the levels are horizontal lines. -/
theorem neckLevel_of_le {s : ℝ} (h : 1 + Real.cos (2 * Real.pi * s) ≤ 1 / 4000) (l : ℝ) :
    neckLevel g s l =
      horizRadius (3 * holeRadius g) ((3 / 20 + 3 / 1600 * l) * holeRadius g)
        (2 * Real.pi * s) := by
  have h1 : neckCut (1 / 40) (1 / 25) s = 1 := neckCut_of_le (by norm_num) (by linarith)
  have h2 : neckCut (1 / 4000) (1 / 2000) s = 1 := neckCut_of_le (by norm_num) h
  rw [neckLevel, h1, h2]
  ring

/-- Away from the angle `π` the curves of the levels are Cassini ovals. -/
theorem neckLevel_of_ge {s : ℝ} (h : 1 / 25 ≤ 1 + Real.cos (2 * Real.pi * s)) (l : ℝ) :
    neckLevel g s l = (15 + l) * holeRadius g ^ 2 := by
  have h1 : neckCut (1 / 40) (1 / 25) s = 0 := neckCut_of_ge (by norm_num) h
  rw [neckLevel, h1]
  ring

/-- The radius of a level, composed with smooth functions, is smooth. -/
theorem contDiff_neckLevel_comp (hg : 0 < g) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {σ L : E → ℝ} (hσ : ContDiff ℝ ∞ σ) (hL : ContDiff ℝ ∞ L)
    (hL' : ∀ x, |L x| ≤ 2) : ContDiff ℝ ∞ fun x => neckLevel g (σ x) (L x) := by
  have hρ := holeRadius_pos hg
  have hc1 : ContDiff ℝ ∞ fun x => neckCut (1 / 4000) (1 / 2000) (σ x) :=
    (contDiff_neckCut _ _).comp hσ
  have hc2 : ContDiff ℝ ∞ fun x => neckCut (1 / 40) (1 / 25) (σ x) :=
    (contDiff_neckCut _ _).comp hσ
  have h1 : ContDiff ℝ ∞ fun x =>
      (1 - neckCut (1 / 40) (1 / 25) (σ x)) * ((15 + L x) * holeRadius g ^ 2) :=
    (contDiff_const.sub hc2).mul ((contDiff_const.add hL).mul contDiff_const)
  have h2 := contDiff_neckCut_mul_vertRadius hρ hσ (D := fun x => 1 - L x / 100)
    (contDiff_const.sub (hL.div_const _)) fun x => by linarith [(abs_le.1 (hL' x)).2]
  have h3 := contDiff_neckCut_mul_horizRadius hρ hσ (Y := fun x => 3 / 20 + 3 / 1600 * L x)
    (contDiff_const.add (contDiff_const.mul hL)) fun x => by linarith [(abs_le.1 (hL' x)).1]
  have e : (fun x => neckLevel g (σ x) (L x)) = fun x =>
      (1 - neckCut (1 / 40) (1 / 25) (σ x)) * ((15 + L x) * holeRadius g ^ 2) +
        ((1 - neckCut (1 / 4000) (1 / 2000) (σ x)) * (neckCut (1 / 40) (1 / 25) (σ x) *
            vertRadius (3 * holeRadius g) ((1 - L x / 100) * holeRadius g)
              (2 * Real.pi * σ x)) +
          neckCut (1 / 40) (1 / 25) (σ x) * (neckCut (1 / 4000) (1 / 2000) (σ x) *
            horizRadius (3 * holeRadius g) ((3 / 20 + 3 / 1600 * L x) * holeRadius g)
              (2 * Real.pi * σ x))) := by
    funext x
    simp only [neckLevel]
    ring
  rw [e]
  exact h1.add (((contDiff_const.sub hc1).mul h2).add (hc2.mul h3))

/-- The radii of the levels increase with the level. -/
theorem neckLevel_lt_neckLevel (hg : 0 < g) (s : ℝ) {l l' : ℝ} (hl : -2 ≤ l) (hll : l < l')
    (hl' : l' ≤ 2) : neckLevel g s l < neckLevel g s l' := by
  have hρ := holeRadius_pos hg
  have hρ2 : 0 < holeRadius g ^ 2 := by positivity
  refine mix_lt_mix (neckCut_nonneg _ _ s) (neckCut_le_one _ _ s) (by nlinarith) fun h2 => ?_
  have hc := lt_of_neckCut_ne_zero (by norm_num) h2
  obtain ⟨hα, hsin⟩ := cos_neg_and_sq_mul_sin_sq_lt_of_lt hρ
    (show 1 + Real.cos (2 * Real.pi * s) < 1 / 20 by linarith)
    (show (49 / 50 : ℝ) ≤ 1 - l' / 100 by linarith)
  refine mix_lt_mix (neckCut_nonneg _ _ s) (neckCut_le_one _ _ s) ?_ fun _ => ?_
  · exact vertRadius_lt_vertRadius (mul_pos (by linarith) hρ) (by nlinarith) (by nlinarith) hα
      hsin.le
  · exact horizRadius_lt_horizRadius _ (mul_pos (by linarith) hρ) (by nlinarith) (by linarith)

/-- The radii of the levels between `-2` and `2` are more than `15/2 ρ²`. -/
theorem lt_neckLevel (hg : 0 < g) (s : ℝ) {l : ℝ} (hl : |l| ≤ 2) :
    15 / 2 * holeRadius g ^ 2 < neckLevel g s l := by
  have hρ := holeRadius_pos hg
  have hρ2 : 0 < holeRadius g ^ 2 := by positivity
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  refine lt_mix (neckCut_nonneg _ _ s) (neckCut_le_one _ _ s) (by nlinarith) fun h2 => ?_
  have hc := lt_of_neckCut_ne_zero (by norm_num) h2
  refine lt_mix (neckCut_nonneg _ _ s) (neckCut_le_one _ _ s) ?_ fun h1 => ?_
  · exact lt_vertRadius_of_lt hρ (by linarith) (by linarith) (by linarith)
  · exact lt_horizRadius_of_lt hρ (lt_of_neckCut_ne_zero (by norm_num) h1) (by linarith)

/-- The radii of the levels between `-2` and `2` are at most `18 ρ²`. -/
theorem neckLevel_le (hg : 0 < g) (s : ℝ) {l : ℝ} (hl : |l| ≤ 2) :
    neckLevel g s l ≤ 18 * holeRadius g ^ 2 := by
  have hρ := holeRadius_pos hg
  have hρ2 : 0 < holeRadius g ^ 2 := by positivity
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  refine mix_le (neckCut_nonneg _ _ s) (neckCut_le_one _ _ s) (by nlinarith) fun h2 => ?_
  have hc := lt_of_neckCut_ne_zero (by norm_num) h2
  refine mix_le (neckCut_nonneg _ _ s) (neckCut_le_one _ _ s) ?_ fun h1 => ?_
  · exact vertRadius_le_of_lt hρ (by linarith) (by linarith)
  · have := horizRadius_le_of_lt hρ (lt_of_neckCut_ne_zero (by norm_num) h1)
      (show (0 : ℝ) < 3 / 20 + 3 / 1600 * l by linarith) (by linarith)
    linarith

/-- The radius of a level increases with the level, with a positive derivative. -/
theorem exists_hasDerivAt_neckLevel_pos (hg : 0 < g) (s : ℝ) {l : ℝ} (hl : |l| ≤ 2) :
    ∃ v : ℝ, 0 < v ∧ HasDerivAt (fun l' => neckLevel g s l') v l := by
  have hρ := holeRadius_pos hg
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  have hA : HasDerivAt (fun l' : ℝ => (15 + l') * holeRadius g ^ 2) (1 * holeRadius g ^ 2) l :=
    ((hasDerivAt_id' l).const_add 15).mul_const (holeRadius g ^ 2)
  by_cases h2 : neckCut (1 / 40) (1 / 25) s = 0
  · refine ⟨1 * holeRadius g ^ 2, by positivity, ?_⟩
    have e : (fun l' => neckLevel g s l') = fun l' => (15 + l') * holeRadius g ^ 2 := by
      funext l'
      rw [neckLevel, h2]
      ring
    rw [e]
    exact hA
  · have hc := lt_of_neckCut_ne_zero (by norm_num) h2
    obtain ⟨hα, hsin⟩ := cos_neg_and_sq_mul_sin_sq_lt_of_lt hρ
      (show 1 + Real.cos (2 * Real.pi * s) < 1 / 20 by linarith)
      (show (49 / 50 : ℝ) ≤ 1 - l / 100 by linarith)
    obtain ⟨v, hv, hV⟩ := exists_hasDerivAt_vertRadius_neg (mul_pos (by linarith) hρ)
      (show (1 - l / 100) * holeRadius g < 3 * holeRadius g by nlinarith) hα hsin
    obtain ⟨u, hu, hU⟩ := exists_hasDerivAt_horizRadius_pos (3 * holeRadius g)
      (τ := (3 / 20 + 3 / 1600 * l) * holeRadius g) (α := 2 * Real.pi * s)
      (mul_pos (by linarith) hρ) (by linarith)
    have hd : HasDerivAt (fun l' : ℝ => (1 - l' / 100) * holeRadius g)
        (-(1 / 100) * holeRadius g) l :=
      (((hasDerivAt_id' l).div_const 100).const_sub 1).mul_const (holeRadius g)
    have hy : HasDerivAt (fun l' : ℝ => (3 / 20 + 3 / 1600 * l') * holeRadius g)
        (3 / 1600 * 1 * holeRadius g) l :=
      (((hasDerivAt_id' l).const_mul (3 / 1600)).const_add (3 / 20)).mul_const (holeRadius g)
    have hV' : HasDerivAt (fun l' : ℝ => vertRadius (3 * holeRadius g)
        ((1 - l' / 100) * holeRadius g) (2 * Real.pi * s))
        (v * (-(1 / 100) * holeRadius g)) l :=
      HasDerivAt.comp (h₂ := fun d' => vertRadius (3 * holeRadius g) d' (2 * Real.pi * s)) l hV hd
    have hU' : HasDerivAt (fun l' : ℝ => horizRadius (3 * holeRadius g)
        ((3 / 20 + 3 / 1600 * l') * holeRadius g) (2 * Real.pi * s))
        (u * (3 / 1600 * 1 * holeRadius g)) l :=
      HasDerivAt.comp (h₂ := fun τ' => horizRadius (3 * holeRadius g) τ' (2 * Real.pi * s)) l hU hy
    refine ⟨_, ?_, (hA.const_mul (1 - neckCut (1 / 40) (1 / 25) s)).add
      (((hV'.const_mul (1 - neckCut (1 / 4000) (1 / 2000) s)).add
        (hU'.const_mul (neckCut (1 / 4000) (1 / 2000) s))).const_mul
          (neckCut (1 / 40) (1 / 25) s))⟩
    have hc2 : 0 < neckCut (1 / 40) (1 / 25) s :=
      lt_of_le_of_ne (neckCut_nonneg _ _ s) (Ne.symm h2)
    have hA' : 0 < v * (-(1 / 100) * holeRadius g) :=
      mul_pos_of_neg_of_neg hv (by nlinarith)
    have hB' : 0 < u * (3 / 1600 * 1 * holeRadius g) := mul_pos hu (by positivity)
    have h1 : 0 ≤ (1 - neckCut (1 / 40) (1 / 25) s) * (1 * holeRadius g ^ 2) :=
      mul_nonneg (sub_nonneg.2 (neckCut_le_one _ _ s)) (by positivity)
    have hin : 0 < (1 - neckCut (1 / 4000) (1 / 2000) s) * (v * (-(1 / 100) * holeRadius g)) +
        neckCut (1 / 4000) (1 / 2000) s * (u * (3 / 1600 * 1 * holeRadius g)) := by
      have h3 := mul_nonneg (sub_nonneg.2 (neckCut_le_one (1 / 4000) (1 / 2000) s)) hA'.le
      rcases eq_or_lt_of_le (neckCut_nonneg (1 / 4000) (1 / 2000) s) with h | h
      · rw [← h]
        linarith
      · have := mul_pos h hB'
        linarith
    exact add_pos_of_nonneg_of_pos h1 (mul_pos hc2 hin)

/-! ### The region of the dumbbell and its band -/

/-- The lower bound of the region of the dumbbell, a function of the angle of the loop chart:
the radius of the level `-2`. -/
def neckLower (g : ℕ) (s : ℝ) : ℝ :=
  neckLevel g (2 * s) (-2)

/-- The upper bound of the region of the dumbbell, a function of the angle of the loop chart:
the radius of the circle of radius `23/4 ρ` about `x₀`. -/
def neckUpper (g : ℕ) (s : ℝ) : ℝ :=
  circleRadius (3 * holeRadius g) (23 / 4 * holeRadius g) (4 * Real.pi * s)

/-- The radius of the band of the dumbbell in the loop chart, as a function of the angle `s`
of the chart and of the parameter `t` across the band: the radius of the level `t`, for
`|t| ≤ 1`. -/
def dumbbellRadius (g : ℕ) (p : ℝ × ℝ) : ℝ :=
  neckLevel g (2 * p.1) (bandClamp p.2)

/-- The band of the dumbbell. -/
def dumbbellBand (g : ℕ) : ℝ × ℝ → ℂ :=
  chartBand (loopChart (neckCentre g) (3 * holeRadius g)) (dumbbellRadius g)

/-- The radius of the inner edge of the dumbbell at the angle `2πs` of the two-centre
coordinate. -/
def neckInner (g : ℕ) (s : ℝ) : ℝ :=
  neckLevel g s (-1)

/-- The radius of the outer edge of the dumbbell at the angle `2πs` of the two-centre
coordinate. -/
def neckOuter (g : ℕ) (s : ℝ) : ℝ :=
  neckLevel g s 1

/-- The radii of the levels have period `1` in the angle of the loop chart. -/
theorem neckLevel_two_mul_add_one (g : ℕ) (s l : ℝ) :
    neckLevel g (2 * (s + 1)) l = neckLevel g (2 * s) l := by
  rw [show 2 * (s + 1) = 2 * s + 1 + 1 by ring, neckLevel_add_one, neckLevel_add_one]

/-- The upper bound of the region of the dumbbell is a function of the angle. -/
theorem neckUpper_add_one (g : ℕ) (s : ℝ) : neckUpper g (s + 1) = neckUpper g s :=
  circleRadius_loop_add_one _ _ s

/-- The focal distance `3 ρ` is less than `P ρ` for `P > 3`. -/
theorem abs_three_mul_holeRadius_lt (hg : 0 < g) {P : ℝ} (hP : 3 < P) :
    |3 * holeRadius g| < P * holeRadius g := by
  have hρ := holeRadius_pos hg
  rw [abs_of_pos (by positivity)]
  nlinarith

/-- The radius of the circle of radius `P ρ > 3 ρ` about `x₀` is at least `(P² - 9) ρ²`. -/
theorem le_circleRadius (hg : 0 < g) {P : ℝ} (hP : 3 < P) (α : ℝ) :
    (P ^ 2 - 9) * holeRadius g ^ 2 ≤ circleRadius (3 * holeRadius g) (P * holeRadius g) α := by
  have h := sq_sub_sq_le_circleRadius (abs_three_mul_holeRadius_lt hg hP) α
  nlinarith

/-- **The radius of the dumbbell is the radius of a band**, in the region between the level
`-2` and the circle of radius `23/4 ρ` about `x₀`: it increases across the band with a
positive derivative. -/
theorem isBandRadius_dumbbellRadius (hg : 0 < g) :
    IsBandRadius (fun (_ : Fin 1) => neckLower g) (fun _ => neckUpper g)
      (fun _ => dumbbellRadius g) := by
  have hρ := holeRadius_pos hg
  have hρ2 : 0 < holeRadius g ^ 2 := by positivity
  have hψ : ∀ t, -2 < bandClamp t ∧ bandClamp t < 2 := fun t => abs_lt.1 (abs_bandClamp_lt t)
  have hcd : ContDiff ℝ ∞ (dumbbellRadius g) :=
    contDiff_neckLevel_comp hg (σ := fun p : ℝ × ℝ => 2 * p.1)
      (L := fun p : ℝ × ℝ => bandClamp p.2) (contDiff_const.mul contDiff_fst)
      (contDiff_bandClamp.comp contDiff_snd) fun p => (abs_bandClamp_lt p.2).le
  refine ⟨fun _ => hcd, fun _ s t => ?_, fun _ s t => ?_, fun _ s t => ?_, fun _ s t _ => ?_⟩
  · exact neckLevel_two_mul_add_one g s _
  · exact neckLevel_lt_neckLevel hg _ le_rfl (hψ t).1 (hψ t).2.le
  · have h1 := neckLevel_le hg (2 * s) (abs_bandClamp_lt t).le
    have h2 := le_circleRadius hg (P := 23 / 4) (by norm_num) (4 * Real.pi * s)
    show dumbbellRadius g (s, t) < neckUpper g s
    unfold dumbbellRadius neckUpper
    nlinarith
  · obtain ⟨v, hv, hV⟩ := exists_hasDerivAt_neckLevel_pos hg (2 * s) (abs_bandClamp_lt t).le
    have hψd : HasDerivAt bandClamp (deriv bandClamp t) t :=
      ((contDiff_bandClamp.differentiable (by simp)) t).hasDerivAt
    have h3 : HasDerivAt (fun t' => dumbbellRadius g (s, t')) (v * deriv bandClamp t) t :=
      HasDerivAt.comp (h₂ := fun l' => neckLevel g (2 * s) l') t hV hψd
    show 0 < fderiv ℝ (dumbbellRadius g) (s, t) (0, 1)
    rw [fderiv_snd_eq hcd h3]
    exact mul_pos hv (deriv_bandClamp_pos t)

/-- **The region of the dumbbell.**  The loop chart about the centres of the holes `0` and `1`
is a chart of angle and radius on the region between the level `-2` and the circle of radius
`23/4 ρ` about `x₀`. -/
theorem isChartRegion_neckDumbbell (hg : 0 < g) :
    IsChartRegion (fun (_ : Fin 1) (q : ℝ × ℝ × ℝ) =>
      loopChart (neckCentre g) (3 * holeRadius g) q.2)
      (fun _ => neckLower g) (fun _ => neckUpper g) := by
  have hρ := holeRadius_pos hg
  have hρ2 : 0 < holeRadius g ^ 2 := by positivity
  have hF := isBandRadius_dumbbellRadius hg
  refine isChartRegion_loopChart (neckCentre g) (3 * holeRadius g)
    (fun _ => contDiff_neckLevel_comp hg (σ := fun s : ℝ => 2 * s) (L := fun _ => (-2 : ℝ))
      (contDiff_const.mul contDiff_id) contDiff_const fun _ => by norm_num)
    (fun _ => contDiff_circleRadius_comp (abs_three_mul_holeRadius_lt hg (by norm_num))
      (contDiff_const.mul contDiff_id))
    (fun _ s => neckLevel_two_mul_add_one g s _) (fun _ s => neckUpper_add_one g s)
    (fun i s => (hF.lower_lt i s 0).trans (hF.lt_upper i s 0))
    (fun _ s => le_trans (by positivity) (lt_neckLevel hg (2 * s) (l := -2) (by norm_num)).le)
    fun _ s hs => ?_
  have hc : Real.cos (2 * Real.pi * (2 * s)) = -1 := by
    rw [← curve_re, hs]
    simp
  show (3 * holeRadius g) ^ 2 ≤ neckLevel g (2 * s) (-2)
  rw [neckLevel_of_le (by rw [hc]; norm_num),
    horizRadius_of_cos_eq_neg_one _ (mul_pos (by norm_num) hρ) hc]
  nlinarith [sq_nonneg ((3 / 20 + 3 / 1600 * -2) * holeRadius g)]

/-- The band of the dumbbell is a family of bands of the plane. -/
theorem isBandFamily_dumbbellBand (hg : 0 < g) :
    IsBandFamily 𝓘(ℝ, ℂ) fun _ : Fin 1 => dumbbellBand g :=
  (isChartRegion_neckDumbbell hg).isBandFamily_chartBand (isBandRadius_dumbbellRadius hg)
    (u := 0) ⟨le_rfl, zero_le_one⟩

/-! ### The dumbbell -/

/-- The dumbbell of the neck: the annulus of the loop chart about the centres of the holes `0`
and `1` between the curves of the inner and of the outer edge. -/
def neckDumbbell (g : ℕ) : Set ℂ :=
  chartAnnulus (loopChart (neckCentre g) (3 * holeRadius g)) (fun s => neckInner g (2 * s))
    fun s => neckOuter g (2 * s)

/-- The band of the dumbbell sweeps out the dumbbell. -/
theorem bandSet_dumbbellBand (hg : 0 < g) :
    bandSet (fun _ : Fin 1 => dumbbellBand g) = neckDumbbell g := by
  have h := (isBandRadius_dumbbellRadius hg).bandSet_chartBand
    (fun _ : Fin 1 => loopChart (neckCentre g) (3 * holeRadius g))
  have h1 : bandClamp (-1) = -1 := bandClamp_of_abs_le (by norm_num)
  have h2 : bandClamp 1 = 1 := bandClamp_of_abs_le (by norm_num)
  simp only [dumbbellRadius, h1, h2, iUnion_const] at h
  exact h

/-- The radii of the levels depend on the angle through its point of the circle only. -/
theorem neckLevel_congr (g : ℕ) {s s' : ℝ} (h : curve s = curve s') (l : ℝ) :
    neckLevel g s l = neckLevel g s' l := by
  have hc : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * s') := by
    rw [← curve_re, ← curve_re, h]
  have hs : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * s') := by
    rw [← curve_im, ← curve_im, h]
  simp only [neckLevel, neckCut, vertRadius, horizRadius, hc, hs]

/-- For `g = 0` the radii of the levels vanish. -/
theorem neckLevel_zero (s l : ℝ) : neckLevel 0 s l = 0 := by
  simp [neckLevel, holeRadius, vertRadius, horizRadius]

/-- The radius of a level is a smooth function of the angle. -/
theorem contDiff_neckLevel (g : ℕ) {l : ℝ} (hl : |l| ≤ 2) :
    ContDiff ℝ ∞ fun s => neckLevel g s l := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp only [neckLevel_zero]
    exact contDiff_const
  · exact contDiff_neckLevel_comp hg contDiff_id contDiff_const fun _ => hl

/-- The radius of the inner edge is smooth. -/
theorem contDiff_neckInner (g : ℕ) : ContDiff ℝ ∞ (neckInner g) :=
  contDiff_neckLevel g (by norm_num)

/-- The radius of the outer edge is smooth. -/
theorem contDiff_neckOuter (g : ℕ) : ContDiff ℝ ∞ (neckOuter g) :=
  contDiff_neckLevel g (by norm_num)

/-- The radius of the inner edge is a function of the angle. -/
theorem neckInner_add_one (g : ℕ) (s : ℝ) : neckInner g (s + 1) = neckInner g s :=
  neckLevel_add_one g s _

/-- The radius of the outer edge is a function of the angle. -/
theorem neckOuter_add_one (g : ℕ) (s : ℝ) : neckOuter g (s + 1) = neckOuter g s :=
  neckLevel_add_one g s _

/-- The radius of the inner edge is positive. -/
theorem neckInner_pos (hg : 2 ≤ g) (s : ℝ) : 0 < neckInner g s := by
  have hg0 : 0 < g := by omega
  have h := lt_neckLevel hg0 s (l := -1) (by norm_num)
  have hρ2 : 0 < holeRadius g ^ 2 := pow_pos (holeRadius_pos hg0) 2
  exact lt_trans (by positivity) h

/-- The inner edge comes before the outer edge. -/
theorem neckInner_lt_neckOuter (hg : 2 ≤ g) (s : ℝ) : neckInner g s < neckOuter g s :=
  neckLevel_lt_neckLevel (by omega) s (by norm_num) (by norm_num) (by norm_num)

/-- **The dumbbell in the coordinates of the oval charts**: a point `z` off the two centres,
with `(z - x₀) ^ 2 - (3ρ) ^ 2` of polar coordinates `(R, 2πs)`, lies on the dumbbell exactly
when `R` lies between the radii of the two edges at the angle `s`. -/
theorem mem_neckDumbbell_iff (hg : 2 ≤ g) {z : ℂ} {s R : ℝ} (hR : 0 < R)
    (h : (z - (neckCentre g : ℂ)) ^ 2 = ((3 * holeRadius g : ℝ) : ℂ) ^ 2 + R * curve s) :
    z ∈ neckDumbbell g ↔ neckInner g s ≤ R ∧ R ≤ neckOuter g s := by
  constructor
  · rintro ⟨s', R', h1, h2, rfl⟩
    have hR' : 0 < R' := lt_of_lt_of_le (neckInner_pos hg _) h1
    have h3 := loopChart_sub_sq (neckCentre g : ℂ) (3 * holeRadius g) (s', R')
    rw [h] at h3
    have h4 : (R : ℂ) * curve s = (R' : ℂ) * curve (2 * s') := add_left_cancel h3
    have h5 : R = R' := by
      have := congrArg norm h4
      rwa [norm_mul, norm_mul, norm_curve, norm_curve, mul_one, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hR.le, Real.norm_of_nonneg hR'.le] at this
    have h6 : curve s = curve (2 * s') := by
      rw [← h5] at h4
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne') h4
    rw [neckInner, neckOuter, neckLevel_congr g h6, neckLevel_congr g h6, h5]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have h3 : (z - (neckCentre g : ℂ)) ^ 2 =
        ((3 * holeRadius g : ℝ) : ℂ) ^ 2 + R * curve (2 * (s / 2)) := by
      rw [h, show 2 * (s / 2) = s by ring]
    rcases loopChart_eq_or_of_sq_eq h3 with h4 | h4
    · refine ⟨s / 2, R, ?_, ?_, h4.symm⟩
      · show neckInner g (2 * (s / 2)) ≤ R
        rwa [show 2 * (s / 2) = s by ring]
      · show R ≤ neckOuter g (2 * (s / 2))
        rwa [show 2 * (s / 2) = s by ring]
    · refine ⟨s / 2 + 1 / 2, R, ?_, ?_, h4.symm⟩
      · show neckInner g (2 * (s / 2 + 1 / 2)) ≤ R
        rwa [show 2 * (s / 2 + 1 / 2) = s + 1 by ring, neckInner_add_one]
      · show R ≤ neckOuter g (2 * (s / 2 + 1 / 2))
        rwa [show 2 * (s / 2 + 1 / 2) = s + 1 by ring, neckOuter_add_one]

/-- Near the angle `π`, where the cosine is negative and the sine at most `1/100` in absolute
value, `1 + cos ≤ 1/4000`. -/
theorem one_add_cos_le_of_sin_sq_lt {θ : ℝ} (hc : Real.cos θ < 0)
    (hs : Real.sin θ ^ 2 < (1 / 100) ^ 2) : 1 + Real.cos θ ≤ 1 / 4000 := by
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.neg_one_le_cos θ
  nlinarith

/-- On the rays of the window `cos (2πs) < 0`, `|sin (2πs)| < 1/100` the inner edge of the
dumbbell is the edge of the straight strips `||im z| - 1 / (20 g)| ≤ 1 / (1600 g)`. -/
theorem neckInner_eq_horizRadius (hg : 2 ≤ g) {s : ℝ} (hc : Real.cos (2 * Real.pi * s) < 0)
    (hs : Real.sin (2 * Real.pi * s) ^ 2 < (1 / 100) ^ 2) :
    neckInner g s = horizRadius (3 * holeRadius g) (1 / (20 * g) - 1 / (1600 * g))
      (2 * Real.pi * s) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  rw [neckInner, neckLevel_of_le (one_add_cos_le_of_sin_sq_lt hc hs)]
  congr 1
  unfold holeRadius
  field_simp
  ring

/-- On the rays of the window `cos (2πs) < 0`, `|sin (2πs)| < 1/100` the outer edge of the
dumbbell is the edge of the straight strips `||im z| - 1 / (20 g)| ≤ 1 / (1600 g)`. -/
theorem neckOuter_eq_horizRadius (hg : 2 ≤ g) {s : ℝ} (hc : Real.cos (2 * Real.pi * s) < 0)
    (hs : Real.sin (2 * Real.pi * s) ^ 2 < (1 / 100) ^ 2) :
    neckOuter g s = horizRadius (3 * holeRadius g) (1 / (20 * g) + 1 / (1600 * g))
      (2 * Real.pi * s) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  rw [neckOuter, neckLevel_of_le (one_add_cos_le_of_sin_sq_lt hc hs)]
  congr 1
  unfold holeRadius
  field_simp

/-! ### The points of the strips as points of the band -/

/-- **The side of the loop chart.**  A point `z` whose two-centre coordinate
`(z - m) ^ 2 - f ^ 2` has the polar coordinates `(R, 4πs)` is the point of the loop chart at
the angle `s`, of the two angles with this double, on whose side it lies. -/
theorem loopChart_eq_of_sq_eq_of_re_pos {m z : ℂ} {f s R : ℝ}
    (h : (z - m) ^ 2 = (f : ℂ) ^ 2 + R * curve (2 * s))
    (hside : 0 < ((z - m) * curve (-s)).re) : loopChart m f (s, R) = z := by
  rcases loopChart_eq_or_of_sq_eq h with h1 | h1
  · exact h1
  · exfalso
    rw [loopChart_add_half] at h1
    have h2 : (z - m) * curve (-s) = -csqrt (R + (f : ℂ) ^ 2 * curve (-(2 * s))) := by
      have h3 := curve_mul_curve_neg s
      rw [← h1, loopChart]
      linear_combination (-csqrt (R + (f : ℂ) ^ 2 * curve (-(2 * s)))) * h3
    rw [h2, Complex.neg_re] at hside
    linarith [re_csqrt_nonneg ((R : ℂ) + (f : ℂ) ^ 2 * curve (-(2 * s)))]

/-- **The points of the strips as points of the band.**  A point `z` of the horizontal lines
at the distance `(3/20 + 3/1600 ψ(t)) ρ` from the axis of the holes, whose two-centre
coordinate has the polar coordinates `(R, 4πs)` with an angle at which the curves of the
levels are horizontal lines, and which lies on the side of the loop chart at the angle `s`, is
the point of the band with the parameters `(s, t)`. -/
theorem dumbbellBand_eq_of_im_eq (hg : 0 < g) {s t R : ℝ} {z : ℂ}
    (hs : 1 + Real.cos (2 * Real.pi * (2 * s)) ≤ 1 / 4000) (hR : 0 < R)
    (hz : (z - (neckCentre g : ℂ)) ^ 2 =
      ((3 * holeRadius g : ℝ) : ℂ) ^ 2 + R * curve (2 * s))
    (him : |(z - (neckCentre g : ℂ)).im| = (3 / 20 + 3 / 1600 * bandClamp t) * holeRadius g)
    (hside : 0 < ((z - (neckCentre g : ℂ)) * curve (-s)).re) :
    dumbbellBand g (s, t) = z := by
  have hρ := holeRadius_pos hg
  have hψ := abs_lt.1 (abs_bandClamp_lt t)
  have hτ : 0 < (3 / 20 + 3 / 1600 * bandClamp t) * holeRadius g := mul_pos (by linarith) hρ
  have hα : Real.cos (2 * Real.pi * (2 * s)) < 1 := by linarith
  have hW : (z - (neckCentre g : ℂ)) ^ 2 =
      (R : ℂ) * Complex.exp (((2 * Real.pi * (2 * s) : ℝ) : ℂ) * Complex.I) +
        ((3 * holeRadius g : ℝ) : ℂ) ^ 2 := by
    rw [hz, curve_eq_exp, add_comm]
  have hrad : dumbbellRadius g (s, t) = R := by
    rw [dumbbellRadius, neckLevel_of_le hs]
    exact (eq_horizRadius_of_abs_im_eq hτ hα hR.le hW him).symm
  rw [dumbbellBand, chartBand, hrad]
  exact loopChart_eq_of_sq_eq_of_re_pos hz hside

end Surface.StandardModel
