import Canon.Lemmas.Skein.GridState
import Canon.Lemmas.Skein.CheckerLattice
import Canon.Lemmas.Skein.TrivialKnot
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The rounded square band

Smoothing the four crossings at the corners of a unit square of the grid, in the way that cuts
the corners of the square off, leaves a band around the boundary of the square: a rounded square.
In the diagonal coordinates `ξ = X - Y`, `η = X + Y` about the centre of the square it is the
region where `corner l ξ + corner l η` lies within `l / 2` of `1`.  This file defines this band
and the two states of the grid all of whose tiles are smoothed in this way, and shows that the
rounded square is a trivial loop: its class in the skein module is `-(A² + A⁻²)` times the class
of the empty link.

The rounded square is the image of a round annulus under the map
`(x, y) ↦ (M x, M y)` of the diagonal coordinates, where `M` is the inverse of the rounded corner
on the positive reals, extended to an odd function.  This product map is not differentiable on
the two axes; it is corrected there by a shear supported near the axes and away from the origin
(`CornerShear.cornerShear`), which does not move the band.  The corrected map is an injective
immersion of the plane, and so is its convex combination with the identity; this gives the
isotopy from the rounded square to a round annulus.

## Main definitions

* `CornerShear.cornerShear m D χ σ`: the product map `(m x, m y)` corrected by shears along the
  four half-axes.
* `Skein.loopBand l c`: the rounded square band about the centre `c`, at scale `l`.
* `Skein.loopState e`: the state with a `0`-smoothing at the grid points `(a, b)` with `a + b + e`
  even and an `∞`-smoothing at the others.

## Main results

* `CornerShear.IsCornerData.injective`, `CornerShear.IsCornerData.injective_fderiv`: the
  corrected product map is an injective immersion.
* `Skein.IsLatticeCover.mk_loopBand`: the class of the rounded square in a quotient of `ℝ³` by
  the checkerboard lattice.
* `Skein.saturation_loopBand`: the grid link of the state of rounded squares consists of the
  translates of one rounded square under the checkerboard lattice.
* `Skein.IsLatticeCover.exists_mk_gridSet_loopState`: the class of the image of the grid link of
  the state of rounded squares.
-/

open scoped ContDiff Topology Manifold
open Set

noncomputable section

namespace CornerShear

/-- The map of the plane `(x, y) ↦ (m x + σ x * χ (x² + y²) * D y, m y + σ y * χ (x² + y²) * D x)`:
the product map `(m x, m y)` corrected by shears along the four half-axes. -/
def cornerShear (m D χ σ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (m p.1 + σ p.1 * χ (p.1 ^ 2 + p.2 ^ 2) * D p.2, m p.2 + σ p.2 * χ (p.1 ^ 2 + p.2 ^ 2) * D p.1)

/-- The hypotheses under which the corrected product map is an injective immersion of the plane:
`m` is differentiable with positive derivative and strictly increasing; the defect `D` is
differentiable, nonnegative and vanishes outside `(-x₁, x₁)`; the step `χ` is differentiable,
nondecreasing and vanishes up to `v₀ > 2 x₁²`; and `σ` is differentiable and equal to the sign
outside `(-x₁, x₁)`. -/
structure IsCornerData (x₁ v₀ : ℝ) (m D χ σ : ℝ → ℝ) : Prop where
  /-- The half-width of the interval carrying the defect is positive. -/
  pos : 0 < x₁
  /-- The step vanishes on a neighbourhood of the square carrying the defect. -/
  lt : 2 * x₁ ^ 2 < v₀
  /-- The function `m` is strictly increasing. -/
  strictMono : StrictMono m
  /-- The function `m` is differentiable. -/
  differentiable_m : Differentiable ℝ m
  /-- The derivative of `m` is positive. -/
  deriv_pos : ∀ x, 0 < deriv m x
  /-- The defect is nonnegative. -/
  nonneg : ∀ x, 0 ≤ D x
  /-- The defect vanishes outside `(-x₁, x₁)`. -/
  eq_zero : ∀ x, x₁ ≤ |x| → D x = 0
  /-- The defect is differentiable. -/
  differentiable_D : Differentiable ℝ D
  /-- The step is nondecreasing. -/
  monotone : Monotone χ
  /-- The step vanishes up to `v₀`. -/
  step_zero : ∀ v, v ≤ v₀ → χ v = 0
  /-- The step is differentiable. -/
  differentiable_χ : Differentiable ℝ χ
  /-- The sign is `1` from `x₁` on. -/
  sign_pos : ∀ x, x₁ ≤ x → σ x = 1
  /-- The sign is `-1` up to `-x₁`. -/
  sign_neg : ∀ x, x ≤ -x₁ → σ x = -1
  /-- The sign is differentiable. -/
  differentiable_σ : Differentiable ℝ σ

variable {x₁ v₀ : ℝ} {m D χ σ : ℝ → ℝ}

/-- The corrected product map commutes with the exchange of the two coordinates. -/
theorem cornerShear_swap (m D χ σ : ℝ → ℝ) (p : ℝ × ℝ) :
    cornerShear m D χ σ p.swap = (cornerShear m D χ σ p).swap := by
  simp only [cornerShear, Prod.swap, add_comm (p.2 ^ 2) (p.1 ^ 2)]

namespace IsCornerData

/-- The step is nonnegative. -/
theorem step_nonneg (h : IsCornerData x₁ v₀ m D χ σ) (v : ℝ) : 0 ≤ χ v := by
  rcases le_total v v₀ with hv | hv
  · rw [h.step_zero v hv]
  · rw [← h.step_zero v₀ le_rfl]
    exact h.monotone hv

/-- The step vanishes on the open square carrying the defect. -/
theorem step_eq_zero_of_abs_lt (h : IsCornerData x₁ v₀ m D χ σ) {x y : ℝ} (hx : |x| < x₁)
    (hy : |y| < x₁) : χ (x ^ 2 + y ^ 2) = 0 := by
  refine h.step_zero _ ?_
  have h1 : x ^ 2 < x₁ ^ 2 := sq_lt_sq' (abs_lt.1 hx).1 (abs_lt.1 hx).2
  have h2 : y ^ 2 < x₁ ^ 2 := sq_lt_sq' (abs_lt.1 hy).1 (abs_lt.1 hy).2
  linarith [h.lt]

/-- The correction of a coordinate vanishes where that coordinate lies in `(-x₁, x₁)`. -/
theorem correction_eq_zero (h : IsCornerData x₁ v₀ m D χ σ) {x y : ℝ} (hx : |x| < x₁) :
    σ x * χ (x ^ 2 + y ^ 2) * D y = 0 := by
  rcases lt_or_ge |y| x₁ with hy | hy
  · rw [h.step_eq_zero_of_abs_lt hx hy, mul_zero, zero_mul]
  · rw [h.eq_zero y hy, mul_zero]

/-- For fixed `x` the correction `y ↦ σ y * χ (x² + y²) * D x` of the second coordinate is
nondecreasing. -/
theorem monotone_correction (h : IsCornerData x₁ v₀ m D χ σ) (x : ℝ) :
    Monotone fun y => σ y * χ (x ^ 2 + y ^ 2) * D x := by
  rcases le_or_gt x₁ |x| with hx | hx
  · have h0 : (fun y => σ y * χ (x ^ 2 + y ^ 2) * D x) = fun _ => 0 := by
      funext y
      rw [h.eq_zero x hx, mul_zero]
    rw [h0]
    exact monotone_const
  · intro y y' hyy'
    refine mul_le_mul_of_nonneg_right ?_ (h.nonneg x)
    have hpos := h.pos
    rcases le_or_gt y (-x₁) with hy | hy
    · rw [h.sign_neg y hy]
      rcases le_or_gt y' (-x₁) with hy' | hy'
      · rw [h.sign_neg y' hy']
        have hsq : x ^ 2 + y' ^ 2 ≤ x ^ 2 + y ^ 2 := by nlinarith
        have := h.monotone hsq
        linarith
      · rcases lt_or_ge y' x₁ with hy'' | hy''
        · rw [h.step_eq_zero_of_abs_lt hx (abs_lt.2 ⟨hy', hy''⟩), mul_zero]
          linarith [h.step_nonneg (x ^ 2 + y ^ 2)]
        · rw [h.sign_pos y' hy'']
          linarith [h.step_nonneg (x ^ 2 + y ^ 2), h.step_nonneg (x ^ 2 + y' ^ 2)]
    · rcases lt_or_ge y x₁ with hy₂ | hy₂
      · rw [h.step_eq_zero_of_abs_lt hx (abs_lt.2 ⟨hy, hy₂⟩), mul_zero]
        rcases lt_or_ge y' x₁ with hy'' | hy''
        · rw [h.step_eq_zero_of_abs_lt hx (abs_lt.2 ⟨by linarith, hy''⟩), mul_zero]
        · rw [h.sign_pos y' hy'']
          linarith [h.step_nonneg (x ^ 2 + y' ^ 2)]
      · rw [h.sign_pos y hy₂, h.sign_pos y' (hy₂.trans hyy')]
        have hsq : x ^ 2 + y ^ 2 ≤ x ^ 2 + y' ^ 2 := by nlinarith
        have := h.monotone hsq
        linarith

/-- For fixed `x` the second coordinate of the corrected product map is strictly increasing in
`y`. -/
theorem strictMono_snd (h : IsCornerData x₁ v₀ m D χ σ) (x : ℝ) :
    StrictMono fun y => m y + σ y * χ (x ^ 2 + y ^ 2) * D x :=
  h.strictMono.add_monotone (h.monotone_correction x)

/-- Where the first coordinate lies in `(-x₁, x₁)`, the first coordinate of the image is `m x`. -/
theorem fst_eq (h : IsCornerData x₁ v₀ m D χ σ) {p : ℝ × ℝ} (hp : |p.1| < x₁) :
    (cornerShear m D χ σ p).1 = m p.1 := by
  simp only [cornerShear]
  rw [h.correction_eq_zero hp, add_zero]

/-- The first coordinate of the image lies in `(m (-x₁), m x₁)` exactly when the first coordinate
lies in `(-x₁, x₁)`. -/
theorem abs_fst_lt_of_fst_eq (h : IsCornerData x₁ v₀ m D χ σ) {p q : ℝ × ℝ}
    (hpq : (cornerShear m D χ σ p).1 = (cornerShear m D χ σ q).1) (hp : |p.1| < x₁) :
    |q.1| < x₁ := by
  by_contra hq
  rw [not_lt] at hq
  have h1 := h.fst_eq hp
  have h2 : m (-x₁) < m p.1 := h.strictMono (abs_lt.1 hp).1
  have h3 : m p.1 < m x₁ := h.strictMono (abs_lt.1 hp).2
  have hD := h.nonneg q.2
  have hχ := h.step_nonneg (q.1 ^ 2 + q.2 ^ 2)
  rcases le_abs.1 hq with hq' | hq'
  · have h4 : m x₁ ≤ (cornerShear m D χ σ q).1 := by
      simp only [cornerShear]
      rw [h.sign_pos q.1 hq', one_mul]
      have := h.strictMono.monotone hq'
      nlinarith
    linarith
  · have h4 : (cornerShear m D χ σ q).1 ≤ m (-x₁) := by
      simp only [cornerShear]
      rw [h.sign_neg q.1 (by linarith)]
      have := h.strictMono.monotone (show q.1 ≤ -x₁ by linarith)
      nlinarith
    linarith

/-- Two points with the same image, the first of which has its first coordinate in `(-x₁, x₁)`,
are equal. -/
theorem eq_of_abs_fst_lt (h : IsCornerData x₁ v₀ m D χ σ) {p q : ℝ × ℝ}
    (hpq : cornerShear m D χ σ p = cornerShear m D χ σ q) (hp : |p.1| < x₁) : p = q := by
  have h1 : (cornerShear m D χ σ p).1 = (cornerShear m D χ σ q).1 := congrArg Prod.fst hpq
  have h2 : (cornerShear m D χ σ p).2 = (cornerShear m D χ σ q).2 := congrArg Prod.snd hpq
  have hq := h.abs_fst_lt_of_fst_eq h1 hp
  rw [h.fst_eq hp, h.fst_eq hq] at h1
  have e1 : p.1 = q.1 := h.strictMono.injective h1
  have e2 : p.2 = q.2 := by
    refine (h.strictMono_snd p.1).injective ?_
    simp only [cornerShear] at h2
    rw [← e1] at h2
    exact h2
  exact Prod.ext e1 e2

/-- The corrected product map is injective. -/
theorem injective (h : IsCornerData x₁ v₀ m D χ σ) :
    Function.Injective (cornerShear m D χ σ) := by
  intro p q hpq
  by_cases hp1 : |p.1| < x₁
  · exact h.eq_of_abs_fst_lt hpq hp1
  by_cases hp2 : |p.2| < x₁
  · have hs : cornerShear m D χ σ p.swap = cornerShear m D χ σ q.swap := by
      rw [cornerShear_swap, cornerShear_swap, hpq]
    have := h.eq_of_abs_fst_lt hs hp2
    exact Prod.swap_injective this
  by_cases hq1 : |q.1| < x₁
  · exact (h.eq_of_abs_fst_lt hpq.symm hq1).symm
  by_cases hq2 : |q.2| < x₁
  · have hs : cornerShear m D χ σ q.swap = cornerShear m D χ σ p.swap := by
      rw [cornerShear_swap, cornerShear_swap, hpq]
    have := h.eq_of_abs_fst_lt hs hq2
    exact (Prod.swap_injective this).symm
  rw [not_lt] at hp1 hp2 hq1 hq2
  have h1 : (cornerShear m D χ σ p).1 = (cornerShear m D χ σ q).1 := congrArg Prod.fst hpq
  have h2 : (cornerShear m D χ σ p).2 = (cornerShear m D χ σ q).2 := congrArg Prod.snd hpq
  simp only [cornerShear] at h1 h2
  rw [h.eq_zero p.2 hp2, h.eq_zero q.2 hq2, mul_zero, mul_zero, add_zero, add_zero] at h1
  rw [h.eq_zero p.1 hp1, h.eq_zero q.1 hq1, mul_zero, mul_zero, add_zero, add_zero] at h2
  exact Prod.ext (h.strictMono.injective h1) (h.strictMono.injective h2)

/-- The corrected product map is differentiable. -/
theorem differentiable (h : IsCornerData x₁ v₀ m D χ σ) :
    Differentiable ℝ (cornerShear m D χ σ) := by
  have hm := h.differentiable_m
  have hD := h.differentiable_D
  have hχ := h.differentiable_χ
  have hσ := h.differentiable_σ
  have h1 : Differentiable ℝ fun p : ℝ × ℝ => p.1 := differentiable_fst
  have h2 : Differentiable ℝ fun p : ℝ × ℝ => p.2 := differentiable_snd
  have hr : Differentiable ℝ fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 := (h1.pow 2).add (h2.pow 2)
  exact ((hm.comp h1).add (((hσ.comp h1).mul (hχ.comp hr)).mul (hD.comp h2))).prodMk
    ((hm.comp h2).add (((hσ.comp h2).mul (hχ.comp hr)).mul (hD.comp h1)))

/-- For fixed `x` the second coordinate of the corrected product map has positive derivative in
`y`. -/
theorem deriv_snd_pos (h : IsCornerData x₁ v₀ m D χ σ) (x y : ℝ) :
    0 < deriv (fun y => m y + σ y * χ (x ^ 2 + y ^ 2) * D x) y := by
  have hK : DifferentiableAt ℝ (fun y => σ y * χ (x ^ 2 + y ^ 2) * D x) y := by
    have hr : Differentiable ℝ fun y : ℝ => x ^ 2 + y ^ 2 :=
      (differentiable_const _).add (differentiable_id.pow 2)
    exact (((h.differentiable_σ).mul (h.differentiable_χ.comp hr)).mul
      (differentiable_const _)).differentiableAt
  rw [deriv_fun_add (h.differentiable_m y) hK]
  have := (h.monotone_correction x).deriv_nonneg (x := y)
  linarith [h.deriv_pos y]

/-- The differential of the corrected product map is injective at the points near which the
first coordinate of the image is `m x`. -/
theorem injective_fderiv_of_eventually (h : IsCornerData x₁ v₀ m D χ σ) {p : ℝ × ℝ}
    (hev : ∀ᶠ q in 𝓝 p, (cornerShear m D χ σ q).1 = m q.1) :
    Function.Injective (fderiv ℝ (cornerShear m D χ σ) p) := by
  have hd : HasFDerivAt (cornerShear m D χ σ) (fderiv ℝ (cornerShear m D χ σ) p) p :=
    (h.differentiable p).hasFDerivAt
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  -- the first coordinate
  have hf1 : HasFDerivAt (fun q : ℝ × ℝ => (cornerShear m D χ σ q).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ (cornerShear m D χ σ) p)) p := hd.fst
  have hf2 : HasFDerivAt (fun q : ℝ × ℝ => m q.1)
      (deriv m p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (h.differentiable_m p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst
  have hf3 : HasFDerivAt (fun q : ℝ × ℝ => (cornerShear m D χ σ q).1)
      (deriv m p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hf2.congr_of_eventuallyEq hev
  have heq := hf1.unique hf3
  have hv1 : v.1 = 0 := by
    have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) heq
    have h2 : deriv m p.1 * v.1 = 0 := by
      have h1' : (fderiv ℝ (cornerShear m D χ σ) p v).1 = deriv m p.1 * v.1 := by
        simpa using h1
      rw [← h1', hv]
      rfl
    exact (mul_eq_zero.1 h2).resolve_left (h.deriv_pos p.1).ne'
  -- the second coordinate along the vertical line
  have hline : HasDerivAt (fun y : ℝ => (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hg : HasDerivAt (fun y : ℝ => cornerShear m D χ σ (p.1, y))
      (fderiv ℝ (cornerShear m D χ σ) p ((0 : ℝ), (1 : ℝ))) p.2 := by
    have hd' : HasFDerivAt (cornerShear m D χ σ) (fderiv ℝ (cornerShear m D χ σ) p)
        ((fun y : ℝ => (p.1, y)) p.2) := hd
    exact hd'.comp_hasDerivAt p.2 hline
  have hg2 : HasDerivAt (fun y : ℝ => m y + σ y * χ (p.1 ^ 2 + y ^ 2) * D p.1)
      (fderiv ℝ (cornerShear m D χ σ) p ((0 : ℝ), (1 : ℝ))).2 p.2 := hg.snd
  have hpos := h.deriv_snd_pos p.1 p.2
  rw [hg2.deriv] at hpos
  have hv' : v = v.2 • ((0 : ℝ), (1 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [hv1]
    · simp
  rw [hv', map_smul] at hv
  have h3 : v.2 * (fderiv ℝ (cornerShear m D χ σ) p ((0 : ℝ), (1 : ℝ))).2 = 0 :=
    congrArg Prod.snd hv
  have hv2 : v.2 = 0 := (mul_eq_zero.1 h3).resolve_right hpos.ne'
  exact Prod.ext hv1 hv2

/-- Near a point whose first coordinate lies in `(-x₁, x₁)`, or whose second coordinate lies
outside `[-x₁, x₁]`, or which lies where the step vanishes, the first coordinate of the image
is `m x`. -/
theorem eventually_fst_eq (h : IsCornerData x₁ v₀ m D χ σ) {p : ℝ × ℝ}
    (hp : |p.1| < x₁ ∨ x₁ < |p.2| ∨ p.1 ^ 2 + p.2 ^ 2 < v₀) :
    ∀ᶠ q in 𝓝 p, (cornerShear m D χ σ q).1 = m q.1 := by
  rcases hp with hp | hp | hp
  · have hc : ContinuousAt (fun q : ℝ × ℝ => |q.1|) p := continuous_fst.abs.continuousAt
    filter_upwards [hc.eventually_lt continuousAt_const hp] with q hq
    exact h.fst_eq hq
  · have hc : ContinuousAt (fun q : ℝ × ℝ => |q.2|) p := continuous_snd.abs.continuousAt
    filter_upwards [continuousAt_const.eventually_lt hc hp] with q hq
    simp only [cornerShear]
    rw [h.eq_zero q.2 hq.le, mul_zero, add_zero]
  · have hc : ContinuousAt (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) p :=
      ((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt
    filter_upwards [hc.eventually_lt continuousAt_const hp] with q hq
    simp only [cornerShear]
    rw [h.step_zero _ hq.le, mul_zero, zero_mul, add_zero]

/-- The differential of the corrected product map is injective at every point. -/
theorem injective_fderiv (h : IsCornerData x₁ v₀ m D χ σ) (p : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (cornerShear m D χ σ) p) := by
  by_cases hp : |p.1| < x₁ ∨ x₁ < |p.2| ∨ p.1 ^ 2 + p.2 ^ 2 < v₀
  · exact h.injective_fderiv_of_eventually (h.eventually_fst_eq hp)
  · have hq : |p.swap.1| < x₁ ∨ x₁ < |p.swap.2| ∨ p.swap.1 ^ 2 + p.swap.2 ^ 2 < v₀ := by
      by_contra hq
      push Not at hp hq
      obtain ⟨h1, h2, h3⟩ := hp
      obtain ⟨h4, h5, h6⟩ := hq
      simp only [Prod.fst_swap, Prod.snd_swap] at h4 h5 h6
      have e1 : |p.1| = x₁ := le_antisymm h5 h1
      have e2 : |p.2| = x₁ := le_antisymm h2 h4
      have e3 : p.1 ^ 2 + p.2 ^ 2 = 2 * x₁ ^ 2 := by
        rw [← sq_abs p.1, ← sq_abs p.2, e1, e2]
        ring
      linarith [h.lt]
    have hinj := h.injective_fderiv_of_eventually (h.eventually_fst_eq hq)
    have hd : HasFDerivAt (cornerShear m D χ σ) (fderiv ℝ (cornerShear m D χ σ) p.swap) p.swap :=
      (h.differentiable p.swap).hasFDerivAt
    have hsw : HasFDerivAt (fun q : ℝ × ℝ => q.swap)
        ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ × ℝ)) p :=
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt
    have hcomp : HasFDerivAt (fun q : ℝ × ℝ => (cornerShear m D χ σ q.swap).swap)
        ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ × ℝ).comp
          ((fderiv ℝ (cornerShear m D χ σ) p.swap).comp
            (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ × ℝ))) p :=
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt.comp p (hd.comp p hsw)
    have hfun : (fun q : ℝ × ℝ => (cornerShear m D χ σ q.swap).swap) = cornerShear m D χ σ := by
      funext q
      rw [cornerShear_swap, Prod.swap_swap]
    rw [hfun] at hcomp
    rw [hcomp.fderiv]
    exact (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).injective.comp
      (hinj.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).injective)

end IsCornerData

end CornerShear

namespace Skein

/-- The rounded square band of scale `l` about the point `c` of `ℝ³`: the points at the height of
`c` at which the sum of the rounded corners of the two diagonal coordinates about `c` lies within
`l / 2` of `1`.  It is a band of width `l / 2` around the boundary of the unit square centred at
`c`, with the four corners rounded off at scale `l`. -/
def loopBand (l : ℝ) (c : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = c 2 ∧
    |corner l ((p 0 - c 0) - (p 1 - c 1)) + corner l ((p 0 - c 0) + (p 1 - c 1)) - 1| ≤ l / 2}

/-- The state of the grid with a `0`-smoothing at the grid points `(a, b)` with `a + b + e` even
and an `∞`-smoothing at the others.  Its grid link consists of rounded squares. -/
def loopState (e : ℤ) (g : ℤ × ℤ) : Tile :=
  if 2 ∣ g.1 + g.2 + e then Tile.zero else Tile.infty

/-- The state of rounded squares is invariant under the checkerboard lattice. -/
theorem loopState_add (e : ℤ) {m n : ℤ} (h : 2 ∣ m - n) (a b : ℤ) :
    loopState e (a + m, b + n) = loopState e (a, b) := by
  unfold loopState
  have h1 : (2 : ℤ) ∣ a + m + (b + n) + e ↔ 2 ∣ a + b + e := by
    constructor <;> intro h' <;> omega
  simp only [h1]

/-- The rounded corner is positive. -/
theorem corner_pos {l : ℝ} (hl : 0 < l) (U : ℝ) : 0 < corner l U :=
  lt_of_lt_of_le hl (le_corner hl U)

/-- The square of the rounded corner. -/
theorem corner_sq {l : ℝ} (hl : 0 < l) (U : ℝ) :
    corner l U ^ 2 = U ^ 2 + l ^ 2 * Real.smoothTransition (2 - U ^ 2 / l ^ 2) := by
  unfold corner
  have h := smoothAbs_mul_self (U / l)
  have h2 : U / l * (U / l) = U ^ 2 / l ^ 2 := by
    field_simp
  rw [h2] at h
  rw [mul_pow, sq (smoothAbs (U / l)), h, mul_add]
  field_simp

/-- A smooth sign: the function `x / corner (1/3) x`, equal to `1` from `1/2` on and to `-1` up
to `-1/2`. -/
def smoothSign (x : ℝ) : ℝ :=
  x / corner (1 / 3) x

/-- The smooth sign is smooth. -/
theorem contDiff_smoothSign : ContDiff ℝ ∞ smoothSign :=
  contDiff_id.div (contDiff_corner _) fun x => (corner_pos (by norm_num) x).ne'

/-- The smooth sign is `1` from `1/2` on. -/
theorem smoothSign_of_le {x : ℝ} (h : 1 / 2 ≤ x) : smoothSign x = 1 := by
  unfold smoothSign
  rw [corner_eq_abs (by norm_num) (by rw [abs_of_pos (by linarith)]; linarith),
    abs_of_pos (by linarith)]
  exact div_self (by linarith)

/-- The smooth sign is odd. -/
theorem smoothSign_neg (x : ℝ) : smoothSign (-x) = -smoothSign x := by
  unfold smoothSign
  rw [corner_neg, neg_div]

/-- The smooth sign is `-1` up to `-1/2`. -/
theorem smoothSign_of_le_neg {x : ℝ} (h : x ≤ -(1 / 2)) : smoothSign x = -1 := by
  have h1 := smoothSign_of_le (x := -x) (by linarith)
  rw [smoothSign_neg] at h1
  linarith

/-- The smooth sign vanishes at the origin. -/
theorem smoothSign_zero : smoothSign 0 = 0 :=
  zero_div _

/-- The smooth sign has absolute value at most `1`. -/
theorem abs_smoothSign_le (x : ℝ) : |smoothSign x| ≤ 1 := by
  unfold smoothSign
  have hs := corner_pos (show (0 : ℝ) < 1 / 3 by norm_num) x
  rw [abs_div, abs_of_pos hs, div_le_one hs]
  exact abs_le_corner (by norm_num) x

/-- The product of a number and its smooth sign is positive unless the number vanishes. -/
theorem mul_smoothSign_pos {x : ℝ} (hx : x ≠ 0) : 0 < x * smoothSign x := by
  unfold smoothSign
  have hs := corner_pos (show (0 : ℝ) < 1 / 3 by norm_num) x
  rw [← mul_div_assoc]
  exact div_pos (mul_self_pos.2 hx) hs

/-- The smooth sign is nondecreasing. -/
theorem monotone_smoothSign : Monotone smoothSign := by
  have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → smoothSign x ≤ smoothSign y := by
    intro x y hx hxy
    unfold smoothSign
    have hl : (0 : ℝ) < 1 / 3 := by norm_num
    have hsx := corner_pos hl x
    have hsy := corner_pos hl y
    rw [div_le_div_iff₀ hsx hsy]
    have h1 : (x * corner (1 / 3) y) ^ 2 ≤ (y * corner (1 / 3) x) ^ 2 := by
      rw [mul_pow, mul_pow, corner_sq hl, corner_sq hl]
      have hx2 : x ^ 2 ≤ y ^ 2 := by nlinarith
      have hT : Real.smoothTransition (2 - y ^ 2 / (1 / 3) ^ 2) ≤
          Real.smoothTransition (2 - x ^ 2 / (1 / 3) ^ 2) := by
        refine Real.smoothTransition.monotone ?_
        have : x ^ 2 / (1 / 3 : ℝ) ^ 2 ≤ y ^ 2 / (1 / 3) ^ 2 :=
          div_le_div_of_nonneg_right hx2 (by norm_num)
        linarith
      have hT0 := Real.smoothTransition.nonneg (2 - y ^ 2 / (1 / 3) ^ 2)
      have hx0 : 0 ≤ x ^ 2 := sq_nonneg x
      nlinarith
    exact (pow_le_pow_iff_left₀ (mul_nonneg hx hsy.le) (mul_nonneg (hx.trans hxy) hsx.le)
      two_ne_zero).1 h1
  intro x y hxy
  rcases le_total 0 x with hx | hx
  · exact key x y hx hxy
  · rcases le_total 0 y with hy | hy
    · have h1 : smoothSign x ≤ 0 := by
        have := key 0 (-x) le_rfl (by linarith)
        rw [smoothSign_neg, smoothSign_zero] at this
        linarith
      have h2 : 0 ≤ smoothSign y := by
        have := key 0 y le_rfl hy
        rwa [smoothSign_zero] at this
      linarith
    · have := key (-y) (-x) (by linarith) (by linarith)
      rw [smoothSign_neg, smoothSign_neg] at this
      linarith

/-- The derivative of the smooth sign is positive at the origin. -/
theorem deriv_smoothSign_zero_pos : 0 < deriv smoothSign 0 := by
  have hl : (0 : ℝ) < 1 / 3 := by norm_num
  have hc : DifferentiableAt ℝ (corner (1 / 3)) 0 :=
    ((contDiff_corner _).differentiable (by simp)).differentiableAt
  have h := (hasDerivAt_id (0 : ℝ)).div hc.hasDerivAt (corner_pos hl 0).ne'
  have h' : deriv smoothSign 0 =
      (1 * corner (1 / 3) 0 - id 0 * deriv (corner (1 / 3)) 0) / corner (1 / 3) 0 ^ 2 := h.deriv
  rw [h']
  have hs := corner_pos hl 0
  simp only [id, zero_mul, sub_zero, one_mul]
  positivity

/-- The coordinate function of the map carrying round circles to rounded squares:
`x ↦ (1/2 - 5 l / 12 + (l / 6) x²) * smoothSign x`, an odd increasing function equal to
`±(1/2 - 5 l / 12 + (l / 6) x²)` outside `(-1/2, 1/2)`. -/
def loopM (l x : ℝ) : ℝ :=
  (1 / 2 - 5 * l / 12 + l / 6 * x ^ 2) * smoothSign x

/-- The coordinate function is smooth. -/
theorem contDiff_loopM (l : ℝ) : ContDiff ℝ ∞ (loopM l) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).mul contDiff_smoothSign

/-- The coordinate function from `1/2` on. -/
theorem loopM_of_le (l : ℝ) {x : ℝ} (h : 1 / 2 ≤ x) :
    loopM l x = 1 / 2 - 5 * l / 12 + l / 6 * x ^ 2 := by
  unfold loopM
  rw [smoothSign_of_le h, mul_one]

/-- The coordinate function is odd. -/
theorem loopM_neg (l x : ℝ) : loopM l (-x) = -loopM l x := by
  unfold loopM
  rw [smoothSign_neg, neg_sq, mul_neg]

/-- The coordinate function up to `-1/2`. -/
theorem loopM_of_le_neg (l : ℝ) {x : ℝ} (h : x ≤ -(1 / 2)) :
    loopM l x = -(1 / 2 - 5 * l / 12 + l / 6 * x ^ 2) := by
  unfold loopM
  rw [smoothSign_of_le_neg h, mul_neg, mul_one]

/-- The coefficient of the coordinate function is positive. -/
theorem loopM_coeff_pos {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) (x : ℝ) :
    0 < 1 / 2 - 5 * l / 12 + l / 6 * x ^ 2 := by
  have := sq_nonneg x
  nlinarith

/-- The coordinate function is bounded by its coefficient. -/
theorem abs_loopM_le {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) (x : ℝ) :
    |loopM l x| ≤ 1 / 2 - 5 * l / 12 + l / 6 * x ^ 2 := by
  unfold loopM
  rw [abs_mul, abs_of_pos (loopM_coeff_pos hl hl' x)]
  have h1 := abs_smoothSign_le x
  have h2 := loopM_coeff_pos hl hl' x
  nlinarith [abs_nonneg (smoothSign x)]

/-- The coordinate function is strictly increasing. -/
theorem strictMono_loopM {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) : StrictMono (loopM l) := by
  have key : ∀ x y : ℝ, 0 ≤ x → x < y → loopM l x < loopM l y := by
    intro x y hx hxy
    unfold loopM
    have h1 := loopM_coeff_pos hl hl' x
    have h2 : 1 / 2 - 5 * l / 12 + l / 6 * x ^ 2 < 1 / 2 - 5 * l / 12 + l / 6 * y ^ 2 := by
      have : x ^ 2 < y ^ 2 := by nlinarith
      nlinarith
    have h3 : smoothSign x ≤ smoothSign y := monotone_smoothSign hxy.le
    have h4 : 0 < smoothSign y := by
      have hy : 0 < y := lt_of_le_of_lt hx hxy
      have := mul_smoothSign_pos hy.ne'
      nlinarith
    calc (1 / 2 - 5 * l / 12 + l / 6 * x ^ 2) * smoothSign x
        ≤ (1 / 2 - 5 * l / 12 + l / 6 * x ^ 2) * smoothSign y :=
          mul_le_mul_of_nonneg_left h3 h1.le
      _ < (1 / 2 - 5 * l / 12 + l / 6 * y ^ 2) * smoothSign y :=
          mul_lt_mul_of_pos_right h2 h4
  have h0 : loopM l 0 = 0 := by
    unfold loopM
    rw [smoothSign_zero, mul_zero]
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · exact key x y hx hxy
  · rcases lt_or_ge 0 y with hy | hy
    · have h1 : loopM l x < 0 := by
        have := key 0 (-x) le_rfl (by linarith)
        rw [loopM_neg, h0] at this
        linarith
      have h2 : 0 < loopM l y := by
        have := key 0 y le_rfl hy
        rwa [h0] at this
      linarith
    · have := key (-y) (-x) (by linarith) (by linarith)
      rw [loopM_neg, loopM_neg] at this
      linarith

/-- The derivative of the coordinate function is positive. -/
theorem deriv_loopM_pos {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) (x : ℝ) : 0 < deriv (loopM l) x := by
  have hA : HasDerivAt (fun x : ℝ => 1 / 2 - 5 * l / 12 + l / 6 * x ^ 2) (l / 6 * (2 * x)) x := by
    have := ((hasDerivAt_pow 2 x).const_mul (l / 6)).const_add (1 / 2 - 5 * l / 12)
    simpa using this
  have hg : HasDerivAt smoothSign (deriv smoothSign x) x :=
    ((contDiff_smoothSign.differentiable (by simp)) x).hasDerivAt
  have h := hA.mul hg
  have h' : deriv (loopM l) x = l / 6 * (2 * x) * smoothSign x +
      (1 / 2 - 5 * l / 12 + l / 6 * x ^ 2) * deriv smoothSign x := h.deriv
  rw [h']
  have h1 := loopM_coeff_pos hl hl' x
  have h2 : 0 ≤ deriv smoothSign x := monotone_smoothSign.deriv_nonneg
  rcases eq_or_ne x 0 with rfl | hx
  · have h3 := deriv_smoothSign_zero_pos
    have : 0 < (1 / 2 - 5 * l / 12 + l / 6 * (0 : ℝ) ^ 2) * deriv smoothSign 0 := mul_pos h1 h3
    linarith
  · have h3 := mul_smoothSign_pos hx
    have h4 : 0 ≤ (1 / 2 - 5 * l / 12 + l / 6 * x ^ 2) * deriv smoothSign x := mul_nonneg h1.le h2
    nlinarith

/-- The defect of the coordinate function: the amount by which the rounded corner of `loopM l x`
falls short of the coefficient `1/2 - 5 l / 12 + (l / 6) x²`. -/
def loopD (l x : ℝ) : ℝ :=
  1 / 2 - 5 * l / 12 + l / 6 * x ^ 2 - corner l (loopM l x)

/-- The defect is smooth. -/
theorem contDiff_loopD (l : ℝ) : ContDiff ℝ ∞ (loopD l) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).sub
    ((contDiff_corner l).comp (contDiff_loopM l))

/-- The rounded corner of the coordinate function in terms of the defect. -/
theorem corner_loopM (l x : ℝ) :
    corner l (loopM l x) = 1 / 2 - 5 * l / 12 + l / 6 * x ^ 2 - loopD l x := by
  unfold loopD
  ring

/-- The defect is nonnegative. -/
theorem loopD_nonneg {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) (x : ℝ) : 0 ≤ loopD l x := by
  unfold loopD
  have h1 := abs_loopM_le hl hl' x
  have h2 := sq_nonneg x
  rcases le_or_gt (3 / 2 * l) |loopM l x| with h | h
  · rw [corner_eq_abs hl h]
    linarith
  · have h3 := corner_le hl (loopM l x)
    nlinarith

/-- The defect vanishes outside `(-1/2, 1/2)`. -/
theorem loopD_eq_zero {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) {x : ℝ} (hx : 1 / 2 ≤ |x|) :
    loopD l x = 0 := by
  unfold loopD
  have h2 := sq_nonneg x
  have h3 : 3 / 2 * l ≤ 1 / 2 - 5 * l / 12 + l / 6 * x ^ 2 := by nlinarith
  rcases le_abs.1 hx with h | h
  · rw [loopM_of_le l h, corner_eq_abs hl (by rw [abs_of_pos (loopM_coeff_pos hl hl' x)]; exact h3),
      abs_of_pos (loopM_coeff_pos hl hl' x), sub_self]
  · rw [loopM_of_le_neg l (by linarith), corner_neg,
      corner_eq_abs hl (by rw [abs_of_pos (loopM_coeff_pos hl hl' x)]; exact h3),
      abs_of_pos (loopM_coeff_pos hl hl' x), sub_self]

/-- The defect is at most the coefficient minus `l`. -/
theorem loopD_le {l : ℝ} (hl : 0 < l) (x : ℝ) :
    loopD l x ≤ 1 / 2 - 5 * l / 12 + l / 6 * x ^ 2 - l := by
  unfold loopD
  linarith [le_corner hl (loopM l x)]

/-- The step: a smooth nondecreasing function equal to `0` up to `1` and to `1` from `2` on. -/
def loopStep (v : ℝ) : ℝ :=
  Real.smoothTransition (v - 1)

/-- The step is smooth. -/
theorem contDiff_loopStep : ContDiff ℝ ∞ loopStep :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

/-- The step is nondecreasing. -/
theorem monotone_loopStep : Monotone loopStep := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

/-- The step vanishes up to `1`. -/
theorem loopStep_eq_zero {v : ℝ} (h : v ≤ 1) : loopStep v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The step is `1` from `2` on. -/
theorem loopStep_eq_one {v : ℝ} (h : 2 ≤ v) : loopStep v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The step is nonnegative. -/
theorem loopStep_nonneg (v : ℝ) : 0 ≤ loopStep v :=
  Real.smoothTransition.nonneg _

/-- The step is at most `1`. -/
theorem loopStep_le_one (v : ℝ) : loopStep v ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The functions of the straight-line family joining the map to rounded squares (`u = 0`) with
the homothety of ratio `κ` (`u = 1`) satisfy the hypotheses of the corrected product map. -/
theorem isCornerData_loop {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) {κ : ℝ} (hκ : 0 < κ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    CornerShear.IsCornerData (1 / 2) 1 (fun x => (1 - u) * loopM l x + u * (κ * x))
      (fun x => (1 - u) * loopD l x) loopStep smoothSign := by
  have hm : Differentiable ℝ (loopM l) := (contDiff_loopM l).differentiable (by simp)
  have hu0 : 0 ≤ 1 - u := by linarith [hu.2]
  have hlin : Differentiable ℝ fun x : ℝ => u * (κ * x) :=
    (differentiable_const _).mul ((differentiable_const _).mul differentiable_id)
  refine
    { pos := by norm_num
      lt := by norm_num
      strictMono := ?_
      differentiable_m := ((differentiable_const _).mul hm).add hlin
      deriv_pos := ?_
      nonneg := fun x => mul_nonneg hu0 (loopD_nonneg hl hl' x)
      eq_zero := fun x hx => by rw [loopD_eq_zero hl hl' hx, mul_zero]
      differentiable_D :=
        (differentiable_const _).mul ((contDiff_loopD l).differentiable (by simp))
      monotone := monotone_loopStep
      step_zero := fun v hv => loopStep_eq_zero hv
      differentiable_χ := contDiff_loopStep.differentiable (by simp)
      sign_pos := fun x hx => smoothSign_of_le hx
      sign_neg := fun x hx => smoothSign_of_le_neg hx
      differentiable_σ := contDiff_smoothSign.differentiable (by simp) }
  · intro x y hxy
    have h1 := strictMono_loopM hl hl' hxy
    show (1 - u) * loopM l x + u * (κ * x) < (1 - u) * loopM l y + u * (κ * y)
    rcases eq_or_lt_of_le hu0 with h0 | h0
    · have hu1 : u = 1 := by linarith
      rw [hu1]
      nlinarith
    · have h2 : (1 - u) * loopM l x < (1 - u) * loopM l y := mul_lt_mul_of_pos_left h1 h0
      have h3 : u * (κ * x) ≤ u * (κ * y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy.le hκ.le) hu.1
      linarith
  · intro x
    have h1 : HasDerivAt (fun x => (1 - u) * loopM l x + u * (κ * x))
        ((1 - u) * deriv (loopM l) x + u * (κ * 1)) x :=
      ((hm x).hasDerivAt.const_mul (1 - u)).add
        (((hasDerivAt_id x).const_mul κ).const_mul u)
    rw [h1.deriv]
    have h2 := deriv_loopM_pos hl hl' x
    rcases eq_or_lt_of_le hu0 with h0 | h0
    · have hu1 : u = 1 := by linarith
      rw [hu1]
      nlinarith
    · have h3 : 0 < (1 - u) * deriv (loopM l) x := mul_pos h0 h2
      have h4 : 0 ≤ u * (κ * 1) := mul_nonneg hu.1 (by linarith)
      linarith

/-- The straight-line family of maps of the plane joining the map which carries round circles to
rounded squares (`u = 0`) with the homothety of ratio `κ` (`u = 1`). -/
def loopMap (l κ u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  CornerShear.cornerShear (fun x => (1 - u) * loopM l x + u * (κ * x))
    (fun x => (1 - u) * loopD l x) loopStep smoothSign p

/-- The first member of the family. -/
theorem loopMap_zero (l κ : ℝ) (p : ℝ × ℝ) :
    loopMap l κ 0 p =
      (loopM l p.1 + smoothSign p.1 * loopStep (p.1 ^ 2 + p.2 ^ 2) * loopD l p.2,
        loopM l p.2 + smoothSign p.2 * loopStep (p.1 ^ 2 + p.2 ^ 2) * loopD l p.1) := by
  simp [loopMap, CornerShear.cornerShear]

/-- The last member of the family is the homothety of ratio `κ`. -/
theorem loopMap_one (l κ : ℝ) (p : ℝ × ℝ) : loopMap l κ 1 p = (κ * p.1, κ * p.2) := by
  simp [loopMap, CornerShear.cornerShear]

/-- The maps of the family commute with the exchange of the coordinates. -/
theorem loopMap_swap (l κ u : ℝ) (p : ℝ × ℝ) : loopMap l κ u p.swap = (loopMap l κ u p).swap :=
  CornerShear.cornerShear_swap _ _ _ _ p

/-- The maps of the family are injective. -/
theorem injective_loopMap {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) {κ : ℝ} (hκ : 0 < κ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : Function.Injective (loopMap l κ u) :=
  (isCornerData_loop hl hl' hκ hu).injective

/-- The maps of the family are differentiable. -/
theorem differentiable_loopMap {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) {κ : ℝ} (hκ : 0 < κ)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : Differentiable ℝ (loopMap l κ u) :=
  (isCornerData_loop hl hl' hκ hu).differentiable

/-- The maps of the family have injective differential at every point. -/
theorem injective_fderiv_loopMap {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) {κ : ℝ} (hκ : 0 < κ)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (loopMap l κ u) p) :=
  (isCornerData_loop hl hl' hκ hu).injective_fderiv p

/-- The family is smooth in the parameter and the point together. -/
theorem contDiff_loopMap (l κ : ℝ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => loopMap l κ x.1 x.2 := by
  have hu : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.1 := contDiff_fst
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.2 := contDiff_snd.comp contDiff_snd
  have hr : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.1 ^ 2 + x.2.2 ^ 2 := (h1.pow 2).add (h2.pow 2)
  have hχ : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => loopStep (x.2.1 ^ 2 + x.2.2 ^ 2) :=
    contDiff_loopStep.comp hr
  have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => 1 - x.1 := contDiff_const.sub hu
  exact (((hc.mul ((contDiff_loopM l).comp h1)).add (hu.mul (contDiff_const.mul h1))).add
    (((contDiff_smoothSign.comp h1).mul hχ).mul (hc.mul ((contDiff_loopD l).comp h2)))).prodMk
    (((hc.mul ((contDiff_loopM l).comp h2)).add (hu.mul (contDiff_const.mul h2))).add
    (((contDiff_smoothSign.comp h2).mul hχ).mul (hc.mul ((contDiff_loopD l).comp h1))))

/-- The maps of the family send the disc of radius `2 √2` into the open square of half-side
`1`: first coordinate. -/
theorem abs_loopMap_fst_lt {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) {κ : ℝ} (hκ : 0 < κ)
    (hκ' : κ ≤ 1 / 3) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 8) : |(loopMap l κ u p).1| < 1 := by
  have hu0 : 0 ≤ 1 - u := by linarith [hu.2]
  have hval : (loopMap l κ u p).1 = (1 - u) * loopM l p.1 + u * (κ * p.1) +
      smoothSign p.1 * loopStep (p.1 ^ 2 + p.2 ^ 2) * ((1 - u) * loopD l p.2) := rfl
  have h1 := abs_loopM_le hl hl' p.1
  have h2 := loopD_le hl p.2
  have h3 := loopD_nonneg hl hl' p.2
  have h4 := abs_smoothSign_le p.1
  have h5 := loopStep_nonneg (p.1 ^ 2 + p.2 ^ 2)
  have h6 := loopStep_le_one (p.1 ^ 2 + p.2 ^ 2)
  have hx : |p.1| < 3 := by
    have : p.1 ^ 2 < 3 ^ 2 := by nlinarith [sq_nonneg p.2]
    exact abs_lt_of_sq_lt_sq this (by norm_num)
  have hk : κ * |p.1| < 1 := by nlinarith [abs_nonneg p.1]
  have e1 : |(1 - u) * loopM l p.1| ≤ (1 - u) * (1 / 2 - 5 * l / 12 + l / 6 * p.1 ^ 2) := by
    rw [abs_mul, abs_of_nonneg hu0]
    exact mul_le_mul_of_nonneg_left h1 hu0
  have e2 : |u * (κ * p.1)| = u * (κ * |p.1|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hu.1, abs_of_pos hκ]
  have e3 : |smoothSign p.1 * loopStep (p.1 ^ 2 + p.2 ^ 2) * ((1 - u) * loopD l p.2)| ≤
      (1 - u) * (1 / 2 - 5 * l / 12 + l / 6 * p.2 ^ 2 - l) := by
    rw [abs_mul, abs_mul, abs_of_nonneg h5, abs_of_nonneg (mul_nonneg hu0 h3)]
    have h7 : |smoothSign p.1| * loopStep (p.1 ^ 2 + p.2 ^ 2) ≤ 1 := by
      nlinarith [abs_nonneg (smoothSign p.1)]
    have h8 : 0 ≤ |smoothSign p.1| * loopStep (p.1 ^ 2 + p.2 ^ 2) :=
      mul_nonneg (abs_nonneg _) h5
    have h9 : (1 - u) * loopD l p.2 ≤ (1 - u) * (1 / 2 - 5 * l / 12 + l / 6 * p.2 ^ 2 - l) :=
      mul_le_mul_of_nonneg_left h2 hu0
    have h10 : 0 ≤ (1 - u) * loopD l p.2 := mul_nonneg hu0 h3
    nlinarith
  rw [hval]
  have hsum := (abs_add_le ((1 - u) * loopM l p.1 + u * (κ * p.1))
    (smoothSign p.1 * loopStep (p.1 ^ 2 + p.2 ^ 2) * ((1 - u) * loopD l p.2))).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  rw [e2] at hsum
  have hμ : 0 < min (l / 2) (1 - κ * |p.1|) := lt_min (by linarith) (by linarith)
  have ha : min (l / 2) (1 - κ * |p.1|) ≤ l / 2 := min_le_left _ _
  have hb : min (l / 2) (1 - κ * |p.1|) ≤ 1 - κ * |p.1| := min_le_right _ _
  have hc1 : (1 - u) * min (l / 2) (1 - κ * |p.1|) ≤ (1 - u) * (l / 2) :=
    mul_le_mul_of_nonneg_left ha hu0
  have hc2 : u * min (l / 2) (1 - κ * |p.1|) ≤ u * (1 - κ * |p.1|) :=
    mul_le_mul_of_nonneg_left hb hu.1
  have hfin : (1 - u) * (1 / 2 - 5 * l / 12 + l / 6 * p.1 ^ 2) + u * (κ * |p.1|) +
      (1 - u) * (1 / 2 - 5 * l / 12 + l / 6 * p.2 ^ 2 - l) < 1 := by
    have e : (1 - u) * (1 / 2 - 5 * l / 12 + l / 6 * p.1 ^ 2) + u * (κ * |p.1|) +
        (1 - u) * (1 / 2 - 5 * l / 12 + l / 6 * p.2 ^ 2 - l) =
        1 - ((1 - u) * (11 * l / 6 - l / 6 * (p.1 ^ 2 + p.2 ^ 2)) + u * (1 - κ * |p.1|)) := by
      ring
    rw [e]
    have h11 : (1 - u) * (l / 2) ≤ (1 - u) * (11 * l / 6 - l / 6 * (p.1 ^ 2 + p.2 ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ hu0
      nlinarith
    nlinarith
  linarith

/-- The maps of the family send the disc of radius `2 √2` into the open square of half-side
`1`: second coordinate. -/
theorem abs_loopMap_snd_lt {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) {κ : ℝ} (hκ : 0 < κ)
    (hκ' : κ ≤ 1 / 3) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 8) : |(loopMap l κ u p).2| < 1 := by
  have h := abs_loopMap_fst_lt hl hl' hκ hκ' hu (p := p.swap)
    (by rw [Prod.fst_swap, Prod.snd_swap, add_comm]; exact hp)
  rwa [loopMap_swap] at h

/-- The rounded corner of a value of the coordinate function outside `(-1/2, 1/2)`, pushed
outwards by `d ≥ 0`. -/
theorem corner_loopM_add {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) {y : ℝ} (hy : 1 / 2 ≤ |y|)
    {d : ℝ} (hd : 0 ≤ d) :
    corner l (loopM l y + smoothSign y * d) = 1 / 2 - 5 * l / 12 + l / 6 * y ^ 2 + d := by
  have h2 := sq_nonneg y
  have h3 : 3 / 2 * l ≤ 1 / 2 - 5 * l / 12 + l / 6 * y ^ 2 + d := by nlinarith
  have h4 : 0 < 1 / 2 - 5 * l / 12 + l / 6 * y ^ 2 + d := by nlinarith
  rcases le_abs.1 hy with h | h
  · rw [loopM_of_le l h, smoothSign_of_le h, one_mul,
      corner_eq_abs hl (by rw [abs_of_pos h4]; exact h3), abs_of_pos h4]
  · rw [loopM_of_le_neg l (by linarith), smoothSign_of_le_neg (by linarith),
      show -(1 / 2 - 5 * l / 12 + l / 6 * y ^ 2) + -1 * d =
        -(1 / 2 - 5 * l / 12 + l / 6 * y ^ 2 + d) by ring, corner_neg,
      corner_eq_abs hl (by rw [abs_of_pos h4]; exact h3), abs_of_pos h4]

/-- On the points at distance at least `√2` from the origin, the sum of the rounded corners of
the two coordinates of the first map of the family is an affine function of the square of the
distance: the map carries round circles to rounded squares. -/
theorem corner_loopMap_zero {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) (κ : ℝ) {p : ℝ × ℝ}
    (hp : 2 ≤ p.1 ^ 2 + p.2 ^ 2) :
    corner l (loopMap l κ 0 p).1 + corner l (loopMap l κ 0 p).2 =
      1 - 5 * l / 6 + l / 6 * (p.1 ^ 2 + p.2 ^ 2) := by
  rw [loopMap_zero, loopStep_eq_one hp]
  simp only [mul_one]
  rcases lt_or_ge |p.1| (1 / 2) with hx | hx
  · have hy : 1 / 2 ≤ |p.2| := by
      have h1 : p.1 ^ 2 < (1 / 2) ^ 2 := sq_lt_sq' (abs_lt.1 hx).1 (abs_lt.1 hx).2
      have h2 : (1 / 2 : ℝ) ^ 2 ≤ p.2 ^ 2 := by nlinarith
      have h3 := sq_le_sq.1 h2
      rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h3
    rw [loopD_eq_zero hl hl' hy, mul_zero, add_zero, corner_loopM,
      corner_loopM_add hl hl' hy (loopD_nonneg hl hl' p.1)]
    ring
  · rw [loopD_eq_zero hl hl' hx, mul_zero, add_zero, corner_loopM,
      corner_loopM_add hl hl' hx (loopD_nonneg hl hl' p.2)]
    ring

/-- Every number of absolute value less than `loopM l (1/2)` is a value of the coordinate
function on `(-1/2, 1/2)`. -/
theorem exists_loopM_eq {l : ℝ} {ξ : ℝ} (hξ : |ξ| < 1 / 2 - 5 * l / 12 + l / 24) :
    ∃ x, |x| < 1 / 2 ∧ loopM l x = ξ := by
  have hc : ContinuousOn (loopM l) (Icc (-(1 / 2)) (1 / 2)) :=
    (contDiff_loopM l).continuous.continuousOn
  have h1 : loopM l (1 / 2) = 1 / 2 - 5 * l / 12 + l / 24 := by
    rw [loopM_of_le l le_rfl]
    ring
  have h2 : loopM l (-(1 / 2)) = -(1 / 2 - 5 * l / 12 + l / 24) := by
    rw [loopM_of_le_neg l le_rfl]
    ring
  have hivt := intermediate_value_Ioo (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2) hc
  have hmem : ξ ∈ Ioo (loopM l (-(1 / 2))) (loopM l (1 / 2)) := by
    rw [h1, h2]
    exact abs_lt.1 hξ
  obtain ⟨x, hx, hxξ⟩ := hivt hmem
  exact ⟨x, abs_lt.2 ⟨hx.1, hx.2⟩, hxξ⟩

/-- Every number `w` of absolute value at least `loopM l (1/2) + d` is a value at some `y`
outside `(-1/2, 1/2)` of the coordinate function pushed outwards by `d`. -/
theorem exists_loopM_add_eq {l : ℝ} (hl : 0 < l) {w d : ℝ}
    (hw : 1 / 2 - 5 * l / 12 + l / 24 + d ≤ |w|) :
    ∃ y, 1 / 2 ≤ |y| ∧ loopM l y + smoothSign y * d = w ∧
      l / 6 * y ^ 2 = |w| - (1 / 2 - 5 * l / 12) - d := by
  have hb : 0 < l / 6 := by positivity
  have hq : 1 / 4 ≤ (|w| - (1 / 2 - 5 * l / 12) - d) / (l / 6) := by
    rw [le_div_iff₀ hb]
    nlinarith
  have hρ2 : Real.sqrt ((|w| - (1 / 2 - 5 * l / 12) - d) / (l / 6)) ^ 2 =
      (|w| - (1 / 2 - 5 * l / 12) - d) / (l / 6) := Real.sq_sqrt (by linarith)
  have hρ1 : 1 / 2 ≤ Real.sqrt ((|w| - (1 / 2 - 5 * l / 12) - d) / (l / 6)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hbρ : l / 6 * Real.sqrt ((|w| - (1 / 2 - 5 * l / 12) - d) / (l / 6)) ^ 2 =
      |w| - (1 / 2 - 5 * l / 12) - d := by
    rw [hρ2]
    field_simp
  rcases le_or_gt 0 w with h0 | h0
  · refine ⟨Real.sqrt ((|w| - (1 / 2 - 5 * l / 12) - d) / (l / 6)), ?_, ?_, hbρ⟩
    · rw [abs_of_pos (by linarith)]
      exact hρ1
    · rw [loopM_of_le l hρ1, smoothSign_of_le hρ1, hbρ, abs_of_nonneg h0]
      ring
  · refine ⟨-Real.sqrt ((|w| - (1 / 2 - 5 * l / 12) - d) / (l / 6)), ?_, ?_, ?_⟩
    · rw [abs_neg, abs_of_pos (by linarith)]
      exact hρ1
    · rw [loopM_of_le_neg l (by linarith), smoothSign_of_le_neg (by linarith), neg_sq, hbρ,
        abs_of_neg h0]
      ring
    · rw [neg_sq]
      exact hbρ

/-- A point of the rounded square band in the coordinates `(ξ, η)` whose first coordinate is
small is the image under the first map of the family of a point at distance between `√2` and
`2 √2` from the origin. -/
theorem exists_loopMap_zero_eq_of_abs_lt {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) (κ : ℝ)
    {ξ η : ℝ} (h : |corner l ξ + corner l η - 1| ≤ l / 2)
    (hξ : |ξ| < 1 / 2 - 5 * l / 12 + l / 24) :
    ∃ p : ℝ × ℝ, 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 8 ∧ loopMap l κ 0 p = (ξ, η) := by
  obtain ⟨x, hx, rfl⟩ := exists_loopM_eq hξ
  have hx2 : x ^ 2 < 1 / 4 := by
    have := sq_lt_sq' (abs_lt.1 hx).1 (abs_lt.1 hx).2
    linarith
  have hD := loopD_nonneg hl hl' x
  rw [corner_loopM, abs_le] at h
  have hlx : l / 6 * x ^ 2 ≤ l / 24 := by nlinarith
  have hη : 3 / 2 * l ≤ |η| := by
    by_contra hcon
    push Not at hcon
    have := corner_le hl η
    linarith [h.1]
  rw [corner_eq_abs hl hη] at h
  obtain ⟨y, hy, hyη, hy2⟩ := exists_loopM_add_eq hl (w := η) (d := loopD l x)
    (by linarith [h.1])
  have hb : (0 : ℝ) < l / 6 := by positivity
  have e1 : l / 6 * 2 ≤ l / 6 * (x ^ 2 + y ^ 2) := by linarith [h.1]
  have e2 : l / 6 * (x ^ 2 + y ^ 2) ≤ l / 6 * 8 := by linarith [h.2]
  have hr : 2 ≤ x ^ 2 + y ^ 2 := le_of_mul_le_mul_left e1 hb
  refine ⟨(x, y), hr, le_of_mul_le_mul_left e2 hb, ?_⟩
  rw [loopMap_zero]
  simp only
  rw [loopStep_eq_one hr, loopD_eq_zero hl hl' hy, mul_zero, add_zero, mul_one, hyη]

/-- Every point of the rounded square band in the coordinates `(ξ, η)` is the image under the
first map of the family of a point at distance between `√2` and `2 √2` from the origin. -/
theorem exists_loopMap_zero_eq {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) (κ : ℝ) {ξ η : ℝ}
    (h : |corner l ξ + corner l η - 1| ≤ l / 2) :
    ∃ p : ℝ × ℝ, 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 8 ∧ loopMap l κ 0 p = (ξ, η) := by
  rcases lt_or_ge |ξ| (1 / 2 - 5 * l / 12 + l / 24) with hξ | hξ
  · exact exists_loopMap_zero_eq_of_abs_lt hl hl' κ h hξ
  rcases lt_or_ge |η| (1 / 2 - 5 * l / 12 + l / 24) with hη | hη
  · obtain ⟨p, h1, h2, h3⟩ := exists_loopMap_zero_eq_of_abs_lt hl hl' κ (ξ := η) (η := ξ)
      (by rwa [add_comm (corner l η)]) hη
    refine ⟨p.swap, ?_, ?_, ?_⟩
    · rw [Prod.fst_swap, Prod.snd_swap, add_comm]
      exact h1
    · rw [Prod.fst_swap, Prod.snd_swap, add_comm]
      exact h2
    · rw [loopMap_swap, h3]
      rfl
  · obtain ⟨x, hx, hxξ, hx2⟩ := exists_loopM_add_eq hl (w := ξ) (d := 0) (by linarith)
    obtain ⟨y, hy, hyη, hy2⟩ := exists_loopM_add_eq hl (w := η) (d := 0) (by linarith)
    rw [mul_zero, add_zero] at hxξ hyη
    have hcξ : corner l ξ = |ξ| := corner_eq_abs hl (by nlinarith)
    have hcη : corner l η = |η| := corner_eq_abs hl (by nlinarith)
    rw [hcξ, hcη, abs_le] at h
    have hb : (0 : ℝ) < l / 6 := by positivity
    have e1 : l / 6 * 2 ≤ l / 6 * (x ^ 2 + y ^ 2) := by linarith [h.1]
    have e2 : l / 6 * (x ^ 2 + y ^ 2) ≤ l / 6 * 8 := by linarith [h.2]
    refine ⟨(x, y), le_of_mul_le_mul_left e1 hb, le_of_mul_le_mul_left e2 hb, ?_⟩
    rw [loopMap_zero]
    simp only
    rw [loopD_eq_zero hl hl' hx, loopD_eq_zero hl hl' hy, mul_zero, mul_zero, add_zero, add_zero,
      hxξ, hyη]

/-- The round annulus of radii `√2` and `2 √2` in the plane, parametrised by the strip: the point
`(s, t)` goes to `ρ (cos 2πs - sin 2πs, cos 2πs + sin 2πs)` with `ρ = 3/2 + t/2`.  These are the
coordinates `(x - y, x + y)` of the points of the standard flat annulus. -/
def annulusParam (p : ℝ × ℝ) : ℝ × ℝ :=
  ((3 / 2 + p.2 / 2) * (Real.cos (2 * Real.pi * p.1) - Real.sin (2 * Real.pi * p.1)),
    (3 / 2 + p.2 / 2) * (Real.cos (2 * Real.pi * p.1) + Real.sin (2 * Real.pi * p.1)))

/-- The parametrised round annulus in terms of the flat tilted band. -/
theorem annulusParam_eq (p : ℝ × ℝ) :
    annulusParam p =
      (tiltedBand 0 p 0 - tiltedBand 0 p 1, tiltedBand 0 p 0 + tiltedBand 0 p 1) := by
  refine Prod.ext ?_ ?_
  · simp [annulusParam, tiltedBand]
    ring
  · simp [annulusParam, tiltedBand]
    ring

/-- The third coordinate of the flat tilted band vanishes. -/
theorem tiltedBand_zero_apply_two (p : ℝ × ℝ) : tiltedBand 0 p 2 = 0 := by
  simp [tiltedBand]

/-- The square of the distance to the origin on the parametrised round annulus. -/
theorem annulusParam_sq (p : ℝ × ℝ) :
    (annulusParam p).1 ^ 2 + (annulusParam p).2 ^ 2 = 2 * (3 / 2 + p.2 / 2) ^ 2 := by
  simp only [annulusParam]
  have h := Real.cos_sq_add_sin_sq (2 * Real.pi * p.1)
  linear_combination (2 * (3 / 2 + p.2 / 2) ^ 2) * h

/-- The parametrised round annulus lies at distance between `√2` and `2 √2` from the origin. -/
theorem annulusParam_sq_mem {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    2 ≤ (annulusParam p).1 ^ 2 + (annulusParam p).2 ^ 2 ∧
      (annulusParam p).1 ^ 2 + (annulusParam p).2 ^ 2 ≤ 8 := by
  rw [annulusParam_sq]
  rw [abs_le] at hp
  constructor <;> nlinarith [hp.1, hp.2]

/-- The parametrisation of the round annulus is smooth. -/
theorem contDiff_annulusParam : ContDiff ℝ ∞ annulusParam := by
  unfold annulusParam
  fun_prop

/-- The parametrisation of the round annulus has period `1` in the first variable. -/
theorem annulusParam_add_one (s t : ℝ) : annulusParam (s + 1, t) = annulusParam (s, t) := by
  simp only [annulusParam, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Two points of the strip with the same image in the round annulus have the same second
coordinate and first coordinates differing by an integer. -/
theorem annulusParam_eq_imp {s t s' t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (h : annulusParam (s, t) = annulusParam (s', t')) : t = t' ∧ ∃ k : ℤ, s' = s + k := by
  refine tiltedBand_eq_imp (a := 0) ht ht' ?_
  rw [annulusParam_eq, annulusParam_eq] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  ext i
  fin_cases i
  · show tiltedBand 0 (s, t) 0 = tiltedBand 0 (s', t') 0
    linarith
  · show tiltedBand 0 (s, t) 1 = tiltedBand 0 (s', t') 1
    linarith
  · show tiltedBand 0 (s, t) 2 = tiltedBand 0 (s', t') 2
    rw [tiltedBand_zero_apply_two, tiltedBand_zero_apply_two]

/-- Every point of the plane at distance between `√2` and `2 √2` from the origin lies on the
parametrised round annulus. -/
theorem exists_annulusParam_eq {q : ℝ × ℝ} (h1 : 2 ≤ q.1 ^ 2 + q.2 ^ 2)
    (h2 : q.1 ^ 2 + q.2 ^ 2 ≤ 8) : ∃ s t : ℝ, |t| ≤ 1 ∧ annulusParam (s, t) = q := by
  have hmem : (!₂[(q.1 + q.2) / 2, (q.2 - q.1) / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      standardAnnulus := by
    refine ⟨by simp, ?_, ?_⟩
    · simp
      nlinarith
    · simp
      nlinarith
  rw [← bandSet_tiltedBand_zero] at hmem
  obtain ⟨_, s, t, ht, hst⟩ := hmem
  have hst' : tiltedBand 0 (s, t) = !₂[(q.1 + q.2) / 2, (q.2 - q.1) / 2, 0] := hst
  refine ⟨s, t, ht, ?_⟩
  rw [annulusParam_eq, hst']
  refine Prod.ext ?_ ?_
  · simp
    ring
  · simp
    ring

/-- The differential of the parametrisation of the round annulus is injective on the strip. -/
theorem injective_fderiv_annulusParam {s t : ℝ} (ht : |t| ≤ 1) :
    Function.Injective (fderiv ℝ annulusParam (s, t)) := by
  set Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) -
      EuclideanSpace.proj (1 : Fin 3)).prod
      ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        EuclideanSpace.proj (1 : Fin 3)) with hΛ
  have hfun : annulusParam = fun p => Λ (tiltedBand 0 p) := by
    funext p
    rw [annulusParam_eq]
    rfl
  have hd : HasFDerivAt (tiltedBand 0) (fderiv ℝ (tiltedBand 0) (s, t)) (s, t) :=
    (differentiable_tiltedBand 0 (s, t)).hasFDerivAt
  have hcomp : HasFDerivAt (fun p => Λ (tiltedBand 0 p))
      (Λ.comp (fderiv ℝ (tiltedBand 0) (s, t))) (s, t) := Λ.hasFDerivAt.comp (s, t) hd
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => tiltedBand 0 p 2)
      ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
        (fderiv ℝ (tiltedBand 0) (s, t))) (s, t) :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp
      (s, t) hd
  have h2' : (fun p : ℝ × ℝ => tiltedBand 0 p 2) = fun _ => (0 : ℝ) :=
    funext tiltedBand_zero_apply_two
  rw [h2'] at h2
  have h3 := h2.unique (hasFDerivAt_const (0 : ℝ) (s, t))
  rw [hfun, hcomp.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hz : fderiv ℝ (tiltedBand 0) (s, t) v = 0 := by
    have e1 : (fderiv ℝ (tiltedBand 0) (s, t) v) 0 - (fderiv ℝ (tiltedBand 0) (s, t) v) 1 = 0 :=
      congrArg Prod.fst hv
    have e2 : (fderiv ℝ (tiltedBand 0) (s, t) v) 0 + (fderiv ℝ (tiltedBand 0) (s, t) v) 1 = 0 :=
      congrArg Prod.snd hv
    have e3 : (fderiv ℝ (tiltedBand 0) (s, t) v) 2 = 0 := by
      have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) h3
      simpa using this
    ext i
    fin_cases i
    · show (fderiv ℝ (tiltedBand 0) (s, t) v) 0 = 0
      linarith
    · show (fderiv ℝ (tiltedBand 0) (s, t) v) 1 = 0
      linarith
    · exact e3
  exact (injective_iff_map_eq_zero _).1 (injective_fderiv_tiltedBand ht) v hz

/-- The bands of the isotopy from the rounded square band to a round annulus: the image of the
round annulus under the maps of the family `loopMap l κ u`, read in the diagonal coordinates
about the point `c` of `ℝ³`. -/
def loopBandParam (l κ u : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  c + !₂[((loopMap l κ u (annulusParam p)).1 + (loopMap l κ u (annulusParam p)).2) / 2,
    ((loopMap l κ u (annulusParam p)).2 - (loopMap l κ u (annulusParam p)).1) / 2, 0]

/-- The bands of the isotopy are smooth, jointly in the parameter and the point. -/
theorem contDiff_loopBandParam (l κ : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => loopBandParam l κ x.1 c x.2 := by
  have hG : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => loopMap l κ x.1 (annulusParam x.2) :=
    (contDiff_loopMap l κ).comp (contDiff_fst.prodMk (contDiff_annulusParam.comp contDiff_snd))
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (loopMap l κ x.1 (annulusParam x.2)).1 :=
    contDiff_fst.comp hG
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (loopMap l κ x.1 (annulusParam x.2)).2 :=
    contDiff_snd.comp hG
  exact contDiff_const.add
    (contDiff_vec3 ((h1.add h2).div_const 2) ((h2.sub h1).div_const 2) contDiff_const)

/-- The last band of the isotopy is a round annulus: the flat tilted band scaled by `κ` and
centred at `c`. -/
theorem loopBandParam_one (l κ : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℝ) :
    loopBandParam l κ 1 c p = c + κ • tiltedBand 0 p := by
  unfold loopBandParam
  rw [loopMap_one, annulusParam_eq]
  congr 1
  ext i
  fin_cases i
  · simp
    ring
  · simp
    ring
  · simp [tiltedBand]

/-- The first band of the isotopy sweeps out the rounded square band. -/
theorem bandSet_loopBandParam_zero {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) (κ : ℝ)
    (c : EuclideanSpace ℝ (Fin 3)) : bandSet ![loopBandParam l κ 0 c] = loopBand l c := by
  ext p
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    fin_cases i
    have hr := annulusParam_sq_mem (p := (s, t)) ht
    have hN := corner_loopMap_zero hl hl' κ hr.1
    have e0 : loopBandParam l κ 0 c (s, t) 0 - c 0 =
        ((loopMap l κ 0 (annulusParam (s, t))).1 +
          (loopMap l κ 0 (annulusParam (s, t))).2) / 2 := by
      simp [loopBandParam]
    have e1 : loopBandParam l κ 0 c (s, t) 1 - c 1 =
        ((loopMap l κ 0 (annulusParam (s, t))).2 -
          (loopMap l κ 0 (annulusParam (s, t))).1) / 2 := by
      simp [loopBandParam]
    have e2 : loopBandParam l κ 0 c (s, t) 2 = c 2 := by
      simp [loopBandParam]
    refine ⟨e2, ?_⟩
    show |corner l
          ((loopBandParam l κ 0 c (s, t) 0 - c 0) - (loopBandParam l κ 0 c (s, t) 1 - c 1)) +
        corner l
          ((loopBandParam l κ 0 c (s, t) 0 - c 0) + (loopBandParam l κ 0 c (s, t) 1 - c 1)) -
        1| ≤ l / 2
    rw [e0, e1]
    have ea : ∀ x y : ℝ, (x + y) / 2 - (y - x) / 2 = x := fun x y => by ring
    have eb : ∀ x y : ℝ, (x + y) / 2 + (y - x) / 2 = y := fun x y => by ring
    rw [ea, eb, hN, abs_le]
    constructor <;> nlinarith [hr.1, hr.2]
  · rintro ⟨h2, h⟩
    obtain ⟨q, hq1, hq2, hq⟩ := exists_loopMap_zero_eq hl hl' κ h
    obtain ⟨s, t, ht, hst⟩ := exists_annulusParam_eq hq1 hq2
    refine ⟨0, s, t, ht, ?_⟩
    show loopBandParam l κ 0 c (s, t) = p
    unfold loopBandParam
    rw [hst, hq]
    ext i
    fin_cases i
    · simp
    · simp
    · simp [h2]

/-- The bands of the isotopy from the rounded square band to a round annulus are bands modulo
the checkerboard lattice. -/
theorem isBandFamilyMod_loopBandParam {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) {κ : ℝ} (hκ : 0 < κ)
    (hκ' : κ ≤ 1 / 3) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (c : EuclideanSpace ℝ (Fin 3)) :
    IsBandFamilyMod checkerLattice ![loopBandParam l κ u c] := by
  have hsmooth : ContDiff ℝ ∞ (loopBandParam l κ u c) := by
    have hpair : ContDiff ℝ ∞ fun p : ℝ × ℝ => (u, p) := contDiff_const.prodMk contDiff_id
    have h := (contDiff_loopBandParam l κ c).comp hpair
    exact h
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' hmem => ?_⟩
  · fin_cases i
    exact hsmooth
  · fin_cases i
    show loopBandParam l κ u c (s + 1, t) - loopBandParam l κ u c (s, t) ∈ checkerLattice
    unfold loopBandParam
    rw [annulusParam_add_one, sub_self]
    exact checkerLattice.zero_mem
  · fin_cases i
    show Function.Injective (fderiv ℝ (loopBandParam l κ u c) (s, t))
    have hGd : DifferentiableAt ℝ (fun p => loopMap l κ u (annulusParam p)) (s, t) :=
      ((differentiable_loopMap hl hl' hκ hu) (annulusParam (s, t))).comp (s, t)
        ((contDiff_annulusParam.differentiable (by simp)) (s, t))
    have hGf : fderiv ℝ (fun p => loopMap l κ u (annulusParam p)) (s, t) =
        (fderiv ℝ (loopMap l κ u) (annulusParam (s, t))).comp (fderiv ℝ annulusParam (s, t)) :=
      fderiv_comp (s, t) ((differentiable_loopMap hl hl' hκ hu) (annulusParam (s, t)))
        ((contDiff_annulusParam.differentiable (by simp)) (s, t))
    have hGinj :
        Function.Injective (fderiv ℝ (fun p => loopMap l κ u (annulusParam p)) (s, t)) := by
      rw [hGf]
      exact (injective_fderiv_loopMap hl hl' hκ hu _).comp (injective_fderiv_annulusParam ht)
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have key := hasDerivAt_apply_line_of_fderiv_eq_zero
      ((hsmooth.differentiable (by simp)) (s, t)) hv
    have hline : HasDerivAt (fun τ : ℝ => (s, t) + τ • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (s, t)
    have hG1 : HasFDerivAt (fun p => loopMap l κ u (annulusParam p))
        (fderiv ℝ (fun p => loopMap l κ u (annulusParam p)) (s, t))
        ((fun τ : ℝ => (s, t) + τ • v) 0) := by
      simpa using hGd.hasFDerivAt
    have hG : HasDerivAt (fun τ : ℝ => loopMap l κ u (annulusParam ((s, t) + τ • v)))
        (fderiv ℝ (fun p => loopMap l κ u (annulusParam p)) (s, t) v) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := fun p => loopMap l κ u (annulusParam p))
        (f := fun τ : ℝ => (s, t) + τ • v) 0 hG1 hline
    have hGa : HasDerivAt (fun τ : ℝ => (loopMap l κ u (annulusParam ((s, t) + τ • v))).1)
        (fderiv ℝ (fun p => loopMap l κ u (annulusParam p)) (s, t) v).1 0 := hG.fst
    have hGb : HasDerivAt (fun τ : ℝ => (loopMap l κ u (annulusParam ((s, t) + τ • v))).2)
        (fderiv ℝ (fun p => loopMap l κ u (annulusParam p)) (s, t) v).2 0 := hG.snd
    have k0 : HasDerivAt (fun τ : ℝ => loopBandParam l κ u c ((s, t) + τ • v) 0)
        (((fderiv ℝ (fun p => loopMap l κ u (annulusParam p)) (s, t) v).1 +
          (fderiv ℝ (fun p => loopMap l κ u (annulusParam p)) (s, t) v).2) / 2) 0 := by
      have := ((hGa.add hGb).div_const 2).const_add (c 0)
      simpa [loopBandParam] using this
    have k1 : HasDerivAt (fun τ : ℝ => loopBandParam l κ u c ((s, t) + τ • v) 1)
        (((fderiv ℝ (fun p => loopMap l κ u (annulusParam p)) (s, t) v).2 -
          (fderiv ℝ (fun p => loopMap l κ u (annulusParam p)) (s, t) v).1) / 2) 0 := by
      have := ((hGb.sub hGa).div_const 2).const_add (c 1)
      simpa [loopBandParam] using this
    have e0 := (key 0).unique k0
    have e1 := (key 1).unique k1
    have hz : fderiv ℝ (fun p => loopMap l κ u (annulusParam p)) (s, t) v = 0 := by
      refine Prod.ext ?_ ?_
      · show (fderiv ℝ (fun p => loopMap l κ u (annulusParam p)) (s, t) v).1 = 0
        linarith
      · show (fderiv ℝ (fun p => loopMap l κ u (annulusParam p)) (s, t) v).2 = 0
        linarith
    exact (injective_iff_map_eq_zero _).1 hGinj v hz
  · fin_cases i
    fin_cases j
    refine ⟨rfl, ?_⟩
    have hmem' : loopBandParam l κ u c (s, t) - loopBandParam l κ u c (s', t') ∈ checkerLattice :=
      hmem
    obtain ⟨-, a, b, ha, hb, hab⟩ := hmem'
    have hr := annulusParam_sq_mem (p := (s, t)) ht
    have hr' := annulusParam_sq_mem (p := (s', t')) ht'
    have b1 := abs_lt.1 (abs_loopMap_fst_lt hl hl' hκ hκ' hu hr.2)
    have b2 := abs_lt.1 (abs_loopMap_snd_lt hl hl' hκ hκ' hu hr.2)
    have b1' := abs_lt.1 (abs_loopMap_fst_lt hl hl' hκ hκ' hu hr'.2)
    have b2' := abs_lt.1 (abs_loopMap_snd_lt hl hl' hκ hκ' hu hr'.2)
    have ha' : ((loopMap l κ u (annulusParam (s, t))).1 +
          (loopMap l κ u (annulusParam (s, t))).2) / 2 -
        ((loopMap l κ u (annulusParam (s', t'))).1 +
          (loopMap l κ u (annulusParam (s', t'))).2) / 2 = a := by
      simpa [loopBandParam] using ha
    have hb' : ((loopMap l κ u (annulusParam (s, t))).2 -
          (loopMap l κ u (annulusParam (s, t))).1) / 2 -
        ((loopMap l κ u (annulusParam (s', t'))).2 -
          (loopMap l κ u (annulusParam (s', t'))).1) / 2 = b := by
      simpa [loopBandParam] using hb
    have hd1 : (loopMap l κ u (annulusParam (s, t))).1 - (loopMap l κ u (annulusParam (s', t'))).1 =
        ((a - b : ℤ) : ℝ) := by
      push_cast
      linarith
    have hd2 : (loopMap l κ u (annulusParam (s, t))).2 - (loopMap l κ u (annulusParam (s', t'))).2 =
        ((a + b : ℤ) : ℝ) := by
      push_cast
      linarith
    have h1 : ((a - b : ℤ) : ℝ) < 2 := by
      rw [← hd1]
      linarith [b1.1, b1.2, b1'.1, b1'.2]
    have h2 : (-2 : ℝ) < ((a - b : ℤ) : ℝ) := by
      rw [← hd1]
      linarith [b1.1, b1.2, b1'.1, b1'.2]
    have h3 : ((a + b : ℤ) : ℝ) < 2 := by
      rw [← hd2]
      linarith [b2.1, b2.2, b2'.1, b2'.2]
    have h4 : (-2 : ℝ) < ((a + b : ℤ) : ℝ) := by
      rw [← hd2]
      linarith [b2.1, b2.2, b2'.1, b2'.2]
    have h1' : a - b < 2 := by exact_mod_cast h1
    have h2' : -2 < a - b := by exact_mod_cast h2
    have h3' : a + b < 2 := by exact_mod_cast h3
    have h4' : -2 < a + b := by exact_mod_cast h4
    have hab0 : a - b = 0 := by omega
    have hab1 : a + b = 0 := by omega
    rw [hab0] at hd1
    rw [hab1] at hd2
    have heq : loopMap l κ u (annulusParam (s, t)) = loopMap l κ u (annulusParam (s', t')) := by
      refine Prod.ext ?_ ?_
      · have := hd1
        push_cast at this
        linarith
      · have := hd2
        push_cast at this
        linarith
    exact annulusParam_eq_imp ht ht' (injective_loopMap hl hl' hκ hu heq)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The rounded square is a trivial loop.**  Through an orientation-preserving covering of a
3-manifold by `ℝ³` whose deck group is the checkerboard lattice, a framed link which is the
image of a rounded square band has the class `-(A² + A⁻²) [∅]` in the skein module: the band is
isotopic, through images of round annuli under a family of injective immersions of the plane, to
a small round annulus in an affine chart. -/
theorem IsLatticeCover.mk_loopBand [T2Space M] {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π checkerLattice) {o : Manifold.Orientation I M}
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) (R : Type*) [CommRing R] (A : Rˣ)
    {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) (c : EuclideanSpace ℝ (Fin 3)) {L : FramedLink I M}
    (hL : (L : Set M) = π '' loopBand l c) :
    SkeinModule.mk o R A L =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • SkeinModule.mk o R A ∅) := by
  have hκ : (0 : ℝ) < 1 / 7 := by norm_num
  have hκ' : (1 / 7 : ℝ) ≤ 1 / 3 := by norm_num
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hiso : L.BandIsotopic (hπ.link (isBandFamilyMod_loopBandParam hl hl' hκ hκ' hu1 c)) := by
    refine hπ.bandIsotopic (F := fun u => ![loopBandParam l (1 / 7) u c]) (fun i => ?_)
      (fun u hu => isBandFamilyMod_loopBandParam hl hl' hκ hκ' hu c) ?_ rfl
    · fin_cases i
      exact contDiff_loopBandParam l (1 / 7) c
    · rw [hL, bandSet_loopBandParam_zero hl hl']
  rw [SkeinModule.mk_eq_of_isotopic o R A hiso.isotopic]
  have hφ : IsOrientedBall o fun p => π (c + (1 / 7 : ℝ) • p) :=
    hπ.isOrientedBall ho c hκ fun γ hγ h0 =>
      exists_lt_abs_of_mem_gridLattice (by norm_num) (checkerLattice_le_gridLattice hγ) h0
  refine SkeinModule.mk_tiltedBand o R A hφ 0 ?_
  rw [IsLatticeCover.coe_link, ← bandSet_comp]
  congr 1
  funext i p
  fin_cases i
  show π (loopBandParam l (1 / 7) 1 c p) = π (c + (1 / 7 : ℝ) • tiltedBand 0 p)
  rw [loopBandParam_one]

/-- **The rounded square near one of its corners.**  In the unit square `|w| + |U| ≤ 1` of the
diagonal coordinates about a grid point, the rounded square band through the corner `w = 1` is
the branch `w ≥ 0` of the smoothing `| |w| - corner l U | ≤ l / 2` of the crossing. -/
theorem abs_corner_add_corner_sub_one_le_iff {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) {U w : ℝ}
    (h : |w| + |U| ≤ 1) :
    |corner l U + corner l (w - 1) - 1| ≤ l / 2 ↔ 0 ≤ w ∧ |w - corner l U| ≤ l / 2 := by
  have c1 := le_corner hl U
  have c2 := abs_le_corner hl U
  have c3 := corner_le hl U
  have d2 := abs_le_corner hl (w - 1)
  have d3 := corner_le hl (w - 1)
  have hw := abs_le.1 (le_trans (le_add_of_nonneg_right (abs_nonneg U)) h)
  have hfar : 3 / 2 * l ≤ 1 - w → corner l (w - 1) = 1 - w := by
    intro h1
    have h2 : |w - 1| = 1 - w := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [corner_eq_abs hl (by rw [h2]; exact h1), h2]
  constructor
  · intro hb
    rw [abs_le] at hb
    have hw0 : 0 ≤ w := by
      by_contra hneg
      push Not at hneg
      have h2 : |w - 1| = 1 - w := by
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [h2] at d2
      linarith [hb.2]
    have hw1 : 3 / 2 * l ≤ 1 - w := by
      by_contra hneg
      push Not at hneg
      have h2 : |w - 1| = 1 - w := by
        rw [abs_of_nonpos (by linarith [hw.2])]
        ring
      rw [h2] at d3
      have h3 : |U| ≤ 1 - w := by
        rw [abs_of_nonneg hw0] at h
        linarith
      linarith [hb.1]
    rw [hfar hw1] at hb
    refine ⟨hw0, ?_⟩
    rw [abs_le]
    constructor <;> linarith [hb.1, hb.2]
  · rintro ⟨hw0, hb⟩
    rw [abs_le] at hb
    have h3 : |U| ≤ 1 - w := by
      rw [abs_of_nonneg hw0] at h
      linarith
    have hw1 : 3 / 2 * l ≤ 1 - w := by linarith [hb.2]
    rw [hfar hw1, abs_le]
    constructor <;> linarith [hb.1, hb.2]

/-- Membership in the rounded square band about the centre of the unit square with lower left
corner `(a, b)`, in the coordinates about that corner. -/
theorem mem_loopBand_half_iff (l : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (a b : ℝ) :
    p ∈ loopBand l !₂[a + 1 / 2, b + 1 / 2, 0] ↔ p 2 = 0 ∧
      |corner l ((p 0 - a) - (p 1 - b)) + corner l ((p 0 - a) + (p 1 - b) - 1) - 1| ≤ l / 2 := by
  have e1 : p 0 - (!₂[a + 1 / 2, b + 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) 0 -
      (p 1 - (!₂[a + 1 / 2, b + 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) 1) =
      (p 0 - a) - (p 1 - b) := by
    simp
    ring
  have e2 : p 0 - (!₂[a + 1 / 2, b + 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) 0 +
      (p 1 - (!₂[a + 1 / 2, b + 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) 1) =
      (p 0 - a) + (p 1 - b) - 1 := by
    simp
    ring
  have e3 : (!₂[a + 1 / 2, b + 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by simp
  show (p 2 = (!₂[a + 1 / 2, b + 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) 2 ∧
    |corner l (p 0 - (!₂[a + 1 / 2, b + 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) 0 -
        (p 1 - (!₂[a + 1 / 2, b + 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) 1)) +
      corner l (p 0 - (!₂[a + 1 / 2, b + 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) 0 +
        (p 1 - (!₂[a + 1 / 2, b + 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) 1)) - 1| ≤ l / 2) ↔ _
  rw [e1, e2, e3]

/-- The diagonal coordinates of a point of the closed unit square about a grid point. -/
theorem abs_add_add_abs_sub_le_one {X Y : ℝ} (hX : |X| ≤ 1 / 2) (hY : |Y| ≤ 1 / 2) :
    |X + Y| + |X - Y| ≤ 1 := by
  rw [abs_le] at hX hY
  rcases abs_cases (X + Y) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
    rcases abs_cases (X - Y) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rw [e1, e2] <;> linarith [hX.1, hX.2, hY.1, hY.2]

/-- The two branches of a smoothing: the strip around `|w| = c` consists of the strip around
`w = c` where `w ≥ 0` and the strip around `-w = c` where `w ≤ 0`. -/
theorem abs_abs_sub_le_iff (w c r : ℝ) :
    |(|w|) - c| ≤ r ↔ (0 ≤ w ∧ |w - c| ≤ r) ∨ (0 ≤ -w ∧ |-w - c| ≤ r) := by
  rcases le_total 0 w with hw | hw
  · rw [abs_of_nonneg hw]
    constructor
    · intro h
      exact Or.inl ⟨hw, h⟩
    · rintro (⟨-, h⟩ | ⟨h0, h⟩)
      · exact h
      · have hw0 : w = 0 := by linarith
        rw [hw0] at h ⊢
        rwa [neg_zero] at h
  · rw [abs_of_nonpos hw]
    constructor
    · intro h
      exact Or.inr ⟨by linarith, h⟩
    · rintro (⟨h0, h⟩ | ⟨-, h⟩)
      · have hw0 : w = 0 := by linarith
        rw [hw0] at h ⊢
        rwa [neg_zero]
      · exact h

/-- Near a grid point carrying an `∞`-smoothing, the grid link of the state of rounded squares
consists of the rounded squares about the centres of the two unit squares above right and below
left of the grid point. -/
theorem mem_gridSet_loopState_iff_of_not_dvd {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) {e : ℤ}
    {p : EuclideanSpace ℝ (Fin 3)} (h : ¬ 2 ∣ round (p 0) + round (p 1) + e) :
    p ∈ gridSet l (loopState e) ↔
      p ∈ loopBand l !₂[(round (p 0) : ℝ) + 1 / 2, (round (p 1) : ℝ) + 1 / 2, 0] ∨
      p ∈ loopBand l
        !₂[((round (p 0) - 1 : ℤ) : ℝ) + 1 / 2, ((round (p 1) - 1 : ℤ) : ℝ) + 1 / 2, 0] := by
  have hσ : loopState e (round (p 0), round (p 1)) = Tile.infty := by
    unfold loopState
    rw [if_neg h]
  have hX : |p 0 - round (p 0)| ≤ 1 / 2 := abs_sub_round (p 0)
  have hY : |p 1 - round (p 1)| ≤ 1 / 2 := abs_sub_round (p 1)
  have hsq := abs_add_add_abs_sub_le_one hX hY
  have hsq' : |-((p 0 - round (p 0)) + (p 1 - round (p 1)))| +
      |(p 0 - round (p 0)) - (p 1 - round (p 1))| ≤ 1 := by
    rwa [abs_neg]
  rw [mem_gridSet_iff_of_infty hl hσ, mem_loopBand_half_iff, mem_loopBand_half_iff]
  have e1 : (p 1 - round (p 1)) - (p 0 - round (p 0)) =
      -((p 0 - round (p 0)) - (p 1 - round (p 1))) := by ring
  have e2 : p 0 - ((round (p 0) - 1 : ℤ) : ℝ) - (p 1 - ((round (p 1) - 1 : ℤ) : ℝ)) =
      (p 0 - round (p 0)) - (p 1 - round (p 1)) := by
    push_cast
    ring
  have e3 : p 0 - ((round (p 0) - 1 : ℤ) : ℝ) + (p 1 - ((round (p 1) - 1 : ℤ) : ℝ)) - 1 =
      -(-((p 0 - round (p 0)) + (p 1 - round (p 1))) - 1) := by
    push_cast
    ring
  rw [e1, corner_neg, e2, e3, corner_neg, abs_corner_add_corner_sub_one_le_iff hl hl' hsq,
    abs_corner_add_corner_sub_one_le_iff hl hl' hsq', abs_abs_sub_le_iff, ← and_or_left]

/-- Near a grid point carrying a `0`-smoothing, the grid link of the state of rounded squares
consists of the rounded squares about the centres of the two unit squares below right and above
left of the grid point. -/
theorem mem_gridSet_loopState_iff_of_dvd {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) {e : ℤ}
    {p : EuclideanSpace ℝ (Fin 3)} (h : 2 ∣ round (p 0) + round (p 1) + e) :
    p ∈ gridSet l (loopState e) ↔
      p ∈ loopBand l !₂[(round (p 0) : ℝ) + 1 / 2, ((round (p 1) - 1 : ℤ) : ℝ) + 1 / 2, 0] ∨
      p ∈ loopBand l !₂[((round (p 0) - 1 : ℤ) : ℝ) + 1 / 2, (round (p 1) : ℝ) + 1 / 2, 0] := by
  have hσ : loopState e (round (p 0), round (p 1)) = Tile.zero := by
    unfold loopState
    rw [if_pos h]
  have hX : |p 0 - round (p 0)| ≤ 1 / 2 := abs_sub_round (p 0)
  have hY : |p 1 - round (p 1)| ≤ 1 / 2 := abs_sub_round (p 1)
  have hsq : |(p 0 - round (p 0)) - (p 1 - round (p 1))| +
      |(p 0 - round (p 0)) + (p 1 - round (p 1))| ≤ 1 := by
    rw [add_comm]
    exact abs_add_add_abs_sub_le_one hX hY
  have hsq' : |-((p 0 - round (p 0)) - (p 1 - round (p 1)))| +
      |(p 0 - round (p 0)) + (p 1 - round (p 1))| ≤ 1 := by
    rwa [abs_neg]
  rw [mem_gridSet_iff_of_zero hl hσ, mem_loopBand_half_iff, mem_loopBand_half_iff]
  have e1 : |(p 1 - round (p 1)) - (p 0 - round (p 0))| =
      |(p 0 - round (p 0)) - (p 1 - round (p 1))| := abs_sub_comm _ _
  have e2 : p 0 - (round (p 0) : ℝ) - (p 1 - ((round (p 1) - 1 : ℤ) : ℝ)) =
      (p 0 - round (p 0)) - (p 1 - round (p 1)) - 1 := by
    push_cast
    ring
  have e3 : p 0 - (round (p 0) : ℝ) + (p 1 - ((round (p 1) - 1 : ℤ) : ℝ)) - 1 =
      (p 0 - round (p 0)) + (p 1 - round (p 1)) := by
    push_cast
    ring
  have e4 : p 0 - ((round (p 0) - 1 : ℤ) : ℝ) - (p 1 - (round (p 1) : ℝ)) =
      -(-((p 0 - round (p 0)) - (p 1 - round (p 1))) - 1) := by
    push_cast
    ring
  have e5 : p 0 - ((round (p 0) - 1 : ℤ) : ℝ) + (p 1 - (round (p 1) : ℝ)) - 1 =
      (p 0 - round (p 0)) + (p 1 - round (p 1)) := by
    push_cast
    ring
  rw [e1, e2, e3, e4, e5, corner_neg,
    add_comm (corner l ((p 0 - round (p 0)) - (p 1 - round (p 1)) - 1)),
    add_comm (corner l (-((p 0 - round (p 0)) - (p 1 - round (p 1))) - 1)),
    abs_corner_add_corner_sub_one_le_iff hl hl' hsq,
    abs_corner_add_corner_sub_one_le_iff hl hl' hsq', abs_abs_sub_le_iff, ← and_or_left]

/-- The rounded squares about the centres of two unit squares of the same colour of the
checkerboard are translates of each other under the checkerboard lattice. -/
theorem mem_saturation_loopBand {l : ℝ} {a b a' b' : ℤ} (h : 2 ∣ (a - a') - (b - b'))
    {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ loopBand l !₂[(a' : ℝ) + 1 / 2, (b' : ℝ) + 1 / 2, 0]) :
    p ∈ saturation checkerLattice (loopBand l !₂[(a : ℝ) + 1 / 2, (b : ℝ) + 1 / 2, 0]) := by
  refine ⟨!₂[((a - a' : ℤ) : ℝ), ((b - b' : ℤ) : ℝ), 0], vec_mem_checkerLattice_iff.2 h, ?_⟩
  rw [mem_loopBand_half_iff] at hp ⊢
  have e0 : (p + !₂[((a - a' : ℤ) : ℝ), ((b - b' : ℤ) : ℝ), 0]) 0 - a = p 0 - a' := by
    simp
    ring
  have e1 : (p + !₂[((a - a' : ℤ) : ℝ), ((b - b' : ℤ) : ℝ), 0]) 1 - b = p 1 - b' := by
    simp
    ring
  have e2 : (p + !₂[((a - a' : ℤ) : ℝ), ((b - b' : ℤ) : ℝ), 0]) 2 = p 2 := by simp
  rw [e0, e1, e2]
  exact hp

/-- The rounded square about the centre of a unit square of the grid lies on the grid link of
the state which smooths the four corners of the square so as to cut them off. -/
theorem loopBand_subset_gridSet {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) {e a b : ℤ}
    (h : ¬ 2 ∣ a + b + e) :
    loopBand l !₂[(a : ℝ) + 1 / 2, (b : ℝ) + 1 / 2, 0] ⊆ gridSet l (loopState e) := by
  intro q hq
  have hq' := (mem_loopBand_half_iff l q a b).1 hq
  have h1 := abs_le_corner hl ((q 0 - a) - (q 1 - b))
  have h2 := abs_le_corner hl ((q 0 - a) + (q 1 - b) - 1)
  have hb := abs_le.1 hq'.2
  have hsum : |(q 0 - a) - (q 1 - b)| + |(q 0 - a) + (q 1 - b) - 1| ≤ 1 + l / 2 := by
    linarith [hb.2]
  have hx : |2 * (q 0 - a) - 1| ≤ 1 + l / 2 := by
    have e1 : 2 * (q 0 - a) - 1 = ((q 0 - a) - (q 1 - b)) + ((q 0 - a) + (q 1 - b) - 1) := by
      ring
    rw [e1]
    exact le_trans (abs_add_le _ _) hsum
  have hy : |2 * (q 1 - b) - 1| ≤ 1 + l / 2 := by
    have e1 : 2 * (q 1 - b) - 1 = ((q 0 - a) + (q 1 - b) - 1) - ((q 0 - a) - (q 1 - b)) := by
      ring
    rw [e1]
    exact le_trans (abs_sub _ _) (by linarith)
  rw [abs_le] at hx hy
  have hX := abs_le.1 (abs_sub_round (q 0))
  have hY := abs_le.1 (abs_sub_round (q 1))
  have hm : round (q 0) = a ∨ round (q 0) = a + 1 := by
    have k1 : (-1 : ℝ) < ((round (q 0) - a : ℤ) : ℝ) := by
      push_cast
      linarith [hx.1, hX.2]
    have k2 : ((round (q 0) - a : ℤ) : ℝ) < 2 := by
      push_cast
      linarith [hx.2, hX.1]
    have k1' : -1 < round (q 0) - a := by exact_mod_cast k1
    have k2' : round (q 0) - a < 2 := by exact_mod_cast k2
    omega
  have hn : round (q 1) = b ∨ round (q 1) = b + 1 := by
    have k1 : (-1 : ℝ) < ((round (q 1) - b : ℤ) : ℝ) := by
      push_cast
      linarith [hy.1, hY.2]
    have k2 : ((round (q 1) - b : ℤ) : ℝ) < 2 := by
      push_cast
      linarith [hy.2, hY.1]
    have k1' : -1 < round (q 1) - b := by exact_mod_cast k1
    have k2' : round (q 1) - b < 2 := by exact_mod_cast k2
    omega
  rcases hm with hm | hm <;> rcases hn with hn | hn
  · have hd : ¬ 2 ∣ round (q 0) + round (q 1) + e := by
      rw [hm, hn]
      exact h
    rw [mem_gridSet_loopState_iff_of_not_dvd hl hl' hd]
    left
    rw [hm, hn]
    exact hq
  · have hd : 2 ∣ round (q 0) + round (q 1) + e := by
      rw [hm, hn]
      omega
    rw [mem_gridSet_loopState_iff_of_dvd hl hl' hd]
    left
    rw [hm, hn, add_sub_cancel_right]
    exact hq
  · have hd : 2 ∣ round (q 0) + round (q 1) + e := by
      rw [hm, hn]
      omega
    rw [mem_gridSet_loopState_iff_of_dvd hl hl' hd]
    right
    rw [hm, hn, add_sub_cancel_right]
    exact hq
  · have hd : ¬ 2 ∣ round (q 0) + round (q 1) + e := by
      rw [hm, hn]
      omega
    rw [mem_gridSet_loopState_iff_of_not_dvd hl hl' hd]
    right
    rw [hm, hn, add_sub_cancel_right, add_sub_cancel_right]
    exact hq

/-- The grid link of the state of rounded squares is saturated under the checkerboard
lattice. -/
theorem saturation_gridSet_loopState (l : ℝ) (e : ℤ) :
    saturation checkerLattice (gridSet l (loopState e)) = gridSet l (loopState e) :=
  saturation_gridSet (fun _ hγ => exists_eq_vec_of_mem_checkerLattice hγ) l
    fun _ _ hmn a b => loopState_add e (vec_mem_checkerLattice_iff.1 hmn) a b

/-- **The grid link of the state of rounded squares is one rounded square modulo the
checkerboard lattice**: the translates of the rounded square about the centre of a unit square
of the right colour make up the whole grid link of the state. -/
theorem saturation_loopBand {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) {e a b : ℤ}
    (h : ¬ 2 ∣ a + b + e) :
    saturation checkerLattice (loopBand l !₂[(a : ℝ) + 1 / 2, (b : ℝ) + 1 / 2, 0]) =
      gridSet l (loopState e) := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rw [← saturation_gridSet_loopState l e]
    exact saturation_mono _ (loopBand_subset_gridSet hl hl' h)
  · by_cases hd : 2 ∣ round (p 0) + round (p 1) + e
    · rcases (mem_gridSet_loopState_iff_of_dvd hl hl' hd).1 hp with hp | hp
      · exact mem_saturation_loopBand (by omega) hp
      · exact mem_saturation_loopBand (by omega) hp
    · rcases (mem_gridSet_loopState_iff_of_not_dvd hl hl' hd).1 hp with hp | hp
      · exact mem_saturation_loopBand (by omega) hp
      · exact mem_saturation_loopBand (by omega) hp

/-- **The state of rounded squares is a trivial loop.**  Through an orientation-preserving
covering of a 3-manifold by `ℝ³` whose deck group is the checkerboard lattice, the image of the
grid link of the state of rounded squares is a framed link, and its class in the skein module is
`-(A² + A⁻²) [∅]`. -/
theorem IsLatticeCover.exists_mk_gridSet_loopState [T2Space M] {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π checkerLattice) {o : Manifold.Orientation I M}
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) (R : Type*) [CommRing R] (A : Rˣ)
    {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) (e : ℤ) :
    ∃ L : FramedLink I M, (L : Set M) = π '' gridSet l (loopState e) ∧
      SkeinModule.mk o R A L =
        -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          SkeinModule.mk o R A ∅) := by
  have hκ : (0 : ℝ) < 1 / 7 := by norm_num
  have hκ' : (1 / 7 : ℝ) ≤ 1 / 3 := by norm_num
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ, ¬ 2 ∣ a + 0 + e := by
    by_cases h : 2 ∣ e
    · exact ⟨1, by omega⟩
    · exact ⟨0, by omega⟩
  have hcar : (hπ.link (isBandFamilyMod_loopBandParam hl hl' hκ hκ' hu0
      !₂[(a : ℝ) + 1 / 2, ((0 : ℤ) : ℝ) + 1 / 2, 0]) : Set M) =
      π '' loopBand l !₂[(a : ℝ) + 1 / 2, ((0 : ℤ) : ℝ) + 1 / 2, 0] := by
    rw [IsLatticeCover.coe_link, bandSet_loopBandParam_zero hl hl']
  refine ⟨_, ?_, hπ.mk_loopBand ho R A hl hl' _ hcar⟩
  rw [hcar]
  refine hπ.image_eq_of_saturation_eq ?_
  rw [saturation_loopBand hl hl' ha, saturation_gridSet_loopState]

end Skein
