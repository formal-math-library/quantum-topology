import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Analysis.SmoothRamp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Coordinates across slid rays

After a slide the squares at the core are the rays `y = -m t` translated by
`K * smoothTransition (2 - t)`. The height over the width between the ray and the translated core,
kept above a margin, increases in the height and is constant on each ray away from the core; with
a decreasing first coordinate it gives a chart in which the rays are lines.

## Main definitions

* `Canon.Sutured.rayWidth`, `Canon.Sutured.rayCoord`

## Main results

* `Canon.Sutured.rayCoord_eq_iff`
* `Canon.Sutured.exists_patternProfile`, `Canon.Sutured.exists_rayChart`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped ContDiff

namespace Canon.Sutured

/-- The width between the ray through height `t` at `y` and the core translated by `K`, kept
above `δ`. -/
def rayWidth (δ K y t : ℝ) : ℝ :=
  δ + δ * smoothTransition (2 * t + 1) * smoothRamp ((K * smoothTransition (2 - t) - y - δ) / δ)

/-- The coordinate across the rays: the height over the width. -/
def rayCoord (δ K y t : ℝ) : ℝ := δ * t / (2 * rayWidth δ K y t)

section

variable {δ K y t m : ℝ}

/-- The width stays above the margin. -/
theorem le_rayWidth (hδ : 0 < δ) : δ ≤ rayWidth δ K y t :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg hδ.le (smoothTransition.nonneg _))
    (smoothRamp_nonneg _).1)

/-- The width is positive. -/
theorem rayWidth_pos (hδ : 0 < δ) : 0 < rayWidth δ K y t :=
  hδ.trans_le (le_rayWidth hδ)

/-- The width is smooth. -/
theorem contDiff_rayWidth : ContDiff ℝ ∞ (rayWidth δ K y) := by
  unfold rayWidth
  exact contDiff_const.add ((contDiff_const.mul (smoothTransition.contDiff.comp
    (by fun_prop))).mul (contDiff_smoothRamp.comp
      ((((contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))).sub
        contDiff_const).sub contDiff_const).div_const _)))

/-- The coordinate across the rays increases along each line of constant `y`: the width grows up
to height zero and shrinks above it. -/
theorem deriv_rayCoord_pos (hδ : 0 < δ) (hK : 0 ≤ K) :
    0 < deriv (rayCoord δ K y) t := by
  set D := rayWidth δ K y with hD
  have hd : ∀ s, HasDerivAt D (deriv D s) s := fun s =>
    ((contDiff_rayWidth (δ := δ) (K := K) (y := y)).differentiable (by simp) s).hasDerivAt
  have hsign : t * deriv D t ≤ 0 := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · refine mul_nonpos_of_nonpos_of_nonneg ht.le ?_
      have he : D =ᶠ[𝓝 t] fun s => D (min s 0) :=
        (eventually_lt_nhds ht).mono fun s hs => by simp [min_eq_left hs.le]
      rw [he.deriv_eq]
      refine Monotone.deriv_nonneg fun s s' hs => ?_
      have h1 : ∀ u, smoothTransition (2 - min u 0) = 1 := fun u =>
        smoothTransition.one_of_one_le (by linarith [min_le_right u (0 : ℝ)])
      simp only [hD, rayWidth, h1]
      gcongr
      · exact (smoothRamp_nonneg _).1
      · exact smoothTransition.monotone (by linarith [min_le_min_right (0 : ℝ) hs])
    · simp
    · refine mul_nonpos_of_nonneg_of_nonpos ht.le ?_
      have he : D =ᶠ[𝓝 t] fun s => D (max s 0) :=
        (eventually_gt_nhds ht).mono fun s hs => by simp [max_eq_left hs.le]
      rw [he.deriv_eq]
      refine Antitone.deriv_nonpos fun s s' hs => ?_
      have h1 : ∀ u, smoothTransition (2 * max u 0 + 1) = 1 := fun u =>
        smoothTransition.one_of_one_le (by linarith [le_max_right u (0 : ℝ)])
      simp only [hD, rayWidth, h1, mul_one]
      gcongr
      refine monotone_smoothRamp (div_le_div_of_nonneg_right ?_ hδ.le)
      have := mul_le_mul_of_nonneg_left (smoothTransition.monotone
        (show 2 - max s' 0 ≤ 2 - max s 0 by linarith [max_le_max_right (0 : ℝ) hs])) hK
      linarith
  have hpos : 0 < D t := rayWidth_pos hδ
  have hv : HasDerivAt (rayCoord δ K y)
      ((δ * 1 * (2 * D t) - δ * t * (2 * deriv D t)) / (2 * D t) ^ 2) t :=
    ((hasDerivAt_id' t).const_mul δ).div ((hd t).const_mul 2) (by positivity)
  rw [hv.deriv]
  exact div_pos (by nlinarith) (by positivity)

/-- The coordinate across the rays is strictly increasing in the height. -/
theorem strictMono_rayCoord (hδ : 0 < δ) (hK : 0 ≤ K) :
    StrictMono (rayCoord δ K y) :=
  strictMono_of_deriv_pos fun _ => deriv_rayCoord_pos hδ hK

/-- The coordinate across the rays is at most half the height. -/
theorem abs_rayCoord_le (hδ : 0 < δ) : |rayCoord δ K y t| ≤ |t| / 2 := by
  have h := le_rayWidth (K := K) (y := y) (t := t) hδ
  rw [rayCoord, abs_div, abs_mul, abs_of_pos hδ,
    abs_of_pos (mul_pos two_pos (rayWidth_pos hδ)), div_le_iff₀ (by linarith)]
  nlinarith [abs_nonneg t]

/-- Below `-1 / 2`, and above two off `y < 0`, the coordinate is half the height. -/
theorem rayCoord_eq_half (hδ : 0 < δ) (hy : 0 ≤ y) (ht : t ≤ -(1 / 2) ∨ 2 ≤ t) :
    rayCoord δ K y t = t / 2 := by
  have h : rayWidth δ K y t = δ := by
    rcases ht with ht | ht
    · rw [rayWidth, smoothTransition.zero_of_nonpos (x := 2 * t + 1) (by linarith)]
      ring
    · rw [rayWidth, smoothTransition.zero_of_nonpos (x := 2 - t) (by linarith),
        smoothRamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
      ring
  rw [rayCoord, h]
  field_simp

/-- Every value in `[-1, 1]` is taken at a height in `[-2, 2]`. -/
theorem exists_rayCoord_eq (hδ : 0 < δ) (hy : 0 ≤ y) {w : ℝ}
    (hw : |w| ≤ 1) : ∃ t ∈ Icc (-2 : ℝ) 2, rayCoord δ K y t = w := by
  have hc : Continuous (rayCoord δ K y) := (continuous_const.mul continuous_id).div
    (continuous_const.mul contDiff_rayWidth.continuous) fun s =>
      (mul_pos two_pos (rayWidth_pos hδ)).ne'
  refine intermediate_value_Icc (by norm_num) hc.continuousOn ?_
  rw [rayCoord_eq_half hδ hy (.inl (by norm_num)), rayCoord_eq_half hδ hy (.inr le_rfl)]
  exact ⟨by linarith [(abs_le.1 hw).1], by linarith [(abs_le.1 hw).2]⟩

/-- On a ray, away from the core, the coordinate across is constant. -/
theorem rayCoord_ray (hδ : 0 < δ) (hm : 0 < m) (ht : 0 ≤ t) (hmt : 2 * δ ≤ m * t)
    (hy : y = -m * t + K * smoothTransition (2 - t)) : rayCoord δ K y t = δ / (2 * m) := by
  have hw : rayWidth δ K y t = m * t := by
    rw [rayWidth, smoothTransition.one_of_one_le (x := 2 * t + 1) (by linarith),
      show K * smoothTransition (2 - t) - y - δ = m * t - δ by rw [hy]; ring,
      smoothRamp_of_one_le (by rw [le_div_iff₀ hδ]; linarith)]
    field_simp
    ring
  have : 0 < t := pos_of_mul_pos_right (lt_of_lt_of_le (by linarith) hmt) hm.le
  rw [rayCoord, hw]
  field_simp

/-- The rays cross the strip inside `0 < im < 1 / 2`, below height two. -/
theorem rayCoord_ray_mem (hδ : 0 < δ) (hm : 2 * δ ≤ m) (ht : 0 < t)
    (hy0 : 0 < y) (hy : y = -m * t + K * smoothTransition (2 - t)) :
    t < 2 ∧ |rayCoord δ K y t| < 1 / 2 := by
  have hm0 : 0 < m := by linarith
  have ht2 : t < 2 := not_le.1 fun h => by
    rw [smoothTransition.zero_of_nonpos (x := 2 - t) (by linarith)] at hy
    nlinarith
  refine ⟨ht2, ?_⟩
  rcases le_total (2 * δ) (m * t) with h | h
  · rw [rayCoord_ray hδ hm0 ht.le h hy, abs_of_pos (by positivity), div_lt_div_iff₀ (by positivity)
      two_pos]
    linarith
  · have ht1 : t ≤ 1 := le_of_mul_le_mul_left (a := m) (by linarith) hm0
    rcases eq_or_lt_of_le ht1 with rfl | ht1
    · rw [rayCoord_ray hδ hm0 ht.le (by linarith) hy, abs_of_pos (by positivity),
        div_lt_div_iff₀ (by positivity) two_pos]
      linarith
    · exact (abs_rayCoord_le hδ).trans_lt (by rw [abs_of_pos ht]; linarith)

/-- Left of the core the lines `im = δ / (2 m)` are the rays. -/
theorem rayCoord_eq_iff (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (hm : 2 * δ ≤ m)
    (hy : y < K - 5 / 16) :
    rayCoord δ K y t = δ / (2 * m) ↔
      0 < t ∧ y = -m * t + K * smoothTransition (2 - t) := by
  have hm0 : 0 < m := by linarith
  have key : 0 < t → t ≤ 1 → 2 * δ < K * smoothTransition (2 - t) - y := fun _ h => by
    rw [smoothTransition.one_of_one_le (by linarith), mul_one]
    linarith
  constructor
  · intro h
    rw [rayCoord, div_eq_div_iff (by linarith [rayWidth_pos (K := K) (y := y) (t := t) hδ])
      (by positivity)] at h
    have hw : rayWidth δ K y t = m * t := by
      refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hδ.ne') ?_
      linarith
    have ht : 0 < t := pos_of_mul_pos_right (hw ▸ rayWidth_pos hδ) hm0.le
    refine ⟨ht, ?_⟩
    rw [rayWidth, smoothTransition.one_of_one_le (x := 2 * t + 1) (by linarith), mul_one] at hw
    set w := (K * smoothTransition (2 - t) - y - δ) / δ with hwdef
    have hw1 : 1 ≤ w := by
      by_contra! hlt
      have : smoothRamp w ≤ 1 := (monotone_smoothRamp hlt.le).trans_eq (smoothRamp_of_one_le le_rfl)
      have := key ht (le_of_mul_le_mul_left (a := m) (by nlinarith) hm0)
      rw [hwdef, div_lt_one hδ] at hlt
      linarith
    rw [smoothRamp_of_one_le hw1, hwdef, mul_div_cancel₀ _ hδ.ne'] at hw
    linarith
  · rintro ⟨ht, hyeq⟩
    refine rayCoord_ray hδ hm0 ht.le ?_ hyeq
    rcases le_total t 1 with h | h
    · have := key ht h
      rw [hyeq] at this
      linarith
    · exact hm.trans (le_mul_of_one_le_right hm0.le h)

end

/-- A decreasing first coordinate: a multiple of `a` near `r`, close to `-1` on the band of the
core at `L₀`, and steep outside. -/
theorem exists_patternProfile {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hanti : Antitone a)
    {r η L₀ : ℝ} (har : a r = 0) (hη : 0 < η) (h1 : 1 ≤ r - 2 * η) (ha1 : a 1 ≤ 1 / 2)
    (hd : ∀ y ∈ Icc (r - 2 * η) (r + 2 * η), deriv a y < 0) (hL : r + 2 * η < L₀ - 1 / 2) :
    ∃ κ : ℝ, ∃ γ : ℝ → ℝ, 0 < κ ∧ κ ≤ 1 ∧ ContDiff ℝ ∞ γ ∧ (∀ y, deriv γ y < 0) ∧
      (∀ y ∈ Icc (r - η) (r + η), γ y = κ * a y) ∧ 4 ≤ γ (r - 2 * η) ∧
      γ (L₀ + 7 / 16) ≤ -(5 / 2) ∧
      ∀ y ∈ Icc (L₀ - 3 / 8) (L₀ + 3 / 8), γ y ∈ Ioo (-(5 / 4) : ℝ) (-(3 / 4)) := by
  set κ := 1 / (16 * (1 + |a (L₀ + 1 / 2)|)) with hκdef
  set k := 1 / (16 * L₀) with hkdef
  have hL0 : 0 < L₀ := by linarith
  have hk : 0 < k := by positivity
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by
    rw [hκdef, div_le_one (by positivity)]
    linarith [abs_nonneg (a (L₀ + 1 / 2))]
  have hsmall : ∀ y ∈ Icc 1 (L₀ + 1 / 2), |κ * a y| ≤ 1 / 16 := fun y hy => by
    rw [abs_mul, abs_of_pos hκ, hκdef, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    have := (hanti hy.1).trans ha1
    have := hanti hy.2
    have : |a y| ≤ 1 / 2 + |a (L₀ + 1 / 2)| :=
      abs_le.2 ⟨by linarith [neg_abs_le (a (L₀ + 1 / 2))],
        by linarith [abs_nonneg (a (L₀ + 1 / 2))]⟩
    linarith
  have hw : 0 < L₀ - 3 / 8 - (r + η) := by linarith
  set w := L₀ - 3 / 8 - (r + η) with hwdef
  set B := 4 / smoothRamp η with hBdef
  have hhη : 0 < smoothRamp η := mul_pos hη (smoothTransition.pos_of_pos hη)
  have hB : 0 < B := by positivity
  set b : ℝ → ℝ := fun y => B * smoothRamp (r - η - y) - k * smoothRamp (y - (r + η)) -
    smoothTransition ((y - (r + η)) / w) - 2 * smoothTransition (16 * (y - (L₀ + 3 / 8))) with hbdef
  have hbs : ContDiff ℝ ∞ b :=
    (((contDiff_const.mul (contDiff_smoothRamp.comp (by fun_prop))).sub
      (contDiff_const.mul (contDiff_smoothRamp.comp (by fun_prop)))).sub
        (smoothTransition.contDiff.comp (by fun_prop))).sub
          (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop)))
  have hda : ∀ y, HasDerivAt a (deriv a y) y := fun y =>
    (ha.differentiable (by simp) y).hasDerivAt
  refine ⟨κ, fun y => κ * a y + b y, hκ, hκ1, (contDiff_const.mul ha).add hbs, fun y => ?_,
    fun y hy => ?_, ?_, ?_, fun y hy => ?_⟩
  · have hh : ∀ u, HasDerivAt smoothRamp (deriv smoothRamp u) u := fun u =>
      (contDiff_smoothRamp.differentiable (by simp) u).hasDerivAt
    have hS : ∀ u, HasDerivAt smoothTransition (deriv smoothTransition u) u := fun u =>
      ((smoothTransition.contDiffAt (n := 1)).differentiableAt (by simp)).hasDerivAt
    have e1 := ((hh (r - η - y)).comp y ((hasDerivAt_id' y).const_sub (r - η))).const_mul B
    have e2 := ((hh (y - (r + η))).comp y ((hasDerivAt_id' y).sub_const (r + η))).const_mul k
    have e3 := (hS ((y - (r + η)) / w)).comp y
      (((hasDerivAt_id' y).sub_const (r + η)).div_const w)
    have e4 := ((hS (16 * (y - (L₀ + 3 / 8)))).comp y
      (((hasDerivAt_id' y).sub_const (L₀ + 3 / 8)).const_mul 16)).const_mul 2
    have e : HasDerivAt (fun y => κ * a y + b y) (κ * deriv a y +
        (B * (deriv smoothRamp (r - η - y) * -1) - k * (deriv smoothRamp (y - (r + η)) * 1) -
          deriv smoothTransition ((y - (r + η)) / w) * (1 / w) -
          2 * (deriv smoothTransition (16 * (y - (L₀ + 3 / 8))) * (16 * 1)))) y :=
      ((hda y).const_mul κ).add (((e1.sub e2).sub e3).sub e4)
    rw [e.deriv]
    have n0 := mul_nonpos_of_nonneg_of_nonpos hκ.le (hanti.deriv_nonpos (x := y))
    have n1 := mul_nonneg hB.le (monotone_smoothRamp.deriv_nonneg (x := r - η - y))
    have n2 := mul_nonneg hk.le (monotone_smoothRamp.deriv_nonneg (x := y - (r + η)))
    have n3 := mul_nonneg (smoothTransition.monotone.deriv_nonneg (x := (y - (r + η)) / w))
      (one_div_pos.2 hw).le
    have n4 := smoothTransition.monotone.deriv_nonneg (x := 16 * (y - (L₀ + 3 / 8)))
    rcases lt_or_ge y (r - η) with h | h
    · nlinarith [mul_pos hB (deriv_smoothRamp_pos (show 0 < r - η - y by linarith))]
    rcases lt_or_ge (r + η) y with h' | h'
    · nlinarith [mul_pos hk (deriv_smoothRamp_pos (show 0 < y - (r + η) by linarith))]
    · nlinarith [mul_neg_of_pos_of_neg hκ (hd y ⟨by linarith, by linarith⟩)]
  · simp only [hbdef, smoothRamp_of_nonpos (show r - η - y ≤ 0 by linarith [hy.1]),
      smoothRamp_of_nonpos (show y - (r + η) ≤ 0 by linarith [hy.2]),
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (show y - (r + η) ≤ 0 by linarith [hy.2]) hw.le),
      smoothTransition.zero_of_nonpos (show 16 * (y - (L₀ + 3 / 8)) ≤ 0 by linarith [hy.2]),
      mul_zero, sub_zero, add_zero]
  · have h0 : 0 ≤ a (r - 2 * η) := har ▸ hanti (by linarith)
    simp only [hbdef, show r - η - (r - 2 * η) = η by ring,
      smoothRamp_of_nonpos (show r - 2 * η - (r + η) ≤ 0 by linarith),
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (show r - 2 * η - (r + η) ≤ 0 by linarith) hw.le),
      smoothTransition.zero_of_nonpos (show 16 * (r - 2 * η - (L₀ + 3 / 8)) ≤ 0 by linarith),
      hBdef, div_mul_cancel₀ _ hhη.ne', mul_zero, sub_zero]
    linarith [mul_nonneg hκ.le h0]
  · simp only [hbdef, smoothRamp_of_nonpos (show r - η - (L₀ + 7 / 16) ≤ 0 by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ (L₀ + 7 / 16 - (r + η)) / w by
        rw [le_div_iff₀ hw]; linarith),
      smoothTransition.one_of_one_le
        (show 1 ≤ 16 * (L₀ + 7 / 16 - (L₀ + 3 / 8)) by norm_num), mul_zero]
    linarith [(abs_le.1 (hsmall (L₀ + 7 / 16) ⟨by linarith, by linarith⟩)).2,
      mul_nonneg hk.le ((smoothRamp_nonneg (L₀ + 7 / 16 - (r + η))).1)]
  · have hk1 : k * smoothRamp (y - (r + η)) ≤ 1 / 16 := by
      refine (mul_le_mul_of_nonneg_left ((smoothRamp_le_max _).trans
        (max_le (show y - (r + η) ≤ L₀ by linarith [hy.2]) hL0.le)) hk.le).trans_eq ?_
      rw [hkdef]
      field_simp
    simp only [hbdef, smoothRamp_of_nonpos (show r - η - y ≤ 0 by linarith [hy.1]),
      smoothTransition.one_of_one_le (show 1 ≤ (y - (r + η)) / w by
        rw [le_div_iff₀ hw]; linarith [hy.1]),
      smoothTransition.zero_of_nonpos (show 16 * (y - (L₀ + 3 / 8)) ≤ 0 by linarith [hy.2]),
      mul_zero, sub_zero]
    obtain ⟨h2, h3⟩ := abs_le.1 (hsmall y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    constructor <;> linarith [mul_nonneg hk.le ((smoothRamp_nonneg (y - (r + η))).1)]

/-- The coordinates of the pattern: the profile less a multiple of `x`, the coordinate across the
rays, and the scaled height. -/
theorem exists_rayChart {γ L : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) (hγd : ∀ y, deriv γ y < 0)
    (hL : ContDiff ℝ ∞ L) (hL0 : ∀ x, 0 ≤ L x) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (κ : ℝ) :
    ∃ c : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ), c.source = univ ∧
      ContDiff ℝ ∞ c ∧ ContDiffOn ℝ ∞ c.symm c.target ∧
      ∀ q : ℂ × ℝ, (c q).1.re = γ q.1.re - κ * q.2 ∧
        (c q).1.im = rayCoord δ (L q.2) q.1.re q.1.im ∧ (c q).2 = q.2 / ε := by
  set v : ℂ × ℝ → ℝ := fun q => rayCoord δ (L q.2) q.1.re q.1.im with hv
  set Φ : ℂ × ℝ → ℂ × ℝ := fun q =>
    (Complex.equivRealProdCLM.symm (γ q.1.re - κ * q.2, v q), q.2 / ε) with hΦ
  have hΦre : ∀ q, (Φ q).1.re = γ q.1.re - κ * q.2 := fun q => rfl
  have hΦim : ∀ q, (Φ q).1.im = v q := fun q => rfl
  have hre : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have hvs : ContDiff ℝ ∞ v := by
    simp only [hv, rayCoord, rayWidth]
    refine (contDiff_const.mul him).div (contDiff_const.mul (contDiff_const.add
      ((contDiff_const.mul (smoothTransition.contDiff.comp ((contDiff_const.mul him).add
        contDiff_const))).mul (contDiff_smoothRamp.comp (((((hL.comp contDiff_snd).mul
          (smoothTransition.contDiff.comp (contDiff_const.sub him))).sub hre).sub
            contDiff_const).div_const _))))) fun q => ?_
    exact (mul_pos two_pos (rayWidth_pos (K := L q.2) (y := q.1.re) (t := q.1.im) hδ)).ne'
  have hΦs : ContDiff ℝ ∞ Φ :=
    (Complex.equivRealProdCLM.symm.contDiff.comp
      (((hγ.comp hre).sub (contDiff_const.mul contDiff_snd)).prodMk hvs)).prodMk
        (contDiff_snd.div_const _)
  have hinj : Injective Φ := fun p q h => by
    have hx : p.2 = q.2 := (div_left_inj' hε.ne').1 (congrArg Prod.snd h)
    have hy : p.1.re = q.1.re := (strictAnti_of_deriv_neg hγd).injective (by
      have := congrArg (fun w : ℂ × ℝ => w.1.re) h
      simp only [hΦre, hx] at this
      linarith)
    have ht : p.1.im = q.1.im := (strictMono_rayCoord (y := p.1.re) hδ (hL0 p.2)).injective (by
      have := congrArg (fun w : ℂ × ℝ => w.1.im) h
      simp only [hΦim, hv, ← hx, ← hy] at this
      exact this)
    exact Prod.ext (Complex.ext hy ht) hx
  have hd : ∀ q, Bijective (fderiv ℝ Φ q) := fun q => by
    have hinjd : Injective (fderiv ℝ Φ q) := (injective_iff_map_eq_zero _).2 fun w hw => by
      have hl : HasDerivAt (fun s : ℝ => Φ (q + s • w)) 0 0 := by
        rw [← hw]
        exact (hΦs.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq 0
          (by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add q) (by simp)
      have hcomp : ∀ T : ℂ × ℝ →L[ℝ] ℝ, HasDerivAt (fun s : ℝ => T (Φ (q + s • w))) 0 0 :=
        fun T => (T.hasFDerivAt.comp_hasDerivAt 0 hl).congr_deriv (map_zero T)
      have hx : w.2 = 0 := by
        have h1 : HasDerivAt (fun s : ℝ => (q.2 + s * w.2) / ε) (w.2 / ε) 0 := by
          simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const w.2).const_add q.2).div_const ε
        have h3 := h1.unique ((hcomp (ContinuousLinearMap.snd ℝ ℂ ℝ)).congr_of_eventuallyEq
          (.of_forall fun s => by simp [hΦ]))
        exact (div_eq_zero_iff.1 h3).resolve_right hε.ne'
      have hy : w.1.re = 0 := by
        have h1 : HasDerivAt (fun s : ℝ => γ (q.1.re + s * w.1.re) - κ * q.2)
            (deriv γ q.1.re * w.1.re) 0 := by
          have := ((hγ.differentiable (by simp) q.1.re).hasDerivAt.comp_of_eq (0 : ℝ)
            (((hasDerivAt_id' (0 : ℝ)).mul_const w.1.re).const_add q.1.re) (by simp))
          simpa using this.sub_const (κ * q.2)
        have h3 := h1.unique ((hcomp (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))
          ).congr_of_eventuallyEq (.of_forall fun s => by simp [hΦre, hx]))
        exact (mul_eq_zero.1 h3).resolve_left (hγd _).ne
      have ht : w.1.im = 0 := by
        have h1 : HasDerivAt (fun s : ℝ => rayCoord δ (L q.2) q.1.re (q.1.im + s * w.1.im))
            (deriv (rayCoord δ (L q.2) q.1.re) q.1.im * w.1.im) 0 := by
          have hR := (differentiableAt_of_deriv_ne_zero
            (deriv_rayCoord_pos (t := q.1.im) (y := q.1.re) hδ (hL0 q.2)).ne').hasDerivAt
          simpa [Function.comp_def] using hR.comp_of_eq (0 : ℝ)
            (((hasDerivAt_id' (0 : ℝ)).mul_const w.1.im).const_add q.1.im) (by simp)
        have h3 := h1.unique ((hcomp (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))
          ).congr_of_eventuallyEq (.of_forall fun s => by simp [hΦim, hv, hx, hy]))
        exact (mul_eq_zero.1 h3).resolve_left (deriv_rayCoord_pos hδ (hL0 q.2)).ne'
      exact Prod.ext (Complex.ext hy ht) hx
    exact ⟨hinjd, LinearMap.surjective_of_injective (f := (fderiv ℝ Φ q).toLinearMap) hinjd⟩
  obtain ⟨c, hs, -, hc, hc'⟩ :=
    exists_smoothChart_of_injOn isOpen_univ hΦs.contDiffOn hinj.injOn fun q _ => hd q
  refine ⟨c, hs, by rw [show ⇑c = Φ from funext hc]; exact hΦs, hc', fun q => ?_⟩
  rw [hc]
  exact ⟨rfl, rfl, rfl⟩

end Canon.Sutured

end
