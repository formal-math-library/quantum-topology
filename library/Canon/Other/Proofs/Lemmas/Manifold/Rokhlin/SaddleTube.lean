import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LinearBox
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Index
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The tube over a saddle of index one

In coordinates `(x, y)` about a saddle of index one the linear field is `(-x, y)` and the level
below consists of two caps `x = ±√(δ + ‖y‖²)`. A tube of points parametrised by the punctured unit
ball of three-space joins the two caps across `x = 0`; it is transverse to the field and meets
every orbit through the caps near the saddle once.

## Main definitions

* `Canon.SaddleTube.point`, `Canon.SaddleTube.cap`, `Canon.SaddleTube.tube`.

## Main results

* `Canon.SaddleTube.eq_zero_of_fderiv_tube_eq`: transversality;
* `Canon.SaddleTube.eq_of_linFlow_tube_eq`, `Canon.SaddleTube.exists_linFlow_tube_eq`.
-/

noncomputable section

open Set Metric Real
open scoped ContDiff Topology InnerProductSpace

namespace Canon.SaddleTube

/-- The point with first coordinate `x` and the others `y`. -/
def point (x : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (Fin.cons x fun l => y l)

@[simp]
theorem point_zero (x : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : point x y 0 = x := rfl

@[simp]
theorem point_succ (x : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (l : Fin 3) : point x y l.succ = y l :=
  rfl

/-- The coordinates are determined by the point. -/
theorem point_inj {x x' : ℝ} {y y' : EuclideanSpace ℝ (Fin 3)} :
    point x y = point x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ⟨by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 0) h,
    PiLp.ext fun l => ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z l.succ) h

/-- Every point has coordinates. -/
theorem exists_point (z : EuclideanSpace ℝ (Fin 4)) : ∃ x y, z = point x y :=
  ⟨z 0, WithLp.toLp 2 fun l => z l.succ, PiLp.ext fun l => Fin.cases rfl (fun _ => rfl) l⟩

/-- The coordinates as a linear map. -/
def pointLin : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => point q.1 q.2
      map_add' := fun _ _ => PiLp.ext fun l => Fin.cases rfl (fun _ => rfl) l
      map_smul' := fun _ _ => PiLp.ext fun l => Fin.cases rfl (fun _ => rfl) l }

@[simp]
theorem pointLin_apply (q : ℝ × EuclideanSpace ℝ (Fin 3)) : pointLin q = point q.1 q.2 := rfl

/-- The Morse form of index one. -/
theorem morseForm_point (x : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    morseForm 1 (point x y) = -x ^ 2 + ‖y‖ ^ 2 := by
  rw [morseForm, Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq]
  simp [morseSign]

/-- The linear field of index one. -/
theorem morseSign_mul_point (x : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    (WithLp.toLp 2 fun l => morseSign 1 l * point x y l : EuclideanSpace ℝ (Fin 4)) =
      point (-x) y :=
  PiLp.ext fun l => Fin.cases (by simp [morseSign]) (fun m => by simp [morseSign]) l

/-- The linear flow of index one. -/
theorem linFlow_point (τ x : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    linFlow 1 τ (point x y) = point (exp (-τ) * x) (exp τ • y) :=
  PiLp.ext fun l => Fin.cases (by simp [morseSign]) (fun m => by simp [morseSign]) l

/-- A step from `-1` to `1` around one half. -/
def step (t : ℝ) : ℝ := 2 * smoothTransition (2 * t - 1 / 2) - 1

/-- A symmetric smoothing of the distance to the nearer end of the unit interval, reversed. -/
def waist (t : ℝ) : ℝ := 1 / 2 + (t - 1 / 2) * step t

/-- The radius of a ball of three-space squeezed into the unit interval. -/
def shrink (r : ℝ) : ℝ := r / √(1 + r ^ 2)

/-- The radius of the tube. -/
def radius (ε t : ℝ) : ℝ := ε * shrink (waist t)

/-- The first coordinate of the tube. -/
def height (δ ε t : ℝ) : ℝ := -(step t * √(δ + radius ε t ^ 2))

/-- The cap of sign `s` of the level `-δ`. -/
def cap (δ s : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  point (s * √(δ + ‖y‖ ^ 2)) y

/-- The ball of radius `ε` squeezed from three-space. -/
def squeezed (ε : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (ε / √(1 + ‖v‖ ^ 2)) • v

/-- The tube: radius and first coordinate by the distance to the origin, direction that of the
parameter. -/
def tube (δ ε : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  point (height δ ε ‖v‖) ((radius ε ‖v‖ / ‖v‖) • v)

variable {δ ε : ℝ}

theorem contDiff_step : ContDiff ℝ ∞ step :=
  (contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub contDiff_const

theorem abs_step_le (t : ℝ) : |step t| ≤ 1 := by
  have h0 := smoothTransition.nonneg (2 * t - 1 / 2)
  have h1 := smoothTransition.le_one (2 * t - 1 / 2)
  rw [step, abs_le]
  constructor <;> linarith

theorem step_of_le {t : ℝ} (h : t ≤ 1 / 4) : step t = -1 := by
  rw [step, smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem step_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : step t = 1 := by
  rw [step, smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem sub_mul_step_nonneg (t : ℝ) : 0 ≤ (t - 1 / 2) * step t := by
  have key : ∀ u : ℝ, 0 ≤ (u - 1 / 2) * (2 * smoothTransition u - 1) := fun u => by
    rcases le_total u (1 / 2) with h | h
    · have := smoothTransition.monotone h
      rw [smoothTransition_half] at this
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have := smoothTransition.monotone h
      rw [smoothTransition_half] at this
      exact mul_nonneg (by linarith) (by linarith)
  have := key (2 * t - 1 / 2)
  rw [step]
  nlinarith

theorem half_le_waist (t : ℝ) : 1 / 2 ≤ waist t := by
  have := sub_mul_step_nonneg t
  rw [waist]
  linarith

theorem waist_lt_one {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : waist t < 1 := by
  have h : |(t - 1 / 2) * step t| < 1 / 2 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (abs_step_le t))
      (abs_lt.2 ⟨by linarith, by linarith⟩)
  rw [waist]
  linarith [abs_lt.1 h]

theorem waist_of_le {t : ℝ} (h : t ≤ 1 / 4) : waist t = 1 - t := by
  rw [waist, step_of_le h]; ring

theorem waist_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : waist t = t := by
  rw [waist, step_of_ge h]; ring

theorem contDiff_waist : ContDiff ℝ ∞ waist :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul contDiff_step)

theorem hasDerivAt_shrink (r : ℝ) :
    HasDerivAt shrink (1 / ((1 + r ^ 2) * √(1 + r ^ 2))) r := by
  have h0 : 0 < 1 + r ^ 2 := by positivity
  have h := (hasDerivAt_id r).div (((hasDerivAt_pow 2 r).const_add 1).sqrt h0.ne')
    (sqrt_pos.2 h0).ne'
  refine h.congr_deriv ?_
  simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, one_mul]
  have hs : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := sq_sqrt h0.le
  have := sqrt_pos.2 h0
  field_simp
  nlinarith

theorem contDiff_shrink : ContDiff ℝ ∞ shrink := by
  refine contDiff_id.div (ContDiff.sqrt (contDiff_const.add (contDiff_id.pow 2)) fun r => ?_)
    fun r => ?_
  · positivity
  · positivity

theorem shrink_strictMono : StrictMono shrink :=
  strictMono_of_hasDerivAt_pos hasDerivAt_shrink fun r => by positivity

theorem shrink_pos {r : ℝ} (h : 0 < r) : 0 < shrink r := by
  simpa [shrink] using shrink_strictMono h

theorem contDiff_radius (ε : ℝ) : ContDiff ℝ ∞ (radius ε) :=
  contDiff_const.mul (contDiff_shrink.comp contDiff_waist)

theorem radius_pos (hε : 0 < ε) (t : ℝ) : 0 < radius ε t :=
  mul_pos hε (shrink_pos (lt_of_lt_of_le (by norm_num) (half_le_waist t)))

theorem radius_lt (hε : 0 < ε) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    radius ε t < ε * shrink 1 :=
  mul_lt_mul_of_pos_left (shrink_strictMono (waist_lt_one h0 h1)) hε

theorem contDiff_height (hδ : 0 < δ) (ε : ℝ) : ContDiff ℝ ∞ (height δ ε) :=
  (contDiff_step.mul ((contDiff_const.add ((contDiff_radius ε).pow 2)).sqrt fun t => by
    positivity)).neg

/-- The orbit invariant of the tube decreases along it. -/
theorem deriv_height_mul_radius_neg (hδ : 0 < δ) (hε : 0 < ε) (t : ℝ) :
    deriv (fun t => height δ ε t * radius ε t) t < 0 := by
  set u := 2 * t - 1 / 2 with hu
  set a := deriv smoothTransition u
  have hst : HasDerivAt step (2 * (a * 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ => 2 * s - 1 / 2) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 / 2)
    have h2 : HasDerivAt smoothTransition a u :=
      ((smoothTransition.contDiff (n := 1)).differentiable (by simp) u).hasDerivAt
    exact (((h2.comp t h1).const_mul (2 : ℝ)).sub_const 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => rfl)
  have hw : HasDerivAt waist (step t + (t - 1 / 2) * (2 * (a * 2))) t := by
    have := (((hasDerivAt_id t).sub_const (1 / 2)).mul hst).const_add (1 / 2 : ℝ)
    exact (this.congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => rfl)
  have hρ : HasDerivAt (radius ε) (ε * (1 / ((1 + waist t ^ 2) * √(1 + waist t ^ 2)) *
      (step t + (t - 1 / 2) * (2 * (a * 2))))) t :=
    ((hasDerivAt_shrink (waist t)).comp t hw).const_mul ε
  set ρ := radius ε t
  set ρ' := ε * (1 / ((1 + waist t ^ 2) * √(1 + waist t ^ 2)) *
    (step t + (t - 1 / 2) * (2 * (a * 2))))
  have hq : 0 < δ + ρ ^ 2 := by positivity
  have hh : HasDerivAt (height δ ε)
      (-(2 * (a * 2) * √(δ + ρ ^ 2) + step t * (2 * ρ * ρ' / (2 * √(δ + ρ ^ 2))))) t := by
    have h1 : HasDerivAt (fun s => δ + radius ε s ^ 2) (2 * ρ * ρ') t := by
      simpa using (hρ.pow 2).const_add δ
    exact (hst.mul (h1.sqrt hq.ne')).neg
  rw [(hh.fun_mul hρ).deriv]
  show _ * ρ + -(step t * √(δ + ρ ^ 2)) * ρ' < 0
  have hρ0 : 0 < ρ := radius_pos hε t
  have hs := sqrt_pos.2 hq
  have ha : 0 ≤ a := smoothTransition.monotone.deriv_nonneg
  set K := ε * (1 / ((1 + waist t ^ 2) * √(1 + waist t ^ 2)))
  have hK : 0 < K := by positivity
  have hsp : step t * ρ' = K * (step t ^ 2 + step t * (t - 1 / 2) * (2 * (a * 2))) := by
    simp only [ρ', K]; ring
  have h2 : 0 ≤ step t * (t - 1 / 2) * (2 * (a * 2)) :=
    mul_nonneg (by rw [mul_comm]; exact sub_mul_step_nonneg t) (by linarith)
  have key : 0 < a ∨ step t ≠ 0 := by
    by_cases hu0 : 0 < u ∧ u < 1
    · exact .inl (deriv_smoothTransition_pos hu0.1 hu0.2)
    · refine .inr ?_
      rw [not_and_or, not_lt, not_lt] at hu0
      rcases hu0 with h | h
      · rw [step, ← hu, smoothTransition.zero_of_nonpos h]; norm_num
      · rw [step, ← hu, smoothTransition.one_of_one_le h]; norm_num
  have hpos : 0 < a + step t * ρ' := by
    rcases key with h | h
    · rw [hsp]; positivity
    · have : 0 < step t ^ 2 := by positivity
      rw [hsp]
      nlinarith
  have e : -(2 * (a * 2) * √(δ + ρ ^ 2) + step t * (2 * ρ * ρ' / (2 * √(δ + ρ ^ 2)))) * ρ +
      -(step t * √(δ + ρ ^ 2)) * ρ' =
      -(4 * √(δ + ρ ^ 2) * ρ * a + step t * ρ' * (ρ ^ 2 / √(δ + ρ ^ 2) + √(δ + ρ ^ 2))) := by
    field_simp
    ring
  rw [e, neg_lt_zero]
  have h3 : 0 ≤ step t * ρ' := by rw [hsp]; positivity
  rcases key with h | h
  · positivity
  · have : 0 < step t * ρ' := by
      rw [hsp]
      exact mul_pos hK (by have : 0 < step t ^ 2 := by positivity
                           linarith)
    positivity

/-- The orbit invariant of the tube is strictly decreasing. -/
theorem strictAnti_height_mul_radius (hδ : 0 < δ) (hε : 0 < ε) :
    StrictAnti fun t => height δ ε t * radius ε t :=
  strictAnti_of_deriv_neg (deriv_height_mul_radius_neg hδ hε)

/-- The tube is smooth off the origin. -/
theorem contDiffAt_tube (hδ : 0 < δ) (ε : ℝ) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (tube δ ε) v := by
  have hn := contDiffAt_norm ℝ (n := ∞) hv
  exact pointLin.contDiff.contDiffAt.comp v
    (((contDiff_height hδ ε).contDiffAt.comp v hn).prodMk
      ((((contDiff_radius ε).contDiffAt.comp v hn).div hn (norm_ne_zero_iff.2 hv)).smul
        contDiffAt_id))

/-- The tube is transverse to the linear field. -/
theorem eq_zero_of_fderiv_tube_eq (hδ : 0 < δ) (hε : 0 < ε) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ≠ 0) {w : EuclideanSpace ℝ (Fin 3)} {a : ℝ}
    (h : fderiv ℝ (tube δ ε) v w =
      a • point (-height δ ε ‖v‖) ((radius ε ‖v‖ / ‖v‖) • v)) :
    w = 0 := by
  set r := ‖v‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hv
  have hN : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => ‖z‖) (fderiv ℝ (fun z => ‖z‖) v) v :=
    (differentiableAt_id.norm ℝ hv).hasFDerivAt
  set N := fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) => ‖z‖) v
  have hNv : N v = r := (differentiableAt_id.norm ℝ hv).fderiv_norm_self
  set hd := deriv (height δ ε) r
  set ρ := radius ε r
  set ρd := deriv (radius ε) r
  have hH : HasDerivAt (height δ ε) hd r :=
    ((contDiff_height hδ ε).differentiable (by simp) r).hasDerivAt
  have hR : HasDerivAt (radius ε) ρd r :=
    ((contDiff_radius ε).differentiable (by simp) r).hasDerivAt
  have hq : HasDerivAt (fun s => radius ε s / s) ((ρd * r - ρ) / r ^ 2) r :=
    (hR.fun_div (hasDerivAt_id' r) hr0.ne').congr_deriv (by simp [ρ])
  have hT := pointLin.hasFDerivAt.comp v ((hH.comp_hasFDerivAt v hN).prodMk
    ((hq.comp_hasFDerivAt v hN).smul (hasFDerivAt_id v)))
  have hfd : fderiv ℝ (tube δ ε) v = _ := HasFDerivAt.fderiv hT
  rw [hfd] at h
  have h' : point (hd * N w) ((ρ / r) • w + ((ρd * r - ρ) / r ^ 2 * N w) • v) =
      point (a * -height δ ε r) ((a * (ρ / r)) • v) := by
    have h2 := h.trans (pointLin.map_smul a (-height δ ε r, (ρ / r) • v)).symm
    simpa [ρ, r, smul_smul] using h2
  obtain ⟨hx, hy⟩ := point_inj.1 h'
  have hρ : 0 < ρ := radius_pos hε r
  set k := (a * (ρ / r) - (ρd * r - ρ) / r ^ 2 * N w) / (ρ / r)
  have hw : w = k • v := by
    have hne : ρ / r ≠ 0 := (div_pos hρ hr0).ne'
    apply smul_right_injective _ hne
    dsimp only
    rw [smul_smul, show ρ / r * k = a * (ρ / r) - (ρd * r - ρ) / r ^ 2 * N w from
      mul_div_cancel₀ _ hne, sub_smul, eq_sub_iff_add_eq]
    exact hy
  have hNw : N w = k * r := by rw [hw, map_smul, hNv, smul_eq_mul]
  have e1 : k * (ρ / r) = a * (ρ / r) - (ρd * r - ρ) / r ^ 2 * (k * r) := by
    rw [← hNw]
    exact div_mul_cancel₀ _ (div_pos hρ hr0).ne'
  have e2 : hd * (k * r) = a * -height δ ε r := hNw ▸ hx
  have e3 : a * ρ = k * (ρd * r) := by
    field_simp at e1
    linarith
  have hP : deriv (fun t => height δ ε t * radius ε t) r = hd * ρ + height δ ε r * ρd :=
    (hH.fun_mul hR).deriv
  have hk : k = 0 := by
    have hneg : hd * ρ + height δ ε r * ρd < 0 := hP ▸ deriv_height_mul_radius_neg hδ hε r
    have : k * r * (hd * ρ + height δ ε r * ρd) = 0 := by
      linear_combination ρ * e2 - height δ ε r * e3
    rcases mul_eq_zero.1 this with h | h
    · exact (mul_eq_zero.1 h).resolve_right hr0.ne'
    · exact absurd h hneg.ne
  rw [hw, hk, zero_smul]

/-- Near the outer end the tube is the cap of negative sign. -/
theorem tube_of_ge {v : EuclideanSpace ℝ (Fin 3)} (hε : 0 < ε) (h : 3 / 4 ≤ ‖v‖) :
    tube δ ε v = cap δ (-1) (squeezed ε v) := by
  have h0 : 0 < ‖v‖ := lt_of_lt_of_le (by norm_num) h
  have hy : (radius ε ‖v‖ / ‖v‖) • v = squeezed ε v := by
    rw [squeezed, radius, waist_of_ge h, shrink]
    congr 1
    field_simp
  have hn : ‖squeezed ε v‖ = radius ε ‖v‖ := by
    rw [← hy, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg (radius_pos hε _).le,
      div_mul_cancel₀ _ h0.ne']
  rw [tube, cap, hy, hn, height, step_of_ge h]
  simp

/-- Near the inner end the tube is the cap of positive sign over the radius reversed. -/
theorem tube_of_le {v : EuclideanSpace ℝ (Fin 3)} (hε : 0 < ε) (hv : v ≠ 0) (h : ‖v‖ ≤ 1 / 4) :
    tube δ ε v = cap δ 1 (squeezed ε (((1 - ‖v‖) / ‖v‖) • v)) := by
  have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 : 0 < 1 - ‖v‖ := by linarith
  have hnf : ‖((1 - ‖v‖) / ‖v‖) • v‖ = 1 - ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos h1 h0).le, div_mul_cancel₀ _ h0.ne']
  have hy : (radius ε ‖v‖ / ‖v‖) • v = squeezed ε (((1 - ‖v‖) / ‖v‖) • v) := by
    rw [squeezed, hnf, smul_smul, radius, waist_of_le h, shrink]
    congr 1
    field_simp
  have hn : ‖squeezed ε (((1 - ‖v‖) / ‖v‖) • v)‖ = radius ε ‖v‖ := by
    rw [← hy, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg (radius_pos hε _).le,
      div_mul_cancel₀ _ h0.ne']
  rw [tube, cap, hy, hn, height, step_of_le h]
  simp

/-- Two points of the tube on one orbit of the linear field are equal. -/
theorem eq_of_linFlow_tube_eq (hδ : 0 < δ) (hε : 0 < ε) {v v' : EuclideanSpace ℝ (Fin 3)}
    (hv : v ≠ 0) (hv' : v' ≠ 0) {τ : ℝ} (h : linFlow 1 τ (tube δ ε v) = tube δ ε v') :
    v = v' := by
  rw [tube, tube, linFlow_point, point_inj, smul_smul] at h
  obtain ⟨hx, hy⟩ := h
  have hr := norm_pos_iff.2 hv
  have hr' := norm_pos_iff.2 hv'
  have hρ := radius_pos hε ‖v‖
  have hρ' := radius_pos hε ‖v'‖
  have hn := congrArg norm hy
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), mul_assoc, div_mul_cancel₀ _ hr.ne',
    div_mul_cancel₀ _ hr'.ne'] at hn
  have hP : height δ ε ‖v‖ * radius ε ‖v‖ = height δ ε ‖v'‖ * radius ε ‖v'‖ := by
    rw [← hx, ← hn, exp_neg]
    field_simp
  have he : ‖v‖ = ‖v'‖ := (strictAnti_height_mul_radius hδ hε).injective hP
  rw [← he] at hn hy
  have hτ : exp τ = 1 := mul_right_cancel₀ hρ.ne' (by rw [hn, one_mul])
  rw [hτ, one_mul] at hy
  exact smul_right_injective _ (div_pos hρ hr).ne' hy

/-- Every cap point near the saddle lies on the orbit of a point of the tube. -/
theorem exists_linFlow_tube_eq (hδ : 0 < δ) (hε : 0 < ε) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {y : EuclideanSpace ℝ (Fin 3)} (hy0 : y ≠ 0) (hy : ‖y‖ < ε * shrink 1) :
    ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧ ‖v‖ < 1 ∧ ∃ τ,
      linFlow 1 τ (tube δ ε v) = cap δ s y := by
  set P := fun t => height δ ε t * radius ε t
  set m := ε * shrink 1
  set q := √(δ + ‖y‖ ^ 2) * ‖y‖
  have hyn := norm_pos_iff.2 hy0
  have hm : 0 < m := mul_pos hε (shrink_pos one_pos)
  have hq : q < √(δ + m ^ 2) * m := by
    have h1 : √(δ + ‖y‖ ^ 2) ≤ √(δ + m ^ 2) :=
      sqrt_le_sqrt (by nlinarith [norm_nonneg y])
    calc q ≤ √(δ + m ^ 2) * ‖y‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < _ := mul_lt_mul_of_pos_left hy (sqrt_pos.2 (by positivity))
  have hq0 : 0 ≤ q := by positivity
  have hP0 : P 0 = √(δ + m ^ 2) * m := by
    simp [P, height, radius, m, step_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num),
      waist_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  have hP1 : P 1 = -(√(δ + m ^ 2) * m) := by
    simp [P, height, radius, m, step_of_ge (show (3 / 4 : ℝ) ≤ 1 by norm_num),
      waist_of_ge (show (3 / 4 : ℝ) ≤ 1 by norm_num)]
  have hsq : s * q ∈ Ioo (P 1) (P 0) := by
    rw [hP0, hP1]
    rcases hs with rfl | rfl <;> constructor <;> nlinarith
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := intermediate_value_Ioo' zero_le_one
    (((contDiff_height hδ ε).continuous.mul (contDiff_radius ε).continuous).continuousOn) hsq
  have hρ := radius_pos hε t
  refine ⟨(t / ‖y‖) • y, smul_ne_zero (div_pos ht0 hyn).ne' hy0, ?_,
    log (‖y‖ / radius ε t), ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hyn.ne']
    exact ht1
  have hnv : ‖(t / ‖y‖) • y‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hyn.ne']
  rw [tube, hnv, linFlow_point, cap, point_inj, exp_neg, exp_log (div_pos hyn hρ), smul_smul,
    smul_smul]
  refine ⟨?_, ?_⟩
  · have ht' : height δ ε t * radius ε t = s * q := ht
    field_simp
    linear_combination ht'
  · convert one_smul ℝ y using 2
    field_simp

/-- Squeezing is the standard open embedding of space as a ball. -/
theorem squeezed_eq_univBall (hε : 0 < ε) :
    squeezed ε = OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) ε := by
  funext v
  simp [squeezed, OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.unitBallBall,
    OpenPartialHomeomorph.univUnitBall, hε, smul_smul, div_eq_mul_inv]

theorem squeezed_zero : squeezed ε 0 = 0 := smul_zero _

/-- The norm of a squeezed vector. -/
theorem norm_squeezed (hε : 0 < ε) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖squeezed ε v‖ = ε * shrink ‖v‖ := by
  rw [squeezed, norm_smul, Real.norm_of_nonneg (by positivity), shrink]
  ring

theorem norm_squeezed_lt (hε : 0 < ε) (v : EuclideanSpace ℝ (Fin 3)) : ‖squeezed ε v‖ < ε := by
  rw [squeezed_eq_univBall hε, ← mem_ball_zero_iff,
    ← OpenPartialHomeomorph.univBall_target _ hε]
  exact OpenPartialHomeomorph.map_source _ (by simp)

theorem squeezed_injective (hε : 0 < ε) : Function.Injective (squeezed ε) := by
  rw [squeezed_eq_univBall hε]
  intro v w h
  exact (OpenPartialHomeomorph.univBall _ ε).injOn (by simp) (by simp) h

theorem exists_squeezed_eq (hε : 0 < ε) {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ < ε) :
    ∃ v, squeezed ε v = y := by
  rw [squeezed_eq_univBall hε]
  exact ⟨_, OpenPartialHomeomorph.right_inv _
    (by rwa [OpenPartialHomeomorph.univBall_target _ hε, mem_ball_zero_iff])⟩

theorem contDiff_squeezed (hε : 0 < ε) : ContDiff ℝ ∞ (squeezed ε) := by
  rw [squeezed_eq_univBall hε]
  exact OpenPartialHomeomorph.contDiff_univBall

/-- The differential of squeezing is injective. -/
theorem fderiv_squeezed_injective (hε : 0 < ε) (v : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (fderiv ℝ (squeezed ε) v) := by
  rw [squeezed_eq_univBall hε]
  set U : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) ε
  have ht : U.target = ball 0 ε := OpenPartialHomeomorph.univBall_target _ hε
  have hv : U v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ε :=
    ht ▸ U.map_source (by simp [U])
  have hd : DifferentiableAt ℝ U.symm (U v) :=
    ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := ⊤) (c := (0 : EuclideanSpace ℝ (Fin 3)))
      (r := ε)).contDiffAt (isOpen_ball.mem_nhds hv)).differentiableAt (by simp)
  have hid : U.symm ∘ U = id := funext fun w => U.left_inv (by simp [U])
  have hU : DifferentiableAt ℝ U v :=
    (OpenPartialHomeomorph.contDiff_univBall (n := ⊤)).differentiable (by simp) v
  have h := fderiv_comp v hd hU
  rw [hid, fderiv_id] at h
  exact Function.LeftInverse.injective (g := fderiv ℝ U.symm (U v))
    fun w => (DFunLike.congr_fun h w).symm

theorem contDiff_cap (hδ : 0 < δ) (s : ℝ) : ContDiff ℝ ∞ (cap δ s) :=
  pointLin.contDiff.comp (((contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt
    fun _ => (add_pos_of_pos_of_nonneg hδ (sq_nonneg _)).ne')).prodMk contDiff_id))

/-- A cap is transverse to the linear field. -/
theorem eq_zero_of_fderiv_cap_eq (hδ : 0 < δ) {s : ℝ} (hs : s ≠ 0)
    {y w : EuclideanSpace ℝ (Fin 3)} {a : ℝ}
    (h : fderiv ℝ (cap δ s) y w = a • point (-(s * √(δ + ‖y‖ ^ 2))) y) : w = 0 := by
  have hpos : 0 < δ + ‖y‖ ^ 2 := by positivity
  have hT := pointLin.hasFDerivAt.comp y
    (((((hasStrictFDerivAt_norm_sq y).hasFDerivAt).const_add δ).sqrt hpos.ne').const_mul s
      |>.prodMk (hasFDerivAt_id y))
  have hfd : fderiv ℝ (cap δ s) y = _ := HasFDerivAt.fderiv hT
  rw [hfd] at h
  have h' := h.trans (pointLin.map_smul a (-(s * √(δ + ‖y‖ ^ 2)), y)).symm
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, pointLin_apply,
    ContinuousLinearMap.id_apply, _root_.smul_apply, innerSL_apply_apply,
    Prod.smul_mk, smul_eq_mul] at h'
  obtain ⟨hx, hy⟩ := point_inj.1 h'
  rw [hy, inner_smul_right, real_inner_self_eq_norm_sq] at hx
  have hq := sqrt_pos.2 hpos
  have hsq : √(δ + ‖y‖ ^ 2) ^ 2 = δ + ‖y‖ ^ 2 := sq_sqrt hpos.le
  have hz : a * (δ + 2 * ‖y‖ ^ 2) = 0 := by
    field_simp at hx
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at hx
    linear_combination (1 / 2 : ℝ) * hx - a * hsq
  have ha : a = 0 := (mul_eq_zero.1 hz).resolve_right (by positivity)
  rw [hy, ha, zero_smul]

/-- Every point of the tube off `x = 0` lies on the orbit of a cap point near the saddle. -/
theorem exists_linFlow_cap_eq (hδ : 0 < δ) (hε : 0 < ε) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ≠ 0) (hv1 : ‖v‖ < 1) (hh : height δ ε ‖v‖ ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ y τ, y ≠ 0 ∧ ‖y‖ < ε * shrink 1 ∧
      linFlow 1 τ (tube δ ε v) = cap δ s y := by
  set r := ‖v‖
  have hr : 0 < r := norm_pos_iff.2 hv
  have hρ : 0 < radius ε r := radius_pos hε r
  set q := |height δ ε r| * radius ε r
  set m := ε * shrink 1
  have hm : 0 < m := mul_pos hε (shrink_pos one_pos)
  have hq : q < √(δ + m ^ 2) * m := by
    have hlt := radius_lt hε hr hv1
    have h1 : |height δ ε r| ≤ √(δ + m ^ 2) := by
      rw [height, abs_neg, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      exact (mul_le_of_le_one_left (sqrt_nonneg _) (abs_step_le r)).trans
        (sqrt_le_sqrt (by nlinarith))
    calc q ≤ √(δ + m ^ 2) * radius ε r := mul_le_mul_of_nonneg_right h1 hρ.le
      _ < _ := mul_lt_mul_of_pos_left hlt (sqrt_pos.2 (by positivity))
  have hq0 : 0 < q := mul_pos (abs_pos.2 hh) hρ
  obtain ⟨ρ, ⟨hρ0, hρm⟩, hρq⟩ : ∃ ρ ∈ Ioo (0 : ℝ) m, √(δ + ρ ^ 2) * ρ = q := by
    have hc : Continuous fun ρ => √(δ + ρ ^ 2) * ρ :=
      ((continuous_const.add (continuous_pow 2)).sqrt).mul continuous_id
    exact intermediate_value_Ioo hm.le hc.continuousOn ⟨by simpa using hq0, hq⟩
  obtain ⟨s, hs, hsq⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ height δ ε r = s * |height δ ε r| := by
    rcases hh.lt_or_gt with h | h
    · exact ⟨-1, .inr rfl, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, .inl rfl, by rw [abs_of_pos h]; ring⟩
  refine ⟨s, hs, (ρ / r) • v, log (ρ / radius ε r),
    smul_ne_zero (div_pos hρ0 hr).ne' hv, ?_, ?_⟩
  · rwa [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hr.ne']
  rw [tube, cap, linFlow_point, point_inj, exp_neg, exp_log (div_pos hρ0 hρ), norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ ρ / r), div_mul_cancel₀ _ hr.ne', smul_smul]
  refine ⟨?_, ?_⟩
  · rw [hsq]
    field_simp
    linear_combination (-s) * hρq
  · congr 1
    field_simp
    rfl

end Canon.SaddleTube

end
