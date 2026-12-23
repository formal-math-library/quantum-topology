/-
Maps of space which squash the planes and turn them about the vertical axis.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Setup
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Skein.BallCompress
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Squashing and turning about the axis

The radial squash carries every horizontal plane into the disc of radius `8` and is the identity
over the disc of radius `5`.  A turn scales and rotates the horizontal planes by a scale and an
angle which depend on the height, and changes the heights.  The squash commutes with rotations,
so a full turn of the part above the middle is absorbed by the angle.

## Main definitions and statements

* `Skein.RogerYang.Quantum.axisSquash`, `preserves_axisSquash`, `axisSquash_injective`.
* `Skein.RogerYang.Quantum.IsTurnData`, `axisTurn`, `IsTurnData.preserves`, `injective`.
* `Skein.RogerYang.Quantum.axisTurn_axisSquash_twist`: the full turn as a change of the angle.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RogerYang.Quantum

/-- The factor by which a point at squared distance `s` from the axis is moved towards it. -/
def squashFactor (s : ℝ) : ℝ :=
  if s ≤ 25 then 1 else 2 * compressLine 1 (Real.sqrt s / 2) / Real.sqrt s

theorem squashFactor_of_le {s : ℝ} (hs : s ≤ 36) : squashFactor s = 1 := by
  by_cases h : s ≤ 25
  · exact if_pos h
  · have h0 : 0 < Real.sqrt s := Real.sqrt_pos.2 (by linarith [not_le.1 h])
    have h6 : Real.sqrt s ≤ 6 := by
      rw [show (6 : ℝ) = Real.sqrt 36 by
        rw [show (36 : ℝ) = 6 * 6 by norm_num, Real.sqrt_mul_self (by norm_num)]]
      exact Real.sqrt_le_sqrt hs
    rw [squashFactor, if_neg h, compressLine_of_abs_le one_pos (by
      rw [abs_of_pos (by linarith)]; linarith)]
    field_simp

theorem squashFactor_eq {s : ℝ} (hs : 0 < s) :
    squashFactor s = 2 * compressLine 1 (Real.sqrt s / 2) / Real.sqrt s := by
  by_cases h : s ≤ 25
  · have h0 : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
    have h5 : Real.sqrt s ≤ 5 := by
      rw [show (5 : ℝ) = Real.sqrt 25 by
        rw [show (25 : ℝ) = 5 * 5 by norm_num, Real.sqrt_mul_self (by norm_num)]]
      exact Real.sqrt_le_sqrt h
    rw [squashFactor, if_pos h, compressLine_of_abs_le one_pos (by
      rw [abs_of_pos (by linarith)]; linarith)]
    field_simp
  · exact if_neg h

theorem compressLine_pos {t : ℝ} (ht : 0 < t) : 0 < compressLine 1 t := by
  have h := strictMono_of_deriv_pos (deriv_compressLine_pos (ε := 1) one_pos) ht
  rwa [compressLine_of_abs_le one_pos (show |(0 : ℝ)| ≤ 3 by norm_num)] at h

theorem squashFactor_pos (s : ℝ) : 0 < squashFactor s := by
  rcases le_or_gt s 25 with h | h
  · rw [squashFactor_of_le (by linarith)]
    exact one_pos
  · rw [squashFactor_eq (by linarith)]
    have h0 : 0 < Real.sqrt s := Real.sqrt_pos.2 (by linarith)
    exact div_pos (mul_pos two_pos (compressLine_pos (by linarith))) h0

theorem sqrt_mul_squashFactor {s : ℝ} (hs : 0 ≤ s) :
    Real.sqrt s * squashFactor s = 2 * compressLine 1 (Real.sqrt s / 2) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [compressLine_of_abs_le one_pos (show |(0 : ℝ)| ≤ 3 by norm_num)]
  · rw [squashFactor_eq hs]
    field_simp [(Real.sqrt_pos.2 hs).ne']

theorem contDiff_squashFactor : ContDiff ℝ ∞ squashFactor := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases lt_or_ge s 36 with h | h
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with t ht
    exact squashFactor_of_le ht.le
  · have hs : (0 : ℝ) < s := by linarith
    refine ContDiffAt.congr_of_eventuallyEq
      (f := fun t => 2 * compressLine 1 (Real.sqrt t / 2) / Real.sqrt t) ?_ ?_
    · have hr : ContDiffAt ℝ ∞ Real.sqrt s := Real.contDiffAt_sqrt hs.ne'
      exact (contDiffAt_const.mul ((contDiff_compressLine 1).contDiffAt.comp s
        (hr.div_const 2))).div hr (Real.sqrt_pos.2 hs).ne'
    · filter_upwards [Ioi_mem_nhds hs] with t ht
      exact squashFactor_eq ht

theorem squashFactor_add_mul_deriv_pos {s : ℝ} (hs : 0 ≤ s) :
    0 < squashFactor s + 2 * s * deriv squashFactor s := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa using squashFactor_pos 0
  · have hr : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s := Real.hasDerivAt_sqrt hs.ne'
    have hq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
    have hc : HasDerivAt (fun t => compressLine 1 (Real.sqrt t / 2))
        (deriv (compressLine 1) (Real.sqrt s / 2) * (1 / (2 * Real.sqrt s) / 2)) s :=
      ((contDiff_compressLine 1).differentiable (by simp) _).hasDerivAt.comp s (hr.div_const 2)
    have hd : HasDerivAt squashFactor _ s := ((hc.const_mul 2).div hr hq.ne').congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hs] with t ht; exact squashFactor_eq ht)
    rw [hd.deriv, squashFactor_eq hs]
    have hp := deriv_compressLine_pos (ε := 1) one_pos (Real.sqrt s / 2)
    have hss : s = Real.sqrt s ^ 2 := (Real.sq_sqrt hs.le).symm
    set q := Real.sqrt s
    rw [hss]
    field_simp
    ring_nf
    have hp' : 0 < deriv (compressLine 1) (q * (1 / 2)) := by
      rwa [show q * (1 / 2) = q / 2 by ring]
    nlinarith [mul_pos hq hp']

/-- The radial squash of the horizontal planes. -/
def axisSquash (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 * squashFactor (p 0 ^ 2 + p 1 ^ 2), p 1 * squashFactor (p 0 ^ 2 + p 1 ^ 2), p 2]

theorem contDiff_axisSquash : ContDiff ℝ ∞ axisSquash := by
  have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    contDiff_euclidean.1 contDiff_id k
  have hf : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      squashFactor (p 0 ^ 2 + p 1 ^ 2) :=
    contDiff_squashFactor.comp (((hk 0).pow 2).add ((hk 1).pow 2))
  refine (contDiff_piLp 2).2 fun k => ?_
  fin_cases k
  · simpa [axisSquash] using (hk 0).mul hf
  · simpa [axisSquash] using (hk 1).mul hf
  · simpa [axisSquash] using hk 2

theorem axisSquash_of_le {p : EuclideanSpace ℝ (Fin 3)} (hp : p 0 ^ 2 + p 1 ^ 2 ≤ 36) :
    axisSquash p = p := by
  ext k
  fin_cases k <;> simp [axisSquash, squashFactor_of_le hp]

/-- The squashed planes lie in the disc of radius `8`. -/
theorem sq_axisSquash_le (p : EuclideanSpace ℝ (Fin 3)) :
    axisSquash p 0 ^ 2 + axisSquash p 1 ^ 2 ≤ 64 := by
  have h0 : 0 ≤ p 0 ^ 2 + p 1 ^ 2 := by positivity
  have h := sqrt_mul_squashFactor h0
  have hb := abs_le.1 (abs_compressLine_lt (ε := 1) one_pos
    (Real.sqrt (p 0 ^ 2 + p 1 ^ 2) / 2)).le
  have h1 := congrArg (· ^ 2) h
  simp only [mul_pow, Real.sq_sqrt h0] at h1
  simp [axisSquash]
  nlinarith [hb.1, hb.2, h1]

theorem axisSquash_injective : Function.Injective axisSquash := by
  intro p q e
  have hk : ∀ k, axisSquash p k = axisSquash q k := fun k => by rw [e]
  have e0 : p 0 * squashFactor (p 0 ^ 2 + p 1 ^ 2) = q 0 * squashFactor (q 0 ^ 2 + q 1 ^ 2) := by
    simpa [axisSquash] using hk 0
  have e1 : p 1 * squashFactor (p 0 ^ 2 + p 1 ^ 2) = q 1 * squashFactor (q 0 ^ 2 + q 1 ^ 2) := by
    simpa [axisSquash] using hk 1
  have e2 : p 2 = q 2 := by simpa [axisSquash] using hk 2
  set s := p 0 ^ 2 + p 1 ^ 2 with hs
  set t := q 0 ^ 2 + q 1 ^ 2 with ht
  have hs0 : 0 ≤ s := by positivity
  have ht0 : 0 ≤ t := by positivity
  have hn : (Real.sqrt s * squashFactor s) ^ 2 = (Real.sqrt t * squashFactor t) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hs0, Real.sq_sqrt ht0, hs, ht]
    linear_combination (p 0 * squashFactor s + q 0 * squashFactor t) * e0 +
      (p 1 * squashFactor s + q 1 * squashFactor t) * e1
  rw [sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (squashFactor_pos _).le)
      (mul_nonneg (Real.sqrt_nonneg _) (squashFactor_pos _).le),
    sqrt_mul_squashFactor hs0, sqrt_mul_squashFactor ht0, mul_right_inj' two_ne_zero] at hn
  have hst : Real.sqrt s = Real.sqrt t := by
    linarith [(strictMono_of_deriv_pos (deriv_compressLine_pos (ε := 1) one_pos)).injective hn]
  rw [Real.sqrt_inj hs0 ht0] at hst
  rw [hst] at e0 e1
  ext k
  fin_cases k
  exacts [mul_right_cancel₀ (squashFactor_pos t).ne' e0,
    mul_right_cancel₀ (squashFactor_pos t).ne' e1, e2]

/-- The coordinate functions are their own derivatives. -/
theorem hasFDerivAt_coord (k : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q k) (EuclideanSpace.proj (𝕜 := ℝ) k) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt

/-- The coordinates of the derivative of a map of space are those of the derivatives. -/
theorem hasFDerivAt_apply {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hG : ContDiff ℝ ∞ G) (k : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun q => G q k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ G p)) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p (hG.differentiable (by simp) p).hasFDerivAt

theorem preserves_axisSquash :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) axisSquash := by
  intro p
  set s := p 0 ^ 2 + p 1 ^ 2 with hs
  have hsq : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 0 ^ 2 + q 1 ^ 2)
      ((2 * p 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (2 * p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p := by
    have := ((hasFDerivAt_coord 0 p).pow 2).add ((hasFDerivAt_coord 1 p).pow 2)
    exact this.congr_fderiv (by ext; simp)
  have hf := (contDiff_squashFactor.differentiable (by simp) s).hasDerivAt.comp_hasFDerivAt p hsq
  have g0 := (hasFDerivAt_apply contDiff_axisSquash 0 p).unique
    (((hasFDerivAt_coord 0 p).mul hf).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [axisSquash]))
  have g1 := (hasFDerivAt_apply contDiff_axisSquash 1 p).unique
    (((hasFDerivAt_coord 1 p).mul hf).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [axisSquash]))
  have g2 := (hasFDerivAt_apply contDiff_axisSquash 2 p).unique
    ((hasFDerivAt_coord 2 p).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [axisSquash]))
  have h0 := fun w => DFunLike.congr_fun g0 w
  have h1 := fun w => DFunLike.congr_fun g1 w
  have h2 := fun w => DFunLike.congr_fun g2 w
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at h0 h1 h2
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, h0, h1, h2]
  simp [← hs]
  have hpos := mul_pos (squashFactor_pos s)
    (squashFactor_add_mul_deriv_pos (s := s) (by positivity))
  rw [hs] at hpos ⊢
  nlinarith [hpos]

/-- A scale and an angle of turning for every height, constant over the middle heights, and an
increasing change of heights. -/
structure IsTurnData (k θ H : ℝ → ℝ) : Prop where
  contDiff_scale : ContDiff ℝ ∞ k
  contDiff_angle : ContDiff ℝ ∞ θ
  contDiff_height : ContDiff ℝ ∞ H
  scale_pos : ∀ z, 0 < k z
  scale_le : ∀ z, k z ≤ 3 / 8
  deriv_height_pos : ∀ z, 0 < deriv H z
  eq_of_abs_le : ∀ z, |z| ≤ 1 / 2 → k z = k 0 ∧ θ z = θ 0

/-- The turn of space with scale `k`, angle `θ` and heights `H`. -/
def axisTurn (k θ H : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[k (p 2) * (Real.cos (θ (p 2)) * p 0 - Real.sin (θ (p 2)) * p 1),
    k (p 2) * (Real.sin (θ (p 2)) * p 0 + Real.cos (θ (p 2)) * p 1), H (p 2)]

variable {k θ H : ℝ → ℝ}

theorem sq_axisTurn (p : EuclideanSpace ℝ (Fin 3)) :
    axisTurn k θ H p 0 ^ 2 + axisTurn k θ H p 1 ^ 2 = k (p 2) ^ 2 * (p 0 ^ 2 + p 1 ^ 2) := by
  simp [axisTurn]
  linear_combination (k (p 2) ^ 2 * (p 0 ^ 2 + p 1 ^ 2)) * Real.sin_sq_add_cos_sq (θ (p 2))

namespace IsTurnData

variable (h : IsTurnData k θ H)
include h

theorem contDiff : ContDiff ℝ ∞ (axisTurn k θ H) := by
  have hk : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p j := fun j =>
    contDiff_euclidean.1 contDiff_id j
  have hc : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => Real.cos (θ (p 2)) :=
    ContDiff.cos (h.contDiff_angle.comp (hk 2))
  have hs : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => Real.sin (θ (p 2)) :=
    ContDiff.sin (h.contDiff_angle.comp (hk 2))
  have hkk := h.contDiff_scale.comp (hk 2)
  refine (contDiff_piLp 2).2 fun j => ?_
  fin_cases j
  · simpa [axisTurn, Function.comp_def] using hkk.mul ((hc.mul (hk 0)).sub (hs.mul (hk 1)))
  · simpa [axisTurn, Function.comp_def] using hkk.mul ((hs.mul (hk 0)).add (hc.mul (hk 1)))
  · simpa [axisTurn, Function.comp_def] using h.contDiff_height.comp (hk 2)

theorem injective : Function.Injective (axisTurn k θ H) := by
  intro p q e
  have hj : ∀ j, axisTurn k θ H p j = axisTurn k θ H q j := fun j => by rw [e]
  have e2 : p 2 = q 2 :=
    (strictMono_of_deriv_pos h.deriv_height_pos).injective (by simpa [axisTurn] using hj 2)
  have e0 : Real.cos (θ (p 2)) * p 0 - Real.sin (θ (p 2)) * p 1 =
      Real.cos (θ (p 2)) * q 0 - Real.sin (θ (p 2)) * q 1 :=
    mul_left_cancel₀ (h.scale_pos (p 2)).ne' (by simpa [axisTurn, ← e2] using hj 0)
  have e1 : Real.sin (θ (p 2)) * p 0 + Real.cos (θ (p 2)) * p 1 =
      Real.sin (θ (p 2)) * q 0 + Real.cos (θ (p 2)) * q 1 :=
    mul_left_cancel₀ (h.scale_pos (p 2)).ne' (by simpa [axisTurn, ← e2] using hj 1)
  have hcs := Real.sin_sq_add_cos_sq (θ (p 2))
  ext j
  fin_cases j
  · simp only [Fin.zero_eta]
    linear_combination Real.cos (θ (p 2)) * e0 + Real.sin (θ (p 2)) * e1 - (p 0 - q 0) * hcs
  · simp only [Fin.mk_one]
    linear_combination Real.cos (θ (p 2)) * e1 - Real.sin (θ (p 2)) * e0 - (p 1 - q 1) * hcs
  · exact e2

theorem preserves :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (axisTurn k θ H) := by
  intro p
  have hz := hasFDerivAt_coord 2 p
  have hth := (h.contDiff_angle.differentiable (by simp) (p 2)).hasDerivAt.comp_hasFDerivAt
    (f := fun q : EuclideanSpace ℝ (Fin 3) => q 2) p hz
  have hk := (h.contDiff_scale.differentiable (by simp) (p 2)).hasDerivAt.comp_hasFDerivAt
    (f := fun q : EuclideanSpace ℝ (Fin 3) => q 2) p hz
  have hc := (Real.hasDerivAt_cos (θ (p 2))).comp_hasFDerivAt
    (f := fun q : EuclideanSpace ℝ (Fin 3) => θ (q 2)) p hth
  have hs := (Real.hasDerivAt_sin (θ (p 2))).comp_hasFDerivAt
    (f := fun q : EuclideanSpace ℝ (Fin 3) => θ (q 2)) p hth
  have g0 := (hasFDerivAt_apply h.contDiff 0 p).unique
    ((hk.mul ((hc.mul (hasFDerivAt_coord 0 p)).sub
      (hs.mul (hasFDerivAt_coord 1 p)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [axisTurn]))
  have g1 := (hasFDerivAt_apply h.contDiff 1 p).unique
    ((hk.mul ((hs.mul (hasFDerivAt_coord 0 p)).add
      (hc.mul (hasFDerivAt_coord 1 p)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [axisTurn]))
  have g2 := (hasFDerivAt_apply h.contDiff 2 p).unique
    (((h.contDiff_height.differentiable (by simp) (p 2)).hasDerivAt.comp_hasFDerivAt
      (f := fun q : EuclideanSpace ℝ (Fin 3) => q 2) p hz).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [axisTurn]))
  have h0 := fun w => DFunLike.congr_fun g0 w
  have h1 := fun w => DFunLike.congr_fun g1 w
  have h2 := fun w => DFunLike.congr_fun g2 w
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at h0 h1 h2
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, h0, h1, h2]
  simp
  have hpos := mul_pos (pow_pos (h.scale_pos (p 2)) 2) (h.deriv_height_pos (p 2))
  have hcs := Real.sin_sq_add_cos_sq (θ (p 2))
  have e : k (p 2) ^ 2 * deriv H (p 2) *
      (Real.sin (θ (p 2)) ^ 2 + Real.cos (θ (p 2)) ^ 2) = k (p 2) ^ 2 * deriv H (p 2) := by
    rw [hcs, mul_one]
  nlinarith [hpos, e]

/-- The turned and squashed planes lie over the square of half-side `3`. -/
theorem abs_apply_le (p : EuclideanSpace ℝ (Fin 3)) :
    |axisTurn k θ H (axisSquash p) 0| ≤ 3 ∧ |axisTurn k θ H (axisSquash p) 1| ≤ 3 := by
  have h1 := sq_axisTurn (k := k) (θ := θ) (H := H) (axisSquash p)
  have h2 := sq_axisSquash_le p
  have h3 : k (axisSquash p 2) ^ 2 ≤ (3 / 8) ^ 2 :=
    pow_le_pow_left₀ (h.scale_pos _).le (h.scale_le _) 2
  have h4 : axisTurn k θ H (axisSquash p) 0 ^ 2 + axisTurn k θ H (axisSquash p) 1 ^ 2 ≤ 3 ^ 2 := by
    rw [h1]
    calc k (axisSquash p 2) ^ 2 * (axisSquash p 0 ^ 2 + axisSquash p 1 ^ 2)
        ≤ (3 / 8) ^ 2 * 64 := mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = 3 ^ 2 := by norm_num
  exact ⟨abs_le_of_sq_le_sq (by linarith [sq_nonneg (axisTurn k θ H (axisSquash p) 1)])
      (by norm_num),
    abs_le_of_sq_le_sq (by linarith [sq_nonneg (axisTurn k θ H (axisSquash p) 0)]) (by norm_num)⟩

end IsTurnData

/-- The full turns above the middle, before the squash and the turn, change the angle. -/
theorem axisTurn_axisSquash_twist (k θ H : ℝ → ℝ) (n : ℤ) (p : EuclideanSpace ℝ (Fin 3)) :
    axisTurn k θ H (axisSquash (twist n p)) =
      axisTurn k (fun z => θ z + n * twistAngle z) H (axisSquash p) := by
  have hs : twist n p 0 ^ 2 + twist n p 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    simp [twist]
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.sin_sq_add_cos_sq (n * twistAngle (p 2))
  ext j
  fin_cases j <;>
    simp [axisTurn, axisSquash, twist, Real.cos_add, Real.sin_add] at hs ⊢ <;>
    rw [hs] <;> ring_nf
  all_goals exact Or.inl trivial

end Skein.RogerYang.Quantum
