/-
The chart of the crossing of a strand at the puncture with a circle around it.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Germ
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.OrientedBall

/-!
# The crossing of a strand and a circle

In polar coordinates about the axis, which put the angle `0` on the negative first axis, the
standard ball is carried onto a small box around the point of the radius `1 / 2` and the angle
`0`.  A shear of the heights by the two hills makes the two ribbons of the standard crossing flat:
one is a piece of the strand of height `e`, the other a piece of the standing circle of height
`-e`.

## Main definitions and statements

* `Skein.RogerYang.Quantum.westPolarPoint`, `crossingMap e`.
* `Skein.RogerYang.Quantum.preserves_crossingMap`, `injOn_crossingMap`: it is an oriented chart.
* `Skein.RogerYang.Quantum.crossingMap_radial`, `crossingMap_circle`: the two flat ribbons.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.RogerYang.Quantum

/-- The point at the distance `r` from the axis in the direction `β` from the negative first
axis, at the height `z`. -/
def westPolarPoint (r β z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(r * Real.cos β), -(r * Real.sin β), z]

@[simp]
theorem westPolarPoint_apply_zero (r β z : ℝ) : westPolarPoint r β z 0 = -(r * Real.cos β) := rfl

@[simp]
theorem westPolarPoint_apply_one (r β z : ℝ) : westPolarPoint r β z 1 = -(r * Real.sin β) := rfl

@[simp]
theorem westPolarPoint_apply_two (r β z : ℝ) : westPolarPoint r β z 2 = z := rfl

theorem westPolarPoint_zero (r z : ℝ) : westPolarPoint r 0 z = !₂[-r, 0, z] := by
  ext k
  fin_cases k <;> simp [westPolarPoint]

theorem westPolarPoint_add_int_mul (r β z : ℝ) (k : ℤ) :
    westPolarPoint r (β + k * (2 * Real.pi)) z = westPolarPoint r β z := by
  simp [westPolarPoint, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem sq_westPolarPoint (r β z : ℝ) :
    westPolarPoint r β z 0 ^ 2 + westPolarPoint r β z 1 ^ 2 = r ^ 2 := by
  simp only [westPolarPoint_apply_zero, westPolarPoint_apply_one]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq β

theorem westPolarPoint_axis_iff {r β z : ℝ} :
    westPolarPoint r β z 0 = 0 ∧ westPolarPoint r β z 1 = 0 ↔ r = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have := sq_westPolarPoint r β z
  rw [h.1, h.2] at this
  simpa using this.symm

theorem abs_westPolarPoint_le {r : ℝ} (hr : 0 ≤ r) (β z : ℝ) :
    |westPolarPoint r β z 0| ≤ r ∧ |westPolarPoint r β z 1| ≤ r := by
  constructor
  · simpa [abs_mul, abs_of_nonneg hr] using
      mul_le_of_le_one_right hr (Real.abs_cos_le_one β)
  · simpa [abs_mul, abs_of_nonneg hr] using
      mul_le_of_le_one_right hr (Real.abs_sin_le_one β)

theorem westPolarPoint_mem_standardBall {r β z : ℝ} (hr : r ∈ Icc (0 : ℝ) 3) (hz : |z| ≤ 3) :
    westPolarPoint r β z ∈ standardBall := fun k => by
  fin_cases k
  · exact (abs_westPolarPoint_le hr.1 β z).1.trans hr.2
  · exact (abs_westPolarPoint_le hr.1 β z).2.trans hr.2
  · exact hz

/-- Two polar points are equal only with equal heights and radii and, off the axis, angles
differing by turns. -/
theorem westPolarPoint_eq {r r' β β' z z' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h : westPolarPoint r β z = westPolarPoint r' β' z') :
    r = r' ∧ z = z' ∧ (r = 0 ∨ ∃ k : ℤ, β' = β + k * (2 * Real.pi)) := by
  have h0 := congrArg (fun p => p 0) h
  have h1 := congrArg (fun p => p 1) h
  have h2 := congrArg (fun p => p 2) h
  simp only [westPolarPoint_apply_zero, westPolarPoint_apply_one, westPolarPoint_apply_two,
    neg_inj] at h0 h1 h2
  have hrr : r = r' := by
    have e : r ^ 2 = r' ^ 2 := by
      linear_combination (r * Real.cos β + r' * Real.cos β') * h0 +
        (r * Real.sin β + r' * Real.sin β') * h1 - r ^ 2 * Real.sin_sq_add_cos_sq β +
        r' ^ 2 * Real.sin_sq_add_cos_sq β'
    exact (pow_left_inj₀ hr hr' two_ne_zero).1 e
  refine ⟨hrr, h2, or_iff_not_imp_left.2 fun h0' => ?_⟩
  subst hrr
  have ha : (Real.Angle.cos β', Real.Angle.sin β') = (Real.Angle.cos β, Real.Angle.sin β) := by
    simp [mul_left_cancel₀ h0' h0, mul_left_cancel₀ h0' h1]
  obtain ⟨hc, hs⟩ := Prod.ext_iff.1 ha
  simp only [Real.Angle.cos_coe, Real.Angle.sin_coe] at hc hs
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj hc hs)
  exact ⟨k, by linarith⟩

/-- The chart of the crossing of the strand of height `e` with the circle of height `-e`. -/
def crossingMap (e : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  westPolarPoint (1 / 2 + compressLine 1 (p 0) / 20) (p 1 / 20)
    (squashLine (p 2 - e * (hill (p 0) - hill (p 1))))

/-- The radius in the chart is positive and less than `3 / 4`. -/
theorem crossingMap_radius_mem (t : ℝ) :
    1 / 2 + compressLine 1 t / 20 ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_compressLine_lt (ε := 1) one_pos t)
  constructor <;> linarith

theorem contDiff_crossingMap (e : ℝ) : ContDiff ℝ ∞ (crossingMap e) := by
  have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    contDiff_euclidean.1 contDiff_id k
  have hr : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => 1 / 2 + compressLine 1 (p 0) / 20 :=
    contDiff_const.add (((contDiff_compressLine 1).comp (hk 0)).div_const 20)
  refine (contDiff_piLp 2).2 fun k => ?_
  fin_cases k
  · simpa [crossingMap] using (hr.mul (((hk 1).div_const 20).cos)).neg
  · simpa [crossingMap] using (hr.mul (((hk 1).div_const 20).sin)).neg
  · simpa [crossingMap, Function.comp_def] using contDiff_squashLine.comp ((hk 2).sub
      (contDiff_const.mul ((contDiff_hill.comp (hk 0)).sub (contDiff_hill.comp (hk 1)))))

theorem preserves_crossingMap (e : ℝ) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (crossingMap e) := by
  intro p
  set r := 1 / 2 + compressLine 1 (p 0) / 20
  have hp : ∀ i : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hd : HasFDerivAt (crossingMap e) (fderiv ℝ (crossingMap e) p) p :=
    ((contDiff_crossingMap e).differentiable (by simp) p).hasFDerivAt
  have hβ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y 1 / 20)
      ((20 : ℝ)⁻¹ • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p := by
    simpa [div_eq_inv_mul] using (hp 1).const_mul (20 : ℝ)⁻¹
  have hr := ((((contDiff_compressLine 1).differentiable (by simp)
      (p 0)).hasDerivAt).comp_hasFDerivAt
    (f := fun y : EuclideanSpace ℝ (Fin 3) => y 0) p (hp 0)).const_mul (20 : ℝ)⁻¹ |>.const_add
      (1 / 2 : ℝ)
  have hh : ∀ i : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => hill (y i))
      (deriv hill (p i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p := fun i =>
    ((contDiff_hill.differentiable (by simp) (p i)).hasDerivAt).comp_hasFDerivAt
      (f := fun y : EuclideanSpace ℝ (Fin 3) => y i) p (hp i)
  have hz := ((contDiff_squashLine.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt
    (f := fun y : EuclideanSpace ℝ (Fin 3) => y 2 - e * (hill (y 0) - hill (y 1))) p
      ((hp 2).sub (((hh 0).sub (hh 1)).const_mul e))
  have g0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp p hd).unique
    ((hr.mul hβ.cos).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [crossingMap, div_eq_inv_mul]))
  have g1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp p hd).unique
    ((hr.mul hβ.sin).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [crossingMap, div_eq_inv_mul]))
  have g2 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp p hd).unique
    (hz.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [crossingMap]))
  have h0 := fun w => DFunLike.congr_fun g0 w
  have h1 := fun w => DFunLike.congr_fun g1 w
  have h2 := fun w => DFunLike.congr_fun g2 w
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at h0 h1 h2
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, h0, h1, h2]
  simp
  have hr0 : 0 < r := lt_trans (by norm_num) (crossingMap_radius_mem (p 0)).1
  have hd0 := deriv_compressLine_pos (ε := 1) one_pos (p 0)
  have hd2 := deriv_squashLine_pos (p 2 - e * (hill (p 0) - hill (p 1)))
  have hcs := Real.sin_sq_add_cos_sq (p 1 / 20)
  simp only [r] at hr0
  nlinarith [mul_pos (mul_pos hr0 hd0) hd2]

theorem crossingMap_mem_standardBall (e : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    crossingMap e p ∈ standardBall := by
  obtain ⟨h1, h2⟩ := crossingMap_radius_mem (p 0)
  exact westPolarPoint_mem_standardBall ⟨by linarith, by linarith⟩
    ((abs_squashLine_lt _).le.trans (by norm_num))

theorem crossingMap_ne_axis (e : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ¬(crossingMap e p 0 = 0 ∧ crossingMap e p 1 = 0) := by
  rw [crossingMap, westPolarPoint_axis_iff]
  linarith [(crossingMap_radius_mem (p 0)).1]

/-- A point of the chart in polar coordinates determines its preimage in the ball. -/
theorem eq_of_crossingMap_eq {e : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall)
    {r β z : ℝ} (hr : 0 ≤ r) (h : crossingMap e p = westPolarPoint r β z) :
    r = 1 / 2 + p 0 / 20 ∧ z = squashLine (p 2 - e * (hill (p 0) - hill (p 1))) ∧
      ∃ k : ℤ, β = p 1 / 20 + k * (2 * Real.pi) := by
  obtain ⟨h1, -⟩ := crossingMap_radius_mem (p 0)
  obtain ⟨e1, e2, e3⟩ := westPolarPoint_eq (by linarith) hr h
  refine ⟨?_, e2.symm, e3.resolve_left (by linarith)⟩
  rw [← e1, compressLine_of_abs_le one_pos (hp 0)]

theorem injOn_crossingMap (e : ℝ) : InjOn (crossingMap e) standardBall := by
  intro p hp q hq h
  obtain ⟨e0, e2, k, e1⟩ := eq_of_crossingMap_eq hp
    (le_trans (by norm_num) (crossingMap_radius_mem (q 0)).1.le) h
  rw [compressLine_of_abs_le one_pos (hq 0)] at e0
  obtain ⟨a1, a2⟩ := abs_le.1 (hp 1)
  obtain ⟨b1, b2⟩ := abs_le.1 (hq 1)
  have hk : k = 0 := by
    have h3 := Real.pi_gt_three
    have hlo : (-1 : ℝ) < k := by nlinarith
    have hhi : (k : ℝ) < 1 := by nlinarith
    have h4 : (-1 : ℤ) < k := by exact_mod_cast hlo
    have h5 : k < 1 := by exact_mod_cast hhi
    omega
  have e01 : p 0 = q 0 := by linarith
  have e11 : p 1 = q 1 := by
    rw [hk] at e1
    push_cast at e1
    linarith
  ext i
  fin_cases i
  · exact e01
  · exact e11
  · have := squashLine_strictMono.injective e2
    simp only [e01, e11] at this
    simpa using this.symm

/-- On the first axis the chart is the flat strand of height `e`. -/
theorem crossingMap_radial {e : ℝ} (he : |e| = 1) {t s : ℝ} (ht : |t| ≤ 3) (hs : |s| ≤ 1) :
    crossingMap e !₂[t, 0, e * hill t + s / 4] = westPolarPoint (1 / 2 + t / 20) 0 (e + s / 4) := by
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  obtain ⟨he1, he2⟩ := abs_le.1 he.le
  simp [crossingMap, compressLine_of_abs_le one_pos ht, hill_zero,
    show e * hill t + s / 4 - e * (hill t - 1) = e + s / 4 by ring,
    squashLine_of_abs_le (t := e + s / 4) (abs_le.2 ⟨by linarith, by linarith⟩)]

/-- On the second axis the chart is the standing circle of height `-e`. -/
theorem crossingMap_circle {e : ℝ} (he : |e| = 1) {t s : ℝ} (hs : |s| ≤ 1) :
    crossingMap e !₂[0, t, -(e * hill t) + s / 4] =
      westPolarPoint (1 / 2) (t / 20) (-e + s / 4) := by
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  obtain ⟨he1, he2⟩ := abs_le.1 he.le
  simp [crossingMap, compressLine_of_abs_le one_pos (show |(0 : ℝ)| ≤ 3 by norm_num), hill_zero,
    show -(e * hill t) + s / 4 - e * (1 - hill t) = -e + s / 4 by ring,
    squashLine_of_abs_le (t := -e + s / 4) (abs_le.2 ⟨by linarith, by linarith⟩)]

end Skein.RogerYang.Quantum
