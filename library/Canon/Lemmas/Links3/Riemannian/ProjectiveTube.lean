/-
A tube around a projective line in real projective three-space.
-/
import Canon.Lemmas.Geometry.SpaceForm.Metric
import Canon.Lemmas.Links3.Riemannian.CuspFilling
import Canon.Lemmas.Manifold.ProjectiveSpaceCover
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A tube around a projective line

Projective space has the metric of the round sphere. The points at the distance `y₀ + a` from a
projective line have cylindrical coordinates `(y₀, y₁, y₂)`, where `y₁` grows by one around a
meridian; when `y₂` grows by one, the line is run through once and `y₁` grows by `1/2`.

* `Published3.Riemannian.ProjectiveTube.map`: the parametrisation.
* `Published3.Riemannian.ProjectiveTube.map_eq_iff`: the points that it identifies.
* `Published3.Riemannian.ProjectiveTube.inner_mfderiv`: the metric in these coordinates.
* `Published3.Riemannian.ProjectiveTube.isClosed_image`,
  `Published3.Riemannian.ProjectiveTube.exists_notMem_image`: the tube is closed and not everything.
-/

open Set Metric
open scoped Manifold ContDiff EuclideanSpace

noncomputable section

namespace Published3.Riemannian.ProjectiveTube

variable {a : ℝ} {y y' : EuclideanSpace ℝ (Fin 3)}

/-- A point of the sphere in cylindrical coordinates around a great circle. -/
def lift (a : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin (3 + 1)) :=
  !₂[Real.sin (y 0 + a) * Real.cos (2 * Real.pi * y 1),
    Real.sin (y 0 + a) * Real.sin (2 * Real.pi * y 1),
    Real.cos (y 0 + a) * Real.cos (Real.pi * y 2), Real.cos (y 0 + a) * Real.sin (Real.pi * y 2)]

/-- The point lies on the unit sphere. -/
theorem norm_lift (a : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ‖lift a y‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [lift, Real.norm_eq_abs, sq_abs]
  simp only [Matrix.cons_val]
  linear_combination Real.sin (y 0 + a) ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * y 1) +
    Real.cos (y 0 + a) ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * y 2) +
    Real.sin_sq_add_cos_sq (y 0 + a)

/-- The point depends smoothly on the coordinates. -/
theorem contDiff_lift (a : ℝ) : ContDiff ℝ ∞ (lift a) := by
  have hp (i : Fin 3) : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => z i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  have h0 := (hp 0).add (contDiff_const (c := a))
  have h1 := (contDiff_const (c := 2 * Real.pi)).mul (hp 1)
  have h2 := (contDiff_const (c := Real.pi)).mul (hp 2)
  fin_cases i
  exacts [h0.sin.mul h1.cos, h0.sin.mul h1.sin, h0.cos.mul h2.cos, h0.cos.mul h2.sin]

/-- The derivative of the point of the sphere. -/
theorem fderiv_lift (a : ℝ) (y u : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (lift a) y u =
      !₂[Real.cos (y 0 + a) * u 0 * Real.cos (2 * Real.pi * y 1) -
          Real.sin (y 0 + a) * (Real.sin (2 * Real.pi * y 1) * (2 * Real.pi * u 1)),
        Real.cos (y 0 + a) * u 0 * Real.sin (2 * Real.pi * y 1) +
          Real.sin (y 0 + a) * (Real.cos (2 * Real.pi * y 1) * (2 * Real.pi * u 1)),
        -(Real.sin (y 0 + a) * u 0 * Real.cos (Real.pi * y 2)) -
          Real.cos (y 0 + a) * (Real.sin (Real.pi * y 2) * (Real.pi * u 2)),
        -(Real.sin (y 0 + a) * u 0 * Real.sin (Real.pi * y 2)) +
          Real.cos (y 0 + a) * (Real.cos (Real.pi * y 2) * (Real.pi * u 2))] := by
  have hp (i : Fin 3) : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => z i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) y := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hi (i : Fin (3 + 1)) : HasFDerivAt (fun z => lift a z i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (lift a) y)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y
      ((contDiff_lift a).differentiable (by simp) y).hasFDerivAt
  have h0 := (hp 0).add_const a
  have h1 := (hp 1).const_mul (2 * Real.pi)
  have h2 := (hp 2).const_mul Real.pi
  ext i
  fin_cases i
  · have := congrArg (· u) ((hi 0).unique (h0.sin.mul h1.cos))
    simp at this ⊢
    rw [this]
    ring
  · have := congrArg (· u) ((hi 1).unique (h0.sin.mul h1.sin))
    simp at this ⊢
    rw [this]
    ring
  · have := congrArg (· u) ((hi 2).unique (h0.cos.mul h2.cos))
    simp at this ⊢
    rw [this]
    ring
  · have := congrArg (· u) ((hi 3).unique (h0.cos.mul h2.sin))
    simp at this ⊢
    rw [this]
    ring

/-- The metric of the sphere in cylindrical coordinates. -/
theorem inner_fderiv_lift (a : ℝ) (y u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (fderiv ℝ (lift a) y u) (fderiv ℝ (lift a) y v) =
      u 0 * v 0 + (2 * Real.pi * Real.sin (y 0 + a)) ^ 2 * (u 1 * v 1) +
        (Real.pi * Real.cos (y 0 + a)) ^ 2 * (u 2 * v 2) := by
  rw [fderiv_lift, fderiv_lift, PiLp.inner_apply, Fin.sum_univ_four]
  simp only [Matrix.cons_val, RCLike.inner_apply, conj_trivial]
  linear_combination
    (Real.cos (y 0 + a) ^ 2 * (u 0 * v 0) +
      (2 * Real.pi * Real.sin (y 0 + a)) ^ 2 * (u 1 * v 1)) *
        Real.sin_sq_add_cos_sq (2 * Real.pi * y 1) +
    (Real.sin (y 0 + a) ^ 2 * (u 0 * v 0) + (Real.pi * Real.cos (y 0 + a)) ^ 2 * (u 2 * v 2)) *
        Real.sin_sq_add_cos_sq (Real.pi * y 2) +
    u 0 * v 0 * Real.sin_sq_add_cos_sq (y 0 + a)

/-- The parametrisation of a tube around a projective line. -/
def map (a : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : FinRealProjectiveSpace 3 :=
  FinRealProjectiveSpace.proj 3 ⟨lift a y, mem_sphere_zero_iff_norm.2 (norm_lift a y)⟩

/-- The parametrisation is smooth. -/
theorem contMDiff_map (a : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (map a) :=
  FinRealProjectiveSpace.contMDiff_proj.comp
    (ContMDiff.codRestrict_sphere (contDiff_lift a).contMDiff fun y =>
      mem_sphere_zero_iff_norm.2 (norm_lift a y))

/-- Near every point the parametrisation is covered by a smooth map to the sphere. -/
theorem exists_sphereLift_comp_map {j : Fin (3 + 1)} (hj : lift a y j ≠ 0) :
    ∃ s : ℝ, s * s = 1 ∧ SpaceForm.sphereLift j ∘ map a =ᶠ[nhds y] fun z => s • lift a z := by
  have hc : Continuous fun z => lift a z j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (contDiff_lift a).continuous
  have h0 (z : EuclideanSpace ℝ (Fin 3)) : lift a z ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [norm_lift]; exact one_ne_zero)
  rcases hj.lt_or_gt with h | h
  · refine ⟨-1, by norm_num, ?_⟩
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with z hz
    exact (SpaceForm.sphereLift_mk_of_neg (h0 z) hz).trans (by rw [norm_lift, inv_one, one_smul,
      neg_one_smul])
  · refine ⟨1, by norm_num, ?_⟩
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with z hz
    exact (SpaceForm.sphereLift_mk_of_pos (h0 z) hz).trans (by rw [norm_lift, inv_one])

/-- The metric of projective space in cylindrical coordinates. -/
theorem inner_mfderiv (a : ℝ) (y u v : EuclideanSpace ℝ (Fin 3)) :
    (_root_.Riemannian.LocalModels.metric (SpaceForm.isLocalMetric_elliptic (n := 3))).inner
        (map a y) (mfderiv (𝓡 3) (𝓡 3) (map a) y u) (mfderiv (𝓡 3) (𝓡 3) (map a) y v) =
      u 0 * v 0 + (2 * Real.pi * Real.sin (y 0 + a)) ^ 2 * (u 1 * v 1) +
        (Real.pi * Real.cos (y 0 + a)) ^ 2 * (u 2 * v 2) := by
  obtain ⟨j, hj⟩ := FinRealProjectiveSpace.exists_mem_affineDomain (map a y)
  obtain ⟨s, hs, he⟩ := exists_sphereLift_comp_map (a := a) (y := y) (j := j) hj
  have hd (w : EuclideanSpace ℝ (Fin 3)) :
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin (3 + 1))) (SpaceForm.sphereLift j) (map a y)
        (mfderiv (𝓡 3) (𝓡 3) (map a) y w) = s • fderiv ℝ (lift a) y w := by
    have h1 := mfderiv_comp y (SpaceForm.mdifferentiableAt_sphereLift hj)
      ((contMDiff_map a).mdifferentiable (by simp) y)
    rw [mfderiv_eq_fderiv, he.fderiv_eq] at h1
    exact (DFunLike.congr_fun h1 w).symm.trans (DFunLike.congr_fun
      (fderiv_const_smul ((contDiff_lift a).differentiable (by simp) y) s) w)
  rw [← inner_fderiv_lift]
  refine ((DFunLike.congr_fun (DFunLike.congr_fun (SpaceForm.pullbackForm_sphereLift hj).symm _)
    _).trans (congrArg₂ (fun p q : EuclideanSpace ℝ (Fin (3 + 1)) => inner ℝ p q)
      (hd u) (hd v))).trans ?_
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc, hs, one_mul]

/-- Two angles whose sines and cosines agree up to a common factor. -/
theorem exists_int {x x' ε : ℝ} (hc : Real.cos x' = ε * Real.cos x)
    (hs : Real.sin x' = ε * Real.sin x) : ∃ k : ℤ, x' = x + k * Real.pi ∧ (-1) ^ k = ε := by
  have h0 : Real.sin (x' - x) = 0 := by
    rw [Real.sin_sub, hc, hs]
    ring
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h0
  have hx : x' = x + k * Real.pi := by linarith
  refine ⟨k, hx, ?_⟩
  rw [hx, Real.cos_add_int_mul_pi] at hc
  rw [hx, Real.sin_add_int_mul_pi] at hs
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 : ((-1) ^ k - ε) * (Real.sin x ^ 2 + Real.cos x ^ 2) = 0 := by
    linear_combination Real.sin x * hs + Real.cos x * hc
  rw [h1, mul_one] at h2
  linarith

/-- The parametrisation identifies a point with its images under `y₁ ↦ y₁ + 1` and
`(y₁, y₂) ↦ (y₁ + 1/2, y₂ + 1)`, and on the line itself the coordinate `y₁` does not count. -/
theorem map_eq_iff (ha : a < Real.pi / 2) (hy : y 0 ∈ Icc (-a) 0) (hy' : y' 0 ∈ Icc (-a) 0) :
    map a y = map a y' ↔ y' 0 = y 0 ∧
      ∃ m n : ℤ, (y 0 = -a ∨ y' 1 = y 1 + m + n * (1 / 2)) ∧ y' 2 = y 2 + n := by
  have hpi := Real.pi_pos
  have hproj : map a y = map a y' ↔ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ lift a y' = ε • lift a y := by
    rw [map, map, FinRealProjectiveSpace.proj_eq_proj_iff, Subtype.ext_iff, Subtype.ext_iff,
      coe_neg_sphere]
    constructor
    · rintro (h | h)
      · exact ⟨1, Or.inl rfl, by rw [one_smul]; exact h.symm⟩
      · exact ⟨-1, Or.inr rfl, by rw [neg_one_smul]; exact (neg_eq_iff_eq_neg.2 h).symm⟩
    · rintro ⟨ε, rfl | rfl, h⟩
      · exact Or.inl (h.trans (one_smul ℝ _)).symm
      · exact Or.inr (neg_eq_iff_eq_neg.1 (h.trans (neg_one_smul ℝ _)).symm)
  rw [hproj]
  constructor
  · rintro ⟨ε, hε, h⟩
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have e0 := congrFun (congrArg WithLp.ofLp h) 0
    have e1 := congrFun (congrArg WithLp.ofLp h) 1
    have e2 := congrFun (congrArg WithLp.ofLp h) 2
    have e3 := congrFun (congrArg WithLp.ofLp h) 3
    simp only [lift, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val, mul_left_comm ε] at e0 e1 e2 e3
    have hc : 0 < Real.cos (y 0 + a) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hc' : 0 < Real.cos (y' 0 + a) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
    have hcc : Real.cos (y' 0 + a) = Real.cos (y 0 + a) := by
      rw [← sq_eq_sq₀ hc'.le hc.le, ← mul_one (Real.cos (y' 0 + a) ^ 2),
        ← Real.cos_sq_add_sin_sq (Real.pi * y' 2), mul_add, ← mul_pow, ← mul_pow, e2, e3]
      linear_combination Real.cos (y 0 + a) ^ 2 * hε2 +
        ε ^ 2 * Real.cos (y 0 + a) ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * y 2)
    have h0 : y' 0 = y 0 := add_right_cancel (Real.injOn_cos
      ⟨by linarith [hy'.1], by linarith [hy'.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ hcc)
    rw [h0] at e0 e1 e2 e3
    obtain ⟨n, hn, hn'⟩ := exists_int (mul_left_cancel₀ hc.ne' e2) (mul_left_cancel₀ hc.ne' e3)
    have h2 : y' 2 = y 2 + n := by
      refine mul_left_cancel₀ hpi.ne' ?_
      rw [hn]
      ring
    refine ⟨h0, ?_⟩
    by_cases ha' : y 0 = -a
    · exact ⟨0, n, Or.inl ha', h2⟩
    · have hs : 0 < Real.sin (y 0 + a) := Real.sin_pos_of_pos_of_lt_pi
        (by linarith [lt_of_le_of_ne hy.1 (Ne.symm ha')]) (by linarith [hy.2])
      obtain ⟨k, hk, hk'⟩ := exists_int (mul_left_cancel₀ hs.ne' e0) (mul_left_cancel₀ hs.ne' e1)
      obtain ⟨m, hm⟩ : ∃ m, k - n = m + m := by
        rcases Int.even_or_odd (k - n) with h3 | h3
        · exact h3
        · have h4 := h3.neg_one_zpow (α := ℝ)
          rw [zpow_sub₀ (by norm_num), hk', hn', div_self (by rintro rfl; norm_num at hε2)] at h4
          norm_num at h4
      have hm' : (k : ℝ) - n = m + m := by exact_mod_cast hm
      refine ⟨m, n, Or.inr (mul_left_cancel₀ (mul_pos two_pos hpi).ne' ?_), h2⟩
      rw [hk]
      linear_combination Real.pi * hm'
  · rintro ⟨h0, m, n, h1, h2⟩
    refine ⟨(-1) ^ n, ?_, ?_⟩
    · rcases Int.even_or_odd n with hn | hn
      · exact Or.inl hn.neg_one_zpow
      · exact Or.inr hn.neg_one_zpow
    · have hl : Real.pi * y' 2 = Real.pi * y 2 + n * Real.pi := by rw [h2]; ring
      have hμ : Real.sin (y 0 + a) * Real.cos (2 * Real.pi * y' 1) =
            (-1) ^ n * (Real.sin (y 0 + a) * Real.cos (2 * Real.pi * y 1)) ∧
          Real.sin (y 0 + a) * Real.sin (2 * Real.pi * y' 1) =
            (-1) ^ n * (Real.sin (y 0 + a) * Real.sin (2 * Real.pi * y 1)) := by
        rcases h1 with h1 | h1
        · simp [h1]
        · have hm : 2 * Real.pi * y' 1 = 2 * Real.pi * y 1 + n * Real.pi + m * (2 * Real.pi) := by
            rw [h1]
            ring
          rw [hm, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
            Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
          exact ⟨by ring, by ring⟩
      ext i
      fin_cases i
      · simpa [lift, h0] using hμ.1
      · simpa [lift, h0] using hμ.2
      · simp only [lift, h0, hl, Real.cos_add_int_mul_pi]
        simp
        ring
      · simp only [lift, h0, hl, Real.sin_add_int_mul_pi]
        simp
        ring

/-- The tube is closed. -/
theorem isClosed_image (ha : a < Real.pi / 2) : IsClosed (map a '' {y | y 0 ∈ Icc (-a) 0}) :=
  (isCompact_image_cylinder (θ := 1 / 2) (contMDiff_map a).continuous.continuousOn
    fun y hy m n => ((map_eq_iff (y' := !₂[y 0, y 1 + m + n * (1 / 2), y 2 + n]) ha hy hy).2
      ⟨rfl, m, n, Or.inr rfl, rfl⟩).symm).isClosed

/-- There are points outside of the tube. -/
theorem exists_notMem_image (ha : a < Real.pi / 2) : ∃ p, p ∉ map a '' {y | y 0 ∈ Icc (-a) 0} := by
  refine ⟨map a !₂[Real.pi / 2 - a, 0, 0], ?_⟩
  rintro ⟨y, hy, h⟩
  have hc : 0 < Real.cos (y 0 + a) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2]⟩
  have h0 : lift a y 2 = 0 ∧ lift a y 3 = 0 := by
    have h1 : lift a !₂[Real.pi / 2 - a, 0, 0] 2 = 0 ∧ lift a !₂[Real.pi / 2 - a, 0, 0] 3 = 0 := by
      simp [lift]
    rcases FinRealProjectiveSpace.proj_eq_proj_iff.1 h with h | h
    · have h2 : lift a y = lift a !₂[Real.pi / 2 - a, 0, 0] := congrArg Subtype.val h
      rwa [h2]
    · have h2 : lift a y = -lift a !₂[Real.pi / 2 - a, 0, 0] :=
        (congrArg Subtype.val h).trans (coe_neg_sphere _)
      rw [h2, PiLp.neg_apply, PiLp.neg_apply, h1.1, h1.2, neg_zero]
      exact ⟨rfl, rfl⟩
  have h2 : Real.cos (y 0 + a) * Real.cos (Real.pi * y 2) = 0 := h0.1
  have h3 : Real.cos (y 0 + a) * Real.sin (Real.pi * y 2) = 0 := h0.2
  have h4 := Real.sin_sq_add_cos_sq (Real.pi * y 2)
  rw [(mul_eq_zero.1 h2).resolve_left hc.ne', (mul_eq_zero.1 h3).resolve_left hc.ne'] at h4
  norm_num at h4

end Published3.Riemannian.ProjectiveTube
