/-
The curvature of spheres with long fibres.
-/
import Canon.Lemmas.Published5.SectionalCurvatures
import Canon.Lemmas.Published5.VectorSpaceMetric
import Canon.Lemmas.Riemannian.ConstantCurvature
import Canon.Lemmas.Riemannian.Warped
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Berger metrics

A Berger metric is the metric of the three-sphere with the fibres of the Hopf fibration lengthened
or shortened. In the coordinates `(r, μ, λ)` of three-space it is
`(dr² + dμ²) / cosh² r + k (dλ + tanh r dμ)²`, with the unit sphere as the base.

* `Published5.bergerMetric k`: this metric. For `k = 1` it has constant curvature `1 / 4`.
* `Published5.sectionalCurvature_bergerMetric`: the planes through the fibres have the sectional
  curvature `k / 4` and the ones orthogonal to them `1 - 3 k / 4`; the others lie in between.
* `Published5.exists_metric_berger`: for `k ≥ 1` the least sectional curvature is `1 - 3 k / 4` at
  all points, and the scalar curvature is `2 - k / 2`.
-/

open scoped Manifold ContDiff Topology
open Riemannian

namespace Published5

/-- The derivative of the hyperbolic tangent. -/
theorem hasDerivAt_tanh (r : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh r ^ 2) r := by
  have h0 := (Real.cosh_pos r).ne'
  have h := (Real.hasDerivAt_sinh r).div (Real.hasDerivAt_cosh r) h0
  rw [show Real.tanh = fun r => Real.sinh r / Real.cosh r from funext Real.tanh_eq_sinh_div_cosh]
  refine h.congr_deriv ?_
  simp only
  field_simp

/-- The metric `(dr² + dμ²) / cosh² r + k (dλ + tanh r dμ)²`. -/
noncomputable def bergerMetric (k : ℝ) (y : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (1 - Real.tanh (y 0) ^ 2) • (coordForm 0 0 + coordForm 1 1) + k • coordForm 2 2 +
    (k * Real.tanh (y 0)) • (coordForm 1 2 + coordForm 2 1) +
      (k * Real.tanh (y 0) ^ 2) • coordForm 1 1

variable {k : ℝ}

/-- The value of the metric on two vectors. -/
theorem bergerMetric_apply (k : ℝ) (y u v : E3) : bergerMetric k y u v =
    (1 - Real.tanh (y 0) ^ 2) * (u 0 * v 0 + u 1 * v 1) +
      k * ((u 2 + Real.tanh (y 0) * u 1) * (v 2 + Real.tanh (y 0) * v 1)) := by
  simp only [bergerMetric, add_apply, smul_apply, coordForm_apply, smul_eq_mul]
  ring

/-- The derivative of the metric. -/
theorem fderiv_bergerMetric_apply (k : ℝ) (y w u v : E3) : fderiv ℝ (bergerMetric k) y w u v =
    w 0 * (1 - Real.tanh (y 0) ^ 2) * (-2 * Real.tanh (y 0) * (u 0 * v 0 + u 1 * v 1) +
      k * (u 1 * (v 2 + Real.tanh (y 0) * v 1) + (u 2 + Real.tanh (y 0) * u 1) * v 1)) := by
  have hp : HasFDerivAt (fun z : E3 => z 0) (coord 0) y := (coord 0).hasFDerivAt
  have hq := (hasDerivAt_tanh (y 0)).comp_hasFDerivAt y hp
  have h : HasFDerivAt (bergerMetric k) _ y :=
    (((hasFDerivAt_smul_const' ((hq.pow 2).const_sub 1) (coordForm 0 0 + coordForm 1 1)).add
      (hasFDerivAt_const (k • coordForm 2 2) y)).add
        (hasFDerivAt_smul_const' (hq.const_mul k) (coordForm 1 2 + coordForm 2 1))).add
          (hasFDerivAt_smul_const' ((hq.pow 2).const_mul k) (coordForm 1 1))
  rw [h.fderiv]
  simp
  ring

/-- The Christoffel symbols of the metric in closed form. -/
noncomputable def bergerChristoffel (k q : ℝ) (u v : E3) : E3 :=
  !₂[-q * (u 0 * v 0 - u 1 * v 1) - k / 2 * (u 1 * v 2 + u 2 * v 1 + 2 * q * (u 1 * v 1)),
    -q * (u 0 * v 1 + u 1 * v 0) +
      k / 2 * (u 0 * v 2 + u 2 * v 0 + q * (u 0 * v 1 + u 1 * v 0)),
    (1 + q ^ 2) / 2 * (u 0 * v 1 + u 1 * v 0) - k / 2 * q * (u 0 * v 2 + u 2 * v 0) -
      k / 2 * q ^ 2 * (u 0 * v 1 + u 1 * v 0)]

/-- The factor of the base is positive. -/
theorem one_sub_tanh_sq_pos (r : ℝ) : 0 < 1 - Real.tanh r ^ 2 :=
  sub_pos.2 (Real.tanh_sq_lt_one r)

/-- The metric is positive definite. -/
theorem bergerMetric_pos (hk : 0 < k) (y : E3) {u : E3} (hu : u ≠ 0) :
    0 < bergerMetric k y u u := by
  have hp := one_sub_tanh_sq_pos (y 0)
  rw [bergerMetric_apply]
  by_cases h : u 0 = 0 ∧ u 1 = 0
  · have h2 : u 2 ≠ 0 := fun h2 => hu (PiLp.ext fun i => by fin_cases i <;> simp [h, h2])
    rw [h.1, h.2]
    have := mul_pos hk (mul_self_pos.2 h2)
    simpa using this
  · have h1 : 0 < u 0 * u 0 + u 1 * u 1 := by
      rcases not_and_or.1 h with h | h
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 h) (mul_self_nonneg _)
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.2 h)
    exact add_pos_of_pos_of_nonneg (mul_pos hp h1) (mul_nonneg hk.le (mul_self_nonneg _))

/-- The Christoffel symbols of the metric. -/
theorem christoffel_bergerMetric (hk : 0 < k) (y u v : E3) :
    christoffel (bergerMetric k) y u v = bergerChristoffel k (Real.tanh (y 0)) u v := by
  refine christoffel_eq_of_compatible (fun z u v => ?_)
    (isInvertible_of_pos _ fun u hu => bergerMetric_pos hk y hu) (fun u v => ?_)
    (fun w u v => ?_) u v
  · rw [bergerMetric_apply, bergerMetric_apply]
    ring
  · ext i
    fin_cases i <;> simp [bergerChristoffel] <;> ring
  · rw [fderiv_bergerMetric_apply, bergerMetric_apply, bergerMetric_apply]
    simp [bergerChristoffel]
    ring

/-- The derivative of the Christoffel symbols. -/
theorem fderiv_bergerChristoffel (k : ℝ) (y u v w : E3) :
    fderiv ℝ (fun z : E3 => bergerChristoffel k (Real.tanh (z 0)) u v) y w =
      (w 0 * (1 - Real.tanh (y 0) ^ 2)) •
        !₂[-(u 0 * v 0 - u 1 * v 1) - k * (u 1 * v 1), (k / 2 - 1) * (u 0 * v 1 + u 1 * v 0),
          (1 - k) * Real.tanh (y 0) * (u 0 * v 1 + u 1 * v 0) -
            k / 2 * (u 0 * v 2 + u 2 * v 0)] := by
  have hp : HasFDerivAt (fun z : E3 => z 0) (coord 0) y := (coord 0).hasFDerivAt
  have hq := (hasDerivAt_tanh (y 0)).comp_hasFDerivAt y hp
  have h (q : ℝ) : bergerChristoffel k q u v =
      !₂[-(k / 2 * (u 1 * v 2 + u 2 * v 1)), k / 2 * (u 0 * v 2 + u 2 * v 0),
        1 / 2 * (u 0 * v 1 + u 1 * v 0)] +
      q • !₂[-(u 0 * v 0 - u 1 * v 1) - k * (u 1 * v 1), (k / 2 - 1) * (u 0 * v 1 + u 1 * v 0),
        -(k / 2 * (u 0 * v 2 + u 2 * v 0))] +
      q ^ 2 • !₂[0, 0, (1 - k) / 2 * (u 0 * v 1 + u 1 * v 0)] := by
    ext i
    fin_cases i <;> simp [bergerChristoffel] <;> ring
  have h' : HasFDerivAt (fun z : E3 => bergerChristoffel k (Real.tanh (z 0)) u v) _ y :=
    (((hasFDerivAt_const _ y).add (hasFDerivAt_smul_const' hq _)).add
      (hasFDerivAt_smul_const' (hq.pow 2) _)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z => h (Real.tanh (z 0)))
  rw [h'.fderiv]
  ext i
  fin_cases i <;> simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring

/-- The curvature tensor in the plane of two vectors. -/
theorem apply_curvature_bergerMetric (hk : 0 < k) (y u v : E3) :
    -(bergerMetric k y (curvature (bergerMetric k) y u v u) v) =
      (1 - 3 * k / 4) * ((1 - Real.tanh (y 0) ^ 2) * (u 0 * v 1 - u 1 * v 0)) ^ 2 +
      k / 4 * ((1 - Real.tanh (y 0) ^ 2) * k *
        ((u 0 * (v 2 + Real.tanh (y 0) * v 1) - (u 2 + Real.tanh (y 0) * u 1) * v 0) ^ 2 +
          (u 1 * v 2 - u 2 * v 1) ^ 2)) := by
  have h (u v : E3) : (fun z => christoffel (bergerMetric k) z u v) =
      fun z : E3 => bergerChristoffel k (Real.tanh (z 0)) u v :=
    funext fun z => christoffel_bergerMetric hk z u v
  rw [curvature, h, h, fderiv_bergerChristoffel, fderiv_bergerChristoffel]
  simp only [christoffel_bergerMetric hk]
  rw [bergerMetric_apply]
  simp [bergerChristoffel]
  ring

/-- The Gram determinant of two vectors. -/
theorem gram_bergerMetric (k : ℝ) (y u v : E3) :
    bergerMetric k y u u * bergerMetric k y v v - bergerMetric k y u v ^ 2 =
      ((1 - Real.tanh (y 0) ^ 2) * (u 0 * v 1 - u 1 * v 0)) ^ 2 +
      (1 - Real.tanh (y 0) ^ 2) * k *
        ((u 0 * (v 2 + Real.tanh (y 0) * v 1) - (u 2 + Real.tanh (y 0) * u 1) * v 0) ^ 2 +
          (u 1 * v 2 - u 2 * v 1) ^ 2) := by
  simp only [bergerMetric_apply]
  ring

set_option maxSynthPendingDepth 3 in
/-- The metric is a Riemannian metric. -/
theorem isMetricOn_bergerMetric (hk : 0 < k) : IsMetricOn (bergerMetric k) Set.univ where
  isOpen := isOpen_univ
  contDiffOn := by
    have h : ContDiff ℝ ∞ fun y : E3 => Real.tanh (y 0) := by
      simp only [Real.tanh_eq_sinh_div_cosh]
      exact (Real.contDiff_sinh.comp (coord 0).contDiff).div (Real.contDiff_cosh.comp
        (coord 0).contDiff) fun y => (Real.cosh_pos _).ne'
    exact (((((contDiff_const.sub (h.pow 2)).smul contDiff_const).add contDiff_const).add
      ((contDiff_const.mul h).smul contDiff_const)).add
        ((contDiff_const.mul (h.pow 2)).smul contDiff_const)).contDiffOn
  symm y u v := by
    rw [bergerMetric_apply, bergerMetric_apply]
    ring
  pos y _ u hu := bergerMetric_pos hk y hu

/-- The sectional curvature of the plane of two vectors. -/
theorem sectionalCurvature_bergerMetric (hk : 0 < k) (y u v : E3) :
    sectionalCurvature (bergerMetric k) y u v =
      ((1 - 3 * k / 4) * ((1 - Real.tanh (y 0) ^ 2) * (u 0 * v 1 - u 1 * v 0)) ^ 2 +
      k / 4 * ((1 - Real.tanh (y 0) ^ 2) * k *
        ((u 0 * (v 2 + Real.tanh (y 0) * v 1) - (u 2 + Real.tanh (y 0) * u 1) * v 0) ^ 2 +
          (u 1 * v 2 - u 2 * v 1) ^ 2))) /
      (((1 - Real.tanh (y 0) ^ 2) * (u 0 * v 1 - u 1 * v 0)) ^ 2 +
      (1 - Real.tanh (y 0) ^ 2) * k *
        ((u 0 * (v 2 + Real.tanh (y 0) * v 1) - (u 2 + Real.tanh (y 0) * u 1) * v 0) ^ 2 +
          (u 1 * v 2 - u 2 * v 1) ^ 2)) := by
  rw [sectionalCurvature, apply_curvature_bergerMetric hk, gram_bergerMetric]

/-- The metric on three-space as a Riemannian metric, with its scalar curvature and its least
sectional curvature. -/
theorem exists_metric_berger (hk : 1 ≤ k) :
    ∃ G : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) => TangentSpace (𝓡 3) x),
      ∀ y, Global.scal G y = 2 - k / 2 ∧
        IsLeast {κ | ∃ v w, LinearIndependent ℝ ![v, w] ∧
          sectionalCurvature (Global.chartG G y) (Global.chartPt y) v w = κ} (1 - 3 * k / 4) := by
  have hk0 : 0 < k := one_pos.trans_le hk
  have hm := isMetricOn_bergerMetric hk0
  obtain ⟨G, hG⟩ := exists_metric_inner_eq (contDiffOn_univ.1 hm.contDiffOn) hm.symm
    fun y => hm.pos y (Set.mem_univ y)
  have h1 (y : E3) : Global.chartG G y = bergerMetric k :=
    funext fun z => (chartMetric_of_symm_eq_id G.inner rfl z).trans (hG z)
  refine ⟨G, fun y => ⟨?_, ?_, ?_⟩⟩
  · -- an orthogonal basis
    have hb : LinearIndependent ℝ ![EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
        EuclideanSpace.single 1 1 - Real.tanh (y 0) • EuclideanSpace.single 2 1,
          EuclideanSpace.single 2 1] := by
      refine Fintype.linearIndependent_iff.2 fun c hc => ?_
      have h (i : Fin 3) := congrArg (fun v : E3 => v i) hc
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      simp [Fin.sum_univ_three] at h0 h1 h2
      intro i
      fin_cases i <;> simp_all
    rw [scal_eq_coord_scal, funext hG, scal_eq_sum_sectionalCurvature hm (Set.mem_univ y)
      (basisOfLinearIndependentOfCardEqFinrank hb (by simp)) fun i j hij => ?_]
    · have := one_sub_tanh_sq_pos (y 0)
      simp [Fin.sum_univ_three, sectionalCurvature_bergerMetric hk0]
      field_simp
      ring
    · fin_cases i <;> fin_cases j <;> simp [bergerMetric_apply] at hij ⊢
      ring
  · refine ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1 - Real.tanh (y 0) •
      EuclideanSpace.single 2 1, ?_, ?_⟩
    · refine LinearIndependent.pair_iff.2 fun s t hst => ?_
      have h0 := congrArg (fun v : E3 => v 0) hst
      have h1 := congrArg (fun v : E3 => v 1) hst
      simp at h0 h1
      exact ⟨h0, h1⟩
    · rw [h1]
      change sectionalCurvature _ y _ _ = _
      rw [sectionalCurvature_bergerMetric hk0]
      have := one_sub_tanh_sq_pos (y 0)
      simp
      field_simp
  · rintro κ ⟨v, w, hvw, rfl⟩
    rw [h1]
    change _ ≤ sectionalCurvature _ y _ _
    have hgr := gram_pos (bergerMetric k y) (hm.symm y) (hm.pos y (Set.mem_univ y)) hvw
    rw [gram_bergerMetric] at hgr
    rw [sectionalCurvature_bergerMetric hk0, le_div_iff₀ hgr]
    have hp := one_sub_tanh_sq_pos (y 0)
    have h2 : 0 ≤ (1 - Real.tanh (y 0) ^ 2) * k *
        ((v 0 * (w 2 + Real.tanh (y 0) * w 1) - (v 2 + Real.tanh (y 0) * v 1) * w 0) ^ 2 +
          (v 1 * w 2 - v 2 * w 1) ^ 2) := by positivity
    nlinarith

end Published5
