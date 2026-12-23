/-
The orientation of the equatorial two-sphere modelled on the half-plane.
-/
import Canon.Lemmas.Knot.EquatorialSurfaces
import Canon.Topology.ManifoldGraph.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The two-sphere as an oriented surface modelled on the half-plane

The two stereographic charts of the equatorial sphere `Sphere2 ⊂ S³` are changed into one
another by `z ↦ 4 / z`, read in `ℂ`, whose real Jacobian is positive.  So the sphere is oriented
by its charts.

## Main results

* `SeifertSurface.Equator.sphereOrientationByCharts`: the orientation.
* `SeifertSurface.Equator.homeomorphUnitSphere`: the homeomorphism with the unit sphere of `ℝ³`.
-/

open Set Metric Module
open scoped Manifold ContDiff Topology

namespace SeifertSurface.Equator

open Hemisphere

noncomputable section

local instance : ChartedSpace (EuclideanHalfSpace 2) Sphere2 := sphereChartedSpace
local instance : IsManifold (𝓡∂ 2) ∞ Sphere2 := sphereIsManifold

/-- The identification `(w₀, w₁) ↦ w₀ + w₁ i` of the plane with `ℂ`. -/
def planeToComplex : E2 ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

theorem planeToComplex_apply (w : E2) : planeToComplex w = w 0 + w 1 * Complex.I := by
  simp [planeToComplex, ← OrthonormalBasis.sum_repr_symm, Fin.sum_univ_two]

/-- Between opposite poles the stereographic coordinates change by `z ↦ 4 / z`. -/
theorem planeToComplex_phi_psi_not (b : Bool) (w : E2) :
    planeToComplex (phi (!b) (psi b w)) = 4 / planeToComplex w := by
  have hs : sg (!b) = -sg b := by cases b <;> simp [sg]
  rcases eq_or_ne (‖w‖ ^ 2) 0 with hw | hw
  · have hw' : w = 0 := by simpa using hw
    subst hw'
    apply Complex.ext <;> simp [planeToComplex_apply, phi, psi_apply]
  have h : phi (!b) (psi b w) =
      WithLp.toLp 2 ![4 * w 0 / ‖w‖ ^ 2, -4 * w 1 / ‖w‖ ^ 2] := by
    have hp : (0 : ℝ) < ‖w‖ ^ 2 + 4 := by positivity
    have hd : 1 - sg (!b) * psi b w 0 = 2 * ‖w‖ ^ 2 / (‖w‖ ^ 2 + 4) := by
      rw [hs, psi_apply, eq_div_iff hp.ne']
      simp only [Matrix.cons_val_zero]
      field_simp
      rw [sg_sq]
      ring
    have h1 : psi b w 1 = 4 * sg b * w 1 / (‖w‖ ^ 2 + 4) := psi_apply b w 1
    have h2 : psi b w 2 = 4 * w 0 / (‖w‖ ^ 2 + 4) := psi_apply b w 2
    refine E2_ext ?_ ?_
    · show 2 * psi b w 2 / (1 - sg (!b) * psi b w 0) = 4 * w 0 / ‖w‖ ^ 2
      rw [hd, h2]
      field_simp
    · show 2 * sg (!b) * psi b w 1 / (1 - sg (!b) * psi b w 0) = -4 * w 1 / ‖w‖ ^ 2
      rw [hd, h1, hs]
      field_simp
      rw [sg_sq]
      ring
  have hz : Complex.normSq (planeToComplex w) = ‖w‖ ^ 2 := by
    rw [norm_sq_E2, planeToComplex_apply, Complex.normSq_add_mul_I]
  rw [h]
  apply Complex.ext <;> simp only [Complex.div_re, Complex.div_im, hz] <;>
    simp only [planeToComplex_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.re_ofNat, Complex.im_ofNat] <;>
    ring

/-- The change of coordinates between two preferred charts has positive Jacobian. -/
theorem tangentCoordChange_det_pos {x y : Sphere2}
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x).source) :
    0 < (tangentCoordChange (𝓡∂ 2) y x y).det := by
  set b := idxS y
  set b' := idxS x
  set v : E2 := extChartAt (𝓡∂ 2) y y with hv
  have hvr : v ∈ range (𝓡∂ 2) := mem_range_self _
  have hv0 : 0 < v 0 := (schart b).map_source (mem_source_idxS y)
  have hpsi : psi b (v - shift) = y.1.1 := by
    have h := (schart b).left_inv (mem_source_idxS y)
    exact congrArg (fun p : Sphere2 => p.1.1) h
  have hev : extChartAt (𝓡∂ 2) x ∘ (extChartAt (𝓡∂ 2) y).symm =ᶠ[𝓝 v]
      fun w => phi b' (psi b (w - shift)) + shift := by
    have hden : 0 < 1 - sg b' * psi b (v - shift) 0 := by rw [hpsi]; exact hy.1
    have hc : ContinuousAt (fun w => phi b' (psi b (w - shift)) 0 + 3) v :=
      (((PiLp.continuous_apply 2 _ 0).continuousAt.comp
        (ContinuousAt.comp (g := phi b') (f := fun w => psi b (w - shift))
          (contDiffAt_phi b' hden.ne').continuousAt
          ((continuous_psi b).comp (continuous_sub_right shift)).continuousAt)).add
        continuousAt_const)
    have hpos : 0 < phi b' (psi b (v - shift)) 0 + 3 := by
      rw [hpsi]
      have h : 0 < max (phi b' y.1.1 0 + 3) 0 := (schart b').map_source hy
      exact (lt_max_iff.1 h).resolve_right (lt_irrefl 0)
    filter_upwards [hc.preimage_mem_nhds (Ioi_mem_nhds hpos),
      (PiLp.continuous_apply 2 _ 0).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hv0)] with w hw hw0
    have hw' : 0 < phi b' (psi b (w - shift)) 0 + 3 := hw
    show WithLp.toLp 2 ![max (phi b' (psi b (((𝓡∂ 2).symm w).1 - shift)) 0 + 3) 0,
      phi b' (psi b (((𝓡∂ 2).symm w).1 - shift)) 1] = _
    rw [symm_val (le_of_lt hw0)]
    exact E2_ext (by simp [shift]; exact hw'.le) (by simp [shift])
  have key : ∃ D : E2 →L[ℝ] E2,
      HasFDerivAt (fun w => phi b' (psi b (w - shift)) + shift) D v ∧ 0 < D.det := by
    rcases eq_or_ne b' b with hb | hb
    · refine ⟨ContinuousLinearMap.id ℝ E2, ?_, by simp [ContinuousLinearMap.det]⟩
      simpa [hb, phi_psi, Function.id_def] using hasFDerivAt_id v
    · have hb' : b' = !b := by revert hb; cases b <;> cases b' <;> simp
      have hne : planeToComplex (v - shift) ≠ 0 := by
        intro h
        have hw : v - shift = 0 := planeToComplex.map_eq_zero_iff.1 h
        have hd := hy.1
        rw [← hpsi, hw, psi_apply, show idxS x = b' from rfl, hb'] at hd
        revert hd
        generalize b = s
        cases s <;> norm_num [sg]
      set c : ℂ := -4 / planeToComplex (v - shift) ^ 2
      have hinv : HasFDerivAt (fun z : ℂ => 4 / z)
          ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ)
          (planeToComplex (v - shift)) := by
        refine HasFDerivAt.restrictScalars ℝ (HasDerivAt.hasFDerivAt ?_)
        simpa [c, div_eq_mul_inv, neg_mul] using (hasDerivAt_inv hne).const_mul (4 : ℂ)
      refine ⟨(planeToComplex.symm : ℂ →L[ℝ] E2).comp
        (((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).comp
          (planeToComplex : E2 →L[ℝ] ℂ)), ?_, ?_⟩
      · have h := ((planeToComplex.symm.hasFDerivAt.comp (planeToComplex (v - shift)) hinv).comp v
          (planeToComplex.hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const shift))).add_const shift
        refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
        simp only [hb', Function.comp_apply, id_eq]
        rw [← planeToComplex_phi_psi_not b, ContinuousLinearEquiv.symm_apply_apply]
      · rw [ContinuousLinearMap.det]
        change 0 < LinearMap.det (planeToComplex.symm.toLinearEquiv.toLinearMap ∘ₗ
          ((ContinuousLinearMap.toSpanSingleton ℂ c).toLinearMap.restrictScalars ℝ) ∘ₗ
          planeToComplex.toLinearEquiv.toLinearMap)
        rw [← LinearEquiv.symm_symm planeToComplex.toLinearEquiv] 
        erw [LinearMap.det_conj, LinearMap.det_restrictScalars]
        have hc : c ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 hne)
        simpa [Algebra.norm_complex_apply] using Complex.normSq_pos.2 hc
  obtain ⟨D, hD, hpos⟩ := key
  rw [tangentCoordChange_def, (hD.hasFDerivWithinAt.congr_of_eventuallyEq
    (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds).fderivWithin
    ((𝓡∂ 2).uniqueDiffOn _ hvr)]
  exact hpos

/-- The orientation of the equatorial sphere by its two charts. -/
def sphereOrientationByCharts : ManifoldOrientation (𝓡∂ 2) Sphere2 where
  toFun _ := (Module.finBasis ℝ E2).orientation
  eventually_det_pos x := by
    filter_upwards [chart_source_mem_nhds (EuclideanHalfSpace 2) x] with y hy b b' hb hb'
    have h := tangentCoordChange_det_pos hy
    rw [tangentCoordChange_def] at h
    rw [(mdifferentiableAt_extChartAt hy).mfderiv]
    have hdet := b.det_comp
      (fderivWithin ℝ (writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, E2) y (extChartAt (𝓡∂ 2) x))
        (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) y y)).toLinearMap b'
    refine lt_of_lt_of_eq (mul_pos h
      ((Module.Basis.orientation_eq_iff_det_pos b b').1 (hb.trans hb'.symm))) ?_
    exact hdet.symm

/-- The equatorial sphere is the unit sphere of `ℝ³`, by forgetting the last coordinate. -/
def homeomorphUnitSphere : Sphere2 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun p := ⟨WithLp.toLp 2 ![p.1.1 0, p.1.1 1, p.1.1 2], mem_sphere_zero_iff_norm.2 <| by
    have h := norm_sq_E4 p.1.1
    rw [norm_eq_of_mem_sphere p.1, show p.1.1 3 = 0 from p.2] at h
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [Real.sqrt_eq_one]
    linarith⟩
  invFun q := ⟨⟨WithLp.toLp 2 ![q.1 0, q.1 1, q.1 2, 0], mem_sphere_zero_iff_norm.2 <| by
    have h := EuclideanSpace.norm_sq_eq q.1
    rw [norm_eq_of_mem_sphere q, Fin.sum_univ_three] at h
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four, Real.sqrt_eq_one]
    simpa using h.symm⟩, rfl⟩
  left_inv p := Subtype.ext <| Subtype.ext <| E4_ext rfl rfl rfl p.2.symm
  right_inv q := Subtype.ext <| by ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end

end SeifertSurface.Equator
