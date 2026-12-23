/-
The annulus as a Riemann surface with boundary, and its maps onto the rings of the plane.
-/
import Canon.Geometry.Manifold.Bordism.HQFTBridge.OddRow
import Canon.Lemmas.RiemannSurface.Bordered
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Complex

/-!
# Rings of the plane

The annulus `ℝ/ℤ × [0, 1]` is a Riemann surface with boundary.  For `l > 0` it is mapped onto the
ring `exp (-l) ≤ |v| ≤ 1` of the plane, preserving the orientation.

## Main definitions and results

* `BorderedRiemannSurface.Ring.toPlane`, `BorderedRiemannSurface.Ring.ofPlane`: the map and its
  inverse.
* `BorderedRiemannSurface.Ring.contMDiff_toPlane`, `BorderedRiemannSurface.Ring.contMDiffOn_ofPlane`:
  they are smooth.
* `BorderedRiemannSurface.Ring.det_ofPlane_pos`: the inverse preserves orientation.
-/

noncomputable section

open Set Filter Topology
open Canon.Models.Annulus EuclideanHalfSpace
open scoped Manifold ContDiff

namespace BorderedRiemannSurface.Ring

/-- A change of charts of the annulus is, near each interior point, `z ↦ ± z + c`. -/
private theorem achart_trans (a a' : ℝ) (b b' : Bool) {z : ℂ} (hz : 0 < z.im) (hz1 : z.im < 1)
    (h : ((fl b z.re - 1 + a : ℝ) : Circ) ≠ a') :
    ∃ c : ℂ, ∀ᶠ u in 𝓝 z, toComplex (achart a' b' ((achart a b).symm (ofComplex u))) =
      (if b = b' then 1 else -1) * u + c := by
  obtain ⟨k, hk⟩ := L_eventually h
  have hang : Continuous fun u : ℂ => fl b u.re - 1 + a :=
    (((continuous_fl b).comp Complex.continuous_re).sub continuous_const).add continuous_const
  refine ⟨⟨fl b' (a - k - a'), fs b' (fs b 0)⟩, ?_⟩
  filter_upwards [hang.continuousAt.eventually hk,
    Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz),
    Complex.continuous_im.continuousAt.eventually (gt_mem_nhds hz1)] with u hu h0 h1
  obtain ⟨v0, v1⟩ := ofComplex_val h0.le
  show toComplex ⟨vec (fs b' (projIcc 0 1 zero_le_one (fs b ((ofComplex u).val 0)) : ℝ))
    (fl b' (L a' ((fl b ((ofComplex u).val 1) - 1 + a : ℝ) : Circ) + 1 - a')), _⟩ = _
  apply Complex.ext <;>
    simp only [toComplex, vec_zero, vec_one, v0, v1, hu,
      projIcc_of_mem _ (fs_mem (b := b) ⟨h0.le, h1.le⟩)] <;>
    cases b <;> cases b' <;> simp <;> ring

/-- The annulus is a Riemann surface with boundary. -/
instance : BorderedRiemannSurface Ann where
  toIsManifold := inferInstance
  toT2Space := inferInstance
  isHolomorphicInside := by
    rintro _ ⟨⟨a, b⟩, rfl⟩ _ ⟨⟨a', b'⟩, rfl⟩
    refine isHolomorphicInside_of_eventuallyEq fun z hz hs => ?_
    rw [OpenPartialHomeomorph.trans_source] at hs
    obtain ⟨v0, v1⟩ := ofComplex_val hz.le
    have h1 : z.im < 1 := by rw [← v0]; exact hs.1.1
    have h2 : ((fl b z.re - 1 + a : ℝ) : Circ) ≠ a' := by rw [← v1]; exact hs.2.1
    obtain ⟨c, hc⟩ := achart_trans a a' b b' hz h1 h2
    exact ⟨_, ((differentiable_id.const_mul _).add_const c).differentiableAt, hc⟩

variable (l : ℝ)

/-- The map of the annulus onto the ring `exp (-l) ≤ |v| ≤ 1`. -/
def toPlane (p : Ann) : ℂ :=
  Real.exp (l * ((p.2 : ℝ) - 1)) * AddCircle.toCircle (-p.1)

/-- The inverse of the map of the annulus onto the ring. -/
def ofPlane (v : ℂ) : Ann :=
  (((-v.arg / (2 * Real.pi) : ℝ) : Circ), projIcc 0 1 zero_le_one (1 + Real.log ‖v‖ / l))

theorem toCircle_coe (t : ℝ) :
    (AddCircle.toCircle (-(t : Circ)) : ℂ) = Complex.exp (-(2 * Real.pi * t) * Complex.I) := by
  rw [← AddCircle.coe_neg, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  push_cast
  ring_nf

theorem norm_toPlane (p : Ann) : ‖toPlane l p‖ = Real.exp (l * ((p.2 : ℝ) - 1)) := by
  rw [toPlane, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- The ring. -/
def ring : Set ℂ :=
  {v | Real.exp (-l) ≤ ‖v‖ ∧ ‖v‖ ≤ 1}

theorem mem_Icc_of_ring {l : ℝ} (hl : 0 < l) {v : ℂ} (hv : v ∈ ring l) :
    1 + Real.log ‖v‖ / l ∈ Icc (0 : ℝ) 1 := by
  have hv' : 0 < ‖v‖ := (Real.exp_pos _).trans_le hv.1
  have hlog : -l ≤ Real.log ‖v‖ := (Real.le_log_iff_exp_le hv').2 hv.1
  constructor
  · have : -1 ≤ Real.log ‖v‖ / l := by rw [le_div_iff₀ hl]; linarith
    linarith
  · linarith [div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hv'.le hv.2) hl.le]

/-- On the ring the second map is a right inverse. -/
theorem toPlane_ofPlane {l : ℝ} (hl : 0 < l) {v : ℂ} (hv : v ∈ ring l) :
    toPlane l (ofPlane l v) = v := by
  have hv' : 0 < ‖v‖ := (Real.exp_pos _).trans_le hv.1
  rw [toPlane, ofPlane, toCircle_coe, projIcc_of_mem _ (mem_Icc_of_ring hl hv)]
  simp only
  rw [show l * (1 + Real.log ‖v‖ / l - 1) = Real.log ‖v‖ by field_simp; ring, Real.exp_log hv']
  have hpi := Real.pi_ne_zero
  have e : (-(2 * (Real.pi : ℂ) * ((-v.arg / (2 * Real.pi) : ℝ) : ℂ)) * Complex.I) =
      v.arg * Complex.I := by
    push_cast
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpi
    field_simp
  rw [e, Complex.norm_mul_exp_arg_mul_I]

/-- The logarithm of the ring in the coordinates of the annulus. -/
def stretch : ℂ →L[ℝ] ℂ :=
  Complex.imCLM.smulRight ((-(2 * Real.pi)⁻¹ : ℝ) : ℂ) +
    Complex.reCLM.smulRight (((l⁻¹ : ℝ) : ℂ) * Complex.I)

theorem stretch_apply (ζ : ℂ) : stretch l ζ = ⟨-ζ.im / (2 * Real.pi), ζ.re / l⟩ := by
  apply Complex.ext <;> simp [stretch, -mul_inv_rev, -Complex.ofReal_inv, -Complex.ofReal_neg,
    div_eq_mul_inv]

/-- The angle of a point near another one. -/
theorem coe_arg {v₀ v : ℂ} (hv₀ : v₀ ≠ 0) (hv : v ≠ 0) :
    ((-v.arg / (2 * Real.pi) : ℝ) : Circ) = ((-v₀.arg / (2 * Real.pi) -
      (Complex.log (v / v₀)).im / (2 * Real.pi) : ℝ) : Circ) := by
  have h := Complex.arg_mul_coe_angle hv₀ (div_ne_zero hv hv₀)
  rw [mul_div_cancel₀ _ hv₀, ← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
  obtain ⟨m, hm⟩ := h
  rw [Complex.log_im]
  have e : -v.arg / (2 * Real.pi) = -v₀.arg / (2 * Real.pi) - (v / v₀).arg / (2 * Real.pi) +
      ((-m : ℤ) : ℝ) := by
    have := Real.pi_ne_zero
    field_simp
    push_cast
    linarith
  rw [e, AddCircle.coe_add, intCast_circ, add_zero]

theorem continuousAt_angle {v₀ : ℂ} (hv₀ : v₀ ≠ 0) : ContinuousAt (fun v : ℂ =>
    -v₀.arg / (2 * Real.pi) - (Complex.log (v / v₀)).im / (2 * Real.pi)) v₀ :=
  continuousAt_const.sub ((Complex.continuous_im.continuousAt.comp
    ((continuousAt_clog (by simp [div_self hv₀])).comp (continuousAt_id.div_const v₀))).div_const _)

/-- In the charts of the annulus the map from the plane is an affine map of the logarithm. -/
theorem exists_chart_ofPlane {l : ℝ} (hl : 0 < l) {v₀ : ℂ} (h₀ : v₀ ∈ ring l) :
    ∃ (ε : ℝ) (c : ℂ), (ε = 1 ∨ ε = -1) ∧ ∀ᶠ v in 𝓝[ring l] v₀,
      toComplex (chartAt (EuclideanHalfSpace 2) (ofPlane l v₀) (ofPlane l v)) =
        c + ε • stretch l (Complex.log (v / v₀)) := by
  have hv₀ : v₀ ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le h₀.1)
  set a := base (ofPlane l v₀).1 with ha
  set b := side (ofPlane l v₀) with hb
  obtain ⟨k, hk⟩ := L_eventually (a := a) (r₀ := -v₀.arg / (2 * Real.pi)) (ne_base (ofPlane l v₀).1)
  have hc0 : -v₀.arg / (2 * Real.pi) - (Complex.log (v₀ / v₀)).im / (2 * Real.pi) =
      -v₀.arg / (2 * Real.pi) := by simp [div_self hv₀]
  have hk' := (continuousAt_angle hv₀).eventually (hc0.symm ▸ hk)
  refine ⟨if b then -1 else 1, ⟨fl b (-v₀.arg / (2 * Real.pi) - k + 1 - a),
    fs b (1 + Real.log ‖v₀‖ / l)⟩, by split_ifs <;> simp, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hk', self_mem_nhdsWithin] with v hv hvr
  have hv' : v ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le hvr.1)
  have hlog : Real.log ‖v‖ = Real.log ‖v₀‖ + (Complex.log (v / v₀)).re := by
    rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.2 hv') (norm_ne_zero_iff.2 hv₀)]
    ring
  have hm := projIcc_of_mem (zero_le_one (α := ℝ)) (mem_Icc_of_ring hl hvr)
  show toComplex ⟨vec (fs b (projIcc 0 1 zero_le_one (1 + Real.log ‖v‖ / l) : ℝ))
    (fl b (L a ((-v.arg / (2 * Real.pi) : ℝ) : Circ) + 1 - a)), _⟩ = _
  rw [stretch_apply, coe_arg hv₀ hv']
  apply Complex.ext
  · simp only [toComplex, vec_one, hv]
    cases b <;> simp <;> ring
  · simp only [toComplex, vec_zero, hm]
    rw [hlog]
    cases b <;> simp <;> ring

/-- The map from the ring to the annulus is continuous. -/
theorem continuousAt_ofPlane {v₀ : ℂ} (hv₀ : v₀ ≠ 0) : ContinuousAt (ofPlane l) v₀ := by
  refine ContinuousAt.prodMk ?_ ?_
  · have h := (AddCircle.continuous_mk' 1).continuousAt.comp (continuousAt_angle hv₀)
    refine h.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hv₀] with v hv
    exact (coe_arg hv₀ hv).symm
  · exact continuous_projIcc.continuousAt.comp (continuousAt_const.add
      ((continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hv₀)).div_const l))

/-- The map from the ring to the annulus is smooth. -/
theorem contMDiffOn_ofPlane {l : ℝ} (hl : 0 < l) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (ofPlane l) (ring l) := by
  intro v₀ h₀
  have hv₀ : v₀ ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le h₀.1)
  obtain ⟨ε, c, -, h⟩ := exists_chart_ofPlane hl h₀
  refine contMDiffWithinAt_iff_target.2 ⟨(continuousAt_ofPlane l hv₀).continuousWithinAt, ?_⟩
  let g : ℂ → ℂ := fun v => c + ε • stretch l (Complex.log (v / v₀))
  have hg : ContDiffAt ℝ ∞ g v₀ := by
    have h1 : ContDiffAt ℝ ∞ Complex.log (v₀ / v₀) :=
      (Complex.contDiffAt_log (n := ∞) (by simp [div_self hv₀])).restrict_scalars ℝ
    have h2 : ContDiffAt ℝ ∞ (fun v => Complex.log (v / v₀)) v₀ :=
      h1.comp (f := fun v : ℂ => v / v₀) v₀ (contDiffAt_id.div_const v₀)
    exact contDiffAt_const.add (((stretch l).contDiff.contDiffAt.comp v₀ h2).const_smul ε)
  have hv : ContDiff ℝ ∞ fun z : ℂ => vec z.im z.re :=
    (contDiff_piLp 2).2 <| Fin.forall_fin_two.2
      ⟨by simpa using! Complex.imCLM.contDiff, by simpa using! Complex.reCLM.contDiff⟩
  have e : (extChartAt (𝓡∂ 2) (ofPlane l v₀) ∘ ofPlane l) =ᶠ[𝓝[ring l] v₀]
      fun v => vec (g v).im (g v).re := by
    filter_upwards [h] with v hv
    show _ = vec (g v).im (g v).re
    rw [show g v = _ from hv.symm]
    exact PiLp.ext (Fin.forall_fin_two.2 ⟨(vec_zero _ _).symm, (vec_one _ _).symm⟩)
  exact ((hv.contDiffAt.comp v₀ hg).contMDiffAt.contMDiffWithinAt).congr_of_eventuallyEq e
    (e.eq_of_nhdsWithin h₀)

/-- At an interior point of the ring the map to the annulus preserves the orientation. -/
theorem hasFDerivAt_ofPlane {l : ℝ} (hl : 0 < l) {v₀ : ℂ} (h₀ : v₀ ∈ interior (ring l)) :
    ∃ D : ℂ →L[ℝ] ℂ, 0 < LinearMap.det (D : ℂ →ₗ[ℝ] ℂ) ∧ HasFDerivAt
      (fun v => toComplex (chartAt (EuclideanHalfSpace 2) (ofPlane l v₀) (ofPlane l v))) D v₀ := by
  have hv₀ : v₀ ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le (interior_subset h₀).1)
  obtain ⟨ε, c, hε, h⟩ := exists_chart_ofPlane hl (interior_subset h₀)
  rw [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 h₀)] at h
  have h1 : HasFDerivAt (fun v : ℂ => Complex.log (v / v₀))
      ((v₀⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) v₀ := by
    have h2 : HasDerivAt (fun v : ℂ => Complex.log (v / v₀)) v₀⁻¹ v₀ :=
      (((hasDerivAt_id v₀).div_const v₀).clog (by simp [div_self hv₀])).congr_deriv
        (by simp [div_self hv₀])
    refine (h2.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    ext1 v
    simp [mul_comm]
  refine ⟨ε • (stretch l).comp ((v₀⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ), ?_,
    (((stretch l).hasFDerivAt.comp v₀ h1).const_smul ε |>.const_add c).congr_of_eventuallyEq h⟩
  have h2 : LinearMap.det (stretch l : ℂ →ₗ[ℝ] ℂ) = (2 * Real.pi * l)⁻¹ := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, stretch_apply, Complex.coe_basisOneI_repr]
    ring
  have h3 : LinearMap.det (((v₀⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ) = Complex.normSq v₀⁻¹ := by
    rw [← Algebra.norm_complex_apply, Algebra.norm_apply]
    rfl
  have h4 : (Module.finrank ℝ ℂ) = 2 := Complex.finrank_real_complex
  rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, h4,
    show ε ^ 2 = 1 by rcases hε with rfl | rfl <;> norm_num, one_mul,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h2, h3]
  have := Real.pi_pos
  have := Complex.normSq_pos.2 (inv_ne_zero hv₀)
  positivity

theorem toPlane_mem_ring {l : ℝ} (hl : 0 < l) (p : Ann) : toPlane l p ∈ ring l := by
  have h := p.2.2
  constructor <;> rw [norm_toPlane]
  · exact Real.exp_le_exp.2 (by nlinarith [h.1])
  · exact Real.exp_le_one_iff.2 (by nlinarith [h.2])

/-- The map of the annulus to the plane is injective. -/
theorem toPlane_injective {l : ℝ} (hl : 0 < l) : Function.Injective (toPlane l) := by
  intro p q h
  have h1 : l * ((p.2 : ℝ) - 1) = l * ((q.2 : ℝ) - 1) :=
    Real.exp_injective ((norm_toPlane l p).symm.trans ((congrArg _ h).trans (norm_toPlane l q)))
  have h2 : p.2 = q.2 := Subtype.ext (sub_left_injective (mul_left_cancel₀ hl.ne' h1))
  refine Prod.ext ?_ h2
  rw [toPlane, toPlane, h2] at h
  have h3 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') h
  exact neg_injective (AddCircle.injective_toCircle one_ne_zero (Subtype.ext h3))

/-- The first map is a right inverse of the second. -/
theorem ofPlane_toPlane {l : ℝ} (hl : 0 < l) (p : Ann) : ofPlane l (toPlane l p) = p :=
  toPlane_injective hl (toPlane_ofPlane hl (toPlane_mem_ring hl p))

/-- The boundary of the annulus goes to that of the ring. -/
theorem mem_boundary_iff {l : ℝ} (hl : 0 < l) (p : Ann) :
    p ∈ (𝓡∂ 2).boundary Ann ↔ ‖toPlane l p‖ = Real.exp (-l) ∨ ‖toPlane l p‖ = 1 := by
  rw [boundary_ann, norm_toPlane]
  refine or_congr ?_ ?_
  · rw [Real.exp_injective.eq_iff]
    constructor
    · intro h
      rw [h]
      ring
    · intro h
      exact mul_left_cancel₀ hl.ne' (by linarith)
  · rw [Real.exp_eq_one_iff, mul_eq_zero, or_iff_right hl.ne', sub_eq_zero]

/-- The map of the annulus to the plane in the chart at `p`. -/
private def written (p : Ann) (w : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Real.exp (l * (fs (side p) (w 0) - 1)) *
    Complex.exp (-(2 * Real.pi * ((fl (side p) (w 1) - 1 + base p.1 : ℝ) : ℂ)) * Complex.I)

private theorem writtenInExtChartAt_toPlane (p : Ann) :
    writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℂ) p (toPlane l) =ᶠ[𝓝[range (𝓡∂ 2)] extChartAt (𝓡∂ 2) p p]
      written l p := by
  have h0 : (extChartAt (𝓡∂ 2) p p) 0 < 1 := (extChart_mem (mem_chart_source _ p)).1
  filter_upwards [nhdsWithin_le_nhds ((PiLp.continuous_apply 2 _ 0).continuousAt.eventually
    (gt_mem_nhds h0)), self_mem_nhdsWithin] with w hw hw0
  rw [range_eq_halfSpace] at hw0
  show toPlane l (((fl (side p) (((𝓡∂ 2).symm w).1 1) - 1 + base p.1 : ℝ) : Circ),
    projIcc 0 1 zero_le_one (fs (side p) (((𝓡∂ 2).symm w).1 0))) = _
  rw [symm_val hw0, toPlane, toCircle_coe, projIcc_of_mem _ (fs_mem ⟨hw0, hw.le⟩), written]

theorem continuous_toPlane : Continuous (toPlane l) :=
  (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
    ((continuous_subtype_val.comp continuous_snd).sub continuous_const)))).mul
      (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst.neg))

private theorem hasFDerivAt_written (p : Ann) (w : EuclideanSpace ℝ (Fin 2)) :
    ∃ ε : ℝ, ε ^ 2 = 1 ∧ ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ, HasFDerivAt (written l p) D w ∧
      ∀ v, D v = ε * written l p w * (l * v 0 - 2 * Real.pi * v 1 * Complex.I) := by
  obtain ⟨ε, hε, hs, hl⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ (∀ x, HasDerivAt (fs (side p)) ε x) ∧
      ∀ x, HasDerivAt (fl (side p)) ε x := by
    unfold fs fl
    cases side p
    · exact ⟨1, by norm_num, fun x => by simpa using! hasDerivAt_id x,
        fun x => by simpa using! hasDerivAt_id x⟩
    · exact ⟨-1, by norm_num, fun x => by simpa using! (hasDerivAt_id x).const_sub 1,
        fun x => by simpa using! (hasDerivAt_id x).neg⟩
  have hv (k : Fin 2) : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => w k)
      (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have h0 := ((((hs (w 0)).comp_hasFDerivAt w (hv 0)).sub_const 1).const_mul l).exp
  have h1 := ((((hl (w 1)).comp_hasFDerivAt w (hv 1)).sub_const 1).add_const (base p.1))
  have h2 := (((Complex.ofRealCLM.hasFDerivAt.comp w h1).const_mul
    (2 * Real.pi : ℂ)).neg.mul_const Complex.I).cexp
  refine ⟨ε, hε, _, (Complex.ofRealCLM.hasFDerivAt.comp w h0).mul h2, fun v => ?_⟩
  simp [written]
  ring

/-- The map of the annulus to the plane is smooth. -/
theorem contMDiff_toPlane : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (toPlane l) := by
  intro p
  have hfs : ContDiff ℝ ∞ (fs (side p)) := by
    unfold fs
    cases side p <;> simp <;> fun_prop
  have hfl : ContDiff ℝ ∞ (fl (side p)) := by
    unfold fl
    cases side p <;> simp <;> fun_prop
  have hv (k : Fin 2) : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  refine contMDiffAt_of_written (continuous_toPlane l).continuousAt (g := written l p) ?_
    (writtenInExtChartAt_toPlane l p)
  have h1 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) =>
      (Real.exp (l * (fs (side p) (w 0) - 1)) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul ((hfs.comp (hv 0)).sub contDiff_const)).exp)
  have h2 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) =>
      ((fl (side p) (w 1) - 1 + base p.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (((hfl.comp (hv 1)).sub contDiff_const).add contDiff_const)
  exact h1.mul (((contDiff_const.mul h2).neg.mul contDiff_const).cexp)

/-- The derivative of the map of the annulus to the plane. -/
theorem mfderiv_toPlane (p : Ann) : ∃ ε : ℝ, ε ^ 2 = 1 ∧ ∀ v : EuclideanSpace ℝ (Fin 2),
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (toPlane l) p v =
      ((ε : ℂ) * toPlane l p * (l * v 0 - 2 * Real.pi * v 1 * Complex.I) : ℂ) := by
  obtain ⟨ε, hε, D, hD, h⟩ := hasFDerivAt_written l p (extChartAt (𝓡∂ 2) p p)
  have hm : extChartAt (𝓡∂ 2) p p ∈ range (𝓡∂ 2) :=
    extChartAt_target_subset_range p (mem_extChartAt_target p)
  have he := (writtenInExtChartAt_toPlane l p).eq_of_nhdsWithin hm
  have he' : written l p (extChartAt (𝓡∂ 2) p p) = toPlane l p := by
    rw [← he]
    exact congrArg (toPlane l) (extChartAt_to_inv p)
  refine ⟨ε, hε, fun v => ?_⟩
  rw [((contMDiff_toPlane l).mdifferentiable (by simp) p).mfderiv,
    (hD.hasFDerivWithinAt.congr_of_eventuallyEq (writtenInExtChartAt_toPlane l p) he).fderivWithin
      ((𝓡∂ 2).uniqueDiffOn _ hm), ← he']
  exact h v

end BorderedRiemannSurface.Ring
