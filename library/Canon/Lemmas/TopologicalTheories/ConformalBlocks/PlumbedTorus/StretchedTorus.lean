/-
The stretched torus as a curve, with the coordinate on its band.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Stretch

/-!
# The stretched torus

The torus stretched by `a ≥ 0` with its further point and coordinate: the stretch changes neither
the collapse off the discs nor the coordinate at the middle, and multiplies the coordinate of the
band by a positive number depending on its modulus.  These are the facts which make it plumbed
from the sphere with the parameter `exp (-(P + a))`.

## Main results

* `FarTopology.PlumbedTorus.stretchedCurve`: the stretched torus as a pointed curve.
* `FarTopology.PlumbedTorus.mdifferentiableAt_collapse_stretched`,
  `FarTopology.PlumbedTorus.bijOn_stretchBand`: the collapse and the band.
-/

open Set Module Metric BordismB BordismB.MarkedSurface BordismB.SphereTorus
  FarTopology.ConformalBlocks
open scoped Manifold ContDiff Topology ComplexConjugate NNReal Real

noncomputable section

namespace FarTopology.PlumbedTorus

open Manifold (FlatTorus)
open RoundSphere (Sign pos neg)

attribute [local instance] PoleSphere.chartedSpace

variable (a : ℝ≥0)

/-- Where `3/8 < tan (π t / 2) < 8/3` the stretched coordinate is the coordinate. -/
theorem eventually_stretchedChart_eq {z : EuclideanSpace ℝ (Fin 2)} (h0 : 0 < z 0) (h1 : z 0 < 1)
    (h : 3 / 8 < radius (z 0)) (h' : radius (z 0) < 8 / 3) :
    ∀ᶠ q in 𝓝 (FlatTorus.proj z), stretchedChart a z q = torusChart 0 z q := by
  have hU : IsOpen {ζ : ℂ | Real.exp ζ.re ∈ Ioo (3 / 8 : ℝ) (8 / 3)} :=
    isOpen_Ioo.preimage (Real.continuous_exp.comp Complex.continuous_re)
  have hz : torusChart 0 z (FlatTorus.proj z) ∈
      {ζ : ℂ | Real.exp ζ.re ∈ Ioo (3 / 8 : ℝ) (8 / 3)} := by
    rw [mem_ofPred_eq, torusChart_proj, ← Complex.norm_exp, norm_exp_cylinder,
      potential_eq_log h0 h1 h.le h'.le, Real.exp_log (radius_pos h0 h1)]
    exact ⟨h, h'⟩
  filter_upwards [((torusChart 0 z).continuousAt (proj_mem_torusChart_source z)).eventually
    (hU.mem_nhds hz)] with q hq
  change stretchPlane a (torusChart 0 z q) = torusChart 0 z q
  have he := stretch_log a hq.1.le hq.2.le
  rw [Real.log_exp] at he
  rw [stretchPlane_apply, he, Complex.re_add_im]

/-- The coordinate at the middle of the stretched torus. -/
def stretchedMidChart : OpenPartialHomeomorph (FlatTorus 2) ℂ :=
  stretchedChart a !₂[1 / 2, 0] ≫ₕ Complex.expOpenPartialHomeomorph ≫ₕ
    (Homeomorph.addRight (-1 : ℂ)).toOpenPartialHomeomorph

/-- The radius at the middle is one. -/
theorem radius_half : radius (1 / 2) = 1 := by
  rw [radius, show π * (1 / 2) = π / 2 by ring]
  simp

/-- Near the middle the stretched coordinate is the coordinate. -/
theorem eventually_stretchedMidChart_eq :
    ∀ᶠ q in 𝓝 midPoint, stretchedMidChart a q = midChart 0 q := by
  filter_upwards [eventually_stretchedChart_eq a (z := !₂[1 / 2, 0]) (by norm_num) (by norm_num)
    (show 3 / 8 < radius (1 / 2) by rw [radius_half]; norm_num)
    (show radius (1 / 2) < 8 / 3 by rw [radius_half]; norm_num)] with q hq
  exact congrArg (fun w => Complex.exp w + -1) hq

/-- The coordinate at the middle is a chart of the stretched torus centred there. -/
theorem stretchedMidChart_spec :
    letI := stretchedSpace a
    stretchedMidChart a ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (FlatTorus 2) ∧
      midPoint ∈ (stretchedMidChart a).source ∧ stretchedMidChart a midPoint = 0 := by
  let := stretchedSpace a
  have := isManifold_stretched a
  have h : stretchedChart a !₂[1 / 2, 0] midPoint = 0 := by
    change stretchPlane a (torusChart 0 _ (FlatTorus.proj _)) = 0
    rw [torusChart_proj, cylinder_mid, stretchPlane_apply, Complex.zero_re, Complex.zero_im]
    have := stretch_log a (ρ := 1) (by norm_num) (by norm_num)
    rw [Real.log_one] at this
    simp [this]
  refine ⟨PoleSphere.trans_mem_maximalAtlas (mem_maximalAtlas_stretched a _) ?_ ?_,
    ⟨(mem_stretchedChart_source a).2 (proj_mem_torusChart_source _), ?_⟩, ?_⟩
  · exact ((differentiable_addRight _).1.comp Complex.differentiable_exp.differentiableOn
      (mapsTo_univ _ _)).mono inter_subset_left
  · exact DifferentiableOn.comp (g := Complex.log) (t := Complex.slitPlane)
      (f := (Homeomorph.addRight (-1 : ℂ)).toOpenPartialHomeomorph.symm)
      (fun z hz => (Complex.differentiableAt_log hz).differentiableWithinAt)
      ((differentiable_addRight _).2.mono (subset_univ _)) fun z hz => hz.2
  · simp only [mem_preimage, OpenPartialHomeomorph.symm_symm]
    rw [h]
    exact ⟨by simp [Complex.expOpenPartialHomeomorph, Real.pi_pos], mem_univ _⟩
  · change Complex.exp (stretchedChart a _ midPoint) + -1 = 0
    rw [h, Complex.exp_zero, add_neg_cancel]

variable (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
  (r' : FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))

/-- The stretched torus with its further point and coordinate. -/
def stretchedCurve : PointedCurve (markedTorusWith ∅ r') 1 where
  complexStructure := stretchedStructure a
  insertion := ⟨((torusCurve r' 0).insertion.1.1, fun _ => stretchedMidChart a),
    fun i => by
      rcases i with p | i
      exacts [(Finset.notMem_empty _ p.2).elim, stretchedMidChart_spec a]⟩
  point_inl _ := rfl
  exists_point_mem x := ⟨Sum.inr 0, (connectedComponent_torus x).ge (mem_univ midPoint)⟩
  coord_ray p := (Finset.notMem_empty _ p.2).elim

/-- Off the discs the identity is holomorphic from the stretched torus to the torus. -/
theorem mdifferentiableAt_id_stretched {y : FlatTorus 2}
    (h0 : 0 < FlatTorus.lift y 0) (h : 3 / 8 < radius (FlatTorus.lift y 0))
    (h' : radius (FlatTorus.lift y 0) < 8 / 3) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (stretchedStructure a).Curve)
      (M' := (torusStructure 0).Curve) id y := by
  set z := FlatTorus.lift y
  have hy : FlatTorus.proj z = y := FlatTorus.proj_lift y
  have key := eventually_stretchedChart_eq a h0 (lift_mem_Ico y 0).2 h h'
  rw [hy] at key
  have hs : y ∈ (torusChart 0 z).source := hy ▸ proj_mem_torusChart_source z
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (stretchedStructure a).Curve)
      (stretchedChart a z) y := by
    let := stretchedSpace a
    have := isManifold_stretched a
    exact ((contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas_stretched a z)).contMDiffAt
      ((stretchedChart a z).open_source.mem_nhds
        ((mem_stretchedChart_source a).2 hs))).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M' := (torusStructure 0).Curve)
      (torusChart 0 z).symm (torusChart 0 z y) := by
    let := chartedSpace 0
    have := isManifold (k := 0)
    exact ((contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas z)).contMDiffAt
      ((torusChart 0 z).open_target.mem_nhds ((torusChart 0 z).map_source hs))).mdifferentiableAt
        (by simp)
  rw [← key.self_of_nhds] at h2
  refine (MDifferentiableAt.comp (M := (stretchedStructure a).Curve)
    (M'' := (torusStructure 0).Curve) y h2 h1).congr_of_eventuallyEq ?_
  filter_upwards [key, (torusChart 0 z).open_source.mem_nhds hs] with q hq hq'
  change q = (torusChart 0 z).symm (stretchedChart a z q)
  rw [hq, (torusChart 0 z).left_inv hq']

/-- Off the discs the collapse is holomorphic on the stretched torus. -/
theorem mdifferentiableAt_collapse_stretched {y : FlatTorus 2}
    (hy : collapse y ∉
      preimageAt r (Sum.inl (northPoint 0 ∅ r)) (closedBall 0 (3 / 4 / 2)) ∪
        preimageAt r (Sum.inl (southPoint 0 ∅ r)) (closedBall 0 (3 / 4 / 2))) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (stretchedStructure a).Curve)
      (M' := PoleSphere.complexStructure.Curve) collapse y := by
  obtain ⟨h0, h1⟩ := lift_mem_Ico y 0
  have hn : ¬PoleSphere.chart pos (collapse y) ∈ closedBall 0 (3 / 4 / 2) :=
    fun h => hy (Or.inl ((mem_preimage_north r).2 h))
  rw [mem_closedBall_zero_iff, norm_chart_collapse, not_le] at hn
  have hne : FlatTorus.lift y 0 ≠ 0 := fun h => by norm_num [h, radius] at hn
  have hpos : 0 < FlatTorus.lift y 0 := h0.lt_of_ne' hne
  have hs : ¬PoleSphere.chart neg (collapse y) ∈ closedBall 0 (3 / 4 / 2) :=
    fun h => hy (Or.inr ((mem_preimage_south r).2 ⟨hne, h⟩))
  rw [mem_closedBall_zero_iff, norm_chart_neg_collapse hne, not_le,
    lt_inv_comm₀ (by norm_num) (radius_pos hpos h1)] at hs
  norm_num at hn hs
  exact MDifferentiableAt.comp (M := (stretchedStructure a).Curve)
    (M' := (torusStructure 0).Curve) (M'' := PoleSphere.complexStructure.Curve) (f := id)
    (g := collapse) y (mdifferentiableAt_collapse (k := 0) r hy)
    (mdifferentiableAt_id_stretched a hpos hn hs)

/-- The stretch of the coordinate of the band: the modulus goes along the stretch of the line. -/
def stretchBand (u : ℂ) : ℂ :=
  (Real.exp (stretch a (Real.log ‖u‖) - Real.log ‖u‖) : ℂ) * u

/-- The stretch of the band takes the logarithm of the modulus along the stretch of the line. -/
theorem norm_stretchBand {u : ℂ} (hu : u ≠ 0) :
    ‖stretchBand a u‖ = Real.exp (stretch a (Real.log ‖u‖)) := by
  rw [stretchBand, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  nth_rw 3 [← Real.exp_log (norm_pos_iff.2 hu)]
  rw [← Real.exp_add, sub_add_cancel]

/-- The stretch of the band fixes the annulus `3/8 ≤ ‖u‖ ≤ 8/3`. -/
theorem stretchBand_eq_self {u : ℂ} (h : 3 / 8 ≤ ‖u‖) (h' : ‖u‖ ≤ 8 / 3) :
    stretchBand a u = u := by
  rw [stretchBand, stretch_log a h h', sub_self, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- The parameter of the stretched torus. -/
def stretchedParameter : ℝ :=
  Real.exp (-(period + a))

/-- The stretch of the band takes `exp (-P) / u` to `exp (-(P + a)) / u` on that annulus. -/
theorem stretchBand_div {u : ℂ} (h : 3 / 8 ≤ ‖u‖) (h' : ‖u‖ ≤ 8 / 3) :
    stretchBand a (parameter / u) = stretchedParameter a / u := by
  have hu : 0 < ‖u‖ := by linarith
  have hn : Real.log ‖(parameter : ℂ) / u‖ = Real.log ‖u‖⁻¹ - period := by
    rw [norm_div, Complex.norm_real, parameter, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.log_div (Real.exp_pos _).ne' hu.ne', Real.log_exp, Real.log_inv]
    ring
  rw [stretchBand, hn, stretch_sub_period, stretch_log a
    (by rw [le_inv_comm₀ (by norm_num) hu]; linarith)
    (by rw [inv_le_comm₀ hu (by norm_num)]; linarith),
    ← mul_div_assoc, ← Complex.ofReal_mul, parameter, stretchedParameter, ← Real.exp_add]
  ring_nf

/-- The stretch maps the annulus of the band onto that of the smaller parameter. -/
theorem bijOn_stretchBand {δ : ℝ} (h : 3 / 8 ≤ δ) (h' : δ ≤ 8 / 3) :
    BijOn (stretchBand a) {z | parameter / δ < ‖z‖ ∧ ‖z‖ < δ}
      {z | stretchedParameter a / δ < ‖z‖ ∧ ‖z‖ < δ} := by
  have hδ : 0 < δ := by linarith
  have hhi : stretch a (Real.log δ) = Real.log δ := stretch_log a h h'
  have hp : parameter / δ = Real.exp (Real.log δ⁻¹ - period) := by
    rw [Real.exp_sub, Real.exp_log (inv_pos.2 hδ), parameter, Real.exp_neg]
    field_simp
  have hlo : stretchedParameter a / δ = Real.exp (stretch a (Real.log δ⁻¹ - period)) := by
    rw [stretch_sub_period, stretch_log a (by rw [le_inv_comm₀ (by norm_num) hδ]; linarith)
      (by rw [inv_le_comm₀ hδ (by norm_num)]; linarith), Real.exp_sub,
      Real.exp_log (inv_pos.2 hδ), stretchedParameter, Real.exp_neg]
    field_simp
  have key : ∀ u : ℂ, u ≠ 0 → (stretchBand a u ∈ {z : ℂ | stretchedParameter a / δ < ‖z‖ ∧ ‖z‖ < δ}
      ↔ u ∈ {z : ℂ | parameter / δ < ‖z‖ ∧ ‖z‖ < δ}) := fun u hu => by
    rw [mem_ofPred_eq, mem_ofPred_eq, norm_stretchBand a hu, hlo, hp, Real.exp_lt_exp,
      OrderIso.lt_iff_lt, ← Real.lt_log_iff_exp_lt (norm_pos_iff.2 hu),
      ← Real.lt_log_iff_exp_lt (y := δ) hδ]
    conv_lhs => rw [← hhi, OrderIso.lt_iff_lt]
    rw [Real.log_lt_log_iff (norm_pos_iff.2 hu) hδ]
  refine ⟨fun u hu => (key u fun e => ?_).2 hu, fun u hu u' hu' he => ?_, fun u hu => ?_⟩
  · have := hu.1
    rw [e, norm_zero] at this
    exact this.not_gt (div_pos (Real.exp_pos _) hδ)
  · have hne : ∀ w ∈ {z : ℂ | parameter / δ < ‖z‖ ∧ ‖z‖ < δ}, w ≠ 0 := fun w hw =>
      norm_pos_iff.1 ((div_pos (Real.exp_pos _) hδ).trans hw.1)
    have hn := congrArg norm he
    rw [norm_stretchBand a (hne u hu), norm_stretchBand a (hne u' hu'), Real.exp_eq_exp,
      (stretch a).injective.eq_iff] at hn
    rw [stretchBand, stretchBand, hn] at he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') he
  · have hu0 : u ≠ 0 := norm_pos_iff.1 ((div_pos (Real.exp_pos _) hδ).trans hu.1)
    set x := (stretch a).symm (Real.log ‖u‖) with hx
    set u₀ : ℂ := (Real.exp (x - Real.log ‖u‖) : ℂ) * u with hu₀
    have hl : Real.log ‖u₀‖ = x := by
      rw [hu₀, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.log_mul (Real.exp_pos _).ne' (norm_pos_iff.2 hu0).ne', Real.log_exp, sub_add_cancel]
    have h0 : u₀ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hu0
    have he : stretchBand a u₀ = u := by
      rw [stretchBand, hl, hx, OrderIso.apply_symm_apply, hu₀, ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.exp_add, ← hx, sub_add_sub_cancel, sub_self, Real.exp_zero, Complex.ofReal_one,
        one_mul]
    exact ⟨u₀, (key u₀ h0).1 (he.symm ▸ hu), he⟩

/-- The coordinate on the band of the stretched torus. -/
def stretchedBandCoordinate (y : FlatTorus 2) : ℂ :=
  stretchBand a (bandCoordinate 0 y)

/-- The stretched coordinate of the band is holomorphic on the stretched torus. -/
theorem mdifferentiableAt_stretchedBandCoordinate {z : EuclideanSpace ℝ (Fin 2)}
    (h : |z 0| < 1 / 2) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (stretchedStructure a).Curve) (stretchedBandCoordinate a)
      (FlatTorus.proj z) := by
  let := stretchedSpace a
  have := isManifold_stretched a
  set f := Manifold.FlatTorus.isLocalHomeomorph_proj (d := 2)
  have hs : FlatTorus.proj z ∈ (f.localInverseAt z).source :=
    f.apply_self_mem_localInverseAt_source
  refine ((Complex.differentiable_exp _).mdifferentiableAt.comp _
    (((contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas_stretched a z)).contMDiffAt
      ((stretchedChart a z).open_source.mem_nhds ((mem_stretchedChart_source a).2
        (proj_mem_torusChart_source z)))).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
  have hV : ∀ᶠ v in 𝓝 z, |v 0| < 1 / 2 :=
    ((continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).continuousAt.eventually_lt
      continuousAt_const h)
  filter_upwards [(f.localInverseAt z).open_source.mem_nhds hs,
    ((f.localInverseAt z).continuousAt hs).eventually
      (by rw [f.localInverseAt_apply_self]; exact hV)] with q hq hv
  conv_lhs => rw [← f.apply_localInverseAt_of_mem hq, stretchedBandCoordinate,
    bandCoordinate_proj hv]
  change stretchBand a (Complex.exp _) = Complex.exp (stretchPlane a (cylinder 0 _))
  rw [stretchBand, Complex.norm_exp, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add,
    stretchPlane_apply]
  congr 1
  apply Complex.ext <;> simp

/-- The stretch of the band turns no point. -/
theorem stretchBand_mul_mem_slitPlane {u c : ℂ} (h : u * c ∈ Complex.slitPlane) :
    stretchBand a u * c ∈ Complex.slitPlane := by
  rw [stretchBand, mul_assoc, Complex.mem_slitPlane_iff]
  rcases Complex.mem_slitPlane_iff.1 h with h | h
  · exact Or.inl (by rw [Complex.re_ofReal_mul]; exact mul_pos (Real.exp_pos _) h)
  · exact Or.inr (by rw [Complex.im_ofReal_mul]; exact mul_ne_zero (Real.exp_pos _).ne' h)

/-- On the outer collar at the north pole the stretched coordinate of the band is that of the
sphere. -/
theorem stretchedBandCoordinate_north {y : FlatTorus 2}
    (hy : collapse y ∈ preimageAt r (Sum.inl (northPoint 0 ∅ r))
      (ball 0 (3 / 4) \ closedBall 0 (3 / 4 / 2))) :
    stretchedBandCoordinate a y = sphereCoord r (Sum.inl (northPoint 0 ∅ r)) (collapse y) := by
  have hm := (mem_preimage_north r).1 hy
  rw [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hm
  rw [stretchedBandCoordinate, bandCoordinate_north r hy]
  change stretchBand a (sphereCoord r _ (collapse y)) = sphereCoord r _ (collapse y)
  rw [sphereCoord_north]
  exact stretchBand_eq_self a (by linarith [hm.2]) (by linarith [hm.1])

/-- On the outer collar at the south pole it is the parameter over the coordinate of the
sphere. -/
theorem stretchedBandCoordinate_south {y : FlatTorus 2}
    (hy : collapse y ∈ preimageAt r (Sum.inl (southPoint 0 ∅ r))
      (ball 0 (3 / 4) \ closedBall 0 (3 / 4 / 2))) :
    stretchedBandCoordinate a y =
      stretchedParameter a / sphereCoord r (Sum.inl (southPoint 0 ∅ r)) (collapse y) := by
  have hm := ((mem_preimage_south r).1 hy).2
  rw [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hm
  rw [stretchedBandCoordinate, bandCoordinate_south r hy]
  change stretchBand a (parameter / sphereCoord r _ (collapse y)) =
    stretchedParameter a / sphereCoord r _ (collapse y)
  rw [sphereCoord_south]
  exact stretchBand_div a (by linarith [hm.2]) (by linarith [hm.1])

/-- Every number in `(0, exp (-P)]` is the parameter of a stretched torus. -/
theorem exists_stretchedParameter_eq {t : ℝ} (ht : 0 < t) (hle : t ≤ parameter) :
    ∃ a : ℝ≥0, stretchedParameter a = t := by
  have ha : 0 ≤ -Real.log t - period := by
    have := Real.log_le_log ht hle
    rw [parameter, Real.log_exp] at this
    linarith
  refine ⟨⟨_, ha⟩, ?_⟩
  change Real.exp (-(period + (-Real.log t - period))) = t
  rw [show -(period + (-Real.log t - period)) = Real.log t by ring, Real.exp_log ht]

end FarTopology.PlumbedTorus

end
