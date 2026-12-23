/-
The torus as the curve plumbed from the sphere at its two poles.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Curves

/-!
# The discs and the band of the torus

The sphere with `u`, `1 / u` at the poles sews to the torus with coordinate `ℓ t + 2 π i s`: the
discs of radius `3/4` are disjoint, the collapse is holomorphic off the smaller ones, and
`exp (ℓ t + 2 π i s)` is the coordinate on the band, for the parameter `exp (-P)`.

## Main definitions and results

* `FarTopology.PlumbedTorus.bandCoordinate`, `FarTopology.PlumbedTorus.parameter`: the coordinate
  on the band and the parameter.
* `FarTopology.PlumbedTorus.bijOn_bandCoordinate`: the band is the annulus.
-/

open Set Module Metric BordismB BordismB.MarkedSurface BordismB.SphereTorus
  FarTopology.ConformalBlocks
open scoped Manifold ContDiff Topology ComplexConjugate Real

noncomputable section

namespace FarTopology.PlumbedTorus

open Manifold (FlatTorus)
open RoundSphere (Sign pos neg planeCoordinate)

attribute [local instance] PoleSphere.chartedSpace

variable {k : ℤ}

variable (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
  (r' : FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))

/-- The points at which the coordinate at the point `i` of the sphere takes values in `U`. -/
def preimageAt (i : PointIndex (markedPoleSphere 0 ∅ r) 1) (U : Set ℂ) :
    Set (markedPoleSphere 0 ∅ r).surface.carrier :=
  (sphereCurve r).coordDomain i ∩ (sphereCurve r).coord i ⁻¹' U

/-- The collapse is in a preimage at the north pole when `u` of it is in the set. -/
theorem mem_preimage_north {U : Set ℂ} {y : FlatTorus 2} :
    collapse y ∈ preimageAt r (Sum.inl (northPoint 0 ∅ r)) U ↔
      PoleSphere.chart pos (collapse y) ∈ U := by
  show collapse y ∈ (sphereCoord r _).source ∩ sphereCoord r _ ⁻¹' U ↔ _
  rw [sphereCoord_north]
  exact and_iff_right (collapse_mem_source y)

/-- The collapse is in a preimage at the south pole when it is off the seam and
`1 / u` of it is in the set. -/
theorem mem_preimage_south {U : Set ℂ} {y : FlatTorus 2} :
    collapse y ∈ preimageAt r (Sum.inl (southPoint 0 ∅ r)) U ↔
      FlatTorus.lift y 0 ≠ 0 ∧ PoleSphere.chart neg (collapse y) ∈ U := by
  show collapse y ∈ (sphereCoord r _).source ∩ sphereCoord r _ ⁻¹' U ↔ _
  rw [sphereCoord_south]
  exact and_congr collapse_mem_neg_source Iff.rfl

/-- Off the seam the modulus of `1 / u` at the collapse is `cot (π t / 2)`. -/
theorem norm_chart_neg_collapse {y : FlatTorus 2} (h : FlatTorus.lift y 0 ≠ 0) :
    ‖PoleSphere.chart neg (collapse y)‖ = (radius (FlatTorus.lift y 0))⁻¹ := by
  rw [chart_neg_eq_inv (collapse_mem_source y) (collapse_mem_neg_source.2 h), norm_inv,
    norm_chart_collapse]

/-- The closed discs of radius `3/4` at the poles are inside the charts, are disjoint
and avoid the further point. -/
theorem isPlumbingRadius :
    (0 : ℝ) < 3 / 4 ∧
      closedBall 0 (3 / 4) ⊆ ((sphereCurve r).insertion.coord (Sum.inl (northPoint 0 ∅ r))).target ∧
      closedBall 0 (3 / 4) ⊆ ((sphereCurve r).insertion.coord (Sum.inl (southPoint 0 ∅ r))).target ∧
      Disjoint (preimageAt r (Sum.inl (northPoint 0 ∅ r)) (closedBall 0 (3 / 4)))
        (preimageAt r (Sum.inl (southPoint 0 ∅ r)) (closedBall 0 (3 / 4))) ∧
      ∀ i, i ≠ Sum.inl (northPoint 0 ∅ r) → i ≠ Sum.inl (southPoint 0 ∅ r) →
        (sphereCurve r).point i ∉ preimageAt r (Sum.inl (northPoint 0 ∅ r)) (closedBall 0 (3 / 4)) ∪
          preimageAt r (Sum.inl (southPoint 0 ∅ r)) (closedBall 0 (3 / 4)) := by
  simp only [preimageAt, PointedCurve.coordDomain, PointedCurve.coord, sphereCurve,
    CFT.InsertionData.coord, sphereCoord_north, sphereCoord_south]
  refine ⟨by norm_num, fun z _ => ⟨trivial, trivial⟩, fun z _ => ⟨trivial, trivial⟩, ?_, ?_⟩
  · rw [disjoint_left]
    rintro x ⟨hx, hu⟩ ⟨hx', hu'⟩
    have h := congrArg norm (chart_mul hx hx')
    rw [norm_mul, norm_one] at h
    have : ‖PoleSphere.chart pos x‖ ≤ 3 / 4 := mem_closedBall_zero_iff.1 hu
    have : ‖PoleSphere.chart neg x‖ ≤ 3 / 4 := mem_closedBall_zero_iff.1 hu'
    nlinarith [norm_nonneg (PoleSphere.chart pos x), norm_nonneg (PoleSphere.chart neg x)]
  · rintro (p | k) hp hq
    · rcases sphere_points_cases r p with rfl | rfl
      exacts [absurd rfl hp, absurd rfl hq]
    · show equatorPoint ∉ _
      rintro (⟨hx, hu⟩ | ⟨hx, hu⟩)
      · have h : ‖PoleSphere.chart pos equatorPoint‖ ≤ 3 / 4 := mem_closedBall_zero_iff.1 hu
        rw [chart_equatorPoint, norm_one] at h
        norm_num at h
      · have h : ‖PoleSphere.chart neg equatorPoint‖ ≤ 3 / 4 := mem_closedBall_zero_iff.1 hu
        rw [chart_neg_eq_inv (equatorPoint_mem_source pos) hx, chart_equatorPoint, inv_one,
          norm_one] at h
        norm_num at h

/-- The collapse takes `(1/2, 0)` to the further point. -/
theorem collapse_midPoint : collapse midPoint = equatorPoint := by
  rw [midPoint, collapse_proj, equatorPoint]
  congr 1
  ext i
  fin_cases i
  · simp [Int.fract_eq_self.2 (show (0 : ℝ) ≤ 2⁻¹ ∧ (2 : ℝ)⁻¹ < 1 by norm_num)]
  · simp

/-- Near `(1/2, 0)` the coordinate of the torus is that of the sphere after the
collapse. -/
theorem midChart_eventuallyEq (i : Fin 1) :
    (torusCurve r' k).coord (Sum.inr i) =ᶠ[𝓝 midPoint]
      (sphereCurve r).coord (Sum.inr i) ∘ collapse := by
  have h : radius (1 / 2) = 1 := by
    rw [radius, show π * (1 / 2) = π / 2 by ring]
    simp
  filter_upwards [eventually_collapse_eq (k := k) (z := !₂[1 / 2, 0]) (by norm_num) (by norm_num)
    (show 3 / 8 < radius (1 / 2) by rw [h]; norm_num)
    (show radius (1 / 2) < 8 / 3 by rw [h]; norm_num)] with q hq
  show Complex.exp (torusChart k _ q) + -1 = PoleSphere.chart pos (collapse q) + -1
  rw [hq]

/-- The collapse is holomorphic off the discs of radius `3/8`. -/
theorem mdifferentiableAt_collapse {y : FlatTorus 2}
    (hy : collapse y ∉
      preimageAt r (Sum.inl (northPoint 0 ∅ r)) (closedBall 0 (3 / 4 / 2)) ∪
        preimageAt r (Sum.inl (southPoint 0 ∅ r)) (closedBall 0 (3 / 4 / 2))) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (torusStructure k).Curve) collapse y := by
  let := chartedSpace k
  have := isManifold (k := k)
  have := PoleSphere.isManifold
  replace hy : ¬PoleSphere.chart pos (collapse y) ∈ closedBall 0 (3 / 4 / 2) ∧
      (FlatTorus.lift y 0 ≠ 0 → ¬PoleSphere.chart neg (collapse y) ∈ closedBall 0 (3 / 4 / 2)) :=
    ⟨fun h => hy (Or.inl ((mem_preimage_north r).2 h)),
      fun hne h => hy (Or.inr ((mem_preimage_south r).2 ⟨hne, h⟩))⟩
  rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_chart_collapse, not_le] at hy
  obtain ⟨h0, h1⟩ := lift_mem_Ico y 0
  have hne : FlatTorus.lift y 0 ≠ 0 := fun h => by
    have := hy.1
    norm_num [h, radius] at this
  have hpos := (lift_fst_mem_Ioo hne).1
  have h2 := hy.2 hne
  rw [norm_chart_neg_collapse hne, not_le, lt_inv_comm₀ (by norm_num) (radius_pos hpos h1)] at h2
  have key := eventually_collapse_eq (k := k) (z := FlatTorus.lift y) hpos h1 (by linarith [hy.1])
    (by norm_num at h2; linarith)
  rw [FlatTorus.proj_lift] at key
  have hsrc : y ∈ (torusChart k (FlatTorus.lift y)).source := by
    simpa only [FlatTorus.proj_lift] using proj_mem_torusChart_source (FlatTorus.lift y)
  have hinv : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (PoleSphere.chart pos).symm
      (Complex.exp (torusChart k (FlatTorus.lift y) y)) := by
    rw [← key.self_of_nhds]
    exact ((contMDiffOn_symm_of_mem_maximalAtlas (PoleSphere.mem_maximalAtlas pos)).contMDiffAt
      ((PoleSphere.chart pos).open_target.mem_nhds
        ((PoleSphere.chart pos).map_source (collapse_mem_source y)))).mdifferentiableAt (by simp)
  refine (hinv.comp y ((Complex.differentiable_exp _).mdifferentiableAt.comp y
    (((contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas (FlatTorus.lift y))).contMDiffAt
      ((torusChart k _).open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)))
    ).congr_of_eventuallyEq ?_
  filter_upwards [key] with q hq
  show collapse q = (PoleSphere.chart pos).symm (Complex.exp (torusChart k _ q))
  rw [← hq, (PoleSphere.chart pos).left_inv (collapse_mem_source q)]

/-- The parameter `exp (-P)` of the plumbing. -/
def parameter : ℝ :=
  Real.exp (-period)

/-- The coordinate on the band: `exp (ℓ t + 2 π i s)` for `t` in `[-1/2, 1/2)`. -/
def bandCoordinate (k : ℤ) (y : FlatTorus 2) : ℂ :=
  Complex.exp (cylinder k (FlatTorus.lift y)) *
    if FlatTorus.lift y 0 < 1 / 2 then 1 else (parameter : ℂ)

/-- The coordinate on the band is the exponential of that of the cylinder for
`|t| < 1/2`. -/
theorem bandCoordinate_proj {z : EuclideanSpace ℝ (Fin 2)} (h : |z 0| < 1 / 2) :
    bandCoordinate k (FlatTorus.proj z) = Complex.exp (cylinder k z) := by
  obtain ⟨h0, h1⟩ := abs_lt.1 h
  have phase : ∀ (n : ℤ) (a x : ℝ), Complex.exp ((a : ℂ) + ((2 * π *
      (x + n) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) + ((2 * π * x : ℝ) : ℂ) * Complex.I) := by
    intro n a x
    rw [show ((a : ℂ) + ((2 * π * (x + n) : ℝ) : ℂ) * Complex.I) =
      (a : ℂ) + ((2 * π * x : ℝ) : ℂ) * Complex.I + (n : ℂ) * (2 * π * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [bandCoordinate, cylinder_apply, cylinder_apply, lift_proj_apply, lift_proj_apply]
  by_cases hz : 0 ≤ z 0
  · rw [Int.fract_eq_self.2 ⟨hz, by linarith⟩, if_pos (by linarith), mul_one,
      show Int.fract (z 1) + k * twist (z 0) = z 1 + k * twist (z 0) + ((-⌊z 1⌋ : ℤ) : ℝ) by
        rw [Int.fract]; push_cast; ring, phase]
  · have hf : Int.fract (z 0) = z 0 + 1 :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, -1, by push_cast; ring⟩
    rw [hf, if_neg (by linarith), potential_add_one, twist_add_one,
      show Int.fract (z 1) + k * (twist (z 0) + 1) =
        z 1 + k * twist (z 0) + ((k - ⌊z 1⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
      phase, parameter, Real.exp_neg]
    push_cast
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_add]
    field_simp [Complex.exp_ne_zero]

/-- The points of the band. -/
theorem band_iff {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (y : FlatTorus 2) :
    (collapse y ∈ preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 δ) ∪
        preimageAt r (Sum.inl (southPoint 0 ∅ r)) (ball 0 δ)) ↔
      ∃ z, |z 0| < level δ ∧ FlatTorus.proj z = y := by
  obtain ⟨h0, h1⟩ := lift_mem_Ico y 0
  have hl := level_lt_half hδ'
  refine (or_congr (mem_preimage_north r) (mem_preimage_south r)).trans ?_
  rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_chart_collapse, radius_lt_iff h0 h1]
  constructor
  · rintro (h | ⟨hs, h⟩)
    · exact ⟨FlatTorus.lift y, by rwa [abs_of_nonneg h0], FlatTorus.proj_lift y⟩
    · rw [norm_chart_neg_collapse hs, inv_lt_comm₀ (radius_pos (lift_fst_mem_Ioo hs).1 h1)
        hδ, lt_radius_iff h0 h1, level_inv hδ] at h
      refine ⟨FlatTorus.lift y - EuclideanSpace.single 0 1, ?_, ?_⟩
      · rw [abs_lt]
        constructor <;> simp <;> linarith [level_pos hδ]
      · rw [← FlatTorus.proj_add_single_one, sub_add_cancel, FlatTorus.proj_lift]
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hz0, hz1⟩ := abs_lt.1 hz
    rw [lift_proj_apply] at h0 h1 ⊢
    by_cases hn : 0 ≤ z 0
    · left
      rw [Int.fract_eq_self.2 ⟨hn, by linarith⟩]
      exact hz1
    · right
      have hf : Int.fract (z 0) = z 0 + 1 :=
        Int.fract_eq_iff.2 ⟨by linarith, by linarith, -1, by push_cast; ring⟩
      have hne : FlatTorus.lift (FlatTorus.proj z) 0 ≠ 0 := by
        rw [lift_proj_apply, hf]; linarith
      refine ⟨by rwa [lift_proj_apply] at hne, ?_⟩
      rw [norm_chart_neg_collapse hne, lift_proj_apply, hf, inv_lt_comm₀
        (radius_pos (by linarith) (by linarith)) hδ,
        lt_radius_iff (by linarith) (by linarith), level_inv hδ]
      linarith

/-- The coordinate on the band is holomorphic for `|t| < 1/2`. -/
theorem mdifferentiableAt_bandCoordinate {z : EuclideanSpace ℝ (Fin 2)} (h : |z 0| < 1 / 2) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (torusStructure k).Curve) (bandCoordinate k)
      (FlatTorus.proj z) := by
  let := chartedSpace k
  have := isManifold (k := k)
  set f := Manifold.FlatTorus.isLocalHomeomorph_proj (d := 2)
  have hs : FlatTorus.proj z ∈ (f.localInverseAt z).source :=
    f.apply_self_mem_localInverseAt_source
  refine ((Complex.differentiable_exp _).mdifferentiableAt.comp _
    (((contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas z)).contMDiffAt
      ((torusChart k z).open_source.mem_nhds (proj_mem_torusChart_source z))).mdifferentiableAt
        (by simp))).congr_of_eventuallyEq ?_
  have hV : ∀ᶠ v in 𝓝 z, |v 0| < 1 / 2 :=
    ((continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).continuousAt.eventually_lt
      continuousAt_const h)
  filter_upwards [(f.localInverseAt z).open_source.mem_nhds hs,
    ((f.localInverseAt z).continuousAt hs).eventually
      (by rw [f.localInverseAt_apply_self]; exact hV)] with q hq hv
  conv_lhs => rw [← f.apply_localInverseAt_of_mem hq, bandCoordinate_proj hv]
  rfl

/-- The coordinate maps the band bijectively onto the annulus. -/
theorem bijOn_bandCoordinate :
    BijOn (bandCoordinate k)
      (collapse ⁻¹' (preimageAt r (Sum.inl (northPoint 0 ∅ r)) (ball 0 (3 / 4)) ∪
        preimageAt r (Sum.inl (southPoint 0 ∅ r)) (ball 0 (3 / 4))))
      {z | parameter / (3 / 4) < ‖z‖ ∧ ‖z‖ < 3 / 4} := by
  have hl := (level_lt_half (c := 3 / 4) (by norm_num))
  have hpos := level_pos (show (0 : ℝ) < 3 / 4 by norm_num)
  have hhi : Real.exp (potential (level (3 / 4))) = 3 / 4 := by
    rw [potential_eq_log hpos (level_lt_one _) (by rw [radius_level]; all_goals norm_num)
      (by rw [radius_level]; all_goals norm_num), radius_level (by norm_num),
      Real.exp_log (by norm_num)]
  have hlo : Real.exp (potential (-level (3 / 4))) = parameter / (3 / 4) := by
    have h := potential_add_one (-level (3 / 4))
    have e : -level (3 / 4) + 1 = level (3 / 4)⁻¹ := by rw [level_inv (by norm_num)]; ring
    rw [e, potential_eq_log (level_pos (by norm_num)) (level_lt_one _)
      (by rw [radius_level]; all_goals norm_num)
      (by rw [radius_level]; all_goals norm_num), radius_level (by norm_num)] at h
    rw [show potential (-level (3 / 4)) = Real.log (3 / 4)⁻¹ - period by linarith, Real.exp_sub,
      Real.exp_log (by norm_num), parameter, Real.exp_neg]
    field_simp
  refine ⟨fun y hy => ?_, fun y hy y' hy' h => ?_, fun w hw => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := (band_iff r (δ := 3 / 4) (by norm_num) (by norm_num) y).1 hy
    rw [mem_ofPred_eq, bandCoordinate_proj (hz.trans hl), norm_exp_cylinder, ← hlo]
    refine ⟨Real.exp_lt_exp.2 (strictMono_potential (abs_lt.1 hz).1), ?_⟩
    exact lt_of_lt_of_eq (Real.exp_lt_exp.2 (strictMono_potential (abs_lt.1 hz).2)) hhi
  · obtain ⟨z, hz, rfl⟩ := (band_iff r (δ := 3 / 4) (by norm_num) (by norm_num) y).1 hy
    obtain ⟨z', hz', rfl⟩ := (band_iff r (δ := 3 / 4) (by norm_num) (by norm_num) y').1 hy'
    rw [bandCoordinate_proj (hz.trans hl), bandCoordinate_proj (hz'.trans hl),
      Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨n, hn⟩ := h
    simp only [cylinder_apply, Complex.ext_iff] at hn
    simp at hn
    have e := strictMono_potential.injective hn.1
    rw [e] at hn
    rw [FlatTorus.proj_eq_proj_iff]
    intro i
    fin_cases i
    · exact ⟨0, by simp [e]⟩
    · refine ⟨-n, ?_⟩
      have h2 : 2 * π * (z' 1 - z 1) = 2 * π * (-n : ℝ) := by linarith [hn.2]
      simpa using mul_left_cancel₀ (by positivity) h2
  · obtain ⟨z, hz⟩ := (cylinder k).surjective (Complex.log w)
    have hw0 : w ≠ 0 := norm_pos_iff.1 ((div_pos (Real.exp_pos _) (by norm_num)).trans hw.1)
    have he : Complex.exp (cylinder k z) = w := by rw [hz, Complex.exp_log hw0]
    have hn := congrArg norm he
    rw [norm_exp_cylinder] at hn
    rw [mem_ofPred_eq, ← hn, ← hlo] at hw
    have hz0 : |z 0| < level (3 / 4) := abs_lt.2
      ⟨strictMono_potential.lt_iff_lt.1 (Real.exp_lt_exp.1 hw.1),
        strictMono_potential.lt_iff_lt.1 (Real.exp_lt_exp.1 (hw.2.trans_eq hhi.symm))⟩
    exact ⟨FlatTorus.proj z, (band_iff r (δ := 3 / 4) (by norm_num)
        (by norm_num) _).2 ⟨z, hz0, rfl⟩,
      (bandCoordinate_proj (hz0.trans hl)).trans he⟩

/-- On the annulus at the north pole the coordinate on the band is `u`. -/
theorem bandCoordinate_north {y : FlatTorus 2}
    (hy : collapse y ∈ preimageAt r (Sum.inl (northPoint 0 ∅ r))
      (ball 0 (3 / 4) \ closedBall 0 (3 / 4 / 2))) :
    bandCoordinate k y = (sphereCurve r).coord (Sum.inl (northPoint 0 ∅ r)) (collapse y) := by
  show _ = sphereCoord r _ (collapse y)
  replace hy := (mem_preimage_north r).1 hy
  rw [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, norm_chart_collapse, not_le] at hy
  obtain ⟨h0, h1⟩ := lift_mem_Ico y 0
  have hlt : FlatTorus.lift y 0 < 1 / 2 :=
    ((radius_lt_iff h0 h1).1 hy.1).trans (level_lt_half (c := 3 / 4) (by norm_num))
  have hpos : 0 < FlatTorus.lift y 0 := h0.lt_of_ne fun h => by
    have := hy.2
    norm_num [← h, radius] at this
  rw [sphereCoord_north, bandCoordinate, if_pos hlt, mul_one,
    exp_cylinder_eq hpos h1 (by linarith [hy.2]) (by linarith [hy.1])]
  rfl

/-- On the annulus at the south pole the coordinate on the band is the parameter over
`1 / u`. -/
theorem bandCoordinate_south {y : FlatTorus 2}
    (hy : collapse y ∈ preimageAt r (Sum.inl (southPoint 0 ∅ r))
      (ball 0 (3 / 4) \ closedBall 0 (3 / 4 / 2))) :
    bandCoordinate k y =
      parameter / (sphereCurve r).coord (Sum.inl (southPoint 0 ∅ r)) (collapse y) := by
  show _ = (parameter : ℂ) / sphereCoord r _ (collapse y)
  replace hy := (mem_preimage_south r).1 hy
  rw [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hy
  obtain ⟨hne, hlt, hgt⟩ := hy
  rw [norm_chart_neg_collapse hne] at hlt hgt
  obtain ⟨h0, h1⟩ := lift_mem_Ico y 0
  have hpos := radius_pos (lift_fst_mem_Ioo hne).1 h1
  rw [inv_lt_comm₀ hpos (by norm_num)] at hlt
  rw [lt_inv_comm₀ (by norm_num) hpos] at hgt
  norm_num at hlt hgt
  have hlev : level (4 / 3) < FlatTorus.lift y 0 := (lt_radius_iff h0 h1).1 hlt
  rw [show (4 / 3 : ℝ) = (3 / 4)⁻¹ by norm_num, level_inv (by norm_num)] at hlev
  rw [sphereCoord_south, chart_neg_eq_inv (collapse_mem_source y) (collapse_mem_neg_source.2 hne),
    bandCoordinate, if_neg (by linarith [(level_lt_half (c := 3 / 4) (by norm_num))]),
    exp_cylinder_eq (lift_fst_mem_Ioo hne).1 h1 (by linarith) hgt.le, div_inv_eq_mul, mul_comm]
  rfl

/-- A number equal to a positive real lies in the slit plane. -/
theorem ofReal_mem_slitPlane' {x : ℝ} (hx : 0 < x) {z : ℂ} (h : z = x) : z ∈ Complex.slitPlane :=
  h ▸ Complex.ofReal_mem_slitPlane.2 hx

/-- At the north pole the coordinate on the band times the conjugate of `u` avoids the cut. -/
theorem pinned_north {y : FlatTorus 2} (hy : y ∉ range (glueing r r').seam)
    (h : collapse y ∈ preimageAt r (Sum.inl (northPoint 0 ∅ r))
      (ball 0 (3 / 4))) :
    (bandCoordinate 0) y * conj ((sphereCurve r).coord (Sum.inl (northPoint 0 ∅ r)) (collapse y)) ∈
      Complex.slitPlane := by
  replace h := (mem_preimage_north r).1 h
  rw [mem_ball_zero_iff, norm_chart_collapse] at h
  obtain ⟨h0, h1⟩ := lift_mem_Ico y 0
  have hlt := ((radius_lt_iff h0 h1).1 h).trans (level_lt_half (c := 3 / 4) (by norm_num))
  have hy' : FlatTorus.lift y 0 ≠ 0 := fun e => hy (range_seam ▸ e)
  show (bandCoordinate 0) y * conj (sphereCoord r _ (collapse y)) ∈ Complex.slitPlane
  refine ofReal_mem_slitPlane' (x := Real.exp (potential (FlatTorus.lift y 0)) *
    radius (FlatTorus.lift y 0))
    (mul_pos (Real.exp_pos _) (radius_pos (lift_fst_mem_Ioo hy').1 h1)) ?_
  rw [sphereCoord_north, bandCoordinate, if_pos hlt, mul_one, collapse, chart_sphPt,
    cylinder_apply, Int.cast_zero, zero_mul, add_zero, Complex.exp_add, map_mul,
        Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg]
  push_cast
  field_simp [Complex.exp_ne_zero]

/-- At the south pole the coordinate on the band times `1 / u` avoids the cut. -/
theorem pinned_south {y : FlatTorus 2}
    (h : collapse y ∈ preimageAt r (Sum.inl (southPoint 0 ∅ r))
      (ball 0 (3 / 4))) :
    (bandCoordinate 0) y * (sphereCurve r).coord (Sum.inl (southPoint 0 ∅ r)) (collapse y) ∈
      Complex.slitPlane := by
  replace h := (mem_preimage_south r).1 h
  rw [mem_ball_zero_iff] at h
  obtain ⟨hne, h⟩ := h
  obtain ⟨h0, h1⟩ := lift_mem_Ico y 0
  have hpos := radius_pos (lift_fst_mem_Ioo hne).1 h1
  rw [norm_chart_neg_collapse hne, inv_lt_comm₀ hpos (by norm_num), lt_radius_iff h0 h1,
    level_inv (by norm_num)] at h
  show (bandCoordinate 0) y * sphereCoord r _ (collapse y) ∈ Complex.slitPlane
  refine ofReal_mem_slitPlane' (x := Real.exp (potential (FlatTorus.lift y 0)) * parameter *
    (radius (FlatTorus.lift y 0))⁻¹)
    (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (inv_pos.2 hpos)) ?_
  rw [sphereCoord_south, chart_neg_eq_inv (collapse_mem_source y) (collapse_mem_neg_source.2 hne),
    bandCoordinate, if_neg (by linarith [(level_lt_half (c := 3 / 4)
        (by norm_num))]), collapse, chart_sphPt,
    cylinder_apply, Int.cast_zero, zero_mul, add_zero, Complex.exp_add]
  push_cast
  field_simp [Complex.exp_ne_zero]

/-- On the seam the coordinate on the band times the conjugate of a direction in `u`
avoids the cut. -/
theorem pinned_seam (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0) :
    (bandCoordinate 0) ((glueing r r').seam (rayOfNeZero ℝ v hv)) *
      conj (coordinateDifferential ((sphereCurve r).coord (Sum.inl (northPoint 0 ∅ r))) north v) ∈
        Complex.slitPlane := by
  obtain ⟨θ, hθ⟩ := exists_planeRay_eq
    (Module.Ray.map northFrame.symm (rayOfNeZero ℝ v hv))
  have hray : rayOfNeZero ℝ v hv = Module.Ray.map northFrame (planeRay θ) := by
    rw [hθ]
    exact ((Module.Ray.map northFrame).apply_symm_apply _).symm
  have hray' := hray
  obtain ⟨a, ha, hva⟩ := exists_pos_of_map_ray northFrame _ v _ hv hray'.symm
  show (bandCoordinate 0) (seam (rayOfNeZero ℝ v hv)) *
    conj (coordinateDifferential (sphereCoord r _) north v) ∈ Complex.slitPlane
  rw [hray, seam_rayMap_planeRay, polarTorus_eq, Function.comp_apply,
    bandCoordinate_proj (by simp [polarPlane]), sphereCoord_north, hva, ← map_smul,
    differential_north]
  refine ofReal_mem_slitPlane' (x := Real.exp (potential 0) * (a / 2)) (by positivity) ?_
  have h1 : planeCoordinate (a • polar 1 θ) = (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [planeCoordinate_apply, polar]
    ring
  have h2 : cylinder 0 (polarPlane (0, θ)) = (potential 0 : ℂ) + (θ : ℂ) * Complex.I := by
    simp [cylinder_apply, polarPlane]
    field_simp
  rw [h1, h2, Complex.exp_add, map_div₀, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg, Complex.conj_ofNat]
  push_cast
  field_simp [Complex.exp_ne_zero]

end FarTopology.PlumbedTorus

end
