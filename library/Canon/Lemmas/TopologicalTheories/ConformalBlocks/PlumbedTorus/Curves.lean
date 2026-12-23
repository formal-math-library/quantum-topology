/-
The sphere with coordinates at its poles and the torus, as pointed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.TorusStructure
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The sphere and the torus of the plumbing example

The sphere with `u` at the north pole, `1 / u` at the south pole and `u - 1` at `(1, 0, 0)`, and the
torus of the potential with the point over `(1, 0, 0)`.

## Main definitions and results

* `FarTopology.PlumbedTorus.sphereCurve`, `FarTopology.PlumbedTorus.torusCurve`: the curves.
* `FarTopology.PlumbedTorus.glueing`: the glueing of the sphere at its poles to the torus.
* `FarTopology.PlumbedTorus.differential_mul_pos`: the coordinates turn the map at the poles into
  complex conjugation of directions.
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

/-! ### The collapse in the coordinates -/

/-- The coordinate `u` of the point of spherical coordinates `(t, s)`. -/
theorem chart_sphPt (z : EuclideanSpace ℝ (Fin 2)) :
    PoleSphere.chart pos (sphPt z) =
      (radius (z 0) : ℂ) * Complex.exp (((2 * π * z 1 : ℝ) : ℂ) * Complex.I) := by
  rw [PoleSphere.chart_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [coe_sphPt, radius, pos]
  ring

/-- `1 + cos π t` is positive for `0 ≤ t < 1`. -/
theorem one_add_cos_pos' {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : 0 < 1 + Real.cos (π * t) := by
  rcases h0.eq_or_lt with rfl | h
  · simp
  · exact one_add_cos_pos h h1

/-- The collapse lands in the domain of the coordinate `u`. -/
theorem collapse_mem_source (y : FlatTorus 2) :
    collapse y ∈ (PoleSphere.chart pos).source := by
  rw [PoleSphere.mem_chart_source]
  obtain ⟨h0, h1⟩ := lift_mem_Ico y 0
  simpa [collapse, coe_sphPt, pos] using (one_add_cos_pos' h0 h1).ne'

/-- The modulus of `u` at the collapse is `tan (π t / 2)`. -/
theorem norm_chart_collapse (y : FlatTorus 2) :
    ‖PoleSphere.chart pos (collapse y)‖ = radius (FlatTorus.lift y 0) := by
  obtain ⟨h0, h1⟩ := lift_mem_Ico y 0
  have : 0 ≤ radius (FlatTorus.lift y 0) := by
    rcases h0.eq_or_lt with h | h
    · simp [radius, ← h]
    · exact (radius_pos h h1).le
  rw [collapse, chart_sphPt, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg this]

/-- The two coordinates at the poles multiply to one. -/
theorem chart_mul {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hp : p ∈ (PoleSphere.chart pos).source) (hn : p ∈ (PoleSphere.chart neg).source) :
    PoleSphere.chart pos p * PoleSphere.chart neg p = 1 :=
  RoundSphere.poleCoordinate_mul (PoleSphere.sphereTurn p) hp.2 hn.2

/-- Where both are defined the coordinate at the south pole is `1 / u`. -/
theorem chart_neg_eq_inv {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hp : p ∈ (PoleSphere.chart pos).source) (hn : p ∈ (PoleSphere.chart neg).source) :
    PoleSphere.chart neg p = (PoleSphere.chart pos p)⁻¹ :=
  eq_inv_of_mul_eq_one_right (chart_mul hp hn)

/-- The collapse lies in the domain of `1 / u` exactly off the seam `t = 0`. -/
theorem collapse_mem_neg_source {y : FlatTorus 2} :
    collapse y ∈ (PoleSphere.chart neg).source ↔ FlatTorus.lift y 0 ≠ 0 := by
  rw [PoleSphere.mem_chart_source]
  obtain ⟨h0, h1⟩ := lift_mem_Ico y 0
  simp only [collapse, coe_sphPt, neg, neg_mul, one_mul, Matrix.cons_val]
  constructor
  · intro h h'
    simp [h'] at h
  · intro h h'
    have : Real.cos (π * FlatTorus.lift y 0) = Real.cos 0 := by simp; linarith
    have h2 := Real.injOn_cos
      (show π * FlatTorus.lift y 0 ∈ Icc 0 π from ⟨by positivity, by nlinarith [Real.pi_pos]⟩)
      (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, Real.pi_pos.le⟩) this
    exact h ((mul_eq_zero.1 h2).resolve_left Real.pi_ne_zero)

/-- Away from the seam, where `3/8 < tan (π t / 2) < 8/3`, the coordinate `u` of the collapse
is the exponential of the coordinate of the torus. -/
theorem exp_cylinder_eq {z : EuclideanSpace ℝ (Fin 2)} (h0 : 0 < z 0) (h1 : z 0 < 1)
    (h : 3 / 8 ≤ radius (z 0)) (h' : radius (z 0) ≤ 8 / 3) :
    Complex.exp (cylinder k z) = PoleSphere.chart pos (sphPt z) := by
  rw [cylinder_apply, Complex.exp_add, ← Complex.ofReal_exp, potential_eq_log h0 h1 h h',
    Real.exp_log (radius_pos h0 h1), chart_sphPt, twist_eq_zero h0 h1 h h', mul_zero, add_zero]

/-- Near such a point `u` of the collapse is the exponential of the coordinate of
the torus. -/
theorem eventually_collapse_eq {z : EuclideanSpace ℝ (Fin 2)} (h0 : 0 < z 0) (h1 : z 0 < 1)
    (h : 3 / 8 < radius (z 0)) (h' : radius (z 0) < 8 / 3) :
    ∀ᶠ q in 𝓝 (FlatTorus.proj z),
      PoleSphere.chart pos (collapse q) = Complex.exp (torusChart k z q) := by
  set f := Manifold.FlatTorus.isLocalHomeomorph_proj (d := 2)
  have hc : ContinuousAt (fun v : EuclideanSpace ℝ (Fin 2) => radius (v 0)) z := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (one_add_cos_pos h0 h1).ne'
  have hV : ∀ᶠ v in 𝓝 z, (0 < v 0 ∧ v 0 < 1) ∧ 3 / 8 ≤ radius (v 0) ∧ radius (v 0) ≤ 8 / 3 :=
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt.eventually_mem
      (Ioo_mem_nhds h0 h1)).and
      ((hc.eventually_mem (Ioo_mem_nhds h h')).mono fun v hv => ⟨hv.1.le, hv.2.le⟩))
  have hs : FlatTorus.proj z ∈ (f.localInverseAt z).source :=
    f.apply_self_mem_localInverseAt_source
  filter_upwards [(f.localInverseAt z).open_source.mem_nhds hs,
    (((f.localInverseAt z).continuousAt hs).tendsto.congr' Filter.EventuallyEq.rfl).eventually
      (by rw [f.localInverseAt_apply_self]; exact hV)] with q hq hv
  conv_lhs => rw [← f.apply_localInverseAt_of_mem hq]
  show _ = Complex.exp (cylinder k (f.localInverseAt z q))
  rw [exp_cylinder_eq hv.1.1 hv.1.2 hv.2.1 hv.2.2, collapse_proj,
    Int.fract_eq_self.2 ⟨hv.1.1.le, hv.1.2⟩]
  congr 2
  ext i
  fin_cases i <;> rfl

/-! ### The curves -/

variable (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
  (r' : FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))

/-- The glueing of the sphere at its poles to the torus. -/
def glueing : (markedPoleSphere 0 ∅ r).Glueing (northPoint 0 ∅ r) (southPoint 0 ∅ r)
    poleGlueingMap (markedTorusWith ∅ r') :=
  torusGlueing 0 ∅ r ∅ r' rfl (fun y => by simp) fun y hy => absurd hy (by simp)

/-- The further point `(1, 0, 0)` of the sphere. -/
def equatorPoint : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  sphPt !₂[1 / 2, 0]

/-- The coordinate `u` is one at the further point. -/
theorem chart_equatorPoint : PoleSphere.chart pos equatorPoint = 1 := by
  rw [equatorPoint, chart_sphPt]
  have h : π * (2 : ℝ)⁻¹ = π / 2 := by ring
  simp [radius, h]

/-- The further point is not a pole. -/
theorem equatorPoint_notMem_poles : equatorPoint ∉ poles := by
  rw [mem_poles, not_or]
  exact ⟨sphPt_ne_north (by norm_num) (by norm_num), sphPt_ne_south (by norm_num) (by norm_num)⟩

/-- The further point is in the domains of both coordinates. -/
theorem equatorPoint_mem_source (σ : Sign) : equatorPoint ∈ (PoleSphere.chart σ).source := by
  rw [PoleSphere.mem_chart_source]
  have h : π * (2 : ℝ)⁻¹ = π / 2 := by ring
  simp [equatorPoint, coe_sphPt, h]

/-- The north pole is the zero of `u` and lies outside the domain of `1 / u`. -/
theorem chart_north : PoleSphere.chart pos north = 0 ∧
    north ∈ (PoleSphere.chart pos).source ∧ north ∉ (PoleSphere.chart neg).source := by
  simp [PoleSphere.chart_apply, PoleSphere.mem_chart_source, north, pos, neg]

/-- The south pole is the zero of `1 / u` and lies outside the domain of `u`. -/
theorem chart_south : PoleSphere.chart neg south = 0 ∧
    south ∈ (PoleSphere.chart neg).source ∧ south ∉ (PoleSphere.chart pos).source := by
  simp [PoleSphere.chart_apply, PoleSphere.mem_chart_source, south, pos, neg]

/-- The differential of a coordinate in which a map of the plane is linear. -/
theorem coordinateDifferential_frame
    {e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ}
    {P : EuclideanSpace ℝ (Fin 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {x}
    (hx : P 0 = x) (he : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) e x)
    (hP : MDifferentiableAt (𝓡 2) (𝓡 2) P 0) (h : ∀ w, e (P w) = planeCoordinate w / 2)
    (v : EuclideanSpace ℝ (Fin 2)) :
    coordinateDifferential e x (mfderiv (𝓡 2) (𝓡 2) P 0 v) = planeCoordinate v / 2 := by
  subst hx
  have hc := mfderiv_comp (0 : EuclideanSpace ℝ (Fin 2)) he hP
  have hL : e ∘ P = ((1 / 2 : ℝ) • planeCoordinate.toContinuousLinearEquiv.toContinuousLinearMap :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) := funext fun w => by
    simp [h, Complex.real_smul, div_eq_inv_mul]
  rw [hL, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hc
  refine (DFunLike.congr_fun hc v).symm.trans ?_
  show (1 / 2 : ℝ) • planeCoordinate v = planeCoordinate v / 2
  rw [Complex.real_smul]
  push_cast
  ring

/-- In `u` the frame at the north pole is half the coordinate of the plane. -/
theorem differential_north (v : EuclideanSpace ℝ (Fin 2)) :
    coordinateDifferential (PoleSphere.chart pos) north (northFrame v) = planeCoordinate v / 2 := by
  rw [northFrame_apply]
  refine coordinateDifferential_frame northChart_zero
    (((PoleSphere.contMDiffOn_chart pos).contMDiffAt
      ((PoleSphere.chart pos).open_source.mem_nhds chart_north.2.1)).mdifferentiableAt (by simp))
    (contMDiff_northChart.mdifferentiableAt (by simp)) (fun w => ?_) v
  have hD : w 0 ^ 2 + w 1 ^ 2 + 4 ≠ 0 := by positivity
  rw [PoleSphere.chart_apply, planeCoordinate_apply,
    show 1 + ((pos : Sign) : ℝ) * (northChart w).1 2 = 8 / (w 0 ^ 2 + w 1 ^ 2 + 4) by
      simp [northChart, pos]; field_simp; ring]
  have hD' := Complex.ofReal_ne_zero.2 hD
  push_cast at hD'
  simp [northChart, pos]
  field_simp
  ring

/-- In `1 / u` the frame at the south pole is half the coordinate of the plane. -/
theorem differential_south (v : EuclideanSpace ℝ (Fin 2)) :
    coordinateDifferential (PoleSphere.chart neg) south (southFrame v) = planeCoordinate v / 2 := by
  rw [southFrame_apply]
  refine coordinateDifferential_frame southChart_zero
    (((PoleSphere.contMDiffOn_chart neg).contMDiffAt
      ((PoleSphere.chart neg).open_source.mem_nhds chart_south.2.1)).mdifferentiableAt (by simp))
    (contMDiff_southChart.mdifferentiableAt (by simp)) (fun w => ?_) v
  have hD : w 0 ^ 2 + (-w 1) ^ 2 + 4 ≠ 0 := by positivity
  rw [PoleSphere.chart_apply, planeCoordinate_apply,
    show 1 + ((neg : Sign) : ℝ) * (southChart w).1 2 = 8 / (w 0 ^ 2 + (-w 1) ^ 2 + 4) by
      simp [southChart, neg]; field_simp; ring]
  have hD' := Complex.ofReal_ne_zero.2 hD
  push_cast [neg_sq] at hD'
  simp [southChart, neg]
  field_simp
  ring

/-- Vectors in the same direction differ by a positive factor. -/
theorem exists_pos_of_map_ray (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u v : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : Module.Ray.map A (rayOfNeZero ℝ u hu) = rayOfNeZero ℝ v hv) :
    ∃ a : ℝ, 0 < a ∧ v = a • A u := by
  rw [Module.Ray.map_apply, ray_eq_iff] at h
  exact h.symm.exists_pos_right hv (A.map_ne_zero_iff.2 hu)

/-- A vector in the direction of the first axis of a frame. -/
theorem exists_pos_of_ray (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0)
    (h : rayOfNeZero ℝ v hv = Module.Ray.map A (planeRay 0)) :
    ∃ a : ℝ, 0 < a ∧ v = A !₂[a, 0] := by
  rw [planeRay, Module.Ray.map_apply, ray_eq_iff] at h
  obtain ⟨a, ha, hva⟩ := h.exists_pos_right hv (by simpa using polar_one_ne_zero 0)
  refine ⟨a, ha, hva.trans ?_⟩
  rw [← map_smul]
  congr 1
  ext i
  fin_cases i <;> simp [polar]

/-- The further coordinate `u - 1`. -/
def equatorChart : OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ :=
  PoleSphere.chart pos ≫ₕ (Homeomorph.addRight (-1 : ℂ)).toOpenPartialHomeomorph

/-- The coordinates at the poles and at the further point. -/
def sphereCoord : PointIndex (markedPoleSphere 0 ∅ r) 1 →
    OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ :=
  Sum.elim (fun p => if (show Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 from p.1) = north
    then PoleSphere.chart pos else PoleSphere.chart neg) fun _ => equatorChart

/-- The poles and the further point. -/
def spherePoint : PointIndex (markedPoleSphere 0 ∅ r) 1 ↪
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun := Sum.elim (fun p => p.1) fun _ => equatorPoint
  inj' := by
    rintro (⟨x, hx⟩ | i) (⟨x', hx'⟩ | i') h
    · exact congrArg Sum.inl (Subtype.ext h)
    · obtain rfl : x = equatorPoint := h
      exact absurd (((mem_points_markedPoleSphere 0 ∅ r).1 hx).resolve_right
          (Finset.notMem_empty _))
        equatorPoint_notMem_poles
    · obtain rfl : equatorPoint = x' := h
      exact absurd
        (((mem_points_markedPoleSphere 0 ∅ r).1 hx').resolve_right (Finset.notMem_empty _))
        equatorPoint_notMem_poles
    · exact congrArg Sum.inr (Subsingleton.elim i i')

/-- The marked points of the sphere are the two poles. -/
theorem sphere_points_cases (p : (markedPoleSphere 0 ∅ r).points) :
    p = northPoint 0 ∅ r ∨ p = southPoint 0 ∅ r := by
  rcases mem_poles.1 (((mem_points_markedPoleSphere 0 ∅ r).1 p.2).resolve_right
    (Finset.notMem_empty _)) with
    h | h
  exacts [Or.inl (Subtype.ext h), Or.inr (Subtype.ext h)]

/-- Translations of the plane are biholomorphic. -/
theorem differentiable_addRight (a : ℂ) :
    DifferentiableOn ℂ (Homeomorph.addRight a).toOpenPartialHomeomorph univ ∧
      DifferentiableOn ℂ (Homeomorph.addRight a).toOpenPartialHomeomorph.symm univ :=
  ⟨(differentiable_id.add_const a).differentiableOn,
    (differentiable_id.add_const (-a)).differentiableOn⟩

/-- The coordinate at the north pole is `u`. -/
theorem sphereCoord_north : sphereCoord r (Sum.inl (northPoint 0 ∅ r)) = PoleSphere.chart pos :=
  if_pos rfl

/-- The coordinate at the south pole is `1 / u`. -/
theorem sphereCoord_south : sphereCoord r (Sum.inl (southPoint 0 ∅ r)) = PoleSphere.chart neg :=
  if_neg north_ne_south.symm

/-- The coordinates are holomorphic charts, centred at their points. -/
theorem sphereCoord_spec (i : PointIndex (markedPoleSphere 0 ∅ r) 1) :
    sphereCoord r i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (Metric.sphere (0 : EuclideanSpace ℝ
      (Fin 3)) 1) ∧ spherePoint r i ∈ (sphereCoord r i).source ∧
        sphereCoord r i (spherePoint r i) = 0 := by
  have := PoleSphere.isManifold
  rcases i with p | k
  · rcases sphere_points_cases r p with rfl | rfl
    · rw [sphereCoord_north]
      exact ⟨PoleSphere.mem_maximalAtlas pos, chart_north.2.1, chart_north.1⟩
    · rw [sphereCoord_south]
      exact ⟨PoleSphere.mem_maximalAtlas neg, chart_south.2.1, chart_south.1⟩
  · refine ⟨PoleSphere.trans_mem_maximalAtlas (PoleSphere.mem_maximalAtlas pos)
      ((differentiable_addRight _).1.mono (subset_univ _))
      ((differentiable_addRight _).2.mono (subset_univ _)),
      ⟨equatorPoint_mem_source pos, mem_univ _⟩, ?_⟩
    show PoleSphere.chart pos equatorPoint + -1 = 0
    rw [chart_equatorPoint, add_neg_cancel]

/-- The sphere is connected. -/
theorem connectedComponent_sphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    connectedComponent x = univ :=
  haveI : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 <| isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one
  PreconnectedSpace.connectedComponent_eq_univ x

/-- The torus is connected. -/
theorem connectedComponent_torus (x : FlatTorus 2) : connectedComponent x = univ :=
  haveI : PreconnectedSpace (FlatTorus 2) :=
    FlatTorus.proj_surjective.denseRange.preconnectedSpace FlatTorus.continuous_proj
  PreconnectedSpace.connectedComponent_eq_univ x

/-- The sphere with `u`, `1 / u` at the poles and `u - 1` at a further point. -/
def sphereCurve : PointedCurve (markedPoleSphere 0 ∅ r) 1 where
  complexStructure := PoleSphere.complexStructure
  insertion := ⟨(spherePoint r, sphereCoord r), sphereCoord_spec r⟩
  point_inl _ := rfl
  exists_point_mem x := ⟨Sum.inr 0,
    (connectedComponent_sphere x).ge (mem_univ equatorPoint)⟩
  coord_ray := by
    intro p v hv hray
    rcases sphere_points_cases r p with rfl | rfl
    · rw [ray_northPoint] at hray
      obtain ⟨a, ha, hva⟩ := exists_pos_of_ray northFrame v hv hray
      show (coordinateDifferential (sphereCoord r (Sum.inl (northPoint 0 ∅ r))) north v).im = 0 ∧
        0 < (coordinateDifferential (sphereCoord r (Sum.inl (northPoint 0 ∅ r))) north v).re
      rw [sphereCoord_north, hva, differential_north]
      simp [planeCoordinate_apply, ha]
    · rw [ray_southPoint] at hray
      obtain ⟨a, ha, hva⟩ := exists_pos_of_ray southFrame v hv hray
      show (coordinateDifferential (sphereCoord r (Sum.inl (southPoint 0 ∅ r))) south v).im = 0 ∧
        0 < (coordinateDifferential (sphereCoord r (Sum.inl (southPoint 0 ∅ r))) south v).re
      rw [sphereCoord_south, hva, differential_south]
      simp [planeCoordinate_apply, ha]

/-- The coordinate `exp (ℓ t + 2 π i s) - 1` at the point `(1/2, 0)` of the torus. -/
def midChart (k : ℤ) : OpenPartialHomeomorph (FlatTorus 2) ℂ :=
  torusChart k !₂[1 / 2, 0] ≫ₕ Complex.expOpenPartialHomeomorph ≫ₕ
    (Homeomorph.addRight (-1 : ℂ)).toOpenPartialHomeomorph

/-- The coordinate of the torus vanishes at `(1/2, 0)`. -/
theorem cylinder_mid : cylinder k !₂[1 / 2, 0] = 0 := by
  simp [cylinder_apply, potential, twist]

/-- The coordinate at `(1/2, 0)` is a holomorphic chart, centred there. -/
theorem midChart_spec :
    letI := chartedSpace k
    midChart k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (FlatTorus 2) ∧
      midPoint ∈ (midChart k).source ∧ midChart k midPoint = 0 := by
  let := chartedSpace k
  have := isManifold (k := k)
  have h : torusChart k !₂[1 / 2, 0] midPoint = 0 :=
    (torusChart_proj !₂[1 / 2, 0]).trans cylinder_mid
  refine ⟨PoleSphere.trans_mem_maximalAtlas (mem_maximalAtlas _) ?_ ?_,
    ⟨proj_mem_torusChart_source _, ?_⟩, ?_⟩
  · exact ((differentiable_addRight _).1.comp Complex.differentiable_exp.differentiableOn
      (mapsTo_univ _ _)).mono inter_subset_left
  · exact DifferentiableOn.comp (g := Complex.log) (t := Complex.slitPlane)
      (f := (Homeomorph.addRight (-1 : ℂ)).toOpenPartialHomeomorph.symm)
      (fun z hz => (Complex.differentiableAt_log hz).differentiableWithinAt)
      ((differentiable_addRight _).2.mono (subset_univ _)) fun z hz => hz.2
  · simp only [mem_preimage, OpenPartialHomeomorph.symm_symm]
    rw [h]
    exact ⟨by simp [Complex.expOpenPartialHomeomorph, Real.pi_pos], mem_univ _⟩
  · show Complex.exp (torusChart k _ midPoint) + -1 = 0
    rw [h, Complex.exp_zero, add_neg_cancel]

/-- The torus with its further point and coordinate. -/
def torusCurve (k : ℤ) : PointedCurve (markedTorusWith ∅ r') 1 where
  complexStructure := torusStructure k
  insertion := ⟨(⟨Sum.elim (fun p => p.1) fun _ => midPoint, by
      rintro (p | i) (p' | i') h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact (Finset.notMem_empty _ p.2).elim
      · exact (Finset.notMem_empty _ p'.2).elim
      · exact congrArg Sum.inr (Subsingleton.elim i i')⟩, fun _ => midChart k),
    fun i => by
      rcases i with p | i
      exacts [(Finset.notMem_empty _ p.2).elim, midChart_spec]⟩
  point_inl _ := rfl
  exists_point_mem x := ⟨Sum.inr 0, (connectedComponent_torus x).ge (mem_univ midPoint)⟩
  coord_ray p := (Finset.notMem_empty _ p.2).elim

/-- The map at the poles matches directions whose coordinates have a positive product. -/
theorem differential_mul_pos :
    ∀ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0) (v' : EuclideanSpace ℝ (Fin 2)) (hv' : v' ≠ 0),
      poleGlueingMap (rayOfNeZero ℝ v hv) = rayOfNeZero ℝ v' hv' →
        ∃ a : ℝ, 0 < a ∧
          coordinateDifferential ((sphereCurve r).coord (Sum.inl (northPoint 0 ∅ r))) north v *
            coordinateDifferential ((sphereCurve r).coord (Sum.inl (southPoint 0 ∅ r))) south v' =
              a := by
  intro v hv v' hv' h
  obtain ⟨a, ha, hv''⟩ := exists_pos_of_map_ray poleEquiv v v' hv hv' h
  obtain ⟨b, hb, rfl⟩ : ∃ b, b ≠ 0 ∧ northFrame b = v :=
    ⟨northFrame.symm v, northFrame.symm.map_ne_zero_iff.2 hv, northFrame.apply_symm_apply v⟩
  subst hv''
  refine ⟨a * Complex.normSq (planeCoordinate b / 2), mul_pos ha (Complex.normSq_pos.2
    (div_ne_zero (planeCoordinate.map_ne_zero_iff.2 hb) two_ne_zero)), ?_⟩
  show coordinateDifferential (sphereCoord r (Sum.inl (northPoint 0 ∅ r))) north (northFrame b) *
    coordinateDifferential (sphereCoord r (Sum.inl (southPoint 0 ∅ r))) south
      (a • poleEquiv (northFrame b)) = _
  rw [sphereCoord_north, sphereCoord_south,
    show poleEquiv (northFrame b) = southFrame (planeReflection b) by simp [poleEquiv],
    ← map_smul, differential_north, differential_south, Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self]
  simp [planeReflection_apply, planeCoordinate_apply, Complex.conj_ofNat]
  ring

end FarTopology.PlumbedTorus

end
