/-
The plumbed torus with a marked point in place of the further point.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Discs

/-!
# The plumbed torus with a marked point

The sphere marked at the poles and at `(1, 0, 0)` sews to the torus marked at `(1/2, 0)`, with
no further points.  The coordinate of the torus at its point is `a (exp (ℓ t + 2 π i s) - 1)`.

## Main definitions

* `FarTopology.PlumbedTorus.markedSphereCurve`, `FarTopology.PlumbedTorus.markedTorusCurve`: the
  curves.
* `FarTopology.PlumbedTorus.markedGlueing`: the glueing data.
-/

open Set Module Metric BordismB BordismB.MarkedSurface BordismB.SphereTorus
  FarTopology.ConformalBlocks
open scoped Manifold ContDiff Topology ComplexConjugate Real

noncomputable section

namespace FarTopology.PlumbedTorus

open Manifold (FlatTorus)
open RoundSphere (Sign pos neg planeCoordinate)

attribute [local instance] PoleSphere.chartedSpace

/-- The ray `(1, 0)` at the points of the torus. -/
def markedRay' (_ : FlatTorus 2) : Module.RaySpace (EuclideanSpace ℝ (Fin 2)) :=
  planeRay 0

/-- The image of the ray `(1, 0)` at the middle of the torus. -/
def markedRay (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)) :=
  Module.Ray.map (collapseFrame midPoint) (planeRay 0)

/-- The middle is the only point off the seam over the point `(1, 0, 0)`. -/
theorem mem_midPoint_iff (y : FlatTorus 2) :
    y ∈ ({midPoint} : Finset (FlatTorus 2)) ↔
      y ∉ range seam ∧
        collapse y ∈
          ({equatorPoint} : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  rw [Finset.mem_singleton, Finset.mem_singleton]
  refine ⟨fun h => h ▸ ⟨midPoint_notMem_range_seam, collapse_midPoint⟩, fun h => ?_⟩
  exact bijOn_collapse_compl_range_seam.injOn h.1 midPoint_notMem_range_seam
    (h.2.trans collapse_midPoint.symm)

/-- The glueing of the sphere with a third marked point to the torus with one. -/
def markedGlueing : (markedPoleSphere 0 {equatorPoint} markedRay).Glueing
    (northPoint 0 {equatorPoint} markedRay) (southPoint 0 {equatorPoint} markedRay) poleGlueingMap
    (markedTorusWith {midPoint} markedRay') :=
  torusGlueing 0 {equatorPoint} markedRay {midPoint} markedRay' rfl mem_midPoint_iff fun y hy => by
    rw [Finset.mem_singleton.1 hy]
    rfl

/-- The coordinate `a (exp (ℓ t + 2 π i s) - 1)` at the middle of the torus. -/
def scaledChart (a : ℝ) (ha : 0 < a) : OpenPartialHomeomorph (FlatTorus 2) ℂ :=
  midChart 0 ≫ₕ
    (Homeomorph.mulLeft₀ (a : ℂ) (Complex.ofReal_ne_zero.2 ha.ne')).toOpenPartialHomeomorph

/-- The scaled coordinate is `a` times the coordinate at the middle. -/
theorem scaledChart_apply {a : ℝ} (ha : 0 < a) (q : FlatTorus 2) :
    scaledChart a ha q = a * midChart 0 q :=
  rfl

/-- Along the first axis the coordinate at the middle increases. -/
theorem differential_scaledChart {a : ℝ} (ha : 0 < a) (c : ℝ) :
    coordinateDifferential (scaledChart a ha) midPoint !₂[c, 0] =
      ((a * density (1 / 2) * c : ℝ) : ℂ) := by
  set z : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0]
  set F : EuclideanSpace ℝ (Fin 2) → ℂ := fun v => (a : ℂ) * (Complex.exp (cylinder 0 v) + -1)
  have hev : scaledChart a ha ∘ FlatTorus.proj =ᶠ[𝓝 z] F := by
    filter_upwards [eventually_torusChart (k := 0) (z' := z) (proj_mem_torusChart_source z)]
      with v hv
    show (a : ℂ) * (Complex.exp (torusChart 0 z (FlatTorus.proj v)) + -1) = _
    rw [hv, torusChart_proj, sub_self, add_zero]
  have hG : ContDiff ℝ ∞ fun w : ℂ => (a : ℂ) * (Complex.exp w + -1) :=
    contDiff_const.mul
      (((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).add contDiff_const)
  have hs : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (scaledChart a ha) (FlatTorus.proj z) :=
    ((hG.contMDiff.comp_contMDiffOn (contMDiffOn_torusChart (k := 0) z)).contMDiffAt
      ((torusChart 0 z).open_source.mem_nhds (proj_mem_torusChart_source z))).mdifferentiableAt
        (by simp)
  have hFd : DifferentiableAt ℝ F z :=
    ((hG.comp (contDiff_cylinder (k := 0))).differentiable (by simp)) z
  have h := mfderiv_comp_apply z hs ((FlatTorus.contMDiff_proj 1 z).mdifferentiableAt one_ne_zero)
    (!₂[c, 0] : EuclideanSpace ℝ (Fin 2))
  have hid : mfderiv (𝓡 2) (𝓡 2) FlatTorus.proj z (!₂[c, 0] : EuclideanSpace ℝ (Fin 2)) =
      (!₂[c, 0] : EuclideanSpace ℝ (Fin 2)) := by
    rw [FlatTorus.mfderiv_proj]
    rfl
  rw [hid, mfderiv_eq_fderiv, hev.fderiv_eq] at h
  have hline : HasDerivAt (fun s : ℝ => z + s • (!₂[c, 0] : EuclideanSpace ℝ (Fin 2)))
      !₂[c, 0] 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (!₂[c, 0] : EuclideanSpace ℝ (Fin 2))).const_add z
  have hleft : HasDerivAt (fun s : ℝ => F (z + s • !₂[c, 0])) (fderiv ℝ F z !₂[c, 0]) 0 :=
    hFd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hright : HasDerivAt
      (fun s : ℝ => ((a * (Real.exp (potential (1 / 2 + s * c)) + -1) : ℝ) : ℂ))
      ((a * density (1 / 2) * c : ℝ) : ℂ) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => potential (1 / 2 + s * c)) (density (1 / 2) * c) 0 := by
      simpa [Function.comp_def] using (hasDerivAt_potential (1 / 2 + (0 : ℝ) * c)).comp (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).mul_const c).const_add (1 / 2))
    convert ((h1.exp.add_const (-1)).const_mul a).ofReal_comp using 2
    simp [potential]
    ring
  have heq : (fun s : ℝ => F (z + s • !₂[c, 0])) =
      fun s : ℝ => ((a * (Real.exp (potential (1 / 2 + s * c)) + -1) : ℝ) : ℂ) := by
    funext s
    simp [F, z, cylinder_apply]
  rw [heq] at hleft
  rw [coordinateDifferential, midPoint]
  exact h.symm.trans (hleft.unique hright)

/-- The coordinates at the three points of the sphere. -/
def markedCoord : PointIndex (markedPoleSphere 0 {equatorPoint} markedRay) 0 →
    OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ :=
  Sum.elim (fun p => if (show Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 from p.1) = north
    then PoleSphere.chart pos
    else if (show Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 from p.1) = south
      then PoleSphere.chart neg else equatorChart) Fin.elim0

/-- The point `(1, 0, 0)` is a marked point. -/
theorem equatorPoint_mem_points :
    equatorPoint ∈ (markedPoleSphere 0 {equatorPoint} markedRay).points :=
  (mem_points_markedPoleSphere 0 _ markedRay).2 (Or.inr (Finset.mem_singleton_self _))

/-- The third marked point of the sphere. -/
def equatorMarked : (markedPoleSphere 0 {equatorPoint} markedRay).points :=
  ⟨equatorPoint, equatorPoint_mem_points⟩

/-- The marked points are the two poles and the third one. -/
theorem marked_points_cases (p : (markedPoleSphere 0 {equatorPoint} markedRay).points) :
    p = northPoint 0 {equatorPoint} markedRay ∨ p = southPoint 0 {equatorPoint} markedRay ∨
      p = equatorMarked := by
  rcases (mem_points_markedPoleSphere 0 _ markedRay).1 p.2 with h | h
  · rcases mem_poles.1 h with h | h
    exacts [Or.inl (Subtype.ext h), Or.inr (Or.inl (Subtype.ext h))]
  · exact Or.inr (Or.inr (Subtype.ext (Finset.mem_singleton.1 h)))

/-- The coordinate at the north pole is `u`. -/
theorem markedCoord_north :
    markedCoord (Sum.inl (northPoint 0 {equatorPoint} markedRay)) = PoleSphere.chart pos :=
  if_pos rfl

/-- The coordinate at the south pole is `1 / u`. -/
theorem markedCoord_south :
    markedCoord (Sum.inl (southPoint 0 {equatorPoint} markedRay)) = PoleSphere.chart neg :=
  (if_neg north_ne_south.symm).trans (if_pos rfl)

/-- The coordinate at the third point is `u - 1`. -/
theorem markedCoord_equator : markedCoord (Sum.inl equatorMarked) = equatorChart :=
  (if_neg fun e => equatorPoint_notMem_poles (mem_poles.2 (Or.inl e))).trans
    (if_neg fun e => equatorPoint_notMem_poles (mem_poles.2 (Or.inr e)))

/-- The three points of the sphere. -/
def markedPoint : PointIndex (markedPoleSphere 0 {equatorPoint} markedRay) 0 ↪
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun := Sum.elim (fun p => p.1) Fin.elim0
  inj' := by
    rintro (p | i) (p' | i') h
    exacts [congrArg Sum.inl (Subtype.ext h), i'.elim0, i.elim0, i.elim0]

/-- The coordinates are holomorphic charts, centred at their points. -/
theorem markedCoord_spec (i : PointIndex (markedPoleSphere 0 {equatorPoint} markedRay) 0) :
    markedCoord i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (Metric.sphere (0 : EuclideanSpace ℝ
      (Fin 3)) 1) ∧ markedPoint i ∈ (markedCoord i).source ∧
        markedCoord i (markedPoint i) = 0 := by
  have := PoleSphere.isManifold
  rcases i with p | i
  · rcases marked_points_cases p with rfl | rfl | rfl
    · rw [markedCoord_north]
      exact ⟨PoleSphere.mem_maximalAtlas pos, chart_north.2.1, chart_north.1⟩
    · rw [markedCoord_south]
      exact ⟨PoleSphere.mem_maximalAtlas neg, chart_south.2.1, chart_south.1⟩
    · rw [markedCoord_equator]
      exact sphereCoord_spec markedRay (Sum.inr 0)
  · exact i.elim0

/-- The sphere with `u`, `1 / u` at the poles and `u - 1` at the marked point `(1, 0, 0)`. -/
def markedSphereCurve : PointedCurve (markedPoleSphere 0 {equatorPoint} markedRay) 0 where
  complexStructure := PoleSphere.complexStructure
  insertion := ⟨(markedPoint, markedCoord), markedCoord_spec⟩
  point_inl _ := rfl
  exists_point_mem x := ⟨Sum.inl equatorMarked,
    (connectedComponent_sphere x).ge (mem_univ equatorPoint)⟩
  coord_ray := by
    intro p v hv hray
    rcases marked_points_cases p with rfl | rfl | rfl
    · rw [ray_northPoint] at hray
      obtain ⟨a, ha, hva⟩ := exists_pos_of_ray northFrame v hv hray
      show (coordinateDifferential (markedCoord (Sum.inl _)) north v).im = 0 ∧
        0 < (coordinateDifferential (markedCoord (Sum.inl _)) north v).re
      rw [markedCoord_north, hva, differential_north]
      simp [planeCoordinate_apply, ha]
    · rw [ray_southPoint] at hray
      obtain ⟨a, ha, hva⟩ := exists_pos_of_ray southFrame v hv hray
      show (coordinateDifferential (markedCoord (Sum.inl _)) south v).im = 0 ∧
        0 < (coordinateDifferential (markedCoord (Sum.inl _)) south v).re
      rw [markedCoord_south, hva, differential_south]
      simp [planeCoordinate_apply, ha]
    · rw [ray_markedPoleSphere_of_notMem_poles 0 _ markedRay _ equatorPoint_notMem_poles] at hray
      obtain ⟨b, hb, hvb⟩ := exists_pos_of_ray (collapseFrame midPoint) v hv hray
      show (coordinateDifferential (markedCoord (Sum.inl equatorMarked)) equatorPoint v).im = 0 ∧
        0 < (coordinateDifferential (markedCoord (Sum.inl equatorMarked)) equatorPoint v).re
      rw [markedCoord_equator, hvb, collapseFrame_apply midPoint_notMem_range_seam]
      have hc : MDifferentiableAt (𝓡 2) (𝓡 2) collapse midPoint :=
        (contMDiffAt_collapse fun e => midPoint_notMem_range_seam
          (range_seam.symm.subset e)).mdifferentiableAt (by simp)
      have he : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) equatorChart equatorPoint :=
        ((((contDiff_id (𝕜 := ℝ) (E := ℂ) (n := ∞)).add contDiff_const).contMDiff.comp_contMDiffOn
          (PoleSphere.contMDiffOn_chart pos)).contMDiffAt
          ((PoleSphere.chart pos).open_source.mem_nhds
            (equatorPoint_mem_source pos))).mdifferentiableAt (by simp)
      have hev : scaledChart 1 one_pos =ᶠ[𝓝 midPoint] equatorChart ∘ collapse := by
        filter_upwards [midChart_eventuallyEq (k := 0) markedRay markedRay' 0] with q hq
        rw [scaledChart_apply, Complex.ofReal_one, one_mul]
        exact hq
      have hcomp := mfderiv_comp_of_eq (x := midPoint) he hc collapse_midPoint
      rw [← hev.mfderiv_eq] at hcomp
      have h1 := (congrArg (fun L => L !₂[b, 0]) hcomp).symm.trans
        (differential_scaledChart one_pos b)
      rw [collapse_midPoint] at h1
      erw [h1]
      exact ⟨Complex.ofReal_im _, by
        rw [Complex.ofReal_re]
        nlinarith [mul_pos hb (zero_lt_one.trans_le (one_le_density (1 / 2)))]⟩

/-- The marked point of the torus is the middle. -/
theorem torus_points_eq (p : (markedTorusWith {midPoint} markedRay').points) : p.1 = midPoint :=
  Finset.mem_singleton.1 p.2

/-- The scaled coordinate takes the ray at the middle to the positive reals. -/
theorem coord_ray_markedTorus {a : ℝ} (ha : 0 < a) {p : FlatTorus 2} (hp : p = midPoint)
    (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0) (hr : rayOfNeZero ℝ v hv = planeRay 0) :
    (coordinateDifferential (scaledChart a ha) p v).im = 0 ∧
      0 < (coordinateDifferential (scaledChart a ha) p v).re := by
  subst hp
  rw [planeRay, ray_eq_iff] at hr
  obtain ⟨b, hb, hvb⟩ := hr.exists_pos_right hv (polar_one_ne_zero 0)
  have hvb' : v = !₂[b, 0] := by
    rw [hvb]
    ext i
    fin_cases i <;> simp [polar]
  subst hvb'
  erw [differential_scaledChart ha b]
  exact ⟨Complex.ofReal_im _, by
    rw [Complex.ofReal_re]
    exact mul_pos (mul_pos ha (zero_lt_one.trans_le (one_le_density _))) hb⟩

/-- The torus with the coordinate `a (exp (ℓ t + 2 π i s) - 1)` at its marked point. -/
def markedTorusCurve (a : ℝ) (ha : 0 < a) :
    PointedCurve (markedTorusWith {midPoint} markedRay') 0 where
  complexStructure := torusStructure 0
  insertion := ⟨(⟨Sum.elim (fun p => p.1) Fin.elim0, by
      rintro (p | i) (p' | i') h
      exacts [congrArg Sum.inl (Subtype.ext h), i'.elim0, i.elim0, i.elim0]⟩,
      fun _ => scaledChart a ha), fun i => by
      let := chartedSpace 0
      have := isManifold (k := 0)
      rcases i with p | i
      · obtain ⟨h1, h2, h3⟩ := midChart_spec (k := 0)
        refine ⟨PoleSphere.trans_mem_maximalAtlas h1
          (differentiable_id.const_mul (a : ℂ)).differentiableOn
          (differentiable_id.const_mul (a : ℂ)⁻¹).differentiableOn, ⟨?_, trivial⟩, ?_⟩
        · show p.1 ∈ (midChart 0).source
          rw [torus_points_eq p]
          exact h2
        show (a : ℂ) * midChart 0 p.1 = 0
        rw [torus_points_eq p, h3, mul_zero]
      · exact i.elim0⟩
  point_inl _ := rfl
  exists_point_mem x := ⟨Sum.inl ⟨midPoint, Finset.mem_singleton_self _⟩,
    (connectedComponent_torus x).ge (mem_univ midPoint)⟩
  coord_ray := fun p v hv hray => coord_ray_markedTorus ha (torus_points_eq p) v hv hray

/-- At the middle the coordinate is that of the sphere only for `a = 1`. -/
theorem scaledChart_eventuallyEq_iff {a : ℝ} (ha : 0 < a) :
    scaledChart a ha =ᶠ[𝓝 midPoint] equatorChart ∘ collapse ↔ a = 1 := by
  have h2 : midChart 0 =ᶠ[𝓝 midPoint] equatorChart ∘ collapse :=
    midChart_eventuallyEq (k := 0) markedRay markedRay' 0
  refine ⟨fun h1 => ?_, fun h => ?_⟩
  · by_contra hne
    have hsrc := (midChart 0).open_source.mem_nhds (midChart_spec (k := 0)).2.1
    have h0 : ∀ᶠ q in 𝓝 midPoint, midChart 0 q = 0 := by
      filter_upwards [h1, h2] with q e1 e2
      have e : (a : ℂ) * midChart 0 q = midChart 0 q := e1.trans e2.symm
      have e' : ((a : ℂ) - 1) * midChart 0 q = 0 := by linear_combination e
      exact (mul_eq_zero.1 e').resolve_left (sub_ne_zero.2 (by exact_mod_cast hne))
    obtain ⟨W, hW, hWo, hWm⟩ := eventually_nhds_iff.1 (h0.and hsrc)
    have hsub : midChart 0 '' W ⊆ {0} := by
      rintro _ ⟨q, hq, rfl⟩
      exact (hW q hq).1
    have hop := (midChart 0).isOpen_image_of_subset_source hWo fun q hq => (hW q hq).2
    exact not_isOpen_singleton (0 : ℂ)
      (hsub.antisymm (singleton_subset_iff.2 ⟨midPoint, hWm, (hW _ hWm).1⟩) ▸ hop)
  · subst h
    filter_upwards [h2] with q hq
    rw [scaledChart_apply, Complex.ofReal_one, one_mul]
    exact hq

/-- At the north pole the coordinate is that of the sphere with two marked points. -/
theorem markedCurve_coord_north :
    markedSphereCurve.coord (Sum.inl (northPoint 0 {equatorPoint} markedRay)) =
      (sphereCurve markedRay).coord (Sum.inl (northPoint 0 ∅ markedRay)) :=
  congrArg (⇑) (markedCoord_north.trans (sphereCoord_north markedRay).symm)

/-- At the south pole the coordinate is that of the sphere with two marked points. -/
theorem markedCurve_coord_south :
    markedSphereCurve.coord (Sum.inl (southPoint 0 {equatorPoint} markedRay)) =
      (sphereCurve markedRay).coord (Sum.inl (southPoint 0 ∅ markedRay)) :=
  congrArg (⇑) (markedCoord_south.trans (sphereCoord_south markedRay).symm)

/-- The preimages about the north pole are those on the sphere with two marked points. -/
theorem markedPreimage_north (U : Set ℂ) :
    markedSphereCurve.coordDomain (Sum.inl (northPoint 0 {equatorPoint} markedRay)) ∩
        markedSphereCurve.coord (Sum.inl (northPoint 0 {equatorPoint} markedRay)) ⁻¹' U =
      preimageAt markedRay (Sum.inl (northPoint 0 ∅ markedRay)) U :=
  congrArg (fun e : OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ =>
    e.source ∩ e ⁻¹' U) (markedCoord_north.trans (sphereCoord_north markedRay).symm)

/-- The preimages about the south pole are those on the sphere with two marked points. -/
theorem markedPreimage_south (U : Set ℂ) :
    markedSphereCurve.coordDomain (Sum.inl (southPoint 0 {equatorPoint} markedRay)) ∩
        markedSphereCurve.coord (Sum.inl (southPoint 0 {equatorPoint} markedRay)) ⁻¹' U =
      preimageAt markedRay (Sum.inl (southPoint 0 ∅ markedRay)) U :=
  congrArg (fun e : OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ =>
    e.source ∩ e ⁻¹' U) (markedCoord_south.trans (sphereCoord_south markedRay).symm)

/-- At the north pole the coordinate has the range it has without the third point. -/
theorem markedTarget_north :
    (markedSphereCurve.insertion.coord
        (Sum.inl (northPoint 0 {equatorPoint} markedRay))).target =
      ((sphereCurve markedRay).insertion.coord (Sum.inl (northPoint 0 ∅ markedRay))).target :=
  congrArg (fun e : OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ =>
    e.target) (markedCoord_north.trans (sphereCoord_north markedRay).symm)

/-- At the south pole the coordinate has the range it has without the third point. -/
theorem markedTarget_south :
    (markedSphereCurve.insertion.coord
        (Sum.inl (southPoint 0 {equatorPoint} markedRay))).target =
      ((sphereCurve markedRay).insertion.coord (Sum.inl (southPoint 0 ∅ markedRay))).target :=
  congrArg (fun e : OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ =>
    e.target) (markedCoord_south.trans (sphereCoord_south markedRay).symm)

/-- Radius three quarters leaves the third point out of the discs. -/
theorem markedPoint_notMem {i : PointIndex (markedPoleSphere 0 {equatorPoint} markedRay) 0}
    (hp : i ≠ Sum.inl (northPoint 0 {equatorPoint} markedRay))
    (hq : i ≠ Sum.inl (southPoint 0 {equatorPoint} markedRay)) :
    markedSphereCurve.point i ∉
      preimageAt markedRay (Sum.inl (northPoint 0 ∅ markedRay)) (closedBall 0 (3 / 4)) ∪
        preimageAt markedRay (Sum.inl (southPoint 0 ∅ markedRay)) (closedBall 0 (3 / 4)) := by
  rcases i with p | i
  · rcases marked_points_cases p with rfl | rfl | rfl
    · exact absurd rfl hp
    · exact absurd rfl hq
    · exact (isPlumbingRadius markedRay).2.2.2.2 (Sum.inr 0) Sum.inr_ne_inl Sum.inr_ne_inl
  · exact i.elim0

/-- The coordinates at the middle agree exactly for `a = 1`. -/
theorem markedCurve_coord_iff {a : ℝ} (ha : 0 < a) :
    (∀ (y : (markedTorusWith {midPoint} markedRay').points)
      (x : (markedPoleSphere 0 {equatorPoint} markedRay).points), collapse y.1 = x.1 →
        (markedTorusCurve a ha).coord (Sum.inl y) =ᶠ[𝓝 y.1]
          markedSphereCurve.coord (Sum.inl x) ∘ collapse) ↔ a = 1 := by
  refine ⟨fun h => ?_, fun h y x hyx => ?_⟩
  · have h1 := h ⟨midPoint, Finset.mem_singleton_self _⟩ equatorMarked collapse_midPoint
    change scaledChart a ha =ᶠ[𝓝 midPoint] ⇑(markedCoord (Sum.inl equatorMarked)) ∘ collapse at h1
    rw [markedCoord_equator] at h1
    exact (scaledChart_eventuallyEq_iff ha).1 h1
  · obtain ⟨y, hy⟩ := y
    obtain rfl := Finset.mem_singleton.1 hy
    obtain rfl : x = equatorMarked := Subtype.ext (hyx.symm.trans collapse_midPoint)
    show scaledChart a ha =ᶠ[𝓝 midPoint] ⇑(markedCoord (Sum.inl equatorMarked)) ∘ collapse
    rw [markedCoord_equator]
    exact (scaledChart_eventuallyEq_iff ha).2 h

end FarTopology.PlumbedTorus

end
