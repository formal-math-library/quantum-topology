import Canon.Other.Proofs.Lemmas.Analysis.HalfPlaneGreen
import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Circle-valued maps on a compact oriented surface with boundary

No smooth map from a compact oriented surface with boundary to the circle is injective on a
non-empty boundary. If it were, squashing the circle about one value would make the closed form
`a db - b da` integrate to `± 2π` along the boundary, against Green's formula in the charts.
-/

noncomputable section

open Module Set Filter MeasureTheory
open scoped Manifold Topology ContDiff

namespace Canon.SurfaceBoundary

open HalfPlaneGreen

/-- The model space of a surface with boundary. -/
abbrev HalfPlane : Type := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)

/-- The model vector space of a surface with boundary. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)

/-- The coordinates of the model vector space. -/
def planeEquiv : Plane ≃L[ℝ] ℝ × ℝ :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).prodCongr
    ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ))

theorem planeEquiv_snd (v : Plane) : (planeEquiv v).2 = v.2 0 := rfl

theorem range_model : range (((𝓡 1).prod
    (𝓡∂ 1)) : HalfPlane → Plane) = planeEquiv ⁻¹' {p | 0 ≤ p.2} := by
  rw [modelWithCorners_prod_coe]
  show range (Prod.map (𝓡 1) (𝓡∂ 1)) = _
  rw [range_prodMap, (𝓡 1).range_eq_univ, range_modelWithCornersEuclideanHalfSpace]
  ext v
  simp [planeEquiv_snd]

theorem interior_range_model :
    interior (range (((𝓡 1).prod (𝓡∂ 1)) : HalfPlane → Plane)) = planeEquiv ⁻¹' {p | 0 < p.2} := by
  have h : interior {p : ℝ × ℝ | 0 ≤ p.2} = {p | 0 < p.2} := by
    rw [show {p : ℝ × ℝ | 0 ≤ p.2} = Prod.snd ⁻¹' Ici 0 from rfl,
      ← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd, interior_Ici]
    rfl
  rw [range_model, ← h]
  exact (planeEquiv.toHomeomorph.preimage_interior _).symm

variable {F : Type*} [TopologicalSpace F] [ChartedSpace HalfPlane F]

/-- The coordinates of a point in the chart at `x`. -/
def coord (x z : F) : ℝ × ℝ := planeEquiv (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x z)

/-- The point with given coordinates in the chart at `x`. -/
def param (x : F) (p : ℝ × ℝ) : F := (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x).symm (planeEquiv.symm p)

/-- The range of the coordinates in the chart at `x`. -/
def target (x : F) : Set (ℝ × ℝ) := planeEquiv.symm ⁻¹' (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x).target

theorem coord_mem_target {x z : F} (hz : z ∈ (chartAt HalfPlane x).source) :
    coord x z ∈ target x := by
  show planeEquiv.symm (planeEquiv (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x z)) ∈ (extChartAt ((𝓡 1).prod
      (𝓡∂ 1)) x).target
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x).map_source (by rwa [extChartAt_source])

theorem param_coord {x z : F} (hz : z ∈ (chartAt HalfPlane x).source) :
    param x (coord x z) = z := by
  show (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x).symm (planeEquiv.symm (planeEquiv _)) = z
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x).left_inv (by rwa [extChartAt_source])

theorem param_mem_source {x : F} {p : ℝ × ℝ} (hp : p ∈ target x) :
    param x p ∈ (chartAt HalfPlane x).source := by
  rw [← extChartAt_source ((𝓡 1).prod (𝓡∂ 1))]
  exact (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x).map_target hp

theorem coord_param {x : F} {p : ℝ × ℝ} (hp : p ∈ target x) : coord x (param x p) = p := by
  show planeEquiv (extChartAt ((𝓡 1).prod (𝓡∂ 1)) x ((extChartAt ((𝓡 1).prod (𝓡∂ 1)) x).symm _)) = p
  rw [(extChartAt ((𝓡 1).prod (𝓡∂ 1)) x).right_inv hp, ContinuousLinearEquiv.apply_symm_apply]

theorem snd_nonneg {x : F} {p : ℝ × ℝ} (hp : p ∈ target x) : 0 ≤ p.2 := by
  have h := extChartAt_target_subset_range x hp
  rw [range_model] at h
  simpa using h

theorem target_mem_nhdsWithin {x : F} {p : ℝ × ℝ} (hp : p ∈ target x) :
    target x ∈ 𝓝[{q | 0 ≤ q.2}] p := by
  have ht : Tendsto planeEquiv.symm (𝓝[{q : ℝ × ℝ | 0 ≤ q.2}] p)
      (𝓝[range (((𝓡 1).prod (𝓡∂ 1)) : HalfPlane → Plane)] planeEquiv.symm p) :=
    planeEquiv.symm.continuous.continuousWithinAt.tendsto_nhdsWithin fun q hq => by
      rw [range_model]
      simpa using hq
  exact ht (extChartAt_target_mem_nhdsWithin_of_mem hp)

theorem continuousOn_param (x : F) : ContinuousOn (param x) (target x) :=
  (continuousOn_extChartAt_symm x).comp planeEquiv.symm.continuous.continuousOn fun _ h => h

theorem continuousOn_coord (x : F) :
    ContinuousOn (coord x) (chartAt HalfPlane x).source := by
  rw [← extChartAt_source ((𝓡 1).prod (𝓡∂ 1))]
  exact planeEquiv.continuous.comp_continuousOn (continuousOn_extChartAt x)

theorem isOpen_source_inter_coord (x : F) {s : Set (ℝ × ℝ)} (hs : IsOpen s) :
    IsOpen ((chartAt HalfPlane x).source ∩ coord x ⁻¹' s) :=
  isOpen_extChartAt_preimage (I := ((𝓡 1).prod (𝓡∂ 1))) x (hs.preimage planeEquiv.continuous)

theorem uniqueDiffOn_target (x : F) : UniqueDiffOn ℝ (target x) :=
  planeEquiv.symm.uniqueDiffOn_preimage_iff.2 (uniqueDiffOn_extChartAt_target x)

variable [IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ F]

theorem contDiffOn_comp_param {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {u : F → G}
    (hu : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, G) ∞ u) (x : F) : ContDiffOn ℝ ∞ (u ∘ param x)
        (target x) :=
  (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn.comp
    planeEquiv.symm.contDiff.contDiffOn fun _ h => h

/-- A point is interior exactly if its height in some, hence any, chart is positive. -/
theorem isInteriorPoint_iff {x z : F} (hz : z ∈ (chartAt HalfPlane x).source) :
    (((𝓡 1).prod (𝓡∂ 1))).IsInteriorPoint z ↔ 0 < (coord x z).2 := by
  rw [ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := ((𝓡 1).prod (𝓡∂ 1))) (n := ∞)
      (by simp)
    (chart_mem_atlas HalfPlane x) hz]
  constructor
  · intro h
    have h' := OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ h
    rw [interior_range_model] at h'
    exact h'
  · intro h
    refine OpenPartialHomeomorph.mem_interior_extend_target (chartAt HalfPlane x)
      ((chartAt HalfPlane x).map_source hz) ?_
    rw [interior_range_model]
    exact h

theorem mem_boundary_iff {x z : F} (hz : z ∈ (chartAt HalfPlane x).source) :
    z ∈ ModelWithCorners.boundary (I := ((𝓡 1).prod (𝓡∂ 1))) F ↔ (coord x z).2 = 0 := by
  show (((𝓡 1).prod (𝓡∂ 1))).IsBoundaryPoint z ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, isInteriorPoint_iff hz, not_lt]
  exact ⟨fun h => h.antisymm (snd_nonneg (coord_mem_target hz)), fun h => h.le⟩

theorem finrank_plane : finrank ℝ Plane = 2 := by simp

/-- The standard frame of the model vector space. -/
def frame : Basis (Fin (finrank ℝ Plane)) ℝ Plane :=
  ((Basis.finTwoProd ℝ).map planeEquiv.symm.toLinearEquiv).reindex (finCongr finrank_plane.symm)

variable (o : ManifoldOrientation ((𝓡 1).prod (𝓡∂ 1)) F)

open Classical in
/-- The sign of the standard frame at `x`. -/
def chartSign (x : F) : ℝ := if o.orient x = frame.orientation then 1 else -1

theorem chartSign_mul_self (x : F) : chartSign o x * chartSign o x = 1 := by
  unfold chartSign
  split_ifs <;> norm_num

theorem orient_eq (x : F) : ∃ h : chartSign o x • frame.det ≠ 0,
    o.orient x = rayOfNeZero ℝ (chartSign o x • frame.det) h := by
  by_cases h : o.orient x = frame.orientation
  · rw [show chartSign o x = 1 from if_pos h]
    simp only [one_smul]
    exact ⟨Basis.det_ne_zero frame, h⟩
  · rw [show chartSign o x = -1 from if_neg h,
      show (-1 : ℝ) • frame.det = -frame.det by ext; simp]
    refine ⟨neg_ne_zero.2 (Basis.det_ne_zero frame), ?_⟩
    rw [((o.orient x).eq_or_eq_neg frame.orientation (Fintype.card_fin _)).resolve_left h]
    exact neg_rayOfNeZero (R := ℝ) frame.det (Basis.det_ne_zero frame)

theorem det_pos_of_preservesOrientation {x y : F} {T : Plane →L[ℝ] Plane}
    (h : PreservesOrientation T.toLinearMap (o.orient x) (o.orient y)) :
    0 < chartSign o x * chartSign o y * T.det := by
  obtain ⟨hx, ex⟩ := orient_eq o x
  obtain ⟨hy, ey⟩ := orient_eq o y
  rw [ex, ey, preservesOrientation_rayOfNeZero_iff hx hy rfl frame] at h
  rw [show frameMap T.toLinearMap rfl frame = T.toLinearMap ∘ frame from rfl] at h
  simp only [AlternatingMap.smul_apply, Basis.det_comp, Basis.det_self, smul_eq_mul,
    mul_one] at h
  rw [mul_assoc]
  exact h

/-- The points whose tangent spaces are oriented as at `x` in the chart at `x`. -/
def goodNbhd (x : F) : Set F :=
  (chartAt HalfPlane x).source ∩ interior
    {y | PreservesOrientation (tangentCoordChange ((𝓡 1).prod (𝓡∂ 1)) x y y).toLinearMap
        (o.orient x) (o.orient y)}

theorem isOpen_goodNbhd (x : F) : IsOpen (goodNbhd o x) :=
  (chartAt HalfPlane x).open_source.inter isOpen_interior

theorem mem_goodNbhd (x : F) : x ∈ goodNbhd o x :=
  ⟨mem_chart_source HalfPlane x, mem_interior_iff_mem_nhds.2 (o.eventually_preserves' x)⟩

theorem det_tangentCoordChange_pos {x y z : F} (hx : z ∈ goodNbhd o x) (hy : z ∈ goodNbhd o y) :
    0 < chartSign o x * chartSign o y * (tangentCoordChange ((𝓡 1).prod (𝓡∂ 1)) x y z).det := by
  refine det_pos_of_preservesOrientation o ?_
  have hxz : PreservesOrientation (tangentCoordChange ((𝓡 1).prod (𝓡∂ 1)) x z z).toLinearMap
      (o.orient x)
      (o.orient z) :=
    interior_subset (s := {w | PreservesOrientation (tangentCoordChange ((𝓡 1).prod
        (𝓡∂ 1)) x w w).toLinearMap
      (o.orient x) (o.orient w)}) hx.2
  have hyz : PreservesOrientation (tangentCoordChange ((𝓡 1).prod (𝓡∂ 1)) y z z).toLinearMap
      (o.orient y)
      (o.orient z) :=
    interior_subset (s := {w | PreservesOrientation (tangentCoordChange ((𝓡 1).prod
        (𝓡∂ 1)) y w w).toLinearMap
      (o.orient y) (o.orient w)}) hy.2
  have h := hxz.comp (hyz.symm (B := (tangentCoordChange ((𝓡 1).prod
      (𝓡∂ 1)) z y z).toLinearMap) fun v =>
    tangentCoordChange_symm hy.1 (mem_chart_source HalfPlane z) v)
  rwa [show (tangentCoordChange ((𝓡 1).prod (𝓡∂ 1)) z y z).toLinearMap ∘ₗ (tangentCoordChange
      ((𝓡 1).prod (𝓡∂ 1)) x z z).toLinearMap
      = (tangentCoordChange ((𝓡 1).prod (𝓡∂ 1)) x y z).toLinearMap from LinearMap.ext fun v =>
    tangentCoordChange_comp (by
      simp only [mem_inter_iff, extChartAt_source]
      exact ⟨⟨hx.1, mem_chart_source HalfPlane z⟩, hy.1⟩)] at h

/-- The transition between two charts at an interior point has a derivative of the sign that the
orientation prescribes. -/
theorem exists_hasFDerivAt_transition {x y z : F} (hx : z ∈ goodNbhd o x)
    (hy : z ∈ goodNbhd o y) (hz : 0 < (coord x z).2) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (coord y ∘ param x) L (coord x z) ∧
      0 < chartSign o x * chartSign o y * L.det := by
  let T := tangentCoordChange ((𝓡 1).prod (𝓡∂ 1)) x y z
  have hT : HasFDerivAt ((extChartAt ((𝓡 1).prod (𝓡∂ 1)) y) ∘ (extChartAt ((𝓡 1).prod
      (𝓡∂ 1)) x).symm) T
      (planeEquiv.symm (coord x z)) := by
    rw [show planeEquiv.symm (coord x z) = extChartAt ((𝓡 1).prod (𝓡∂ 1)) x z from
      planeEquiv.symm_apply_apply _]
    refine (hasFDerivWithinAt_tangentCoordChange (I := ((𝓡 1).prod (𝓡∂ 1)))
      ⟨by rw [extChartAt_source]; exact hx.1, by rw [extChartAt_source]; exact hy.1⟩).hasFDerivAt ?_
    refine mem_interior_iff_mem_nhds.1 ?_
    rw [interior_range_model]
    exact hz
  refine ⟨(planeEquiv : Plane →L[ℝ] ℝ × ℝ).comp (T.comp (planeEquiv.symm : ℝ × ℝ →L[ℝ] Plane)),
    planeEquiv.hasFDerivAt.comp _ (hT.comp _ planeEquiv.symm.hasFDerivAt), ?_⟩
  have e : ((planeEquiv : Plane →L[ℝ] ℝ × ℝ).comp
      (T.comp (planeEquiv.symm : ℝ × ℝ →L[ℝ] Plane))).det = T.det :=
    LinearMap.det_conj T.toLinearMap planeEquiv.toLinearEquiv
  rw [e]
  exact det_tangentCoordChange_pos o hx hy

theorem abs_eq_of_sign {s d : ℝ} (hs : s * s = 1) (h : 0 < s * d) : |d| = s * d := by
  rcases mul_self_eq_one_iff.1 hs with rfl | rfl
  · rw [abs_of_pos (by linarith), one_mul]
  · rw [abs_of_neg (by linarith), neg_one_mul]

/-- The integral over the open part of the chart at `x` of `w` times the bracket of `u`. -/
def chartIntegral (A B u w : F → ℝ) (x : F) : ℝ :=
  ∫ p in target x ∩ {q | 0 < q.2},
    w (param x p) * circleBracket univ (A ∘ param x) (B ∘ param x) (u ∘ param x) p

theorem differentiableAt_comp_param {u : F → ℝ} (hu : ContMDiff ((𝓡 1).prod
    (𝓡∂ 1)) 𝓘(ℝ) ∞ u) {x : F}
    {p : ℝ × ℝ} (hp : p ∈ target x) (hp0 : 0 < p.2) : DifferentiableAt ℝ (u ∘ param x) p :=
  ((contDiffOn_comp_param hu x).contDiffAt
    (mem_nhds_of_pos (fun _ => target_mem_nhdsWithin) hp hp0)).differentiableAt (by simp)

/-- Where the weights live in two well-oriented charts, their integrals agree up to the signs. -/
theorem chartIntegral_transfer {A B u : F → ℝ} (hA : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ A)
    (hB : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ B) (hu : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ u)
        (w : F → ℝ) {x y : F}
    (hW : ∀ z ∉ goodNbhd o x ∩ goodNbhd o y, u =ᶠ[𝓝 z] 0 ∨ w z = 0) :
    chartSign o x * chartIntegral A B u w x = chartSign o y * chartIntegral A B u w y := by
  set W := goodNbhd o x ∩ goodNbhd o y
  have hWo : IsOpen W := (isOpen_goodNbhd o x).inter (isOpen_goodNbhd o y)
  -- only the overlap matters, in either chart
  have restrict : ∀ v : F, IsOpen (target v ∩ {q | 0 < q.2} ∩ param v ⁻¹' W) ∧
      chartIntegral A B u w v = ∫ p in target v ∩ {q | 0 < q.2} ∩ param v ⁻¹' W,
        w (param v p) * circleBracket univ (A ∘ param v) (B ∘ param v) (u ∘ param v) p := by
    intro v
    have hO := isOpen_inter_pos (T := target v) fun _ => target_mem_nhdsWithin
    refine ⟨((continuousOn_param v).mono inter_subset_left).isOpen_inter_preimage hO hWo, ?_⟩
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hO.measurableSet inter_subset_left
      fun p hp => ?_
    rcases hW _ fun h => hp.2 ⟨hp.1, h⟩ with h | h
    · have hc : ContinuousAt (param v) p := ((continuousOn_param v).continuousWithinAt
        hp.1.1).continuousAt (mem_nhds_of_pos (fun _ => target_mem_nhdsWithin) hp.1.1 hp.1.2)
      have h' : u ∘ param v =ᶠ[𝓝 p] 0 := hc.eventually h
      rw [circleBracket_eq_zero (by simpa using h') h'.self_of_nhds, mul_zero]
    · rw [h, zero_mul]
  have maps : ∀ a b : F, (∀ z ∈ W, z ∈ goodNbhd o a ∧ z ∈ goodNbhd o b) →
      ∀ p ∈ target a ∩ {q : ℝ × ℝ | 0 < q.2} ∩ param a ⁻¹' W,
        coord b (param a p) ∈ target b ∩ {q | 0 < q.2} ∩ param b ⁻¹' W ∧
          param b (coord b (param a p)) = param a p := by
    intro a b hab p hp
    have hb := (hab _ hp.2).2.1
    have hi : 0 < (coord b (param a p)).2 := by
      rw [← isInteriorPoint_iff hb, isInteriorPoint_iff (param_mem_source hp.1.1),
        coord_param hp.1.1]
      exact hp.1.2
    refine ⟨⟨⟨coord_mem_target hb, hi⟩, ?_⟩, param_coord hb⟩
    show param b (coord b (param a p)) ∈ W
    rw [param_coord hb]
    exact hp.2
  obtain ⟨hSo, hSx⟩ := restrict x
  obtain ⟨-, hSy⟩ := restrict y
  set S := target x ∩ {q : ℝ × ℝ | 0 < q.2} ∩ param x ⁻¹' W with hS
  have hxy : ∀ z ∈ W, z ∈ goodNbhd o x ∧ z ∈ goodNbhd o y := fun z h => h
  have hyx : ∀ z ∈ W, z ∈ goodNbhd o y ∧ z ∈ goodNbhd o x := fun z h => ⟨h.2, h.1⟩
  have himage : (coord y ∘ param x) '' S = target y ∩ {q | 0 < q.2} ∩ param y ⁻¹' W := by
    refine Subset.antisymm (image_subset_iff.2 fun p hp => (maps x y hxy p hp).1) fun q hq =>
      ⟨coord x (param y q), (maps y x hyx q hq).1, ?_⟩
    show coord y (param x (coord x (param y q))) = q
    rw [(maps y x hyx q hq).2, coord_param hq.1.1]
  have hinj : InjOn (coord y ∘ param x) S := fun p hp q hq e => by
    have e' : param x p = param x q := by
      rw [← (maps x y hxy p hp).2, ← (maps x y hxy q hq).2]
      exact congrArg (param y) e
    rw [← coord_param hp.1.1, ← coord_param hq.1.1, e']
  choose! L hL hLdet using fun p (hp : p ∈ S) => exists_hasFDerivAt_transition o
    (x := x) (y := y) (z := param x p) hp.2.1 hp.2.2
    (show 0 < (coord x (param x p)).2 by rw [coord_param hp.1.1]; exact hp.1.2)
  have hL' : ∀ p ∈ S, HasFDerivAt (coord y ∘ param x) (L p) p := fun p hp => by
    have h := hL p hp
    rwa [coord_param hp.1.1] at h
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  rw [hSx, hSy, ← himage, integral_image_eq_integral_abs_det_fderiv_smul volume hSo.measurableSet
    (fun p hp => (hL' p hp).hasFDerivWithinAt) hinj]
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun hSo.measurableSet fun p hp => ?_
  have hs : chartSign o x * chartSign o y * (chartSign o x * chartSign o y) = 1 := by
    rw [mul_mul_mul_comm, chartSign_mul_self, chartSign_mul_self, one_mul]
  obtain ⟨hp', hpe⟩ := maps x y hxy p hp
  have hd : ∀ {v : F → ℝ}, ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ v →
      DifferentiableAt ℝ (v ∘ param y) (coord y (param x p)) := fun hv =>
    differentiableAt_comp_param hv hp'.1.1 hp'.1.2
  have hev : ∀ v : F → ℝ, v ∘ param x =ᶠ[𝓝 p] (v ∘ param y) ∘ (coord y ∘ param x) := fun v => by
    filter_upwards [hSo.mem_nhds hp] with q hq
    exact (congrArg v (maps x y hxy q hq).2).symm
  have hb : circleBracket univ (A ∘ param x) (B ∘ param x) (u ∘ param x) p = (L p).det *
      circleBracket univ (A ∘ param y) (B ∘ param y) (u ∘ param y) (coord y (param x p)) := by
    have h := circleBracket_univ_comp (hL' p hp) (hd hA) (hd hB) (hd hu)
    rw [show (coord y ∘ param x) p = coord y (param x p) from rfl] at h
    rw [← h]
    simp only [circleBracket, fderivWithin_univ, (hev _).fderiv_eq]
    rw [(hev A).self_of_nhds, (hev B).self_of_nhds]
  show chartSign o x * (w (param x p) * _) = chartSign o y * (|(L p).det| • (w (param y _) * _))
  rw [show (coord y ∘ param x) p = coord y (param x p) from rfl, hpe, hb,
    abs_eq_of_sign hs (hLdet p hp), smul_eq_mul]
  linear_combination -(chartSign o x * (L p).det * w (param x p) *
    circleBracket univ (A ∘ param y) (B ∘ param y) (u ∘ param y) (coord y (param x p))) *
      chartSign_mul_self o y

variable [CompactSpace F]

/-- The weights of a partition of unity, each in a well-oriented chart, have signed boundary
integrals that add up to zero. -/
theorem sum_chartSign_mul_integral_eq_zero [T2Space F] {ι : Type*} [Fintype ι] (c : ι → F)
    (ρ : ι → F → ℝ) (hρ : ∀ i, ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ (ρ i))
    (hsupp : ∀ i, tsupport (ρ i) ⊆ goodNbhd o (c i)) (hsum : ∀ z, ∑ i, ρ i z = 1)
    {A B : F → ℝ} (hA : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ A) (hB : ContMDiff ((𝓡 1).prod
        (𝓡∂ 1)) 𝓘(ℝ) ∞ B)
    (hAB : ∀ z, A z ^ 2 + B z ^ 2 = 1) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ i, coord (c i) '' tsupport (ρ i) ⊆ Ioo (-R) R ×ˢ Iio R) :
    ∑ i, chartSign o (c i) * ∫ t in (-R)..R, (target (c i)).indicator
      (circleForm (target (c i)) (A ∘ param (c i)) (B ∘ param (c i)) (ρ i ∘ param (c i)) (1, 0))
      (t, 0) = 0 := by
  have hK : ∀ i, IsCompact (coord (c i) '' tsupport (ρ i)) := fun i =>
    (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((continuousOn_coord _).mono fun z hz => (hsupp i hz).1)
  have hKT : ∀ i, coord (c i) '' tsupport (ρ i) ⊆ target (c i) := fun i => by
    rintro _ ⟨z, hz, rfl⟩
    exact coord_mem_target (hsupp i hz).1
  have h0 : ∀ i, ∀ p ∈ target (c i), p ∉ coord (c i) '' tsupport (ρ i) →
      (ρ i ∘ param (c i)) p = 0 := fun i p hp hpK => by
    by_contra h
    exact hpK ⟨param (c i) p, subset_tsupport _ h, coord_param hp⟩
  have hgreen : ∀ i, (∫ t in (-R)..R, (target (c i)).indicator
      (circleForm (target (c i)) (A ∘ param (c i)) (B ∘ param (c i)) (ρ i ∘ param (c i)) (1, 0))
      (t, 0)) = ∫ p in target (c i) ∩ {q | 0 < q.2},
        circleBracket univ (A ∘ param (c i)) (B ∘ param (c i)) (ρ i ∘ param (c i)) p := fun i =>
    (integral_circleBracket (fun _ => target_mem_nhdsWithin) (uniqueDiffOn_target _) (hK i)
      (hKT i) (contDiffOn_comp_param hA _) (contDiffOn_comp_param hB _)
      (contDiffOn_comp_param (hρ i) _) (h0 i) (fun p _ => hAB _) (hR i) hR0).symm
  have hint : ∀ i j, IntegrableOn (fun p => ρ j (param (c i) p) *
      circleBracket univ (A ∘ param (c i)) (B ∘ param (c i)) (ρ i ∘ param (c i)) p)
      (target (c i) ∩ {q | 0 < q.2}) := fun i j =>
    integrableOn_mul_circleBracket (fun _ => target_mem_nhdsWithin) (uniqueDiffOn_target _) (hK i)
      (hKT i) (contDiffOn_comp_param hA _) (contDiffOn_comp_param hB _)
      (contDiffOn_comp_param (hρ i) _) ((hρ j).continuous.comp_continuousOn (continuousOn_param _))
      (h0 i)
  have hW : ∀ i j, ∀ z ∉ goodNbhd o (c i) ∩ goodNbhd o (c j),
      ρ i =ᶠ[𝓝 z] 0 ∨ ρ j z = 0 := fun i j z hz => by
    by_cases hi : z ∈ tsupport (ρ i)
    · exact Or.inr (by_contra fun h => hz ⟨hsupp i hi, hsupp j (subset_tsupport _ h)⟩)
    · exact Or.inl (notMem_tsupport_iff_eventuallyEq.1 hi)
  have hint' : ∀ j i, IntegrableOn (fun p => ρ j (param (c j) p) *
      circleBracket univ (A ∘ param (c j)) (B ∘ param (c j)) (ρ i ∘ param (c j)) p)
      (target (c j) ∩ {q | 0 < q.2}) := fun j i => by
    have hO := isOpen_inter_pos (T := target (c j)) fun _ => target_mem_nhdsWithin
    have hBc := continuousOn_circleBracket (uniqueDiffOn_target (c j))
      (contDiffOn_comp_param hA _) (contDiffOn_comp_param hB _) (contDiffOn_comp_param (hρ i) _)
    have h1 : IntegrableOn (fun p => (ρ j ∘ param (c j)) p * circleBracket (target (c j))
        (A ∘ param (c j)) (B ∘ param (c j)) (ρ i ∘ param (c j)) p)
        (target (c j) ∩ {q | 0 < q.2}) :=
      ((((hρ j).continuous.comp_continuousOn (continuousOn_param _)).mul hBc).mono
        (hKT j)).integrableOn_compact (hK j) |>.of_forall_sdiff_eq_zero hO.measurableSet
          fun p hp => by
            have h := h0 j p hp.1.1 hp.2
            simp [Function.comp_apply] at h
            simp [h]
    exact h1.congr_fun (fun p hp => congrArg (ρ j (param (c j) p) * ·)
      (circleBracket_congr_nhds (mem_nhds_of_pos (fun _ => target_mem_nhdsWithin) hp.1 hp.2) _ _ _))
      hO.measurableSet
  calc _ = ∑ i, chartSign o (c i) * ∑ j, chartIntegral A B (ρ i) (ρ j) (c i) :=
        Finset.sum_congr rfl fun i _ => by
          rw [hgreen i]
          simp only [chartIntegral]
          rw [← integral_finsetSum _ fun j _ => hint i j]
          refine congrArg _ (setIntegral_congr_fun
            (isOpen_inter_pos fun _ => target_mem_nhdsWithin).measurableSet fun p _ => ?_)
          rw [← Finset.sum_mul, hsum, one_mul]
    _ = ∑ j, ∑ i, chartSign o (c j) * chartIntegral A B (ρ i) (ρ j) (c j) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
          chartIntegral_transfer o hA hB (hρ i) _ (hW i j)
    _ = 0 := Finset.sum_eq_zero fun j _ => by
        simp only [chartIntegral]
        rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ => hint' j i]
        have hz : ∀ p ∈ target (c j) ∩ {q : ℝ × ℝ | 0 < q.2}, ∑ i, ρ j (param (c j) p) *
            circleBracket univ (A ∘ param (c j)) (B ∘ param (c j)) (ρ i ∘ param (c j)) p = 0 := by
          intro p hp
          have hd : ∀ e, ∑ i, fderiv ℝ (ρ i ∘ param (c j)) p e = 0 := fun e => by
            have h := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
              (differentiableAt_comp_param (hρ i) hp.1 hp.2).hasFDerivAt).unique
                ((hasFDerivAt_const (1 : ℝ) p).congr_of_eventuallyEq
                  (Eventually.of_forall fun q => hsum (param (c j) q)))
            simpa using DFunLike.congr_fun h e
          simp only [circleBracket, fderivWithin_univ, ← Finset.mul_sum, Finset.sum_sub_distrib,
            ← Finset.sum_mul, hd]
          ring
        rw [setIntegral_eq_zero_of_forall_eq_zero hz, mul_zero]

/-- The height of a point of the circle, squashed to an angle. -/
def squashAngle (δ s : ℝ) : ℝ := Real.pi * (2 * Real.smoothTransition ((s + δ) / (2 * δ)) - 1)

open Classical in
/-- The circle with everything outside a short arc about `1` squashed to `-1`. -/
def squash (δ : ℝ) (u : ℂ) : ℂ :=
  if 0 < u.re then Complex.exp ((squashAngle δ u.im : ℝ) * Complex.I) else -1

theorem squashAngle_eq {δ s : ℝ} (hδ : 0 < δ) :
    (δ ≤ s → squashAngle δ s = Real.pi) ∧ (s ≤ -δ → squashAngle δ s = -Real.pi) := by
  constructor <;> intro h
  · rw [squashAngle, Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by linarith)]; linarith)]
    ring
  · rw [squashAngle, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    ring

theorem squash_eq_neg_one {δ : ℝ} (hδ : 0 < δ) {u : ℂ} (h : u.re ≤ 0 ∨ δ ≤ |u.im|) :
    squash δ u = -1 := by
  by_cases hu : 0 < u.re
  · rw [squash, if_pos hu]
    rcases le_abs.1 (h.resolve_left hu.not_ge) with h' | h'
    · rw [(squashAngle_eq hδ).1 h', Complex.exp_pi_mul_I]
    · rw [(squashAngle_eq hδ).2 (by linarith), Complex.ofReal_neg, neg_mul, Complex.exp_neg,
        Complex.exp_pi_mul_I]
      norm_num
  · rw [squash, if_neg hu]

theorem norm_squash (δ : ℝ) (u : ℂ) : ‖squash δ u‖ = 1 := by
  unfold squash
  split_ifs
  · exact Complex.norm_exp_ofReal_mul_I _
  · simp

theorem contDiff_squashAngle (δ : ℝ) : ContDiff ℝ ∞ (squashAngle δ) :=
  contDiff_const.mul ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const _))).sub contDiff_const)

theorem contDiffAt_squash {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {u : ℂ} (hu : ‖u‖ = 1) :
    ContDiffAt ℝ ∞ (squash δ) u := by
  have hsq : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
  by_cases h : 0 < u.re
  · refine ContDiffAt.congr_of_eventuallyEq ?_ ((isOpen_lt continuous_const
      Complex.continuous_re).eventually_mem h |>.mono fun w hw => if_pos hw)
    exact ((Complex.contDiff_exp (𝕜 := ℂ) |>.restrict_scalars ℝ).comp
      ((Complex.ofRealCLM.contDiff.comp
        ((contDiff_squashAngle δ).comp Complex.imCLM.contDiff)).mul contDiff_const)).contDiffAt
  · refine (contDiffAt_const (c := (-1 : ℂ))).congr_of_eventuallyEq ?_
    have hmem : u ∈ {w : ℂ | w.re < 0} ∪ {w | δ < |w.im|} := by
      rcases (not_lt.1 h).lt_or_eq with h' | h'
      · exact Or.inl h'
      · refine Or.inr (hδ1.trans_le ?_)
        rw [h', mul_zero, zero_add] at hsq
        rcases mul_self_eq_one_iff.1 hsq with e | e <;> simp [e]
    filter_upwards [((isOpen_lt Complex.continuous_re continuous_const).union (isOpen_lt
      continuous_const Complex.continuous_im.abs)).mem_nhds hmem] with w hw
    exact squash_eq_neg_one hδ (hw.imp le_of_lt le_of_lt)

variable {A B : F → ℝ} (hA : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ A) (hB : ContMDiff ((𝓡 1).prod
    (𝓡∂ 1)) 𝓘(ℝ) ∞ B)

omit [CompactSpace F] in
theorem hasDerivAt_line {u : F → ℝ} (hu : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ u) {x : F} {t : ℝ}
    (ht : (t, (0 : ℝ)) ∈ target x) :
    HasDerivAt (fun s : ℝ => u (param x (s, 0)))
      (fderivWithin ℝ (u ∘ param x) (target x) (t, 0) (1, 0)) t := by
  have hnhds : ∀ᶠ s in 𝓝 t, (s, (0 : ℝ)) ∈ target x := by
    have hc : ContinuousWithinAt (fun s : ℝ => (s, (0 : ℝ))) univ t :=
      (continuous_id.prodMk continuous_const).continuousWithinAt
    have := hc.tendsto_nhdsWithin (t := {q : ℝ × ℝ | 0 ≤ q.2}) (fun s _ => le_refl (0 : ℝ))
      (target_mem_nhdsWithin ht)
    rwa [nhdsWithin_univ] at this
  exact (((contDiffOn_comp_param hu x).differentiableOn (by simp) _
    ht).hasFDerivWithinAt.comp_hasDerivWithinAt
    (s := {s | (s, (0 : ℝ)) ∈ target x}) t ((hasDerivAt_id t).prodMk
      (hasDerivAt_const t (0 : ℝ))).hasDerivWithinAt fun _ h => h).hasDerivAt hnhds

include hA hB in
omit [CompactSpace F] in
/-- Along an edge on which `(A, B)` runs like `(cos θ, sin θ)` the form is `r θ'`. -/
theorem circleForm_eq_mul_deriv {ρ : F → ℝ} {x : F} {t : ℝ} {θ : ℝ → ℝ} {d : ℝ}
    (ht : (t, (0 : ℝ)) ∈ target x) (hθ : HasDerivAt θ d t)
    (hθA : ∀ᶠ s in 𝓝 t, A (param x (s, 0)) = Real.cos (θ s))
    (hθB : ∀ᶠ s in 𝓝 t, B (param x (s, 0)) = Real.sin (θ s)) :
    circleForm (target x) (A ∘ param x) (B ∘ param x) (ρ ∘ param x) (1, 0) (t, 0) =
      ρ (param x (t, 0)) * d := by
  have ea := (hasDerivAt_line hA ht).unique (hθ.cos.congr_of_eventuallyEq hθA)
  have eb := (hasDerivAt_line hB ht).unique (hθ.sin.congr_of_eventuallyEq hθB)
  simp only [circleForm, Function.comp_apply, ea, eb, hθA.self_of_nhds, hθB.self_of_nhds]
  linear_combination ρ (param x (t, 0)) * d * Real.cos_sq_add_sin_sq (θ t)

include hA hB in
omit [CompactSpace F] in
/-- The form vanishes on an edge near which `(A, B)` is constant. -/
theorem circleForm_eq_zero_of_eventually {ρ : F → ℝ} {x : F} {t : ℝ}
    (ht : (t, (0 : ℝ)) ∈ target x)
    (h : ∀ᶠ s in 𝓝 t, A (param x (s, 0)) = -1 ∧ B (param x (s, 0)) = 0) :
    circleForm (target x) (A ∘ param x) (B ∘ param x) (ρ ∘ param x) (1, 0) (t, 0) = 0 := by
  rw [circleForm_eq_mul_deriv hA hB ht (hasDerivAt_const t Real.pi)
    (h.mono fun s hs => by rw [hs.1, Real.cos_pi]) (h.mono fun s hs => by rw [hs.2, Real.sin_pi]),
    mul_zero]

include o in
/-- **No smooth map of a compact oriented surface to the circle is injective on a non-empty
boundary**: such a map would have degree `±1` there. -/
theorem not_injOn_boundary [T2Space F] {u₀ : F → ℂ} (hu₀ : ContMDiff ((𝓡 1).prod
    (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ u₀)
    (hnorm₀ : ∀ z, ‖u₀ z‖ = 1) {z₀ : F} (hz₀ : z₀ ∈ ModelWithCorners.boundary (I := ((𝓡 1).prod
        (𝓡∂ 1))) F) :
    ¬ InjOn u₀ (ModelWithCorners.boundary (I := ((𝓡 1).prod (𝓡∂ 1))) F) := by
  intro hinj₀
  set bd := ModelWithCorners.boundary (I := ((𝓡 1).prod (𝓡∂ 1))) F
  let u : F → ℂ := fun z => u₀ z * (starRingEnd ℂ) (u₀ z₀)
  have hu : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ u :=
    (contDiff_id.mul contDiff_const).comp_contMDiff hu₀
  have hnorm : ∀ z, ‖u z‖ = 1 := fun z => by simp [u, hnorm₀]
  have hu1 : u z₀ = 1 := by
    simp only [u, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm₀]
    simp
  have hinj : InjOn u bd := fun a ha b hb e => hinj₀ ha hb <| mul_right_cancel₀
    (b := (starRingEnd ℂ) (u₀ z₀)) (fun h => by simpa [hnorm₀] using congrArg norm h) e
  have huc : Continuous u := hu.continuous
  -- a box about `z₀`
  set t₀ := (coord z₀ z₀).1
  have hsrc := mem_chart_source HalfPlane z₀
  have hp₀ : coord z₀ z₀ = (t₀, 0) := Prod.ext rfl ((mem_boundary_iff hsrc).1 hz₀)
  have hT₀ : (t₀, (0 : ℝ)) ∈ target z₀ := hp₀ ▸ coord_mem_target hsrc
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, Metric.ball (t₀, (0 : ℝ)) ε ∩ {q | 0 ≤ q.2} ⊆
      target z₀ ∩ param z₀ ⁻¹' (goodNbhd o z₀ ∩ {z | 0 < (u z).re}) := by
    refine Metric.mem_nhdsWithin_iff.1 (inter_mem (target_mem_nhdsWithin hT₀) ?_)
    refine ((continuousOn_param z₀ _ hT₀).mono_of_mem_nhdsWithin (target_mem_nhdsWithin hT₀)
      ).preimage_mem_nhdsWithin (((isOpen_goodNbhd o z₀).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp huc))).mem_nhds ?_)
    rw [← hp₀, param_coord hsrc]
    exact ⟨mem_goodNbhd o z₀, by simp [hu1]⟩
  set r := ε / 2 with hrε
  set box : Set (ℝ × ℝ) := Icc (t₀ - r) (t₀ + r) ×ˢ Icc 0 r
  have hbox : box ⊆ target z₀ ∩ param z₀ ⁻¹' (goodNbhd o z₀ ∩ {z | 0 < (u z).re}) := by
    rintro ⟨s, v⟩ ⟨hs, hv⟩
    refine hball ⟨?_, hv.1⟩
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp only at hs hv ⊢
    exact max_lt (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  set N := param z₀ '' box with hN_def
  have hN : IsClosed N := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    ((continuousOn_param z₀).mono fun p hp => (hbox hp).1)).isClosed
  set V := (chartAt HalfPlane z₀).source ∩ coord z₀ ⁻¹' (Ioo (t₀ - r) (t₀ + r) ×ˢ Iio r)
  have hV : IsOpen V := isOpen_source_inter_coord z₀ (isOpen_Ioo.prod isOpen_Iio)
  have hVN : V ⊆ N := fun z hz => ⟨coord z₀ z, ⟨Ioo_subset_Icc_self hz.2.1,
    snd_nonneg (coord_mem_target hz.1), hz.2.2.le⟩, param_coord hz.1⟩
  have hz₀V : z₀ ∈ V := ⟨hsrc, by
    show coord z₀ z₀ ∈ Ioo (t₀ - r) (t₀ + r) ×ˢ Iio r
    rw [hp₀]
    exact ⟨⟨by linarith, by linarith⟩, show (0 : ℝ) < r by positivity⟩⟩
  -- the arc on which the squashed map moves
  have hbdc : IsCompact (u '' (bd \ V)) :=
    (((ModelWithCorners.isClosed_boundary (I := ((𝓡 1).prod (𝓡∂ 1))) (n := ∞)
        (by simp)).sdiff hV).isCompact).image
      huc
  have h1 : (1 : ℂ) ∈ (u '' (bd \ V))ᶜ := by
    rintro ⟨z, hz, he⟩
    exact hz.2 (hinj hz.1 hz₀ (he.trans hu1.symm) ▸ hz₀V)
  obtain ⟨c, hc, hcball⟩ := Metric.isOpen_iff.1 hbdc.isClosed.isOpen_compl 1 h1
  set δ := min (c / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hout : ∀ z ∈ bd, z ∉ V → (u z).re ≤ 0 ∨ δ ≤ |(u z).im| := fun z hz hzV => by
    rcases le_or_gt (u z).re 0 with h | h
    · exact Or.inl h
    refine Or.inr ((min_le_left _ _).trans ?_)
    have hd : c ≤ ‖u z - 1‖ := not_lt.1 fun h' =>
      hcball (mem_ball_iff_norm.2 h') ⟨z, ⟨hz, hzV⟩, rfl⟩
    have hsq : (u z).re * (u z).re + (u z).im * (u z).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm, one_pow]
    have hd2 : ‖u z - 1‖ ^ 2 = 2 * (1 - (u z).re) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      linear_combination hsq
    have hc2 : c * c ≤ 2 * (1 - (u z).re) := hd2 ▸ (by rw [sq]; gcongr)
    have hre : (u z).re ≤ 1 := by nlinarith
    have : (c / 2) ^ 2 ≤ |(u z).im| ^ 2 := by
      rw [sq_abs]
      nlinarith
    exact pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) two_ne_zero |>.1 this
  let A : F → ℝ := fun z => (squash δ (u z)).re
  let B : F → ℝ := fun z => (squash δ (u z)).im
  have hA : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ A := fun z =>
    (Complex.reCLM.contDiff.contDiffAt.comp _ (contDiffAt_squash hδ hδ1 (hnorm z))).comp_contMDiffAt
      (hu z)
  have hB : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ B := fun z =>
    (Complex.imCLM.contDiff.contDiffAt.comp _ (contDiffAt_squash hδ hδ1 (hnorm z))).comp_contMDiffAt
      (hu z)
  have hAB : ∀ z, A z ^ 2 + B z ^ 2 = 1 := fun z => by
    rw [← one_pow 2, ← norm_squash δ (u z), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  -- off the box the squashed map is constant along the edges
  have hfar : ∀ (x : F) (t : ℝ), (t, (0 : ℝ)) ∈ target x → param x (t, 0) ∉ N → ∀ ρ : F → ℝ,
      circleForm (target x) (A ∘ param x) (B ∘ param x) (ρ ∘ param x) (1, 0) (t, 0) = 0 := by
    intro x t ht hnot ρ
    refine circleForm_eq_zero_of_eventually hA hB ht ?_
    have hev := (hasFDerivAt_id (𝕜 := ℝ) t).continuousAt
    have h2 : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝 t) (𝓝[{q | 0 ≤ q.2}] (t, 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_id.prodMk continuous_const).continuousAt,
        Eventually.of_forall fun s => le_refl (0 : ℝ)⟩
    have h3 : ∀ᶠ q in 𝓝[{q : ℝ × ℝ | 0 ≤ q.2}] (t, 0), q ∈ target x ∧ param x q ∈ Nᶜ :=
      inter_mem (target_mem_nhdsWithin ht) (((continuousOn_param x _ ht).mono_of_mem_nhdsWithin
        (target_mem_nhdsWithin ht)).preimage_mem_nhdsWithin (hN.isOpen_compl.mem_nhds hnot))
    filter_upwards [h2.eventually h3] with s hs
    have hb : param x (s, 0) ∈ bd := by
      rw [mem_boundary_iff (param_mem_source hs.1), coord_param hs.1]
    have he := squash_eq_neg_one hδ (hout _ hb fun h => hs.2 (hVN h))
    simp [A, B, he]
  -- the cover
  obtain ⟨tc, htc⟩ := isCompact_univ.elim_finite_subcover (fun x : F => goodNbhd o x)
    (isOpen_goodNbhd o) fun x _ => mem_iUnion.2 ⟨x, mem_goodNbhd o x⟩
  let cen : Option tc → F := fun i => i.elim z₀ Subtype.val
  let U : Option tc → Set F := fun i => i.elim (goodNbhd o z₀) fun y => goodNbhd o y.1 \ N
  obtain ⟨ρ, hρU⟩ := SmoothPartitionOfUnity.exists_isSubordinate ((𝓡 1).prod (𝓡∂ 1)) isClosed_univ U
    (fun i => match i with
      | none => isOpen_goodNbhd o z₀
      | some y => (isOpen_goodNbhd o y.1).sdiff hN)
    (fun z _ => by
      by_cases hz : z ∈ N
      · obtain ⟨p, hp, rfl⟩ := hz
        exact mem_iUnion.2 ⟨none, (hbox hp).2.1⟩
      · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (htc (mem_univ z))
        exact mem_iUnion.2 ⟨some ⟨y, hy⟩, hzy, hz⟩)
  have hsupp : ∀ i, tsupport (ρ i) ⊆ goodNbhd o (cen i) := fun i => match i with
    | none => hρU none
    | some y => (hρU (some y)).trans sdiff_subset
  have hsum : ∀ z, ∑ i, ρ i z = 1 := fun z => by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ z)
  have hoff : ∀ y z, z ∈ N → ρ (some y) z = 0 := fun y z hz =>
    by_contra fun h => (hρU (some y) (subset_tsupport _ h)).2 hz
  obtain ⟨R₁, hR₁⟩ := ((isCompact_iUnion fun i =>
    (isClosed_tsupport _).isCompact.image_of_continuousOn
    ((continuousOn_coord (cen i)).mono fun z hz => (hsupp i hz).1)).union
      (isCompact_Icc.prod isCompact_Icc (s := Icc (t₀ - r) (t₀ + r)) (t := Icc (0 : ℝ) r))
    ).isBounded.subset_ball (0 : ℝ × ℝ)
  set R := max R₁ 1
  have hR0 : 0 < R := lt_max_of_lt_right one_pos
  have hsub : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) R₁, p ∈ Ioo (-R) R ×ˢ Iio R := fun p hp => by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_lt, abs_lt] at hp
    have := le_max_left R₁ 1
    exact ⟨⟨by linarith, by linarith⟩, show p.2 < R by linarith⟩
  have key := sum_chartSign_mul_integral_eq_zero o cen (fun i => ρ i) (fun i => (ρ i).contMDiff)
    hsupp hsum hA hB hAB hR0 fun i p hp => hsub p (hR₁ (Or.inl (mem_iUnion.2 ⟨i, hp⟩)))
  rw [Fintype.sum_option] at key
  have hsome : ∀ y : tc, (∫ t in (-R)..R, (target (cen (some y))).indicator
      (circleForm (target (cen (some y))) (A ∘ param (cen (some y))) (B ∘ param (cen (some y)))
        (ρ (some y) ∘ param (cen (some y))) (1, 0)) (t, 0)) = 0 := fun y => by
    refine intervalIntegral.integral_zero_ae ?_
    filter_upwards with t _
    by_cases ht : (t, (0 : ℝ)) ∈ target (cen (some y))
    · rw [indicator_of_mem ht]
      by_cases hz : param (cen (some y)) (t, 0) ∈ N
      · simp [circleForm, hoff y _ hz]
      · exact hfar _ t ht hz _
    · rw [indicator_of_notMem ht]
  simp only [hsome, mul_zero, Finset.sum_const_zero, add_zero, mul_eq_zero] at key
  replace key := key.resolve_left fun h => by simpa [h] using chartSign_mul_self o (cen none)
  -- the edge through `z₀`
  set f : ℝ → ℝ := fun t => (target z₀).indicator
    (circleForm (target z₀) (A ∘ param z₀) (B ∘ param z₀) (ρ none ∘ param z₀) (1, 0)) (t, 0)
  change ∫ t in (-R)..R, f t = 0 at key
  have hf : Continuous f := by
    have h := continuousOn_indicator_of_eq_zero (T := target z₀)
      (K := coord z₀ '' tsupport (ρ none)) (fun _ => target_mem_nhdsWithin)
      ((isClosed_tsupport _).isCompact.image_of_continuousOn
        ((continuousOn_coord z₀).mono fun z hz => (hsupp none hz).1))
      (by rintro _ ⟨z, hz, rfl⟩; exact coord_mem_target (hsupp none hz).1)
      (φ := circleForm (target z₀) (A ∘ param z₀) (B ∘ param z₀) (ρ none ∘ param z₀) (1, 0))
      ((((ρ none).contMDiff.continuous.comp_continuousOn (continuousOn_param z₀))).mul
        (((hA.continuous.comp_continuousOn (continuousOn_param z₀)).mul
          (((contDiffOn_comp_param hB z₀).continuousOn_fderivWithin (uniqueDiffOn_target z₀)
            (by simp)).clm_apply continuousOn_const)).sub
          ((hB.continuous.comp_continuousOn (continuousOn_param z₀)).mul
          (((contDiffOn_comp_param hA z₀).continuousOn_fderivWithin (uniqueDiffOn_target z₀)
            (by simp)).clm_apply continuousOn_const))))
      (fun p hp hpK => by
        have : ρ none (param z₀ p) = 0 := by_contra fun h =>
          hpK ⟨param z₀ p, subset_tsupport _ h, coord_param hp⟩
        simp [circleForm, this])
    exact h.comp_continuous (continuous_id.prodMk continuous_const) fun _ => le_refl (0 : ℝ)
  have hfout : ∀ t, t ∉ Icc (t₀ - r) (t₀ + r) → f t = 0 := fun t ht => by
    by_cases hT : (t, (0 : ℝ)) ∈ target z₀
    · show indicator _ _ _ = 0
      rw [indicator_of_mem hT]
      refine hfar z₀ t hT ?_ _
      rintro ⟨p, hp, he⟩
      have := congrArg (coord z₀) he
      rw [coord_param (hbox hp).1, coord_param hT] at this
      exact ht (show (t, (0 : ℝ)).1 ∈ _ from this ▸ hp.1)
    · exact indicator_of_notMem hT _
  set a := t₀ - r
  set b := t₀ + r
  have hr : 0 < r := by positivity
  have hline : ∀ t ∈ Icc a b, (t, (0 : ℝ)) ∈ box := fun t ht => ⟨ht, le_rfl, hr.le⟩
  let s : ℝ → ℝ := fun t => (u (param z₀ (t, 0))).im
  have hbd : ∀ t ∈ Icc a b, param z₀ (t, 0) ∈ bd := fun t ht => by
    have hT := (hbox (hline t ht)).1
    rw [mem_boundary_iff (param_mem_source hT), coord_param hT]
  have hscont : ContinuousOn s (Icc a b) := Complex.continuous_im.comp_continuousOn
    (huc.comp_continuousOn ((continuousOn_param z₀).comp
      (continuous_id.prodMk continuous_const).continuousOn fun t ht => (hbox (hline t ht)).1))
  have hsinj : InjOn s (Icc a b) := fun t ht t' ht' e => by
    have h1 : 0 < (u (param z₀ (t, 0))).re := (hbox (hline t ht)).2.2
    have h2 : 0 < (u (param z₀ (t', 0))).re := (hbox (hline t' ht')).2.2
    have hu' : u (param z₀ (t, 0)) = u (param z₀ (t', 0)) := by
      refine Complex.ext ?_ e
      have n1 := congrArg (· ^ 2) (hnorm (param z₀ (t, 0)))
      have n2 := congrArg (· ^ 2) (hnorm (param z₀ (t', 0)))
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at n1 n2
      have e' : (u (param z₀ (t, 0))).im = (u (param z₀ (t', 0))).im := e
      rw [e'] at n1
      exact (pow_left_inj₀ h1.le h2.le two_ne_zero).1 (by linear_combination n1 - n2)
    have := congrArg (coord z₀) (hinj (hbd t ht) (hbd t' ht') hu')
    rw [coord_param (hbox (hline t ht)).1, coord_param (hbox (hline t' ht')).1] at this
    exact congrArg Prod.fst this
  have hab : a < b := by simp only [a, b]; linarith
  have hs0 : s t₀ = 0 := by
    simp only [s]
    rw [← hp₀, param_coord hsrc, hu1, Complex.one_im]
  have hmid : t₀ ∈ Icc a b := ⟨by simp only [a]; linarith, by simp only [b]; linarith⟩
  have hend : ∀ t ∈ Icc a b, t = a ∨ t = b → δ ≤ |s t| := fun t ht hte => by
    refine (hout _ (hbd t ht) fun h => ?_).resolve_left (hbox (hline t ht)).2.2.not_ge
    have h' : coord z₀ (param z₀ (t, 0)) ∈ Ioo a b ×ˢ Iio r := h.2
    rw [coord_param (hbox (hline t ht)).1] at h'
    rcases hte with rfl | rfl
    · exact lt_irrefl a h'.1.1
    · exact lt_irrefl b h'.1.2
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hbI : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hjump : squashAngle δ (s b) - squashAngle δ (s a) ≠ 0 := by
    have ea := hend a haI (Or.inl rfl)
    have eb := hend b hbI (Or.inr rfl)
    have hta : a < t₀ := by simp only [a]; linarith
    have htb : t₀ < b := by simp only [b]; linarith
    rcases hscont.strictMonoOn_of_injOn_Icc' hab.le hsinj with hm | hm
    · have la := hm haI hmid hta
      have lb := hm hmid hbI htb
      rw [hs0] at la lb
      rw [abs_of_neg la] at ea
      rw [abs_of_pos lb] at eb
      rw [(squashAngle_eq hδ).1 eb, (squashAngle_eq hδ).2 (by linarith)]
      linarith [Real.pi_pos]
    · have la := hm haI hmid hta
      have lb := hm hmid hbI htb
      rw [hs0] at la lb
      rw [abs_of_pos la] at ea
      rw [abs_of_neg lb] at eb
      rw [(squashAngle_eq hδ).1 ea, (squashAngle_eq hδ).2 (by linarith)]
      linarith [Real.pi_pos]
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt (fun t => squashAngle δ (s t)) (f t) t := by
    intro t ht
    have hI := Ioo_subset_Icc_self ht
    have hT := (hbox (hline t hI)).1
    have hA' : HasDerivAt (fun v : ℝ => (u (param z₀ (v, 0))).im) _ t :=
      hasDerivAt_line (u := fun z => (u z).im) (fun z =>
        Complex.imCLM.contDiff.contDiffAt.comp_contMDiffAt (hu z)) hT
    have hθ := (((contDiff_squashAngle δ).differentiable (by simp)) (s t)).hasDerivAt.comp t hA'
    refine hθ.congr_deriv (Eq.symm ?_)
    show indicator _ _ _ = _
    rw [indicator_of_mem hT]
    have hev : ∀ᶠ v in 𝓝 t, squash δ (u (param z₀ (v, 0))) =
        Complex.exp ((squashAngle δ (s v) : ℝ) * Complex.I) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with v hv
      exact if_pos (hbox (hline v (Ioo_subset_Icc_self hv))).2.2
    rw [circleForm_eq_mul_deriv hA hB hT hθ (hev.mono fun v hv => by
        simp [A, hv, Complex.exp_ofReal_mul_I_re])
      (hev.mono fun v hv => by simp [B, hv, Complex.exp_ofReal_mul_I_im])]
    have hρ1 : ρ none (param z₀ (t, 0)) = 1 := by
      have := hsum (param z₀ (t, 0))
      rw [Fintype.sum_option, Finset.sum_eq_zero fun y _ => hoff y _ ⟨_, hline t hI, rfl⟩,
        add_zero] at this
      exact this
    rw [hρ1, one_mul]
  have haR := (hsub _ (hR₁ (Or.inr (hline a haI)))).1
  have hbR := (hsub _ (hR₁ (Or.inr (hline b hbI)))).1
  have hfi : ∀ x y : ℝ, IntervalIntegrable f volume x y := fun x y => hf.intervalIntegrable x y
  rw [← intervalIntegral.integral_add_adjacent_intervals (hfi (-R) a) (hfi a R),
    ← intervalIntegral.integral_add_adjacent_intervals (hfi a b) (hfi b R),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      ((contDiff_squashAngle δ).continuous.comp_continuousOn hscont) hderiv (hfi a b)] at key
  rw [intervalIntegral.integral_zero_ae, intervalIntegral.integral_zero_ae] at key
  · simp only [Function.comp_apply, zero_add, add_zero] at key
    exact hjump key
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton b)] with t ht htR
    rw [uIoc_of_le hbR.2.le] at htR
    exact hfout t fun h => absurd h.2 (not_le.2 htR.1)
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton a)] with t ht htR
    rw [uIoc_of_le haR.1.le] at htR
    exact hfout t fun h => ht (le_antisymm htR.2 h.1)

end Canon.SurfaceBoundary
