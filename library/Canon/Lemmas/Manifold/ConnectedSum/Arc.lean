/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.Bordism.Cobordism
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.ConnectedSum.Opposite
import Canon.Lemmas.Manifold.ConnectedSum.Sphere
import Canon.Lemmas.Manifold.IntervalsOverPoints
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Two arcs glued along their open interiors

In dimension one a ball is an open arc, and removing it from an arc leaves two half-open arcs.
This file cuts the unit interval at its midpoint and spreads the two halves over the unit
intervals over two points; two intervals cut opposite ways cover the two intervals over the two
points and meet in their open parts, where the inversion `x ↦ 1 / x` of the line, read in an
increasing and in a decreasing parametrisation of the open interval, matches them.  So the
intervals over two points are two copies of the unit interval glued along their punctured open
parts.

With the orientation of increasing parameter this describes the arc `[0, 1]` as a cobordism from
the empty manifold to the two points `S⁰` and from `S⁰` to the empty manifold, and the cylinder
over `S⁰`, which consists of two arcs and is not connected.

## Main definitions

* `IntervalsOverPoints.height`, `IntervalsOverPoints.stretch`: the parameter of a point of the
  intervals over the points of a manifold of dimension `0`, and the affine maps of the parameter.
* `IntervalsOverPoints.arcChart s`: the line as the open unit interval, increasing for `s = 1`
  and decreasing for `s = -1`.
* `IntervalsOverPoints.arcSplit a b`: the unit interval cut at its midpoint, the upper half sent
  to the interval over `a` and the lower half to the interval over `b`.
* `ClosedOrientedManifold.zeroSphere`: two points with opposite orientations.
* `ClosedOrientedManifold.Cobordism.arcOut`, `ClosedOrientedManifold.Cobordism.arcIn`: the arc
  as a cobordism from the empty manifold to the two points, and back.
* `ClosedOrientedManifold.Cobordism.zeroSphereCylinder`: the cylinder over the two points.
* `ClosedOrientedManifold.Cobordism.disjointArcs`: the two arcs side by side, a cobordism with
  the manifold and the orientation of the cylinder and other ends.

## Main statements

* `Manifold.isSmoothEmbedding_restrict_of_contMDiffOn`: a smooth partial homeomorphism with
  smooth inverse restricts to a smooth embedding of every open subset of its source.
* `IntervalsOverPoints.orientation_iff_of_height_eventuallyEq`: a map between intervals over
  points that changes the parameter by an affine function of positive slope keeps the standard
  orientation.
* `IntervalsOverPoints.isSmoothEmbedding_arcChart`, `IntervalsOverPoints.range_arcChart`: the
  arc charts are smooth embeddings of the line onto the open unit interval.
* `IntervalsOverPoints.isSmoothEmbedding_arcSplit`, `IntervalsOverPoints.arcSplit_image_union`,
  `IntervalsOverPoints.arcSplit_image_inter`, `IntervalsOverPoints.arcSplit_arcChart_inversion`,
  `IntervalsOverPoints.orientation_arcSplit_iff`: the cut arc is embedded off its midpoint, two
  arcs cut opposite ways cover the intervals over two points, meet in the image of the punctured
  open arc and are matched there by the inversion, and cutting keeps the standard orientation.
* `IntervalsOverPoints.height_lt_of_reversing`: a map of the unit interval into intervals over
  points that is a smooth embedding near a segment and reverses the standard orientation lowers
  the height along the segment.
* `ClosedOrientedManifold.Cobordism.zeroSphereCylinder.not_connectedSpace`: the cylinder over
  the two points is not connected.
* `ClosedOrientedManifold.Cobordism.disjointArcs.not_glue`: the two arcs side by side are not
  glued from the two arcs along punctured open arcs with the ends going to the ends.
-/

open scoped Manifold ContDiff Topology Real
open Set Module Manifold Fact.Manifold

noncomputable section

namespace Manifold

section Restriction

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H M'] {k : WithTop ℕ∞}

/-- A partial homeomorphism between manifolds that is smooth with a smooth inverse restricts to a
smooth embedding of every open subset of its source. -/
theorem isSmoothEmbedding_restrict_of_contMDiffOn [IsManifold I k M] [IsManifold I k M']
    (Φ : OpenPartialHomeomorph M M') (hΦ : ContMDiffOn I I k Φ Φ.source)
    (hΦ' : ContMDiffOn I I k Φ.symm Φ.target) (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) ⊆ Φ.source) : IsSmoothEmbedding I I k fun x : U => Φ x := by
  obtain ⟨F, _, _, hF⟩ := (IsSmoothEmbedding.of_opens (I := I) (n := k) U).isImmersion
  refine ⟨⟨F, inferInstance, inferInstance, fun x => ?_⟩,
    Φ.isOpenEmbedding_restrict.isEmbedding.comp (Topology.IsEmbedding.inclusion hU)⟩
  have h := hF x
  have hc : Φ.symm ≫ₕ h.codChart ∈ IsManifold.maximalAtlas I k M' := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
        (hΦ'.mono inter_subset_left) fun y hy => hy.2
    · exact hΦ.comp ((contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).mono
        inter_subset_left) fun y hy => hy.2
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    ((Φ.continuousAt (hU x.2)).comp continuousAt_subtype_val) h.equiv h.domChart
    (Φ.symm ≫ₕ h.codChart) h.mem_domChart_source
    ⟨Φ.map_source (hU x.2), by
      change Φ.symm (Φ x) ∈ h.codChart.source
      rw [Φ.left_inv (hU x.2)]
      exact h.mem_codChart_source⟩
    h.domChart_mem_maximalAtlas hc ?_
  intro z hz
  have h1 := h.writtenInCharts hz
  simp only [Function.comp_apply] at h1 ⊢
  rw [← h1]
  change I (h.codChart (Φ.symm (Φ ((h.domChart.extend I).symm z : U)))) = _
  rw [Φ.left_inv (hU ((h.domChart.extend I).symm z : U).2)]
  rfl

end Restriction

end Manifold

namespace IntervalsOverPoints

section Ends

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Y]

/-- The preferred chart of the unit interval at each of its two ends sends the end to the
origin. -/
theorem chartAt_extend_end {t : Icc (0 : ℝ) 1} (ht : t = ⊥ ∨ t = ⊤) :
    (chartAt (EuclideanHalfSpace 1) t).extend (𝓡∂ 1) t = 0 := by
  rcases ht with rfl | rfl
  · rw [Icc_chartedSpaceChartAt_of_le_top (show ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 from zero_lt_one)]
    exact IccLeftChart_extend_bot
  · rw [Icc_chartedSpaceChartAt_of_top_le le_rfl]
    exact IccRightChart_extend_top

/-- An injective map from a compact manifold of dimension `0` to the ends of the intervals over
`Y` is a smooth embedding. -/
theorem isSmoothEmbedding_of_ends [IsManifold (𝓡 0) ∞ Y] [T2Space Y] {Y' : Type*}
    [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Y'] [IsManifold (𝓡 0) ∞ Y']
    [CompactSpace Y']
    {f : Y' → Y × Icc (0 : ℝ) 1} (hf : Function.Injective f)
    (hends : ∀ y, (f y).2 = ⊥ ∨ (f y).2 = ⊤) :
    IsSmoothEmbedding (𝓡 0) ((𝓡 0).prod (𝓡∂ 1)) ∞ f := by
  have := IntervalOverPoint.subsingleton_euclidean_zero
  have hd : DiscreteTopology Y' := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) Y'
  have hfc : Continuous f := continuous_of_discreteTopology
  refine ⟨?_, (hfc.isClosedEmbedding hf).isEmbedding⟩
  refine IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun z => ?_
  refine IsImmersionAtOfComplement.mk_of_continuousAt hfc.continuousAt
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)))
    (chartAt _ z) (chartAt _ (f z)) (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _) ?_
  intro u hu
  have hz : ((chartAt (EuclideanSpace ℝ (Fin 0)) z).extend (𝓡 0)).symm u = z := by
    have h1 : ((chartAt (EuclideanSpace ℝ (Fin 0)) z).extend (𝓡 0)).symm u ∈
        (chartAt (EuclideanSpace ℝ (Fin 0)) z).source := by
      have := ((chartAt (EuclideanSpace ℝ (Fin 0)) z).extend (𝓡 0)).map_target hu
      rwa [OpenPartialHomeomorph.extend_source] at this
    exact (chartAt (EuclideanSpace ℝ (Fin 0)) z).injOn h1 (mem_chart_source _ z)
      (Subsingleton.elim _ _)
  rw [Function.comp_apply, Function.comp_apply, hz]
  exact Prod.ext (Subsingleton.elim _ _) (chartAt_extend_end (hends z))

end Ends

variable {Y Y' : Type*}

/-- The height of a point of the intervals over the points of `Y`: its parameter. -/
def height (x : Y × Icc (0 : ℝ) 1) : ℝ := x.2

/-- The map between intervals over points that sends every point into the interval over `y'` and
moves the parameter `t` to `a + c * t`, pushed back into the interval. -/
def stretch (y' : Y') (a c : ℝ) (p : Y × Icc (0 : ℝ) 1) : Y' × Icc (0 : ℝ) 1 :=
  (y', projIcc 0 1 zero_le_one (a + c * p.2))

/-- The height after a stretch, where the new parameter stays in the interval. -/
theorem height_stretch (y' : Y') {a c : ℝ} {p : Y × Icc (0 : ℝ) 1}
    (h : a + c * height p ∈ Icc (0 : ℝ) 1) : height (stretch y' a c p) = a + c * height p :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one h)

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Y']

/-- The height is smooth. -/
theorem contMDiff_height :
    ContMDiff ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (height : Y × Icc (0 : ℝ) 1 → ℝ) :=
  contMDiff_subtypeVal_Icc.comp contMDiff_snd

/-- The rate at which the height changes along a tangent vector. -/
def heightDeriv (x : Y × Icc (0 : ℝ) 1) (v : TangentSpace ((𝓡 0).prod (𝓡∂ 1)) x) : ℝ :=
  mfderiv ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) height x v

/-- The rate of change of the height, in the preferred chart. -/
theorem heightDeriv_eq (x : Y × Icc (0 : ℝ) 1) (v : TangentSpace ((𝓡 0).prod (𝓡∂ 1)) x) :
    heightDeriv x v = IntervalOverPoint.chartSign x.2 * WithLp.ofLp v.2 0 := by
  have h1 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) x.2 :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1)
      (Prod.snd : Y × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) x :=
    mdifferentiableAt_snd
  have h := mfderiv_comp x h1 h2
  rw [heightDeriv, show (height : Y × Icc (0 : ℝ) 1 → ℝ) = Subtype.val ∘ Prod.snd from rfl, h,
    mfderiv_snd]
  exact IntervalOverPoint.mfderiv_subtypeVal x.2 v.2

/-- A tangent vector is positive for the standard orientation exactly when the height increases
along it. -/
theorem orientation_eq_stdOrientation_iff_height (x : Y × Icc (0 : ℝ) 1)
    (c : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) x)) :
    c.orientation = stdOrientation x ↔ 0 < heightDeriv x (c 0) := by
  rw [heightDeriv_eq]
  exact orientation_eq_stdOrientation_iff x c

/-- A map between intervals over points that is differentiable at `x` and, near `x`, changes the
height by an affine function of positive slope keeps the standard orientation at `x`. -/
theorem orientation_iff_of_height_eventuallyEq {f : Y × Icc (0 : ℝ) 1 → Y' × Icc (0 : ℝ) 1}
    {x : Y × Icc (0 : ℝ) 1} {a c : ℝ} (hc : 0 < c)
    (hf : MDifferentiableAt ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) f x)
    (hh : (fun p => height (f p)) =ᶠ[𝓝 x] fun p => a + c * height p)
    (b : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) x))
    (b' : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) (f x)))
    (hb : ∀ i, b' i = mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) f x (b i)) :
    b.orientation = stdOrientation x ↔ b'.orientation = stdOrientation (f x) := by
  have hg : MDifferentiableAt ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) height (f x) :=
    contMDiff_height.mdifferentiableAt (by simp)
  have hg' : MDifferentiableAt ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) height x :=
    contMDiff_height.mdifferentiableAt (by simp)
  have hd : HasFDerivAt (fun r : ℝ => a + c * r) (c • ContinuousLinearMap.id ℝ ℝ) (height x) :=
    ((hasFDerivAt_id (height x)).const_smul c).const_add a
  have hk : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => a + c * r) (height x) :=
    hd.differentiableAt.mdifferentiableAt
  have h1 := mfderiv_comp x hg hf
  have h2 : mfderiv ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) (height ∘ f) x =
      mfderiv ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ((fun r : ℝ => a + c * r) ∘ height) x :=
    Filter.EventuallyEq.mfderiv_eq hh
  have h3 := mfderiv_comp x hk hg'
  rw [h2, h3, mfderiv_eq_fderiv, hd.fderiv] at h1
  have h4 : heightDeriv (f x) (mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) f x (b 0)) =
      c * heightDeriv x (b 0) :=
    (congrArg (fun L => L (b 0)) h1).symm
  rw [orientation_eq_stdOrientation_iff_height, orientation_eq_stdOrientation_iff_height, hb 0,
    h4]
  exact (mul_pos_iff_of_pos_left hc).symm

/-- A stretch is smooth on the set of points whose new parameter stays in the interval. -/
theorem contMDiffOn_stretch (y' : Y') (a c : ℝ) :
    ContMDiffOn ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) ∞ (stretch (Y := Y) y' a c)
      {p | a + c * height p ∈ Icc (0 : ℝ) 1} := by
  have hk : ContDiff ℝ ∞ fun r : ℝ => a + c * r := by fun_prop
  have hh : ContMDiff ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      fun p : Y × Icc (0 : ℝ) 1 => a + c * height p :=
    hk.comp_contMDiff contMDiff_height
  exact contMDiffOn_const.prodMk (contMDiffOn_projIcc.comp hh.contMDiffOn fun p hp => hp)

/-! ### The open arc as a ball -/

/-- The midpoint of the unit interval over the point. -/
def arcMid : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 :=
  (0, ⟨1 / 2, by norm_num, by norm_num⟩)

/-- The midpoint is the only point of height `1/2`. -/
theorem eq_arcMid_iff (p : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) :
    p = arcMid ↔ height p = 1 / 2 := by
  have := IntervalOverPoint.subsingleton_euclidean_zero
  exact ⟨fun h => h ▸ rfl, fun h => Prod.ext (Subsingleton.elim _ _) (Subtype.ext h)⟩

/-- The line as the open unit interval over the point: `x ↦ 1/2 + s · arctan x / π`, increasing
for `s = 1` and decreasing for `s = -1`. -/
def arcChart (s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 :=
  (0, projIcc 0 1 zero_le_one (1 / 2 + s * (Real.arctan (x 0) / π)))

/-- The inverse of `arcChart s` on the open interval: `t ↦ tan (s · π · (t − 1/2))`. -/
def arcCoord (s : ℝ) (p : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (Real.tan (s * (π * (height p - 1 / 2))))

/-- The values `1/2 ± arctan t / π` lie strictly between `0` and `1`. -/
theorem arcChart_mem {s : ℝ} (hs : s = 1 ∨ s = -1) (t : ℝ) :
    0 < 1 / 2 + s * (Real.arctan t / π) ∧ 1 / 2 + s * (Real.arctan t / π) < 1 := by
  have h1 := Real.neg_pi_div_two_lt_arctan t
  have h2 := Real.arctan_lt_pi_div_two t
  have hπ := Real.pi_pos
  have h3 : -(1 / 2) < Real.arctan t / π := by rw [lt_div_iff₀ hπ]; linarith
  have h4 : Real.arctan t / π < 1 / 2 := by rw [div_lt_iff₀ hπ]; linarith
  rcases hs with rfl | rfl <;> constructor <;> linarith

/-- The height of a point of the open arc, in terms of its coordinate. -/
theorem height_arcChart {s : ℝ} (hs : s = 1 ∨ s = -1) (x : EuclideanSpace ℝ (Fin 1)) :
    height (arcChart s x) = 1 / 2 + s * (Real.arctan (x 0) / π) :=
  congrArg Subtype.val
    (projIcc_of_mem zero_le_one ⟨(arcChart_mem hs _).1.le, (arcChart_mem hs _).2.le⟩)

/-- The arc chart sends the origin to the midpoint. -/
theorem arcChart_zero {s : ℝ} (hs : s = 1 ∨ s = -1) : arcChart s 0 = arcMid := by
  rw [eq_arcMid_iff, height_arcChart hs]
  simp

/-- The coordinate of a point of the open arc. -/
theorem arcCoord_arcChart {s : ℝ} (hs : s = 1 ∨ s = -1) (x : EuclideanSpace ℝ (Fin 1)) :
    arcCoord s (arcChart s x) = x := by
  have hπ := Real.pi_pos.ne'
  have h : s * (π * (height (arcChart s x) - 1 / 2)) = Real.arctan (x 0) := by
    rw [height_arcChart hs]
    rcases hs with rfl | rfl <;> field_simp <;> ring
  rw [arcCoord, h, Real.tan_arctan]
  ext i
  rw [Subsingleton.elim i 0]
  simp

/-- The point of the open arc with a given coordinate. -/
theorem arcChart_arcCoord {s : ℝ} (hs : s = 1 ∨ s = -1)
    {p : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1} (hp : 0 < height p ∧ height p < 1) :
    arcChart s (arcCoord s p) = p := by
  have := IntervalOverPoint.subsingleton_euclidean_zero
  have hπ := Real.pi_pos
  refine Prod.ext (Subsingleton.elim _ _) (Subtype.ext ?_)
  change height (arcChart s (arcCoord s p)) = height p
  have h0 : (arcCoord s p) 0 = Real.tan (s * (π * (height p - 1 / 2))) := by
    simp [arcCoord]
  have h1 : -(π / 2) < s * (π * (height p - 1 / 2)) := by
    rcases hs with rfl | rfl <;> nlinarith [hp.1, hp.2]
  have h2 : s * (π * (height p - 1 / 2)) < π / 2 := by
    rcases hs with rfl | rfl <;> nlinarith [hp.1, hp.2]
  rw [height_arcChart hs, h0, Real.arctan_tan h1 h2]
  rcases hs with rfl | rfl <;> field_simp <;> ring

/-- The open unit interval over the point is open. -/
theorem isOpen_openArc :
    IsOpen {p : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 | 0 < height p ∧ height p < 1} :=
  (isOpen_lt continuous_const contMDiff_height.continuous).inter
    (isOpen_lt contMDiff_height.continuous continuous_const)

/-- The arc chart is a diffeomorphism of the line onto the open unit interval over the point. -/
theorem isSmoothEmbedding_arcChart {s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsSmoothEmbedding (𝓡 1) ((𝓡 0).prod (𝓡∂ 1)) ∞ (arcChart s) := by
  have hπ := Real.pi_pos
  refine Manifold.isSmoothEmbedding_of_leftInverse (n := 0) (g := arcCoord s) isOpen_openArc
    ?_ ?_ (fun u => ?_) (arcCoord_arcChart hs) (fun w hw => arcChart_arcCoord hs hw)
  · have hk : ContDiff ℝ ∞
        fun x : EuclideanSpace ℝ (Fin 1) => 1 / 2 + s * (Real.arctan (x 0) / π) :=
      contDiff_const.add (contDiff_const.mul
        ((Real.contDiff_arctan.comp (contDiff_piLp_apply 2 (i := (0 : Fin 1)))).div_const _))
    refine contMDiff_const.prodMk (contMDiff_iff_comp_subtypeVal_Icc.2 ⟨?_, ?_⟩)
    · exact continuous_projIcc.comp hk.continuous
    · exact hk.contMDiff.congr fun x => height_arcChart hs x
  · have hk : ContDiffOn ℝ ∞
        (fun r : ℝ => EuclideanSpace.single (0 : Fin 1) (Real.tan (s * (π * (r - 1 / 2)))))
        (Ioo 0 1) := by
      refine contDiffOn_euclidean.2 fun i r hr => ?_
      have h1 : -(π / 2) < s * (π * (r - 1 / 2)) := by
        rcases hs with rfl | rfl <;> nlinarith [hr.1, hr.2]
      have h2 : s * (π * (r - 1 / 2)) < π / 2 := by
        rcases hs with rfl | rfl <;> nlinarith [hr.1, hr.2]
      have h3 : ContDiffAt ℝ ∞ (Real.tan ∘ fun r : ℝ => s * (π * (r - 1 / 2))) r :=
        ContDiffAt.comp r (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩).ne')
          (by fun_prop)
      refine h3.contDiffWithinAt.congr (fun r' _ => ?_) ?_ <;>
        · rw [Subsingleton.elim i 0]
          simp
    exact (contMDiffOn_iff_contDiffOn.2 hk).comp contMDiff_height.contMDiffOn fun p hp => hp
  · change 0 < height (arcChart s u) ∧ height (arcChart s u) < 1
    rw [height_arcChart hs]
    exact arcChart_mem hs _

/-- The range of the arc chart is the open unit interval over the point. -/
theorem range_arcChart {s : ℝ} (hs : s = 1 ∨ s = -1) :
    range (arcChart s) = {p | 0 < height p ∧ height p < 1} :=
  Manifold.range_eq_of_leftInverse (g := arcCoord s)
    (fun u => by
      change 0 < height (arcChart s u) ∧ height (arcChart s u) < 1
      rw [height_arcChart hs]
      exact arcChart_mem hs _)
    fun w hw => arcChart_arcCoord hs hw

/-- The range of the arc chart is open. -/
theorem isOpen_range_arcChart {s : ℝ} (hs : s = 1 ∨ s = -1) : IsOpen (range (arcChart s)) := by
  rw [range_arcChart hs]
  exact isOpen_openArc

/-! ### Cutting the arc at its midpoint -/

/-- Heights are at least `0`. -/
theorem height_nonneg {Y : Type*} (p : Y × Icc (0 : ℝ) 1) : 0 ≤ height p := p.2.2.1

/-- Heights are at most `1`. -/
theorem height_le_one {Y : Type*} (p : Y × Icc (0 : ℝ) 1) : height p ≤ 1 := p.2.2.2

/-- The unit interval over the point, cut at its midpoint and spread over the intervals over two
points: the upper half `t > 1/2` goes to the interval over `a` by `t ↦ 2t − 1`, the rest to the
interval over `b` by `t ↦ 2t`. -/
def arcSplit {Y' : Type*} (a b : Y') (p : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) :
    Y' × Icc (0 : ℝ) 1 :=
  if 1 / 2 < height p then stretch a (-1) 2 p else stretch b 0 2 p

open Classical in
/-- The inverse of `arcSplit a b`: the interval over `a` goes to the upper half of the arc by
`t ↦ (1 + t) / 2`, every other interval to the lower half by `t ↦ t / 2`. -/
def arcMerge {Y' : Type*} (a : Y') (q : Y' × Icc (0 : ℝ) 1) :
    EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 :=
  if q.1 = a then stretch 0 (1 / 2) (1 / 2) q else stretch 0 0 (1 / 2) q

section Split

variable {Y' : Type*} {a b : Y'} {p : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1}
  {q : Y' × Icc (0 : ℝ) 1}

/-- The upper half of the arc goes to the interval over `a`. -/
theorem arcSplit_of_lt (a b : Y') (h : 1 / 2 < height p) :
    (arcSplit a b p).1 = a ∧ height (arcSplit a b p) = 2 * height p - 1 := by
  rw [arcSplit, if_pos h]
  exact ⟨rfl, (height_stretch a ⟨by linarith, by linarith [height_le_one p]⟩).trans (by ring)⟩

/-- The lower half of the arc goes to the interval over `b`. -/
theorem arcSplit_of_le (a b : Y') (h : height p ≤ 1 / 2) :
    (arcSplit a b p).1 = b ∧ height (arcSplit a b p) = 2 * height p := by
  rw [arcSplit, if_neg (not_lt.2 h)]
  exact ⟨rfl, (height_stretch b ⟨by linarith [height_nonneg p], by linarith⟩).trans (by ring)⟩

/-- The interval over `a` goes to the upper half of the arc. -/
theorem height_arcMerge_of_eq (h : q.1 = a) : height (arcMerge a q) = (1 + height q) / 2 := by
  rw [arcMerge, if_pos h]
  exact (height_stretch 0 ⟨by linarith [height_nonneg q], by linarith [height_le_one q]⟩).trans
    (by ring)

/-- The other intervals go to the lower half of the arc. -/
theorem height_arcMerge_of_ne (h : q.1 ≠ a) : height (arcMerge a q) = height q / 2 := by
  rw [arcMerge, if_neg h]
  exact (height_stretch 0 ⟨by linarith [height_nonneg q], by linarith [height_le_one q]⟩).trans
    (by ring)

/-- Cutting the arc and merging the two halves again gives the arc back. -/
theorem arcMerge_arcSplit (hab : a ≠ b) (p : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) :
    arcMerge a (arcSplit a b p) = p := by
  have := IntervalOverPoint.subsingleton_euclidean_zero
  refine Prod.ext (Subsingleton.elim _ _) (Subtype.ext ?_)
  change height (arcMerge a (arcSplit a b p)) = height p
  rcases lt_or_ge (1 / 2) (height p) with h | h
  · obtain ⟨h1, h2⟩ := arcSplit_of_lt a b h
    rw [height_arcMerge_of_eq h1, h2]
    ring
  · obtain ⟨h1, h2⟩ := arcSplit_of_le a b h
    rw [height_arcMerge_of_ne (h1.trans_ne hab.symm), h2]
    ring

/-- Merging and cutting again gives back every point over `a` above the end `0` and every point
over `b` below the end `1`. -/
theorem arcSplit_arcMerge (hab : a ≠ b)
    (hq : q.1 = a ∧ 0 < height q ∨ q.1 = b ∧ height q < 1) :
    arcSplit a b (arcMerge a q) = q := by
  rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 := height_arcMerge_of_eq h1
    obtain ⟨h4, h5⟩ := arcSplit_of_lt a b (p := arcMerge a q) (by rw [h3]; linarith)
    exact Prod.ext (h4.trans h1.symm)
      (Subtype.ext (h5.trans (by rw [h3]; change _ = height q; ring)))
  · have h3 := height_arcMerge_of_ne (h1.trans_ne hab.symm)
    obtain ⟨h4, h5⟩ := arcSplit_of_le a b (p := arcMerge a q) (by rw [h3]; linarith)
    exact Prod.ext (h4.trans h1.symm)
      (Subtype.ext (h5.trans (by rw [h3]; change _ = height q; ring)))

/-- The end `1` of the arc goes to the end `1` over `a`. -/
theorem arcSplit_top (a b : Y') (y : EuclideanSpace ℝ (Fin 0)) :
    arcSplit a b (y, ⊤) = (a, ⊤) := by
  have h : (1 : ℝ) / 2 < height ((y, ⊤) : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) := by
    change (1 : ℝ) / 2 < 1
    norm_num
  obtain ⟨h1, h2⟩ := arcSplit_of_lt a b h
  exact Prod.ext h1 (Subtype.ext (h2.trans (by change 2 * (1 : ℝ) - 1 = 1; norm_num)))

/-- The end `0` of the arc goes to the end `0` over `b`. -/
theorem arcSplit_bot (a b : Y') (y : EuclideanSpace ℝ (Fin 0)) :
    arcSplit a b (y, ⊥) = (b, ⊥) := by
  have h : height ((y, ⊥) : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) ≤ 1 / 2 := by
    change (0 : ℝ) ≤ 1 / 2
    norm_num
  obtain ⟨h1, h2⟩ := arcSplit_of_le a b h
  exact Prod.ext h1 (Subtype.ext (h2.trans (by change 2 * (0 : ℝ) = 0; norm_num)))

/-- The inversion of the line exchanges the two halves of the arc: a point of the increasing
arc chart and its mirror image in the decreasing arc chart go to the same point when the second
arc is cut the other way round. -/
theorem arcSplit_arcChart_inversion (a b : Y') {x : EuclideanSpace ℝ (Fin 1)} (hx : x ≠ 0) :
    arcSplit a b (arcChart 1 x) = arcSplit b a (arcChart (-1) ((‖x‖ ^ 2)⁻¹ • x)) := by
  have hπ := Real.pi_pos
  have ht : x 0 ≠ 0 := fun h => hx (by
    ext i
    rw [Subsingleton.elim i 0]
    exact h)
  have hinv : ((‖x‖ ^ 2)⁻¹ • x) 0 = (x 0)⁻¹ := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    change ((x 0) ^ 2)⁻¹ * x 0 = (x 0)⁻¹
    field_simp
  have h1 := height_arcChart (Or.inl rfl) x
  have h2 := height_arcChart (Or.inr rfl) ((‖x‖ ^ 2)⁻¹ • x)
  rw [hinv] at h2
  rcases lt_or_gt_of_ne ht with h | h
  · have h3 := Real.arctan_lt_zero.2 h
    have h4 := Real.arctan_lt_zero.2 (inv_lt_zero.2 h)
    have h5 : Real.arctan (x 0) / π < 0 := div_neg_of_neg_of_pos h3 hπ
    have h6 : Real.arctan (x 0)⁻¹ / π < 0 := div_neg_of_neg_of_pos h4 hπ
    obtain ⟨h7, h8⟩ := arcSplit_of_le a b (p := arcChart 1 x) (by rw [h1]; linarith)
    obtain ⟨h9, h10⟩ := arcSplit_of_lt b a (p := arcChart (-1) ((‖x‖ ^ 2)⁻¹ • x))
      (by rw [h2]; linarith)
    refine Prod.ext (h7.trans h9.symm) (Subtype.ext ((h8.trans ?_).trans h10.symm))
    rw [h1, h2, Real.arctan_inv_of_neg h]
    field_simp
    ring
  · have h3 := Real.arctan_pos.2 h
    have h4 := Real.arctan_pos.2 (inv_pos.2 h)
    have h5 : 0 < Real.arctan (x 0) / π := div_pos h3 hπ
    have h6 : 0 < Real.arctan (x 0)⁻¹ / π := div_pos h4 hπ
    obtain ⟨h7, h8⟩ := arcSplit_of_lt a b (p := arcChart 1 x) (by rw [h1]; linarith)
    obtain ⟨h9, h10⟩ := arcSplit_of_le b a (p := arcChart (-1) ((‖x‖ ^ 2)⁻¹ • x))
      (by rw [h2]; linarith)
    refine Prod.ext (h7.trans h9.symm) (Subtype.ext ((h8.trans ?_).trans h10.symm))
    rw [h1, h2, Real.arctan_inv_of_pos h]
    field_simp
    ring

end Split

section SplitSmooth

variable {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Y']
  {a b : Y'}

/-- Cutting the arc is smooth off the midpoint. -/
theorem contMDiffOn_arcSplit (a b : Y') :
    ContMDiffOn ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) ∞ (arcSplit a b) {arcMid}ᶜ := by
  intro p hp
  have hp' : height p ≠ 1 / 2 := fun h => hp ((eq_arcMid_iff p).2 h)
  have hc : Continuous (height : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 → ℝ) :=
    contMDiff_height.continuous
  refine ContMDiffAt.contMDiffWithinAt ?_
  rcases lt_or_gt_of_ne hp' with h | h
  · have hU : {p' : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 | height p' < 1 / 2} ∈ 𝓝 p :=
      (isOpen_lt hc continuous_const).mem_nhds h
    refine ((contMDiffOn_stretch b 0 2).contMDiffAt
      (Filter.mem_of_superset hU fun p' hp' => ?_)).congr_of_eventuallyEq
      (Filter.mem_of_superset hU fun p' hp' => if_neg (not_lt.2 (le_of_lt hp')))
    exact ⟨by linarith [height_nonneg p'], by linarith [show height p' < 1 / 2 from hp']⟩
  · have hU : {p' : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 | 1 / 2 < height p'} ∈ 𝓝 p :=
      (isOpen_lt continuous_const hc).mem_nhds h
    refine ((contMDiffOn_stretch a (-1) 2).contMDiffAt
      (Filter.mem_of_superset hU fun p' hp' => ?_)).congr_of_eventuallyEq
      (Filter.mem_of_superset hU fun p' hp' => if_pos hp')
    exact ⟨by linarith [show 1 / 2 < height p' from hp'], by linarith [height_le_one p']⟩

/-- Merging the intervals into the arc is smooth. -/
theorem contMDiff_arcMerge (a : Y') :
    ContMDiff ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) ∞ (arcMerge a) := by
  have := IntervalOverPoint.subsingleton_euclidean_zero
  have : DiscreteTopology Y' := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) Y'
  intro q
  by_cases h : q.1 = a
  · have hU : {q' : Y' × Icc (0 : ℝ) 1 | q'.1 = a} ∈ 𝓝 q :=
      ((isOpen_discrete {a}).preimage continuous_fst).mem_nhds h
    refine ((contMDiffOn_stretch 0 (1 / 2) (1 / 2)).contMDiffAt
      (Filter.univ_mem' fun q' => ?_)).congr_of_eventuallyEq
      (Filter.mem_of_superset hU fun q' hq' => if_pos hq')
    exact ⟨by linarith [height_nonneg q'], by linarith [height_le_one q']⟩
  · have hU : {q' : Y' × Icc (0 : ℝ) 1 | q'.1 ≠ a} ∈ 𝓝 q :=
      ((isOpen_discrete {a}ᶜ).preimage continuous_fst).mem_nhds h
    refine ((contMDiffOn_stretch 0 0 (1 / 2)).contMDiffAt
      (Filter.univ_mem' fun q' => ?_)).congr_of_eventuallyEq
      (Filter.mem_of_superset hU fun q' hq' => if_neg hq')
    exact ⟨by linarith [height_nonneg q'], by linarith [height_le_one q']⟩

/-- Cutting the arc at its midpoint, as a partial homeomorphism: from the arc without its
midpoint onto the interval over `a` without its end `0` and the interval over `b` without its
end `1`. -/
def arcSplitHomeomorph (hab : a ≠ b) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) (Y' × Icc (0 : ℝ) 1) where
  toFun := arcSplit a b
  invFun := arcMerge a
  source := {arcMid}ᶜ
  target := {q | q.1 = a ∧ 0 < height q ∨ q.1 = b ∧ height q < 1}
  map_source' p hp := by
    have hp' : height p ≠ 1 / 2 := fun h => hp ((eq_arcMid_iff p).2 h)
    rcases lt_or_gt_of_ne hp' with h | h
    · obtain ⟨h1, h2⟩ := arcSplit_of_le a b h.le
      exact Or.inr ⟨h1, by rw [h2]; linarith⟩
    · obtain ⟨h1, h2⟩ := arcSplit_of_lt a b h
      exact Or.inl ⟨h1, by rw [h2]; linarith⟩
  map_target' q hq := by
    intro h
    have h0 := (eq_arcMid_iff _).1 h
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [height_arcMerge_of_eq h1] at h0
      linarith
    · rw [height_arcMerge_of_ne (h1.trans_ne hab.symm)] at h0
      linarith
  left_inv' p _ := arcMerge_arcSplit hab p
  right_inv' _ hq := arcSplit_arcMerge hab hq
  open_source := isOpen_compl_singleton
  open_target := by
    have := IntervalOverPoint.subsingleton_euclidean_zero
    have : DiscreteTopology Y' := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) Y'
    have hc : Continuous (height : Y' × Icc (0 : ℝ) 1 → ℝ) := contMDiff_height.continuous
    exact (((isOpen_discrete {a}).preimage continuous_fst).inter
      (isOpen_lt continuous_const hc)).union
      (((isOpen_discrete {b}).preimage continuous_fst).inter (isOpen_lt hc continuous_const))
  continuousOn_toFun := (contMDiffOn_arcSplit a b).continuousOn
  continuousOn_invFun := (contMDiff_arcMerge a).continuous.continuousOn

/-- The image of the arc without its midpoint: the interval over `a` without its end `0` and the
interval over `b` without its end `1`. -/
theorem arcSplit_image_compl (hab : a ≠ b) :
    arcSplit a b '' {arcMid}ᶜ = {q | q.1 = a ∧ 0 < height q ∨ q.1 = b ∧ height q < 1} :=
  (arcSplitHomeomorph hab).image_source_eq_target

/-- Cutting the arc is a smooth embedding of the arc without its midpoint. -/
theorem isSmoothEmbedding_arcSplit [IsManifold (𝓡 0) ∞ Y'] (hab : a ≠ b)
    {m : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1} (hm : m = arcMid) :
    IsSmoothEmbedding ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) ∞
      fun p : (⟨{m}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens
        (EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1)) => arcSplit a b p := by
  subst hm
  exact Manifold.isSmoothEmbedding_restrict_of_contMDiffOn (arcSplitHomeomorph hab)
    (contMDiffOn_arcSplit a b) (contMDiff_arcMerge a).contMDiffOn _ subset_rfl

/-- Two arcs cut opposite ways cover the intervals over `a` and `b`. -/
theorem arcSplit_image_union (hab : a ≠ b) (h : ∀ y : Y', y = a ∨ y = b) :
    arcSplit a b '' {arcMid}ᶜ ∪ arcSplit b a '' {arcMid}ᶜ = univ := by
  rw [arcSplit_image_compl hab, arcSplit_image_compl hab.symm]
  refine eq_univ_of_forall fun q => ?_
  rcases h q.1 with h1 | h1
  · rcases (height_nonneg q).eq_or_lt with h2 | h2
    · exact Or.inr (Or.inr ⟨h1, by linarith⟩)
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
  · rcases (height_nonneg q).eq_or_lt with h2 | h2
    · exact Or.inl (Or.inr ⟨h1, by linarith⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)

/-- Two arcs cut opposite ways meet exactly in the image of the punctured open arc. -/
theorem arcSplit_image_inter (hab : a ≠ b) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    arcSplit a b '' {arcMid}ᶜ ∩ arcSplit b a '' {arcMid}ᶜ =
      arcSplit a b '' (arcChart s '' {0}ᶜ) := by
  rw [arcSplit_image_compl hab, arcSplit_image_compl hab.symm]
  ext q
  constructor
  · intro hq
    have hq' : (q.1 = a ∨ q.1 = b) ∧ 0 < height q ∧ height q < 1 := by
      rcases hq with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
      · exact absurd (h1.symm.trans h3) hab
      · exact ⟨Or.inl h1, h2, h4⟩
      · exact ⟨Or.inr h1, h4, h2⟩
      · exact absurd (h3.symm.trans h1) hab
    refine ⟨arcMerge a q, ?_, arcSplit_arcMerge hab hq.1⟩
    have hm : 0 < height (arcMerge a q) ∧ height (arcMerge a q) < 1 ∧
        height (arcMerge a q) ≠ 1 / 2 := by
      rcases hq'.1 with h1 | h1
      · rw [height_arcMerge_of_eq h1]
        exact ⟨by linarith, by linarith, by linarith⟩
      · rw [height_arcMerge_of_ne (h1.trans_ne hab.symm)]
        exact ⟨by linarith, by linarith, by linarith⟩
    refine ⟨arcCoord s (arcMerge a q), fun h0 => hm.2.2 ?_, arcChart_arcCoord hs ⟨hm.1, hm.2.1⟩⟩
    rw [← (eq_arcMid_iff _), ← arcChart_arcCoord hs ⟨hm.1, hm.2.1⟩, h0]
    exact arcChart_zero hs
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx' : arcChart s x ≠ arcMid := fun h => hx (show x = 0 by
      rw [← arcCoord_arcChart hs x, h, ← arcChart_zero hs, arcCoord_arcChart hs])
    have h1 : height (arcChart s x) ≠ 1 / 2 := fun h => hx' ((eq_arcMid_iff _).2 h)
    have h2 := arcChart_mem hs (x 0)
    rw [← height_arcChart hs x] at h2
    rcases lt_or_gt_of_ne h1 with h | h
    · obtain ⟨h3, h4⟩ := arcSplit_of_le a b h.le
      exact ⟨Or.inr ⟨h3, by rw [h4]; linarith⟩, Or.inl ⟨h3, by rw [h4]; linarith⟩⟩
    · obtain ⟨h3, h4⟩ := arcSplit_of_lt a b h
      exact ⟨Or.inl ⟨h3, by rw [h4]; linarith⟩, Or.inr ⟨h3, by rw [h4]; linarith⟩⟩

/-- Cutting the arc is not continuous at the midpoint: the two sides go to different
intervals. -/
theorem not_continuousAt_arcSplit (hab : a ≠ b) : ¬ ContinuousAt (arcSplit a b) arcMid := by
  intro hc
  have := IntervalOverPoint.subsingleton_euclidean_zero
  have : DiscreteTopology Y' := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) Y'
  let γ : ℝ → EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 := fun ε =>
    (0, projIcc 0 1 zero_le_one (1 / 2 + ε))
  have hγ : Continuous γ :=
    continuous_const.prodMk (continuous_projIcc.comp (continuous_const.add continuous_id))
  have hγh : ∀ ε, 0 ≤ ε → ε ≤ 1 / 2 → height (γ ε) = 1 / 2 + ε := fun ε h0 h1 =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩)
  have hγ0 : γ 0 = arcMid := (eq_arcMid_iff _).2 ((hγh 0 le_rfl (by norm_num)).trans (by ring))
  have hmid : (arcSplit a b arcMid).1 = b :=
    (arcSplit_of_le a b (p := arcMid) (le_of_eq ((eq_arcMid_iff _).1 rfl))).1
  have hc' : ContinuousAt (fun ε => (arcSplit a b (γ ε)).1) 0 :=
    continuous_fst.continuousAt.comp (ContinuousAt.comp_of_eq hc hγ.continuousAt hγ0)
  have hev : (fun ε => (arcSplit a b (γ ε)).1) ⁻¹' {b} ∈ 𝓝 (0 : ℝ) :=
    hc'.preimage_mem_nhds ((isOpen_discrete {b}).mem_nhds (by
      change (arcSplit a b (γ 0)).1 = b
      rw [hγ0, hmid]))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hev
  have hε : min (δ / 2) (1 / 4) ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (by linarith) (by norm_num))]
    exact (min_le_left _ _).trans_lt (by linarith)
  have h1 : (arcSplit a b (γ (min (δ / 2) (1 / 4)))).1 = b := hball hε
  have h2 : (0 : ℝ) < min (δ / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  have h3 : min (δ / 2) (1 / 4) ≤ (1 : ℝ) / 4 := min_le_right _ _
  have h4 := (arcSplit_of_lt a b (p := γ (min (δ / 2) (1 / 4)))
    (by rw [hγh _ h2.le (by linarith)]; linarith)).1
  exact hab (h4.symm.trans h1)

/-- Cutting the arc keeps the standard orientation: it raises the height with slope `2` off
the midpoint, and at the midpoint, where it is not continuous, its derivative carries no basis
to a basis. -/
theorem orientation_arcSplit_iff (hab : a ≠ b) (p : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1)
    (c : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) p))
    (c' : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) (arcSplit a b p)))
    (hc : ∀ i, c' i = mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) (arcSplit a b) p (c i)) :
    c.orientation = stdOrientation p ↔ c'.orientation = stdOrientation (arcSplit a b p) := by
  by_cases hp : p = arcMid
  · subst hp
    have h0 := hc 0
    rw [mfderiv_zero_of_not_mdifferentiableAt fun h =>
      not_continuousAt_arcSplit hab h.continuousAt] at h0
    exact absurd h0 (c'.ne_zero 0)
  · have hp' : height p ≠ 1 / 2 := fun h => hp ((eq_arcMid_iff p).2 h)
    have hf : MDifferentiableAt ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) (arcSplit a b) p :=
      ((contMDiffOn_arcSplit a b).contMDiffAt
        (isOpen_compl_singleton.mem_nhds hp)).mdifferentiableAt (by simp)
    have hcont : Continuous (height : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 → ℝ) :=
      contMDiff_height.continuous
    rcases lt_or_gt_of_ne hp' with h | h
    · refine orientation_iff_of_height_eventuallyEq (a := 0) two_pos hf ?_ c c' hc
      refine Filter.mem_of_superset ((isOpen_lt hcont continuous_const).mem_nhds h)
        fun p' hp' => ?_
      exact ((arcSplit_of_le a b (le_of_lt hp')).2).trans (by ring)
    · refine orientation_iff_of_height_eventuallyEq (a := -1) two_pos hf ?_ c c' hc
      refine Filter.mem_of_superset ((isOpen_lt continuous_const hcont).mem_nhds h)
        fun p' hp' => ?_
      exact ((arcSplit_of_lt a b hp').2).trans (by ring)

end SplitSmooth

section Sides

variable {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Y']
  {f : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 → Y' × Icc (0 : ℝ) 1}
  {m p p' : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1}

/-- A map from the unit interval over the point to intervals over points that is continuous off
the point `m` sends two points on the same side of `m` to the same interval. -/
theorem fst_eq_of_continuousOn (hf : ContinuousOn f {m}ᶜ) (hpp' : height p ≤ height p')
    (hm : height m < height p ∨ height p' < height m) : (f p).1 = (f p').1 := by
  have := IntervalOverPoint.subsingleton_euclidean_zero
  have : DiscreteTopology Y' := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) Y'
  let γ : ℝ → EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 := fun t =>
    (0, projIcc 0 1 zero_le_one t)
  have hγ : Continuous γ := continuous_const.prodMk continuous_projIcc
  have hγh : ∀ t ∈ Icc (height p) (height p'), height (γ t) = t := fun t ht =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one
      ⟨(height_nonneg p).trans ht.1, ht.2.trans (height_le_one p')⟩)
  have hsub : γ '' Icc (height p) (height p') ⊆ {m}ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ h
    have h1 : height m = t := by rw [← hγh t ht, h]
    rcases hm with hm | hm
    · linarith [ht.1]
    · linarith [ht.2]
  have hpre : IsPreconnected (γ '' Icc (height p) (height p')) :=
    isPreconnected_Icc.image γ hγ.continuousOn
  have hp : p ∈ γ '' Icc (height p) (height p') :=
    ⟨height p, ⟨le_rfl, hpp'⟩, Prod.ext (Subsingleton.elim _ _)
      (Subtype.ext (hγh _ ⟨le_rfl, hpp'⟩))⟩
  have hp' : p' ∈ γ '' Icc (height p) (height p') :=
    ⟨height p', ⟨hpp', le_rfl⟩, Prod.ext (Subsingleton.elim _ _)
      (Subtype.ext (hγh _ ⟨hpp', le_rfl⟩))⟩
  exact hpre.constant (continuous_fst.comp_continuousOn (hf.mono hsub)) hp hp'

end Sides

section Reversing

variable {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Y']

/-- The height does not stay still along a nonzero tangent vector. -/
theorem heightDeriv_eq_zero_iff (x : Y' × Icc (0 : ℝ) 1)
    (v : TangentSpace ((𝓡 0).prod (𝓡∂ 1)) x) : heightDeriv x v = 0 ↔ v = 0 := by
  rw [heightDeriv_eq]
  constructor
  · intro h
    have h0 : WithLp.ofLp v.2 0 = 0 :=
      (mul_eq_zero.1 h).resolve_left (IntervalOverPoint.chartSign_ne_zero x.2)
    have := IntervalOverPoint.subsingleton_euclidean_zero
    refine Prod.ext (Subsingleton.elim _ _) (PiLp.ext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact h0
  · rintro rfl
    exact mul_zero (IntervalOverPoint.chartSign x.2)

variable [IsManifold (𝓡 0) ∞ Y']

set_option backward.isDefEq.respectTransparency false in
/-- A map of the unit interval over the point into intervals over points that is a smooth
embedding near the points between `p` and `q` and reverses the standard orientation lowers the
height from `p` to `q`. -/
theorem height_lt_of_reversing
    {f : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 → Y' × Icc (0 : ℝ) 1}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1)}
    (hf : IsSmoothEmbedding ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) ∞ fun r : U => f r)
    (hrev : ∀ (r : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1)
      (c : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) r))
      (c' : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) (f r))),
      (∀ i, c' i = mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) f r (c i)) →
        (c.orientation = -stdOrientation r ↔ c'.orientation = stdOrientation (f r)))
    {p q : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1} (hpq : height p < height q)
    (hU : ∀ r, height p ≤ height r → height r ≤ height q → r ∈ U) :
    height (f q) < height (f p) := by
  have := IntervalOverPoint.subsingleton_euclidean_zero
  let γ : ℝ → EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 := fun t =>
    (0, projIcc 0 1 zero_le_one t)
  have hγc : Continuous γ := continuous_const.prodMk continuous_projIcc
  have hγh : ∀ t ∈ Icc (height p) (height q), height (γ t) = t := fun t ht =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one
      ⟨(height_nonneg p).trans ht.1, ht.2.trans (height_le_one q)⟩)
  have hγU : ∀ t ∈ Icc (height p) (height q), γ t ∈ U := fun t ht =>
    hU _ (by rw [hγh t ht]; exact ht.1) (by rw [hγh t ht]; exact ht.2)
  have hfc : ContinuousOn f U :=
    continuousOn_iff_continuous_domRestrict.2 hf.isEmbedding.continuous
  have hc : ContinuousOn (fun t => height (f (γ t))) (Icc (height p) (height q)) :=
    contMDiff_height.continuous.comp_continuousOn (hfc.comp hγc.continuousOn hγU)
  have hd : ∀ t ∈ interior (Icc (height p) (height q)),
      deriv (fun t => height (f (γ t))) t < 0 := by
    intro t ht
    rw [interior_Icc] at ht
    have ht' : t ∈ Icc (height p) (height q) := ⟨ht.1.le, ht.2.le⟩
    have ht0 : 0 < t := (height_nonneg p).trans_lt ht.1
    have ht1 : t < 1 := ht.2.trans_le (height_le_one q)
    obtain ⟨hfd, hinj⟩ :=
      Manifold.IsSmoothEmbedding.mfderiv_injective_of_opens hf ⟨γ t, hγU t ht'⟩
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 0).prod (𝓡∂ 1)) γ t :=
      mdifferentiableAt_const.prodMk
        (((contMDiffOn_projIcc (n := 1)).contMDiffAt (Icc_mem_nhds ht0 ht1)).mdifferentiableAt
          one_ne_zero)
    have hhd : MDifferentiableAt ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) height (f (γ t)) :=
      contMDiff_height.mdifferentiableAt (by simp)
    have hhd' : MDifferentiableAt ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) height (γ t) :=
      contMDiff_height.mdifferentiableAt (by simp)
    -- the velocity of the path has height rate `1`
    have h1 : heightDeriv (γ t) (mfderiv 𝓘(ℝ, ℝ) ((𝓡 0).prod (𝓡∂ 1)) γ t (1 : ℝ)) = 1 := by
      have e1 : (height ∘ γ) =ᶠ[𝓝 t] id :=
        Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) fun s hs => hγh s hs
      have e2 := mfderiv_comp t hhd' hγd
      rw [e1.mfderiv_eq, mfderiv_id] at e2
      exact (congrArg (fun L => L (1 : ℝ)) e2).symm
    -- the derivative of the height along the image of the path
    have h2 : deriv (fun t => height (f (γ t))) t = heightDeriv (f (γ t))
        (mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) f (γ t)
          (mfderiv 𝓘(ℝ, ℝ) ((𝓡 0).prod (𝓡∂ 1)) γ t (1 : ℝ))) := by
      have e3 := mfderiv_comp t (hhd.comp (γ t) hfd) hγd
      have e4 := mfderiv_comp (γ t) hhd hfd
      rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((height ∘ f) ∘ γ) t (1 : ℝ) = _
      rw [e3, e4]
      rfl
    -- a positive basis at the point of the path, and its image
    let c : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) (γ t)) :=
      IntervalOverPoint.frameBasis (γ t).2
    let D : (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) :=
      show (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) from
        (mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) f (γ t)).toLinearMap
    have hD : Function.Injective D := hinj
    let c' : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) (f (γ t))) :=
      (show Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) from c).map
        (LinearEquiv.ofInjectiveEndo D hD)
    have hc' : ∀ i, c' i =
        mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) f (γ t) (c i) := fun i => rfl
    have hcpos : c.orientation = stdOrientation (γ t) := rfl
    have h3 : ¬ c'.orientation = stdOrientation (f (γ t)) := fun h =>
      absurd ((hrev (γ t) c c' hc').2 h) (by rw [hcpos]; exact Module.Ray.ne_neg_self _)
    rw [orientation_eq_stdOrientation_iff_height, not_lt] at h3
    have h4 : heightDeriv (f (γ t)) (c' 0) ≠ 0 := fun h0 =>
      c'.ne_zero 0 ((heightDeriv_eq_zero_iff _ _).1 h0)
    have h5 : 0 < heightDeriv (γ t) (c 0) :=
      (orientation_eq_stdOrientation_iff_height (γ t) c).1 hcpos
    have hs : ∀ (x : Y' × Icc (0 : ℝ) 1) (a : ℝ) (v : TangentSpace ((𝓡 0).prod (𝓡∂ 1)) x),
        heightDeriv x (a • v) = a * heightDeriv x v := fun x a v =>
      (mfderiv ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) height x).map_smul a v
    have h6 : mfderiv 𝓘(ℝ, ℝ) ((𝓡 0).prod (𝓡∂ 1)) γ t (1 : ℝ) =
        (heightDeriv (γ t) (c 0))⁻¹ • c 0 := by
      refine sub_eq_zero.1 ((heightDeriv_eq_zero_iff (γ t) _).1 ?_)
      have e5 : heightDeriv (γ t) ((heightDeriv (γ t) (c 0))⁻¹ • c 0) = 1 :=
        ((mfderiv ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) height (γ t)).map_smul _ _).trans
          (inv_mul_cancel₀ h5.ne')
      exact ((mfderiv ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) height (γ t)).map_sub _ _).trans
        (by rw [show mfderiv ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) height (γ t)
          (mfderiv 𝓘(ℝ, ℝ) ((𝓡 0).prod (𝓡∂ 1)) γ t (1 : ℝ)) = (1 : ℝ) from h1,
          show mfderiv ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) height (γ t)
            ((heightDeriv (γ t) (c 0))⁻¹ • c 0) = (1 : ℝ) from e5]; exact sub_self _)
    rw [h2, h6, (mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) f (γ t)).map_smul, ← hc' 0, hs]
    exact mul_neg_of_pos_of_neg (inv_pos.2 h5) (lt_of_le_of_ne h3 h4)
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc _ _) hc hd
  have h1 := hanti (left_mem_Icc.2 hpq.le) (right_mem_Icc.2 hpq.le) hpq
  have hp : γ (height p) = p := Prod.ext (Subsingleton.elim _ _)
    (Subtype.ext (hγh _ (left_mem_Icc.2 hpq.le)))
  have hq : γ (height q) = q := Prod.ext (Subsingleton.elim _ _)
    (Subtype.ext (hγh _ (right_mem_Icc.2 hpq.le)))
  simpa only [hp, hq] using h1

end Reversing

end IntervalsOverPoints

namespace ClosedOrientedManifold

/-- The sphere `S⁰` as the oriented boundary of the arc: two points, the first with the positive
and the second with the negative orientation of its tangent space `0`. -/
@[reducible] def zeroSphere : ClosedOrientedManifold.{0} 0 where
  carrier := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)
  compactSpace :=
    have := IntervalOverPoint.subsingleton_euclidean_zero
    Finite.compactSpace
  orientation :=
    ⟨fun y => Sum.elim (fun _ => positiveOrientation) (fun _ => -positiveOrientation) y,
    IntervalOverPoint.exists_frame_of_dim_zero _⟩

namespace Cobordism

/-- The orientation of the unit intervals over the points of a manifold `Y` of dimension `0` for
which the direction of increasing parameter is positive. -/
def intervalsOrientation (Y : Type) [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Y] [IsManifold (𝓡 0) ∞ Y] :
    TangentOrientation ((𝓡 0).prod (𝓡∂ 1)) (Y × Icc (0 : ℝ) 1) 1 :=
  ⟨IntervalsOverPoints.stdOrientation, IntervalsOverPoints.exists_frame_stdOrientation⟩

/-- The ball of dimension one as a cobordism from the empty manifold to `S⁰`: the arc `[0, 1]`,
oriented by the direction of increasing parameter, with the positive point at its end `1` and
the negative point at its end `0`. -/
def arcOut : Cobordism (empty 0) zeroSphere where
  W := EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1
  orientation := intervalsOrientation (EuclideanSpace ℝ (Fin 0))
  inclIn y := (empty.instIsEmpty 0).elim y
  inclOut := Sum.elim (fun y => (y, ⊤)) (fun y => (y, ⊥))
  isSmoothEmbedding_inclIn := IntervalOverPoint.isSmoothEmbedding_of_isEmpty _
  isSmoothEmbedding_inclOut := by
    refine IntervalsOverPoints.isSmoothEmbedding_of_ends ?_ ?_
    · rintro (y | y) (y' | y') h
      · exact congrArg Sum.inl (congrArg Prod.fst h)
      · exact absurd (congrArg (fun p : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 => (p.2 : ℝ)) h)
          one_ne_zero
      · exact absurd (congrArg (fun p : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 => (p.2 : ℝ)) h)
          zero_ne_one
      · exact congrArg Sum.inr (congrArg Prod.fst h)
    · rintro (y | y)
      · exact Or.inr rfl
      · exact Or.inl rfl
  disjoint_range := by
    rw [range_eq_empty]
    exact empty_disjoint _
  range_union := by
    rw [IntervalsOverPoints.boundary_eq, range_eq_empty, empty_union]
    ext x
    constructor
    · rintro ⟨y | y, rfl⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (h | h)
      · exact ⟨Sum.inr x.1, Prod.ext rfl h.symm⟩
      · exact ⟨Sum.inl x.1, Prod.ext rfl h.symm⟩
  isBoundaryOrientation_in y := (empty.instIsEmpty 0).elim y
  isBoundaryOrientation_out z b b' _ hv := by
    rcases z with z | z
    · exact iff_of_true ((IntervalsOverPoints.orientation_eq_stdOrientation_top_iff
        (Y := EuclideanSpace ℝ (Fin 0)) z b).2 hv) (Basis.orientation_isEmpty b')
    · refine iff_of_false (fun h => ?_) ?_
      · exact lt_asymm hv ((IntervalsOverPoints.orientation_eq_stdOrientation_bot_iff
          (Y := EuclideanSpace ℝ (Fin 0)) z b).1 h)
      · rw [Basis.orientation_isEmpty b']
        exact fun h => Module.Ray.ne_neg_self _ h

/-- The ball of dimension one as a cobordism from `S⁰` to the empty manifold: the arc `[0, 1]`,
oriented by the direction of increasing parameter, with its ends identified with `S⁰` through
the reflection: the positive point at its end `0` and the negative point at its end `1`. -/
def arcIn : Cobordism zeroSphere (empty 0) where
  W := EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1
  orientation := intervalsOrientation (EuclideanSpace ℝ (Fin 0))
  inclIn := Sum.elim (fun y => (y, ⊥)) (fun y => (y, ⊤))
  inclOut y := (empty.instIsEmpty 0).elim y
  isSmoothEmbedding_inclIn := by
    refine IntervalsOverPoints.isSmoothEmbedding_of_ends ?_ ?_
    · rintro (y | y) (y' | y') h
      · exact congrArg Sum.inl (congrArg Prod.fst h)
      · exact absurd (congrArg (fun p : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 => (p.2 : ℝ)) h)
          zero_ne_one
      · exact absurd (congrArg (fun p : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 => (p.2 : ℝ)) h)
          one_ne_zero
      · exact congrArg Sum.inr (congrArg Prod.fst h)
    · rintro (y | y)
      · exact Or.inl rfl
      · exact Or.inr rfl
  isSmoothEmbedding_inclOut := IntervalOverPoint.isSmoothEmbedding_of_isEmpty _
  disjoint_range := Set.disjoint_right.2 fun _ ⟨y, _⟩ => (empty.instIsEmpty 0).elim y
  range_union := by
    rw [IntervalsOverPoints.boundary_eq]
    ext x
    constructor
    · rintro (⟨y | y, rfl⟩ | ⟨y, -⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (empty.instIsEmpty 0).elim y
    · rintro (h | h)
      · exact Or.inl ⟨Sum.inl x.1, Prod.ext rfl h.symm⟩
      · exact Or.inl ⟨Sum.inr x.1, Prod.ext rfl h.symm⟩
  isBoundaryOrientation_in z b b' _ hv := by
    rcases z with z | z
    · refine iff_of_false (fun h => ?_) ?_
      · exact lt_asymm hv ((IntervalsOverPoints.orientation_eq_stdOrientation_bot_iff
          (Y := EuclideanSpace ℝ (Fin 0)) z b).1 h)
      · rw [Basis.orientation_isEmpty b']
        exact fun h => Module.Ray.ne_neg_self _ h
    · exact iff_of_true ((IntervalsOverPoints.orientation_eq_stdOrientation_top_iff
        (Y := EuclideanSpace ℝ (Fin 0)) z b).2 hv)
        ((neg_neg b'.orientation).symm.trans
          (congrArg Neg.neg (congrArg Neg.neg (Basis.orientation_isEmpty b'))))
  isBoundaryOrientation_out y := (empty.instIsEmpty 0).elim y

/-- The cylinder over `S⁰` as a cobordism from `S⁰` to `S⁰`: two arcs `[0, 1]`, one over each
of the two points and each running from that point to itself.  Both arcs are oriented by the
direction of increasing parameter, so the arc over the positive point is entered through its end
`0` and left through its end `1`, and the arc over the negative point is entered through its end
`1` and left through its end `0`. -/
def zeroSphereCylinder : Cobordism zeroSphere zeroSphere where
  W := (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) × Icc (0 : ℝ) 1
  compactSpace :=
    have := IntervalOverPoint.subsingleton_euclidean_zero
    have : CompactSpace (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) :=
      Finite.compactSpace
    inferInstance
  orientation := intervalsOrientation (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0))
  inclIn := Sum.elim (fun y => (Sum.inl y, ⊥)) (fun y => (Sum.inr y, ⊤))
  inclOut := Sum.elim (fun y => (Sum.inl y, ⊤)) (fun y => (Sum.inr y, ⊥))
  isSmoothEmbedding_inclIn := by
    have := IntervalOverPoint.subsingleton_euclidean_zero
    have : CompactSpace (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) :=
      Finite.compactSpace
    refine IntervalsOverPoints.isSmoothEmbedding_of_ends ?_ ?_
    · rintro (y | y) (y' | y') h
      · exact congrArg Sum.inl (Sum.inl_injective (congrArg Prod.fst h))
      · exact absurd (congrArg Prod.fst h) Sum.inl_ne_inr
      · exact absurd (congrArg Prod.fst h) Sum.inr_ne_inl
      · exact congrArg Sum.inr (Sum.inr_injective (congrArg Prod.fst h))
    · rintro (y | y)
      · exact Or.inl rfl
      · exact Or.inr rfl
  isSmoothEmbedding_inclOut := by
    have := IntervalOverPoint.subsingleton_euclidean_zero
    have : CompactSpace (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) :=
      Finite.compactSpace
    refine IntervalsOverPoints.isSmoothEmbedding_of_ends ?_ ?_
    · rintro (y | y) (y' | y') h
      · exact congrArg Sum.inl (Sum.inl_injective (congrArg Prod.fst h))
      · exact absurd (congrArg Prod.fst h) Sum.inl_ne_inr
      · exact absurd (congrArg Prod.fst h) Sum.inr_ne_inl
      · exact congrArg Sum.inr (Sum.inr_injective (congrArg Prod.fst h))
    · rintro (y | y)
      · exact Or.inr rfl
      · exact Or.inl rfl
  disjoint_range := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨y | y, rfl⟩ ⟨y' | y', h⟩
    · exact zero_ne_one (congrArg (fun p : (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) ×
        Icc (0 : ℝ) 1 => (p.2 : ℝ)) h).symm
    · exact Sum.inr_ne_inl (congrArg Prod.fst h)
    · exact Sum.inl_ne_inr (congrArg Prod.fst h)
    · exact zero_ne_one (congrArg (fun p : (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) ×
        Icc (0 : ℝ) 1 => (p.2 : ℝ)) h)
  range_union := by
    rw [IntervalsOverPoints.boundary_eq]
    ext x
    constructor
    · rintro (⟨y | y, rfl⟩ | ⟨y | y, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    · obtain ⟨y | y, t⟩ := x
      · rintro (h | h)
        · exact Or.inl ⟨Sum.inl y, Prod.ext rfl h.symm⟩
        · exact Or.inr ⟨Sum.inl y, Prod.ext rfl h.symm⟩
      · rintro (h | h)
        · exact Or.inr ⟨Sum.inr y, Prod.ext rfl h.symm⟩
        · exact Or.inl ⟨Sum.inr y, Prod.ext rfl h.symm⟩
  isBoundaryOrientation_in z b b' _ hv := by
    rcases z with z | z
    · refine iff_of_false (fun h => ?_) ?_
      · exact lt_asymm hv ((IntervalsOverPoints.orientation_eq_stdOrientation_bot_iff
          (Y := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) _ b).1 h)
      · rw [Basis.orientation_isEmpty b']
        exact fun h => Module.Ray.ne_neg_self _ h
    · exact iff_of_true ((IntervalsOverPoints.orientation_eq_stdOrientation_top_iff
        (Y := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) _ b).2 hv)
        ((neg_neg b'.orientation).symm.trans
          (congrArg Neg.neg (congrArg Neg.neg (Basis.orientation_isEmpty b'))))
  isBoundaryOrientation_out z b b' _ hv := by
    rcases z with z | z
    · exact iff_of_true ((IntervalsOverPoints.orientation_eq_stdOrientation_top_iff
        (Y := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) _ b).2 hv)
        (Basis.orientation_isEmpty b')
    · refine iff_of_false (fun h => ?_) ?_
      · exact lt_asymm hv ((IntervalsOverPoints.orientation_eq_stdOrientation_bot_iff
          (Y := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) _ b).1 h)
      · rw [Basis.orientation_isEmpty b']
        exact fun h => Module.Ray.ne_neg_self _ h

/-- The two arcs side by side as a cobordism from `S⁰` to `S⁰`: the arc over the first point is
entered at both of its ends, as `arcIn`, and the arc over the second point is left at both of
its ends, as `arcOut`.  Its manifold and its orientation are those of the cylinder over `S⁰`;
the ends are attached to other places. -/
def disjointArcs : Cobordism zeroSphere zeroSphere where
  W := (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) × Icc (0 : ℝ) 1
  compactSpace :=
    have := IntervalOverPoint.subsingleton_euclidean_zero
    have : CompactSpace (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) :=
      Finite.compactSpace
    inferInstance
  orientation := intervalsOrientation (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0))
  inclIn := Sum.elim (fun y => (Sum.inl y, ⊥)) (fun y => (Sum.inl y, ⊤))
  inclOut := Sum.elim (fun y => (Sum.inr y, ⊤)) (fun y => (Sum.inr y, ⊥))
  isSmoothEmbedding_inclIn := by
    have := IntervalOverPoint.subsingleton_euclidean_zero
    have : CompactSpace (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) :=
      Finite.compactSpace
    refine IntervalsOverPoints.isSmoothEmbedding_of_ends ?_ ?_
    · rintro (y | y) (y' | y') h
      · exact congrArg Sum.inl (Sum.inl_injective (congrArg Prod.fst h))
      · exact absurd (congrArg (fun p : (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) ×
          Icc (0 : ℝ) 1 => (p.2 : ℝ)) h) zero_ne_one
      · exact absurd (congrArg (fun p : (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) ×
          Icc (0 : ℝ) 1 => (p.2 : ℝ)) h) one_ne_zero
      · exact congrArg Sum.inr (Sum.inl_injective (congrArg Prod.fst h))
    · rintro (y | y)
      · exact Or.inl rfl
      · exact Or.inr rfl
  isSmoothEmbedding_inclOut := by
    have := IntervalOverPoint.subsingleton_euclidean_zero
    have : CompactSpace (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) :=
      Finite.compactSpace
    refine IntervalsOverPoints.isSmoothEmbedding_of_ends ?_ ?_
    · rintro (y | y) (y' | y') h
      · exact congrArg Sum.inl (Sum.inr_injective (congrArg Prod.fst h))
      · exact absurd (congrArg (fun p : (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) ×
          Icc (0 : ℝ) 1 => (p.2 : ℝ)) h) one_ne_zero
      · exact absurd (congrArg (fun p : (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) ×
          Icc (0 : ℝ) 1 => (p.2 : ℝ)) h) zero_ne_one
      · exact congrArg Sum.inr (Sum.inr_injective (congrArg Prod.fst h))
    · rintro (y | y)
      · exact Or.inr rfl
      · exact Or.inl rfl
  disjoint_range := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨y | y, rfl⟩ ⟨y' | y', h⟩ <;> exact Sum.inr_ne_inl (congrArg Prod.fst h)
  range_union := by
    rw [IntervalsOverPoints.boundary_eq]
    ext x
    constructor
    · rintro (⟨y | y, rfl⟩ | ⟨y | y, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    · obtain ⟨y | y, t⟩ := x
      · rintro (h | h)
        · exact Or.inl ⟨Sum.inl y, Prod.ext rfl h.symm⟩
        · exact Or.inl ⟨Sum.inr y, Prod.ext rfl h.symm⟩
      · rintro (h | h)
        · exact Or.inr ⟨Sum.inr y, Prod.ext rfl h.symm⟩
        · exact Or.inr ⟨Sum.inl y, Prod.ext rfl h.symm⟩
  isBoundaryOrientation_in z b b' _ hv := by
    rcases z with z | z
    · refine iff_of_false (fun h => ?_) ?_
      · exact lt_asymm hv ((IntervalsOverPoints.orientation_eq_stdOrientation_bot_iff
          (Y := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) _ b).1 h)
      · rw [Basis.orientation_isEmpty b']
        exact fun h => Module.Ray.ne_neg_self _ h
    · exact iff_of_true ((IntervalsOverPoints.orientation_eq_stdOrientation_top_iff
        (Y := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) _ b).2 hv)
        ((neg_neg b'.orientation).symm.trans
          (congrArg Neg.neg (congrArg Neg.neg (Basis.orientation_isEmpty b'))))
  isBoundaryOrientation_out z b b' _ hv := by
    rcases z with z | z
    · exact iff_of_true ((IntervalsOverPoints.orientation_eq_stdOrientation_top_iff
        (Y := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) _ b).2 hv)
        (Basis.orientation_isEmpty b')
    · refine iff_of_false (fun h => ?_) ?_
      · exact lt_asymm hv ((IntervalsOverPoints.orientation_eq_stdOrientation_bot_iff
          (Y := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) _ b).1 h)
      · rw [Basis.orientation_isEmpty b']
        exact fun h => Module.Ray.ne_neg_self _ h

open IntervalsOverPoints

/-- The arc is connected. -/
theorem arcOut.connectedSpace : ConnectedSpace arcOut.W :=
  { toPreconnectedSpace := IntervalOverPoint.preconnectedSpace
    toNonempty := ⟨(0, ⊥)⟩ }

/-- The arc is connected. -/
theorem arcIn.connectedSpace : ConnectedSpace arcIn.W :=
  { toPreconnectedSpace := IntervalOverPoint.preconnectedSpace
    toNonempty := ⟨(0, ⊥)⟩ }

/-- The cylinder over the two points, two arcs, is not connected. -/
theorem zeroSphereCylinder.not_connectedSpace : ¬ ConnectedSpace zeroSphereCylinder.W := by
  intro h
  have hl : Continuous
      (Sum.isLeft : EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0) → Bool) :=
    continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩
  have hc : Continuous fun p : (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) ×
      Icc (0 : ℝ) 1 => Sum.isLeft p.1 :=
    hl.comp continuous_fst
  have h1 : Sum.isLeft (Sum.inl 0 : EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) =
      Sum.isLeft (Sum.inr 0 : EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) :=
    PreconnectedSpace.constant (α := zeroSphereCylinder.W) h.toPreconnectedSpace hc
      (x := (Sum.inl 0, ⊥)) (y := (Sum.inr 0, ⊥))
  exact Bool.noConfusion h1

/-- The arc, cut with its upper half over the positive point, leaves the cylinder through the
outgoing ends of the cylinder. -/
theorem arcSplit_comp_arcOut_inclOut :
    arcSplit (Sum.inl 0) (Sum.inr 0) ∘ arcOut.inclOut = zeroSphereCylinder.inclOut := by
  have := IntervalOverPoint.subsingleton_euclidean_zero
  funext y
  rcases y with y | y
  · exact (arcSplit_top _ _ y).trans (by rw [Subsingleton.elim y 0]; rfl)
  · exact (arcSplit_bot _ _ y).trans (by rw [Subsingleton.elim y 0]; rfl)

/-- The arc, cut with its upper half over the negative point, enters the cylinder through the
incoming ends of the cylinder. -/
theorem arcSplit_comp_arcIn_inclIn :
    arcSplit (Sum.inr 0) (Sum.inl 0) ∘ arcIn.inclIn = zeroSphereCylinder.inclIn := by
  have := IntervalOverPoint.subsingleton_euclidean_zero
  funext y
  rcases y with y | y
  · exact (arcSplit_bot _ _ y).trans (by rw [Subsingleton.elim y 0]; rfl)
  · exact (arcSplit_top _ _ y).trans (by rw [Subsingleton.elim y 0]; rfl)

/-- Every point of the two points is the positive or the negative one. -/
theorem zeroSphere_eq_or_eq (y : zeroSphere) : y = Sum.inl 0 ∨ y = Sum.inr 0 := by
  have := IntervalOverPoint.subsingleton_euclidean_zero
  rcases y with y | y
  · exact Or.inl (congrArg Sum.inl (Subsingleton.elim _ _))
  · exact Or.inr (congrArg Sum.inr (Subsingleton.elim _ _))

/-- The two arcs side by side are not glued from the two arcs along punctured open arcs: with the
ends going to the ends, the first arc off its centre would go to the arc over the second point
and the second to the arc over the first, so they would not meet. -/
theorem disjointArcs.not_glue
    {β β' : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1}
    {e e' : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 → disjointArcs.W}
    (hβ : Function.Injective β) (hβ' : Function.Injective β') (he : ContinuousOn e {β 0}ᶜ)
    (he' : ContinuousOn e' {β' 0}ᶜ) (hglue : ∀ x ≠ 0, e (β x) = e' (β' ((‖x‖ ^ 2)⁻¹ • x)))
    (hout : e ∘ arcOut.inclOut = disjointArcs.inclOut)
    (hin : e' ∘ arcIn.inclIn = disjointArcs.inclIn) : False := by
  have := IntervalOverPoint.subsingleton_euclidean_zero
  have key : ∀ p, p ≠ β 0 → ∃ y, (e p).1 = Sum.inr y := by
    intro p hp
    have hp' : height p ≠ height (β 0) := fun h =>
      hp (Prod.ext (Subsingleton.elim _ _) (Subtype.ext h))
    rcases lt_or_gt_of_ne hp' with h | h
    · have h1 := fst_eq_of_continuousOn he (p := (p.1, ⊥)) (p' := p) (height_nonneg p) (Or.inr h)
      exact ⟨p.1, h1.symm.trans (congrArg Prod.fst (congrFun hout (Sum.inr p.1)))⟩
    · have h1 := fst_eq_of_continuousOn he (p := p) (p' := (p.1, ⊤)) (height_le_one p) (Or.inl h)
      exact ⟨p.1, h1.trans (congrArg Prod.fst (congrFun hout (Sum.inl p.1)))⟩
  have key' : ∀ p, p ≠ β' 0 → ∃ y, (e' p).1 = Sum.inl y := by
    intro p hp
    have hp' : height p ≠ height (β' 0) := fun h =>
      hp (Prod.ext (Subsingleton.elim _ _) (Subtype.ext h))
    rcases lt_or_gt_of_ne hp' with h | h
    · have h1 := fst_eq_of_continuousOn he' (p := (p.1, ⊥)) (p' := p) (height_nonneg p)
        (Or.inr h)
      exact ⟨p.1, h1.symm.trans (congrArg Prod.fst (congrFun hin (Sum.inl p.1)))⟩
    · have h1 := fst_eq_of_continuousOn he' (p := p) (p' := (p.1, ⊤)) (height_le_one p)
        (Or.inl h)
      exact ⟨p.1, h1.trans (congrArg Prod.fst (congrFun hin (Sum.inr p.1)))⟩
  have hx : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
    simp at h1
  have hx' : (‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2)⁻¹ •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ≠ 0 :=
    smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))) hx
  obtain ⟨y, hy⟩ := key (β _) fun h => hx (hβ h)
  obtain ⟨y', hy'⟩ := key' (β' _) fun h => hx' (hβ' h)
  rw [hglue _ hx] at hy
  exact Sum.inl_ne_inr (hy'.symm.trans hy)

end Cobordism

end ClosedOrientedManifold
