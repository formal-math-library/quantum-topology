/-
The unit intervals over the points of a manifold of dimension zero: frame, orientation, ends.
-/
import Canon.Lemmas.Manifold.IntervalOverPoint

/-!
# Intervals over the points of a manifold of dimension zero

For a manifold `Y` of dimension `0`, the product `Y × Icc 0 1` is a disjoint union of unit
intervals, one over each point of `Y`. This file carries the frame and the standard orientation
of the interval over a point (`Canon.Lemmas.Manifold.IntervalOverPoint`) to this product, with no
reference to a notion of this library:

* `IntervalsOverPoints.frame`: the unit vector field in the direction of increasing parameter,
  continuous on the interval over each point (`IntervalsOverPoints.continuousOn_frame`), which
  is an open subset (`IntervalsOverPoints.slice_mem_nhds`);
* `IntervalsOverPoints.stdOrientation`: the orientation for which that field is positive, with
  its criteria at the two ends and its local frames
  (`IntervalsOverPoints.exists_frame_stdOrientation`);
* an embedding of a manifold of dimension `0` into `Y`, placed at the ends `0` or at the ends
  `1`, is a smooth embedding (`IntervalsOverPoints.isSmoothEmbedding_prodMk_bot`,
  `IntervalsOverPoints.isSmoothEmbedding_prodMk_top`), and the ends make up the boundary
  (`IntervalsOverPoints.boundary_eq`).
-/

open Set Module Manifold Fact.Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace IntervalsOverPoints

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Y]

/-- The unit vector field of the intervals over the points of `Y`, in the direction of increasing
parameter. -/
def frame (x : Y × Icc (0 : ℝ) 1) : TangentBundle ((𝓡 0).prod (𝓡∂ 1)) (Y × Icc (0 : ℝ) 1) :=
  ⟨x, ((0 : EuclideanSpace ℝ (Fin 0)),
    IntervalOverPoint.chartSign x.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))⟩

/-- The inclusion of the interval over a point as the interval over the point `y` of `Y`. -/
def slice (y : Y) (x : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) : Y × Icc (0 : ℝ) 1 := (y, x.2)

/-- The inclusion of the interval over a point of `Y` is smooth. -/
theorem contMDiff_slice (y : Y) :
    ContMDiff ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) ∞ (slice y) :=
  contMDiff_const.prodMk contMDiff_snd

/-- The inclusion of the interval over a point of `Y` carries the unit vector field to the unit
vector field. -/
theorem tangentMap_slice_frame (y : Y) (x : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) :
    tangentMap ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) (slice y) (IntervalOverPoint.frame x) =
      frame (y, x.2) := by
  have hs := IntervalOverPoint.subsingleton_euclidean_zero
  have h1 : MDifferentiableAt ((𝓡 0).prod (𝓡∂ 1)) (𝓡 0)
      (fun _ : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 => y) x := mdifferentiableAt_const
  have h2 : MDifferentiableAt ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1)
      (Prod.snd : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) x :=
    mdifferentiableAt_snd
  have h := mfderiv_prodMk h1 h2
  unfold tangentMap frame
  refine (Bundle.TotalSpace.ext_iff).2 ⟨rfl, heq_of_eq ?_⟩
  change mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) (fun z => (y, z.2)) x
    (IntervalOverPoint.frame x).2 = _
  rw [h, mfderiv_snd]
  exact Prod.ext (Subsingleton.elim _ _) rfl

/-- The intervals over the points of `Y` are open: `Y` is discrete. -/
theorem slice_mem_nhds (x : Y × Icc (0 : ℝ) 1) :
    ({x.1} ×ˢ univ : Set (Y × Icc (0 : ℝ) 1)) ∈ 𝓝 x := by
  have := IntervalOverPoint.subsingleton_euclidean_zero
  have : DiscreteTopology Y := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) Y
  exact prod_mem_nhds (isOpen_discrete _ |>.mem_nhds rfl) Filter.univ_mem

/-- The standard orientation of the intervals over the points of `Y`: the direction of increasing
parameter is positive. -/
def stdOrientation (x : Y × Icc (0 : ℝ) 1) :
    Orientation ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) x) (Fin 1) :=
  (IntervalOverPoint.frameBasis x.2).orientation

/-- A tangent vector is positive for the standard orientation exactly when its coordinate in the
preferred chart has the sign of that chart. -/
theorem orientation_eq_stdOrientation_iff (x : Y × Icc (0 : ℝ) 1)
    (c : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) x)) :
    c.orientation = stdOrientation x ↔
      0 < IntervalOverPoint.chartSign x.2 * WithLp.ofLp (c 0).2 0 :=
  IntervalOverPoint.orientation_eq_frameBasis_iff x.2 c

/-- At the ends `0` the positive vectors are those that point into the intervals. -/
theorem orientation_eq_stdOrientation_bot_iff (y : Y)
    (c : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) ((y, ⊥) : Y × Icc (0 : ℝ) 1))) :
    c.orientation = stdOrientation (y, ⊥) ↔ 0 < WithLp.ofLp (c 0).2 0 := by
  rw [orientation_eq_stdOrientation_iff, IntervalOverPoint.chartSign_bot, one_mul]

/-- At the ends `1` the positive vectors are those that point out of the intervals. -/
theorem orientation_eq_stdOrientation_top_iff (y : Y)
    (c : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) ((y, ⊤) : Y × Icc (0 : ℝ) 1))) :
    c.orientation = stdOrientation (y, ⊤) ↔ WithLp.ofLp (c 0).2 0 < 0 := by
  rw [orientation_eq_stdOrientation_iff, IntervalOverPoint.chartSign_top, neg_one_mul, neg_pos]

/-- The boundary of the intervals over the points of `Y` consists of their ends. -/
theorem boundary_eq :
    ((𝓡 0).prod (𝓡∂ 1)).boundary (Y × Icc (0 : ℝ) 1) = {x | x.2 = ⊥ ∨ x.2 = ⊤} := by
  rw [boundary_product]
  ext x
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

variable [IsManifold (𝓡 0) ∞ Y]

/-- The unit vector field is continuous on the interval over each point of `Y`. -/
theorem continuousOn_frame (y : Y) :
    ContinuousOn (frame : Y × Icc (0 : ℝ) 1 → _) ({y} ×ˢ univ) := by
  have h : ContinuousOn
      (fun x : Y × Icc (0 : ℝ) 1 => tangentMap ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) (slice y)
        (IntervalOverPoint.frame ((0 : EuclideanSpace ℝ (Fin 0)), x.2))) ({y} ×ˢ univ) :=
    (((contMDiff_slice y).continuous_tangentMap (by norm_num)).comp
      (IntervalOverPoint.continuous_frame.comp
        (continuous_const.prodMk continuous_snd))).continuousOn
  exact h.congr fun x hx =>
    ((tangentMap_slice_frame y _).trans (congrArg frame (Prod.ext hx.1.symm rfl))).symm

/-- The standard orientation has a continuous positive frame near every point: the unit vector
field on the interval through the point. -/
theorem exists_frame_stdOrientation (x₀ : Y × Icc (0 : ℝ) 1) :
    ∃ U ∈ 𝓝 x₀, ∃ v : Fin 1 → Y × Icc (0 : ℝ) 1 →
        TangentBundle ((𝓡 0).prod (𝓡∂ 1)) (Y × Icc (0 : ℝ) 1),
      (∀ i, ContinuousOn (v i) U) ∧ ∃ s : Bool, ∀ x ∈ U,
        ∃ b : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) x),
          (∀ i, (v i x).proj = x ∧ b i = (v i x).2) ∧ (b.orientation = stdOrientation x ↔ s) :=
  ⟨{x₀.1} ×ˢ univ, slice_mem_nhds x₀, fun _ => frame, fun _ => continuousOn_frame x₀.1, true,
    fun x _ => ⟨IntervalOverPoint.frameBasis x.2, fun i => ⟨rfl, by
      rw [Subsingleton.elim i 0]
      exact IntervalOverPoint.frameBasis_zero (((0 : EuclideanSpace ℝ (Fin 0)), x.2))⟩,
      iff_of_true rfl rfl⟩⟩

/-- A topological embedding of a manifold of dimension `0` into `Y`, placed at the height `t`,
is a smooth embedding as soon as the preferred chart at `t` sends `t` to the origin. -/
theorem isSmoothEmbedding_prodMk {Y' : Type*} [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Y'] [IsManifold (𝓡 0) ∞ Y'] {σ : Y' → Y}
    (hσ : Topology.IsEmbedding σ) (t : Icc (0 : ℝ) 1)
    (ht : (chartAt (EuclideanHalfSpace 1) t).extend (𝓡∂ 1) t = 0) :
    IsSmoothEmbedding (𝓡 0) ((𝓡 0).prod (𝓡∂ 1)) ∞
      (fun y : Y' => ((σ y, t) : Y × Icc (0 : ℝ) 1)) := by
  have := IntervalOverPoint.subsingleton_euclidean_zero
  refine ⟨IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun y => ?_,
    (isEmbedding_prodMkLeft t).comp hσ⟩
  have hcont : ContinuousAt (fun z : Y' => ((σ z, t) : Y × Icc (0 : ℝ) 1)) y :=
    (hσ.continuous.prodMk continuous_const).continuousAt
  exact IsImmersionAtOfComplement.mk_of_continuousAt hcont
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)))
    (chartAt _ y) (chartAt _ (σ y, t)) (mem_chart_source _ _)
    (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _)
    (IsManifold.chart_mem_maximalAtlas _)
    fun _ _ => Prod.ext (Subsingleton.elim _ _) ht

/-- A topological embedding of a manifold of dimension `0` into `Y`, placed at the ends `0` of
the intervals, is a smooth embedding. -/
theorem isSmoothEmbedding_prodMk_bot {Y' : Type*} [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Y'] [IsManifold (𝓡 0) ∞ Y'] {σ : Y' → Y}
    (hσ : Topology.IsEmbedding σ) :
    IsSmoothEmbedding (𝓡 0) ((𝓡 0).prod (𝓡∂ 1)) ∞
      (fun y : Y' => ((σ y, ⊥) : Y × Icc (0 : ℝ) 1)) :=
  isSmoothEmbedding_prodMk hσ ⊥ (by
    rw [Icc_chartedSpaceChartAt_of_le_top (show ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 from zero_lt_one)]
    exact IccLeftChart_extend_bot)

/-- A topological embedding of a manifold of dimension `0` into `Y`, placed at the ends `1` of
the intervals, is a smooth embedding. -/
theorem isSmoothEmbedding_prodMk_top {Y' : Type*} [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Y'] [IsManifold (𝓡 0) ∞ Y'] {σ : Y' → Y}
    (hσ : Topology.IsEmbedding σ) :
    IsSmoothEmbedding (𝓡 0) ((𝓡 0).prod (𝓡∂ 1)) ∞
      (fun y : Y' => ((σ y, ⊤) : Y × Icc (0 : ℝ) 1)) :=
  isSmoothEmbedding_prodMk hσ ⊤ (by
    have htop : (1 : ℝ) ≤ ((⊤ : Icc (0 : ℝ) 1) : ℝ) := le_rfl
    rw [Icc_chartedSpaceChartAt_of_top_le htop]
    exact IccRightChart_extend_top)

end IntervalsOverPoints
