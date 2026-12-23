/-
The natural numbers and the circle as conically smooth stratified spaces.
-/
import Canon.Lemmas.Topology.Conical.ChartFamily
import Canon.Topology.Stratified.Conical.Basics
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The natural numbers and the circle

Two conically smooth stratified spaces with one stratum that are not finite disjoint unions of
basics: the natural numbers have infinitely many components, and the circle is compact, connected
and not a point.

## Main definitions

* `Topology.Conical.naturals`, `Topology.Conical.circle`: the spaces, with maximal atlases through
  the points and through the arcs of length at most `2`.
* `Topology.Conical.arcChart`: the arcs.
* `Topology.Conical.natHom`, `Topology.Conical.arcHom`: the point and the line embedded in them.

## Main results

* `Topology.Conical.range_subsingleton_of_isBasic`: a basic maps to a point of a discrete space.
* `Topology.Conical.subsingleton_of_isBasic_of_compact`: a compact basic is a point.
* `Topology.Conical.exists_arcs`: the circle is covered by finitely many images of the line.
-/

open Set
open scoped NNReal

noncomputable section

namespace Topology.Conical

open ConicalLevel OpenPartialHomeomorph

/-! ### Basics -/

/-- A continuous map from a basic to a discrete space is constant. -/
theorem range_subsingleton_of_isBasic {U : ConicallySmoothStratifiedSpace} (hU : U.IsBasic)
    {D : Type} [TopologicalSpace D] [DiscreteTopology D] {f : U.carrier → D} (hf : Continuous f) :
    (range f).Subsingleton := by
  obtain ⟨φ, hφ, h⟩ := hU
  have hc := hf.comp (U.str.isOpenEmbedding_map hφ).continuous
  have key : ∀ z, f (φ.map z) = f (φ.map (0, OpenCone.apex)) := by
    rintro ⟨p, c⟩
    refine Eq.trans ?_ (PreconnectedSpace.constant (Y := D) inferInstance
      (f := fun p => f (φ.map (p, OpenCone.apex)))
      (hc.comp (continuous_id.prodMk continuous_const)) (x := p) (y := 0))
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, y, -, rfl⟩
    · rfl
    · have := PreconnectedSpace.constant (Y := D) inferInstance
        (f := fun s : ℝ => f (φ.map (p, OpenCone.mk (Real.toNNReal s) y)))
        (hc.comp (continuous_const.prodMk (OpenCone.continuous_mk.comp
          (continuous_real_toNNReal.prodMk continuous_const)))) (x := (t : ℝ)) (y := 0)
      simpa [OpenCone.mk_eq_apex_iff.2 rfl] using this
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  obtain ⟨u, rfl⟩ := range_eq_univ.1 h x
  obtain ⟨v, rfl⟩ := range_eq_univ.1 h y
  exact (key u).trans (key v).symm

/-- A compact basic is a point. -/
theorem subsingleton_of_isBasic_of_compact {U : ConicallySmoothStratifiedSpace} (hU : U.IsBasic)
    [CompactSpace U.carrier] : Subsingleton U.carrier := by
  obtain ⟨φ, hφ, h⟩ := hU
  have he := U.str.isOpenEmbedding_map hφ
  let e := he.isEmbedding.toHomeomorphOfSurjective (range_eq_univ.1 h)
  have : CompactSpace (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
    e.symm.compactSpace
  have : Nonempty (OpenCone φ.link.carrier) := ⟨OpenCone.apex⟩
  have : Subsingleton (EuclideanSpace ℝ (Fin φ.dim)) := by
    have : CompactSpace (EuclideanSpace ℝ (Fin φ.dim)) :=
      ⟨by simpa [Prod.fst_surjective.range_eq] using (isCompact_univ (X := EuclideanSpace ℝ (Fin φ.dim) ×
        OpenCone φ.link.carrier)).image continuous_fst⟩
    by_contra hne
    rw [not_subsingleton_iff_nontrivial] at hne
    exact noncompact_univ (EuclideanSpace ℝ (Fin φ.dim)) isCompact_univ
  have : IsEmpty φ.link.carrier := by
    refine ⟨fun w => ?_⟩
    have hb := (isCompact_univ (X := EuclideanSpace ℝ (Fin φ.dim) ×
      OpenCone φ.link.carrier)).image (NNReal.continuous_coe.comp
        (OpenCone.continuous_radius.comp continuous_snd))
    obtain ⟨C, hC⟩ := hb.bddAbove
    have := hC ⟨(0, OpenCone.mk (Real.toNNReal (|C| + 1)) w), mem_univ _, rfl⟩
    simp [OpenCone.radius_mk] at this
    linarith [le_abs_self C]
  exact e.symm.injective.subsingleton

/-! ### The natural numbers -/

/-- The chart of the natural numbers at `k`. -/
def natChart (k : ℕ) : BasicChart (upTo 1).Str (StratifiedSpace.oneStratum ℕ) :=
  ⟨0, StratifiedSpace.empty, emptyLink₁, fun _ => k⟩

theorem isOpenEmbedding_natChart (k : ℕ) : IsOpenEmbedding (natChart k).map :=
  .of_continuous_injective_isOpenMap continuous_const
    (fun _ _ _ => Prod.ext (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
      (Subsingleton.elim (α := OpenCone PEmpty) _ _))
    fun _ _ => isOpen_discrete _

theorem isPreAtlas_natCharts :
    (upTo 1).IsPreAtlas 1 (StratifiedSpace.oneStratum ℕ) (range natChart) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact inferInstanceAs (CompactSpace PEmpty)
  · rintro _ ⟨k, rfl⟩
    exact (zero_lt_one : (0 : ℕ∞) < 1)
  · rintro _ ⟨k, rfl⟩
    exact isStratifiedOpenEmbedding_of_emptyLink (isOpenEmbedding_natChart k)
      (WithUpper.toUpper PUnit.unit) fun _ => rfl
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun x u hx _ => ?_
    · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact isOpen_discrete _
    · exact ⟨_, mem_image_of_mem _ ⟨x, rfl⟩, ⟨(0, OpenCone.apex), rfl⟩,
        by rintro _ ⟨y, rfl⟩; exact hx⟩
  · rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ g hg
    refine isSmoothOpenEmbedding_emptyLink ?_ (fun _ => 0) (fun _ => 0)
      (fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _) contDiff_const
      (fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
      contDiffOn_const
    refine IsOpenEmbedding.of_comp g (isOpenEmbedding_natChart k') ?_
    rw [hg]
    exact isOpenEmbedding_natChart k

theorem exists_naturals :
    ∃ A : (upTo 1).Atlas 1 (StratifiedSpace.oneStratum ℕ), range natChart ⊆ A.charts := by
  refine exists_atlas_superset (hasRank_oneStratum _) ?_ isPreAtlas_natCharts
  refine .of_openCover (ι := ℕ) (fun _ => StratifiedSpace.oneStratum PUnit.{1})
    (fun k => ⟨⟨fun _ => k, continuous_const⟩,
      ⟨fun _ => WithUpper.toUpper PUnit.unit, continuous_const⟩, fun _ => rfl⟩)
    (fun _ => RelEmbedding.refl _) (fun _ => isCZeroStratified_oneStratum_point) (fun k => ?_)
    (fun _ _ => rfl) fun x => ⟨x, PUnit.unit, rfl⟩
  exact .of_continuous_injective_isOpenMap continuous_const
    (fun _ _ _ => Subsingleton.elim _ _) fun _ _ => isOpen_discrete _

/-- The natural numbers with one stratum and a maximal atlas through the points. -/
def naturals : ConicallySmoothStratifiedSpace :=
  ⟨_, 1, exists_naturals.choose⟩

/-- A natural number as an embedding of the point. -/
def natHom (k : ℕ) : Snglr.of (euclidean 0) ⟶ Snglr.of naturals :=
  let φ : BasicChart ConicallySmoothStructure naturals.toStratifiedSpace :=
    BasicChart.mapStr (fun _ => toStructure 1) (natChart k)
  haveI : IsEmpty φ.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  ⟨fun _ => k,
    isConicallySmoothOpenEmbedding_chart (Y := naturals) (φ := φ)
      (Set.mem_image_of_mem (BasicChart.mapStr fun _ => toStructure 1)
        (exists_naturals.choose_spec ⟨k, rfl⟩))⟩

/-! ### The circle -/

/-- The arc of the circle of radius `r` around `exp c`, as a map of the line. -/
def arc (c : EuclideanSpace ℝ (Fin 1)) (r : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : Circle :=
  Circle.exp (univBall c r x 0)

/-- The chart of the circle onto an arc. -/
def arcChart (c : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    BasicChart (upTo 1).Str (StratifiedSpace.oneStratum Circle) :=
  ⟨1, StratifiedSpace.empty, emptyLink₁, fun x => arc c r x.1⟩

theorem abs_univBall_sub_lt (c : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin 1)) : |univBall c r x 0 - c 0| < r := by
  have h : univBall c r x ∈ Metric.ball c r := range_univBall c hr ▸ mem_range_self x
  rw [Metric.mem_ball, dist_eq_norm] at h
  calc |univBall c r x 0 - c 0| = ‖(univBall c r x - c) 0‖ := by simp
    _ ≤ ‖univBall c r x - c‖ := PiLp.norm_apply_le _ _
    _ < r := h

theorem eq_of_exp_eq {s t : ℝ} (h : Circle.exp s = Circle.exp t) (hst : |s - t| < 4) : s = t := by
  obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h
  rw [add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hst
  have hm : |(m : ℝ)| < 1 := by nlinarith [Real.two_le_pi, abs_nonneg (m : ℝ)]
  have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm)
  simp [this]

theorem isOpenEmbedding_arc (c : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    IsOpenEmbedding (arc c r) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  refine .of_continuous_injective_isOpenMap
    (Circle.exp.continuous.comp (e.continuous.comp (continuous_univBall c r))) (fun x y h => ?_)
    (isLocalHomeomorph_circleExp.isOpenMap.comp (e.isOpenMap.comp
      ((univBall c r).isOpenEmbedding (univBall_source c r)).isOpenMap))
  refine ((univBall c r).isOpenEmbedding (univBall_source c r)).injective
    (PiLp.ext fun i => ?_)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hx := abs_lt.1 (abs_univBall_sub_lt c hr x)
  have hy := abs_lt.1 (abs_univBall_sub_lt c hr y)
  exact eq_of_exp_eq h (abs_lt.2 ⟨by linarith, by linarith⟩)

theorem isOpenEmbedding_arcChart (c : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : IsOpenEmbedding (arcChart c r).map :=
  (isOpenEmbedding_arc c hr hr1).comp (Homeomorph.prodUnique _ _).isOpenEmbedding

theorem univBall_add (c v : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin 1)) : univBall (c + v) r x = univBall c r x + v := by
  rw [univBall, dif_pos hr, univBall, dif_pos hr]
  exact (add_assoc _ _ _).symm

theorem isPreAtlas_arcCharts :
    (upTo 1).IsPreAtlas 1 (StratifiedSpace.oneStratum Circle)
      {φ | ∃ c r, 0 < r ∧ r ≤ 1 ∧ φ = arcChart c r} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨c, r, -, -, rfl⟩
    exact inferInstanceAs (CompactSpace PEmpty)
  · rintro _ ⟨c, r, -, -, rfl⟩
    exact (zero_lt_one : (0 : ℕ∞) < 1)
  · rintro _ ⟨c, r, hr, hr1, rfl⟩
    exact isStratifiedOpenEmbedding_of_emptyLink (isOpenEmbedding_arcChart c hr hr1)
      (WithUpper.toUpper PUnit.unit) fun _ => rfl
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun z u hz hu => ?_
    · rintro _ ⟨_, ⟨c, r, hr, hr1, rfl⟩, rfl⟩
      exact (isOpenEmbedding_arcChart c hr hr1).isOpen_range
    · obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
      let p : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (hu.preimage
        (show Continuous fun q : EuclideanSpace ℝ (Fin 1) => Circle.exp (q 0) from
          Circle.exp.continuous.comp (by fun_prop))) p (by simpa [p] using hz)
      have hr' : 0 < min r 1 := lt_min hr one_pos
      refine ⟨_, mem_image_of_mem _ ⟨p, min r 1, hr', min_le_right _ _, rfl⟩,
        ⟨(0, OpenCone.apex), ?_⟩, ?_⟩
      · change Circle.exp (univBall p (min r 1) 0 0) = Circle.exp t
        simp [p]
      · rintro _ ⟨y, rfl⟩
        exact hsub (Metric.ball_subset_ball (min_le_left r 1)
          (range_univBall p hr' ▸ mem_range_self y.1))
  · rintro _ ⟨c, r, hr, hr1, rfl⟩ _ ⟨c', r', hr', hr1', rfl⟩ g hg
    let x₀ : EuclideanSpace ℝ (Fin 1) × OpenCone StratifiedSpace.empty.carrier :=
      (0, OpenCone.apex)
    let v := univBall c' r' (g x₀).1 - c
    refine isSmoothOpenEmbedding_of_univBall (c := c + v) (c' := c') hr hr' fun x => ?_
    rw [univBall_add c v hr]
    refine PiLp.ext fun i => ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hexp : ∀ y, Circle.exp (univBall c' r' (g y).1 0) = Circle.exp (univBall c r y.1 0) :=
      fun y => congrFun hg y
    refine eq_of_exp_eq ?_ ?_
    · have h0 := hexp x₀
      simp only [x₀, univBall_apply_zero] at h0
      simp only [PiLp.add_apply, v, PiLp.sub_apply, Circle.exp_add, Circle.exp_sub, hexp x, x₀, h0]
      simp
    · have h₁ := abs_lt.1 (abs_univBall_sub_lt c' hr' (g x).1)
      have h₂ := abs_lt.1 (abs_univBall_sub_lt c' hr' (g x₀).1)
      have h₃ := abs_lt.1 (abs_univBall_sub_lt c hr x.1)
      simp only [PiLp.add_apply, v, PiLp.sub_apply]
      exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem exists_circle :
    ∃ A : (upTo 1).Atlas 1 (StratifiedSpace.oneStratum Circle),
      {φ | ∃ c r, 0 < r ∧ r ≤ 1 ∧ φ = arcChart c r} ⊆ A.charts := by
  refine exists_atlas_superset (hasRank_oneStratum _) ?_ isPreAtlas_arcCharts
  refine .of_openCover (ι := EuclideanSpace ℝ (Fin 1))
    (fun _ => StratifiedSpace.oneStratum (EuclideanSpace ℝ (Fin 1)))
    (fun c => ⟨⟨arc c 1, (isOpenEmbedding_arc c one_pos le_rfl).continuous⟩,
      ⟨fun _ => WithUpper.toUpper PUnit.unit, continuous_const⟩, fun _ => rfl⟩)
    (fun _ => RelEmbedding.refl _) (fun _ => isCZeroStratified_oneStratum_euclidean 1)
    (fun c => isOpenEmbedding_arc c one_pos le_rfl) (fun _ _ => rfl) fun z => ?_
  obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
  exact ⟨EuclideanSpace.single 0 t, 0, by simp [arc]⟩

/-- The circle with one stratum and a maximal atlas through the arcs. -/
def circle : ConicallySmoothStratifiedSpace :=
  ⟨_, 1, exists_circle.choose⟩

/-- The arc around `exp c` of radius one as an embedding of the line. -/
def arcHom (c : EuclideanSpace ℝ (Fin 1)) : Snglr.of (euclidean 1) ⟶ Snglr.of circle :=
  let φ : BasicChart ConicallySmoothStructure circle.toStratifiedSpace :=
    BasicChart.mapStr (fun _ => toStructure 1) (arcChart c 1)
  haveI : IsEmpty φ.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  ⟨fun x => arc c 1 x,
    isConicallySmoothOpenEmbedding_chart (Y := circle) (φ := φ)
      (Set.mem_image_of_mem (BasicChart.mapStr fun _ => toStructure 1)
        (exists_circle.choose_spec ⟨c, 1, one_pos, le_rfl, rfl⟩))⟩

/-- Finitely many embedded lines cover the circle. -/
theorem exists_arcs : ∃ s : Finset (EuclideanSpace ℝ (Fin 1)),
    ⋃ c : s, range (arcHom c.1).1 = (univ : Set Circle) := by
  obtain ⟨s, hs⟩ := (isCompact_univ (X := Circle)).elim_finite_subcover
    (fun c => range (arc c 1)) (fun c => (isOpenEmbedding_arc c one_pos le_rfl).isOpen_range)
    (fun z _ => by
      obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
      exact mem_iUnion.2 ⟨EuclideanSpace.single 0 t, 0, by simp [arc]⟩)
  refine ⟨s, eq_univ_of_forall fun z => ?_⟩
  obtain ⟨c, hc⟩ := mem_iUnion.1 (hs (mem_univ z))
  obtain ⟨hcs, hz⟩ := mem_iUnion.1 hc
  exact mem_iUnion.2 ⟨⟨c, hcs⟩, hz⟩

end Topology.Conical
