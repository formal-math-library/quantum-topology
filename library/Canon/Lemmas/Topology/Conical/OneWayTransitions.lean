/-
Embeddings of basics without a condition on the inverse.
-/
import Canon.Lemmas.Topology.Conical.ChartsOffLocus
import Canon.Lemmas.Topology.Conical.Euclidean
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The inverse of a transition map

A conically smooth open embedding is an isomorphism onto its image (Ayala, Francis and Tanaka,
p. 8), so its inverse is conically smooth as well. The conditions that they list for the transition
maps of an atlas (p. 7) say nothing about the inverse. Taken by the letter they do not define the
smooth structures of a manifold: on `ℝⁿ` a maximal collection of basics may contain the identity
and, near `0`, the charts `x ↦ ‖x‖² x`.

## Main definitions

* `Topology.IsTransitionOneWay Y Z f`, `Topology.IsAtlasOneWay X A`: the conditions
  `IsConicallySmoothTransition` and `IsAtlasOfBasics` without the one on the inverse.

## Main results

* `Topology.exists_maximal_isAtlasOneWay`: on `ℝⁿ` some maximal collection that satisfies them is
  not the set of charts of a conically smooth structure.

## See more

* D. Ayala, J. Francis, H. L. Tanaka, *Factorization homology of stratified spaces*, section 1.1
-/

open Set Filter Topology OpenPartialHomeomorph

noncomputable section

namespace Topology

/-- The condition `IsConicallySmoothTransition` on an open embedding `f` of basics without the
condition on its inverse. -/
def IsTransitionOneWay {i j : ℕ} (Y Z : ConicallySmoothStratifiedSpace)
    (f : EuclideanSpace ℝ (Fin i) × OpenCone Y.carrier →
      EuclideanSpace ℝ (Fin j) × OpenCone Z.carrier) : Prop :=
  ((∀ x, (f x).2 ≠ OpenCone.apex) → IsChartOffLocus Y Z f) ∧
  ((∃ x, (f x).2 = OpenCone.apex) →
    (∀ ψ ∈ Y.charts, ∀ (k : ℕ) (l : EuclideanSpace ℝ (Fin k) ≃L[ℝ]
        EuclideanSpace ℝ (Fin i) × ℝ × EuclideanSpace ℝ (Fin ψ.dim)),
      IsChartOffLocus ⟨ψ.link, ψ.str⟩ Z fun z => f (ψ.coneChart _ (l z.1, z.2))) ∧
    ∀ k, HasConicalDerivatives k (EuclideanSpace ℝ (Fin i)) (EuclideanSpace ℝ (Fin j)) univ f)

/-- The conditions `IsAtlasOfBasics` on a collection of basics with these transition maps. -/
def IsAtlasOneWay (X : StratifiedSpace.{0})
    (A : Set (BasicChart ConicallySmoothStructure X)) : Prop :=
  (∀ φ ∈ A, CompactSpace φ.link.carrier ∧ (∃ c : LTSeries X.poset, c.length = φ.str.1) ∧
    IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin φ.dim)) φ.link) X.strat φ.map) ∧
  TopologicalSpace.IsTopologicalBasis ((fun φ => range φ.map) '' A) ∧
  ∀ φ ∈ A, ∀ ψ ∈ A, ∀ f, ψ.map ∘ f = φ.map →
    IsTransitionOneWay ⟨φ.link, φ.str⟩ ⟨ψ.link, ψ.str⟩ f

/-- Conically smooth transition maps satisfy the condition. -/
theorem IsConicallySmoothTransition.oneWay {i j : ℕ} {Y Z : ConicallySmoothStratifiedSpace}
    {f : EuclideanSpace ℝ (Fin i) × OpenCone Y.carrier →
      EuclideanSpace ℝ (Fin j) × OpenCone Z.carrier} (h : IsConicallySmoothTransition Y Z f) :
    IsTransitionOneWay Y Z f :=
  ⟨h.1, fun hl => ⟨(h.2 hl).1, (h.2 hl).2.1⟩⟩

/-- Over empty links, smooth maps satisfy the condition. -/
theorem isTransitionOneWay_of_contDiff {i j : ℕ} {Y Z : ConicallySmoothStratifiedSpace}
    [IsEmpty Y.carrier] [IsEmpty Z.carrier]
    {f : EuclideanSpace ℝ (Fin i) × OpenCone Y.carrier →
      EuclideanSpace ℝ (Fin j) × OpenCone Z.carrier}
    (hf : ContDiff ℝ (⊤ : ℕ∞) fun p => (f (p, OpenCone.apex)).1) : IsTransitionOneWay Y Z f :=
  ⟨fun h => (h (0, OpenCone.apex) (Subsingleton.elim _ _)).elim, fun _ =>
    ⟨fun ψ hψ => absurd (show ψ ∈ Y.str.charts from hψ) (by simp [Y.str.charts_eq_empty]),
      fun k => (hasConicalDerivatives_iff isOpen_univ).2
        (ConicallyContDiffAlong.of_contDiffOn isOpen_univ hf.contDiffOn)⟩⟩

namespace Conical

section Flatten

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem contDiffAt_flatten_symm {y : E} (hy : y ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E => (‖y‖ ^ 2) ^ (-(1 / 3) : ℝ) • y) y :=
  ((contDiffAt_id.norm_sq ℝ).rpow_const_of_ne (by simpa using hy)).smul contDiffAt_id

/-- The homeomorphism `x ↦ ‖x‖² x`. It is smooth, but its inverse is not smooth at `0`. -/
def flatten : E ≃ₜ E where
  toFun x := ‖x‖ ^ 2 • x
  invFun y := (‖y‖ ^ 2) ^ (-(1 / 3) : ℝ) • y
  left_inv x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have h : 0 < ‖x‖ ^ 2 := by positivity
    beta_reduce
    rw [norm_smul, smul_smul, norm_pow, norm_norm, show (‖x‖ ^ 2 * ‖x‖) ^ 2 = (‖x‖ ^ 2) ^ 3 by ring,
      ← Real.rpow_natCast, ← Real.rpow_mul h.le]
    norm_num [Real.rpow_neg_one, h.ne']
  right_inv y := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have h : 0 < ‖y‖ ^ 2 := by positivity
    have h3 : ((‖y‖ ^ 2) ^ (-(1 / 3) : ℝ)) ^ 3 = (‖y‖ ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h.le]
      norm_num [Real.rpow_neg_one]
    beta_reduce
    rw [norm_smul, smul_smul, Real.norm_of_nonneg (by positivity),
      show ((‖y‖ ^ 2) ^ (-(1 / 3) : ℝ) * ‖y‖) ^ 2 * (‖y‖ ^ 2) ^ (-(1 / 3) : ℝ) =
        ((‖y‖ ^ 2) ^ (-(1 / 3) : ℝ)) ^ 3 * ‖y‖ ^ 2 by ring, h3, inv_mul_cancel₀ h.ne', one_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    rcases eq_or_ne y 0 with rfl | hy
    · have h : ∀ y : E, ‖(‖y‖ ^ 2) ^ (-(1 / 3) : ℝ) • y‖ = ‖y‖ ^ (1 / 3 : ℝ) := fun y => by
        rcases eq_or_ne y 0 with rfl | hy
        · simp
        have h : 0 < ‖y‖ := by positivity
        rw [norm_smul, Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul h.le, ← Real.rpow_add_one h.ne']
        norm_num
      rw [ContinuousAt, smul_zero, tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [h]
      exact (continuous_norm.rpow_const fun _ => Or.inr (by norm_num)).tendsto' _ _ (by simp)
    · exact (contDiffAt_flatten_symm hy).continuousAt

theorem flatten_zero : flatten (0 : E) = 0 :=
  smul_zero _

theorem flatten_symm_zero : flatten.symm (0 : E) = 0 :=
  smul_zero _

theorem contDiff_flatten : ContDiff ℝ (⊤ : ℕ∞) (flatten : E → E) :=
  (contDiff_id.norm_sq ℝ).smul contDiff_id

theorem not_differentiableAt_flatten_symm [Nontrivial E] :
    ¬ DifferentiableAt ℝ (flatten.symm : E → E) 0 := by
  intro h
  have h1 : HasFDerivAt (flatten : E → E) (0 : E →L[ℝ] E) (flatten.symm 0) := by
    rw [flatten_symm_zero]
    simpa using! (hasStrictFDerivAt_norm_sq (0 : E)).hasFDerivAt.smul (hasFDerivAt_id 0)
  have h2 := h1.comp 0 h.hasFDerivAt
  rw [flatten.self_comp_symm, ContinuousLinearMap.zero_comp] at h2
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact hv (congrArg (fun L : E →L[ℝ] E => L v) ((hasFDerivAt_id 0).unique h2))

end Flatten

open ConicalLevel

/-- The chart of `ℝⁿ` onto the ball `B(0, r)`, as a chart of the structure. -/
private def ball (n : ℕ) (r : ℝ) :
    BasicChart ConicallySmoothStructure (euclidean n).toStratifiedSpace :=
  BasicChart.mapStr (fun _ => toStructure 1) (ballChart n 0 r)

private theorem ball_mem (n : ℕ) {r : ℝ} (hr : 0 < r) : ball n r ∈ (euclidean n).charts :=
  mem_image_of_mem _ ((exists_euclidean n).choose_spec ⟨0, r, hr, rfl⟩)

/-- The chart `x ↦ ‖x‖² x` on the ball `B(0, r)`. -/
def flatChart (n : ℕ) (r : ℝ) :
    BasicChart ConicallySmoothStructure (euclidean n).toStratifiedSpace :=
  ⟨n, StratifiedSpace.empty, toStructure 1 emptyLink₁,
    fun z => (flatten (univBall 0 r z.1) : EuclideanSpace ℝ (Fin n))⟩

/-- The charts of `ℝⁿ` that miss `0` or are onto, and the charts `x ↦ ‖x‖² x` near `0`. -/
def oneWayCharts (n : ℕ) :
    Set (BasicChart ConicallySmoothStructure (euclidean n).toStratifiedSpace) :=
  {φ | φ ∈ (euclidean n).charts ∧
    ((∀ z, φ.map z ≠ (0 : EuclideanSpace ℝ (Fin n))) ∨ range φ.map = univ)} ∪
    {φ | ∃ r, 0 < r ∧ φ = flatChart n r}

/-- The flat charts near `0` are small. -/
theorem exists_flatten_univBall_mem {n : ℕ} {u : Set (EuclideanSpace ℝ (Fin n))} (hu : IsOpen u)
    (h : 0 ∈ u) : ∃ r, 0 < r ∧ flatten (univBall (0 : EuclideanSpace ℝ (Fin n)) r 0) = 0 ∧
      ∀ z, flatten (univBall (0 : EuclideanSpace ℝ (Fin n)) r z) ∈ u := by
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.1 (hu.preimage flatten.continuous) 0
    (by rwa [mem_preimage, flatten_zero])
  exact ⟨r, hr, by rw [univBall_apply_zero, flatten_zero],
    fun z => hru (range_univBall 0 hr ▸ mem_range_self z)⟩

/-- The image of the flat chart is bounded. -/
theorem exists_forall_flatten_univBall_ne (n : ℕ) [NeZero n] {r : ℝ} (hr : 0 < r) :
    ∃ y, ∀ z, flatten (univBall (0 : EuclideanSpace ℝ (Fin n)) r z) ≠ y := by
  refine ⟨flatten (EuclideanSpace.single 0 r), fun z hz => ?_⟩
  have h := range_univBall (0 : EuclideanSpace ℝ (Fin n)) hr ▸ mem_range_self z
  rw [flatten.injective hz] at h
  simp [abs_of_pos hr] at h

/-- Off `0` the flat chart has a smooth inverse. -/
theorem contDiff_of_flatten_univBall {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (h0 : ∀ p, g p ≠ 0) {r : ℝ} (hr : 0 < r) (h : ∀ p, flatten (univBall 0 r (f p)) = g p) :
    ContDiff ℝ (⊤ : ℕ∞) f := by
  have h' : ∀ p, univBall 0 r (f p) = flatten.symm (g p) := fun p =>
    flatten.injective ((h p).trans (flatten.apply_symm_apply _).symm)
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun p => univBall (0 : EuclideanSpace ℝ (Fin n)) r (f p) := by
    rw [funext h', contDiff_iff_contDiffAt]
    exact fun p => (contDiffAt_flatten_symm (h0 p)).comp p hg.contDiffAt
  refine contDiffOn_univ.1 ((contDiffOn_univBall_symm.comp h1.contDiffOn fun p _ =>
    range_univBall 0 hr ▸ mem_range_self (f p)).congr fun p _ => ?_)
  exact ((univBall 0 r).left_inv
    (univBall_source (0 : EuclideanSpace ℝ (Fin n)) r ▸ mem_univ _)).symm

/-- The charts of a Euclidean space are smooth maps. -/
theorem contDiff_map_euclidean {n : ℕ}
    {φ : BasicChart ConicallySmoothStructure (euclidean n).toStratifiedSpace}
    (hφ : φ ∈ (euclidean n).charts) : ContDiff ℝ (F := EuclideanSpace ℝ (Fin n)) (⊤ : ℕ∞)
      fun p : EuclideanSpace ℝ (Fin φ.dim) => φ.map (p, OpenCone.apex) :=
  contDiffOn_univ.1 <| (contDiffOn_chart_lift contDiff_id hφ (identityChart_mem_euclidean n)
    (g := fun z => (φ.map z, OpenCone.apex)) fun _ _ => rfl).mono
      fun p _ => ⟨(φ.map (p, OpenCone.apex), OpenCone.apex), rfl⟩

theorem isAtlasOneWay_oneWayCharts (n : ℕ) [NeZero n] :
    IsAtlasOneWay (euclidean n).toStratifiedSpace (oneWayCharts n) := by
  have h := (isConicallySmoothAtlas_iff.1
    (euclidean n).str.isConicallySmoothAtlas_charts).2.1
  have hflat (r : ℝ) : IsOpenEmbedding (flatChart n r).map :=
    (flatten (E := EuclideanSpace ℝ (Fin n))).isOpenEmbedding.comp
      (isOpenEmbedding_univBall_fst 0 r)
  refine ⟨?_, TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun x u hx hu => ?_, ?_⟩
  · rintro _ (⟨hφ, -⟩ | ⟨r, hr, rfl⟩)
    · exact h.1 _ hφ
    · exact ⟨(h.1 _ (ball_mem n hr)).1, (h.1 _ (ball_mem n hr)).2.1,
        isStratifiedOpenEmbedding_of_emptyLink (hflat r) (WithUpper.toUpper PUnit.unit)
          fun _ => rfl⟩
  · rintro _ ⟨_, ⟨hφ, -⟩ | ⟨r, hr, rfl⟩, rfl⟩
    · exact (h.1 _ hφ).2.2.1.isOpen_range
    · exact (hflat r).isOpen_range
  · by_cases hx0 : x = (0 : EuclideanSpace ℝ (Fin n))
    · subst hx0
      obtain ⟨r, hr, h0, hru⟩ := exists_flatten_univBall_mem hu hx
      refine ⟨_, ⟨_, Or.inr ⟨r, hr, rfl⟩, rfl⟩, ⟨(0, OpenCone.apex), h0⟩, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact hru z.1
    · obtain ⟨_, ⟨φ, hφ, rfl⟩, hxφ, hφu⟩ := h.2.1.exists_subset_of_mem_open (a := x)
        (u := u ∩ {(0 : EuclideanSpace ℝ (Fin n))}ᶜ) ⟨hx, hx0⟩ (hu.inter isOpen_compl_singleton)
      exact ⟨_, ⟨φ, Or.inl ⟨hφ, Or.inl fun z => (hφu (mem_range_self z)).2⟩, rfl⟩, hxφ,
        fun y hy => (hφu hy).1⟩
  · rintro φ (⟨hφ, hφ0⟩ | ⟨r, hr, rfl⟩) ψ (⟨hψ, hψ0⟩ | ⟨s, hs, rfl⟩) f hf
    · exact (h.2.2 φ hφ ψ hψ f hf).oneWay
    · rcases hφ0 with hφ0 | hφ0
      · have := isEmpty_link_euclidean hφ
        have : IsEmpty (flatChart n s).link.carrier := inferInstanceAs (IsEmpty PEmpty)
        exact isTransitionOneWay_of_contDiff (Y := ⟨φ.link, φ.str⟩)
          (Z := ⟨(flatChart n s).link, (flatChart n s).str⟩)
          (contDiff_of_flatten_univBall (contDiff_map_euclidean hφ) (fun p => hφ0 _) hs
            fun p => congrFun hf _)
      · obtain ⟨y, hy⟩ := exists_forall_flatten_univBall_ne n hs
        obtain ⟨z, hz⟩ := (hφ0 ▸ mem_univ y : y ∈ range φ.map)
        exact absurd ((congrFun hf z).trans hz) (hy _)
    · have := isEmpty_link_euclidean hψ
      have : IsEmpty (flatChart n r).link.carrier := inferInstanceAs (IsEmpty PEmpty)
      exact isTransitionOneWay_of_contDiff (Y := ⟨(flatChart n r).link, (flatChart n r).str⟩)
        (Z := ⟨ψ.link, ψ.str⟩) <| contDiffOn_univ.1 <| (contDiffOn_chart_lift contDiff_flatten
          (ball_mem n hr) hψ (g := f) fun z _ => congrFun hf z).mono
            fun p _ => ⟨f (p, OpenCone.apex), congrFun hf _⟩
    · exact (h.2.2 _ (ball_mem n hr) _ (ball_mem n hs) f (funext fun z =>
        (flatten (E := EuclideanSpace ℝ (Fin n))).injective (congrFun hf z))).oneWay

end Conical

open Conical

/-- **Without a condition on the inverse** of a transition map there are too many maximal atlases of
basics: on `ℝⁿ`, for `n > 0`, one of them is not the set of charts of any conically smooth
structure. -/
theorem exists_maximal_isAtlasOneWay (n : ℕ) [NeZero n] :
    ∃ A, Maximal (IsAtlasOneWay (euclidean n).toStratifiedSpace) A ∧
      ∀ a : ConicallySmoothStructure (euclidean n).toStratifiedSpace, a.charts ≠ A := by
  obtain ⟨A, hA, hmax⟩ := exists_maximal_basics (fun φ hφ => hφ.2.2.1.isOpen_range)
    (isAtlasOneWay_oneWayCharts n)
  refine ⟨A, hmax, ?_⟩
  rintro a rfl
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := inferInstance
  have : IsEmpty (flatChart n 1).link.carrier := inferInstanceAs (IsEmpty PEmpty)
  have hU : IsOpen {p : E | flatten.symm p ∈ Metric.ball 0 1} :=
    Metric.isOpen_ball.preimage flatten.symm.continuous
  have hb {y : E} (hy : y ∈ Metric.ball 0 1) : univBall (0 : E) 1 ((univBall 0 1).symm y) = y :=
    (univBall 0 1).right_inv (univBall_target (0 : E) one_pos ▸ hy)
  have hι := hA (Or.inl ⟨identityChart_mem_euclidean n, Or.inr
    (eq_univ_of_forall fun x => ⟨(x, OpenCone.apex), rfl⟩)⟩)
  have h := contDiffOn_of_smoothOn (hU.preimage continuous_fst)
    (smoothOn_transition a hι (hA (Or.inr ⟨1, one_pos, rfl⟩))
      (fun z => ((univBall (0 : E) 1).symm (flatten.symm z.1), OpenCone.apex)) _ fun z hz => ?_)
  · have h0 : (0 : E) ∈ {p : E | flatten.symm p ∈ Metric.ball 0 1} := by
      rw [mem_ofPred_eq, flatten_symm_zero]
      exact Metric.mem_ball_self one_pos
    have h1 := ((contDiff_univBall (n := ⊤) (c := (0 : E)) (r := 1)).comp_contDiffOn h).contDiffAt
      (hU.mem_nhds h0)
    refine not_differentiableAt_flatten_symm ((h1.differentiableAt (by simp)).congr_of_eventuallyEq
      ?_)
    filter_upwards [hU.mem_nhds h0] with p hp
    exact (hb hp).symm
  · exact (congrArg flatten (hb hz)).trans (flatten.apply_symm_apply _)

end Topology
