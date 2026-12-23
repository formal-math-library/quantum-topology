/-
The coordinates of the height flow of a balanced diagram about its surface.
-/
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Sutured.DiagramOfField.Circles
import Canon.Lemmas.Sutured.DiagramOfField.SlabCoordinates
import Canon.Lemmas.Sutured.DiagramOfField.SuturedFlow
import Canon.Lemmas.Sutured.GeneratorSpinc.Trajectory
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram
import Canon.Lemmas.Sutured.Slides.SideRetraction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The flow coordinates about the surface of a diagram

The height flow of a balanced diagram carries the product of the line and the surface onto an
open part of the interior, by a diffeomorphism that takes the line direction to the field.  The
points of the circles move to the zeros of the field, uniformly on each circle.

## Main definitions

* `Sutured.CountedSpinc.IsDiagramFlow D v Θ s`: the field of the diagram, slowed down outside
  the levels between `-s` and `s`, which hold all zeros, with its flow.
* `Sutured.CountedSpinc.flowMap D Θ`: the time and a point of the surface give the moved point.

## Main results

* `Sutured.CountedSpinc.IsDiagramFlow.isOpenEmbedding_flowMap`.
* `Sutured.CountedSpinc.IsDiagramFlow.eventually_flowMap_lower_mem`,
  `Sutured.CountedSpinc.IsDiagramFlow.eventually_flowMap_upper_mem`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold Topology

noncomputable section

namespace Sutured.CountedSpinc

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- The field `v`, with flow `Θ`, is the field of the diagram between the levels `-s` and `s`,
which hold all its zeros, and vanishes only there or at the extreme levels. -/
structure IsDiagramFlow (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (Θ : ℝ → M → M) (s : ℝ) : Prop where
  /-- The flow. -/
  flow : IsHeightFlow v D.height Θ
  /-- The band is not empty. -/
  pos : 0 < s
  /-- Between the levels the field is that of the diagram. -/
  eq_field : ∀ q, |D.height q| ≤ s → v q = D.field q
  /-- The zeros lie between the levels. -/
  abs_height_lt : ∀ q, D.field q = 0 → |D.height q| < s
  /-- There are no other zeros. -/
  eq_zero_iff : ∀ q, v q = 0 ↔ 1 ≤ |D.height q| ∨ D.field q = 0

/-- A balanced diagram has such a flow. -/
theorem exists_isDiagramFlow : ∃ v Θ s, IsDiagramFlow D v Θ s := by
  have hgl := D.isGradientLike
  set T : Set M := range D.lowerZero ∪ range D.upperZero
  have hT : T.Finite := (finite_range _).union (finite_range _)
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s ∧ ∀ q ∈ T, |D.height q| < s :=
    Filter.Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds one_pos))
      (hT.eventually_all.2 fun q hq => nhdsWithin_le_nhds
        (eventually_gt_nhds (hgl.abs_lt_one_of_zero ((hgl.2.2.2.1 q).2 hq))))
  obtain ⟨s, ⟨h0, hs⟩, h1⟩ := (hev.and eventually_mem_nhdsWithin).exists
  obtain ⟨v, Θ, h, hvw, hv0⟩ :=
    hgl.exists_heightFlow D.tori_eq_empty h0.le h1 fun q => hgl.abs_lt_one_of_zero
  exact ⟨v, Θ, s, h, h0, hvw, fun q hq => hs q ((hgl.2.2.2.1 q).1 hq), hv0⟩

/-- The point of the surface moved for the given time. -/
def flowMap (Θ : ℝ → M → M) (x : ℝ × D.Surface) : M :=
  Θ x.1 (D.inclusion x.2)

namespace IsDiagramFlow

variable {D} {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {Θ : ℝ → M → M} {s : ℝ}
  (h : IsDiagramFlow D v Θ s)

include h

omit h in
/-- The surface lies in the interior at height zero. -/
theorem inclusion_mem (p : D.Surface) :
    D.inclusion p ∈ (𝓡∂ 3).interior M ∧ D.height (D.inclusion p) = 0 :=
  D.range_inclusion.subset ⟨p, rfl⟩

/-- The field has no zero on the surface. -/
theorem field_inclusion_ne_zero (p : D.Surface) : v (D.inclusion p) ≠ 0 := by
  intro h0
  rcases (h.eq_zero_iff _).1 h0 with h1 | h1
  · rw [(inclusion_mem p).2, abs_zero] at h1; linarith
  · rcases (D.isGradientLike.2.2.2.1 _).1 h1 with ⟨i, hi⟩ | ⟨j, hj⟩
    · have := (D.isGradientLike.2.2.2.2.1 i).2
      rw [hi, (inclusion_mem p).2] at this
      exact lt_irrefl _ this
    · have := (D.isGradientLike.2.2.2.2.2.1 j).2
      rw [hj, (inclusion_mem p).2] at this
      exact lt_irrefl _ this

/-- The moved points are in the interior. -/
theorem flowMap_mem_interior (x : ℝ × D.Surface) : flowMap D Θ x ∈ (𝓡∂ 3).interior M :=
  (h.flow.mem_interior_iff _ _).2 (inclusion_mem x.2).1

/-- The field has no zero at the moved points. -/
theorem field_flowMap_ne_zero (x : ℝ × D.Surface) : v (flowMap D Θ x) ≠ 0 :=
  h.flow.field_flow_ne_zero (h.field_inclusion_ne_zero x.2) _

/-- The moved points reach the surface after the opposite time. -/
theorem levelTime_flowMap (x : ℝ × D.Surface) :
    levelTime D.height Θ 0 (flowMap D Θ x) = -x.1 ∧
      levelPoint D.height Θ 0 (flowMap D Θ x) = D.inclusion x.2 := by
  have hback : Θ (-x.1) (flowMap D Θ x) = D.inclusion x.2 := h.flow.flow_neg_flow _ _
  have h1 : levelTime D.height Θ 0 (flowMap D Θ x) = -x.1 :=
    h.flow.levelTime_eq (h.field_flowMap_ne_zero x) (by rw [hback, (inclusion_mem x.2).2])
  exact ⟨h1, by rw [levelPoint, h1, hback]⟩

/-- The moved point determines time and point. -/
theorem injective_flowMap : Injective (flowMap D Θ) := fun x y hxy => by
  obtain ⟨h1, h2⟩ := h.levelTime_flowMap x
  obtain ⟨h3, h4⟩ := h.levelTime_flowMap y
  exact Prod.ext (neg_injective (h1.symm.trans (hxy ▸ h3)))
    (D.isEmbedding.injective (h2.symm.trans (hxy ▸ h4)))

/-- The flow coordinates are smooth. -/
theorem contMDiff_flowMap :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3) ∞ (flowMap D Θ) := fun x =>
  ContMDiffAt.comp (g := fun p : ℝ × M => Θ p.1 p.2)
    (f := fun y : ℝ × D.Surface => (y.1, D.inclusion y.2)) x
    (h.flow.contMDiffAt_flow (inclusion_mem x.2).1)
    (contMDiffAt_fst.prodMk (D.contMDiff.contMDiffAt.comp x contMDiffAt_snd))

/-- The flow coordinates are continuous. -/
theorem continuous_flowMap : Continuous (flowMap D Θ) :=
  h.flow.continuous_flow.comp (continuous_fst.prodMk (D.isEmbedding.continuous.comp continuous_snd))

/-- The flow coordinates are an open embedding. -/
theorem isOpenEmbedding_flowMap : IsOpenEmbedding (flowMap D Θ) := by
  classical
  set U : Set M := {q | q ∈ (𝓡∂ 3).interior M ∧ v q ≠ 0 ∧ ∃ t, D.height (Θ t q) = 0}
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun q ⟨hqi, hq, hex⟩ => by
    filter_upwards [(Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds hqi,
      h.flow.eventually_field_ne_zero hq, h.flow.eventually_levelTime_mem hq hex one_pos]
      with y hy1 hy2 hy3 using ⟨hy1, hy2, hy3.1⟩
  have hrange : range (flowMap D Θ) = U := by
    refine Set.ext fun q => ⟨?_, fun ⟨hqi, hq, t, ht⟩ => ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨h.flowMap_mem_interior x, h.field_flowMap_ne_zero x, -x.1,
        (congrArg D.height (h.flow.flow_neg_flow _ _)).trans (inclusion_mem x.2).2⟩
    · obtain ⟨p, hp⟩ := D.range_inclusion.symm.subset
        ⟨(h.flow.mem_interior_iff t q).2 hqi, ht⟩
      exact ⟨(-t, p), by rw [flowMap, hp, h.flow.flow_neg_flow]⟩
  refine ⟨?_, hrange ▸ hU⟩
  set J : ℝ × D.Surface → range (flowMap D Θ) := rangeFactorization (flowMap D Θ)
  let g : range (flowMap D Θ) → ℝ × D.Surface := fun q => q.2.choose
  have hgJ : LeftInverse g J := fun x => h.injective_flowMap (J x).2.choose_spec
  have hg : Continuous g := by
    have hlev : ∀ q : range (flowMap D Θ), levelTime D.height Θ 0 q = -(g q).1 ∧
        levelPoint D.height Θ 0 q = D.inclusion (g q).2 := fun q => by
      have := h.levelTime_flowMap (g q)
      rwa [show flowMap D Θ (g q) = q from q.2.choose_spec] at this
    refine Continuous.prodMk ?_ (D.isEmbedding.isInducing.continuous_iff.2 ?_)
    · refine (continuous_iff_continuousAt.2 fun q => ?_).congr fun q =>
        show -levelTime D.height Θ 0 q = (g q).1 by rw [(hlev q).1, neg_neg]
      obtain ⟨-, hq, hex⟩ := hrange.subset q.2
      exact ((h.flow.continuousAt_levelTime hq hex).comp continuousAt_subtype_val).neg
    · refine (continuous_iff_continuousAt.2 fun q => ?_).congr fun q =>
        show levelPoint D.height Θ 0 q = _ from (hlev q).2
      obtain ⟨-, hq, hex⟩ := hrange.subset q.2
      exact (h.flow.continuousAt_flow_levelTime hq hex).comp continuousAt_subtype_val
  exact Topology.IsEmbedding.subtypeVal.comp
    (IsEmbedding.of_leftInverse hgJ hg (h.continuous_flowMap.codRestrict _))

/-- The differential of the flow coordinates takes the line direction to the field. -/
theorem mfderiv_flowMap_fst (x : ℝ × D.Surface) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3) (flowMap D Θ) x ((1 : ℝ), (0 : ℂ)) =
      v (flowMap D Θ x) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun t : ℝ => (t, x.2)) x.1
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℂ)) :=
    (hasMFDerivAt_id x.1).prodMk (hasMFDerivAt_const x.2 x.1)
  have h2 := HasMFDerivAt.comp x.1
    (g := flowMap D Θ) ((h.contMDiff_flowMap (x.1, x.2)).mdifferentiableAt (by simp)).hasMFDerivAt h1
  have h3 := (h.flow.isMIntegralCurve (D.inclusion x.2) x.1).mfderiv
  rw [show (fun t => Θ t (D.inclusion x.2)) = flowMap D Θ ∘ fun t => (t, x.2) from rfl,
    h2.mfderiv] at h3
  have h4 := DFunLike.congr_fun h3 (1 : ℝ)
  exact h4.trans (one_smul ℝ (v (flowMap D Θ x)))

/-- The flow coordinates have an injective differential. -/
theorem injective_mfderiv_flowMap (x : ℝ × D.Surface) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3) (flowMap D Θ) x) := by
  have hJ := (h.contMDiff_flowMap x).mdifferentiableAt (n := ∞) (by simp)
  have hq := h.flowMap_mem_interior x
  have hv := h.field_flowMap_ne_zero x
  have hex : ∃ t, D.height (Θ t (flowMap D Θ x)) = 0 :=
    ⟨-x.1, (congrArg D.height (h.flow.flow_neg_flow _ _)).trans (inclusion_mem x.2).2⟩
  have hτ := (h.flow.contMDiffAt_levelTime hq hv hex).mdifferentiableAt (n := ∞) (by simp)
  have hπ := (h.flow.contMDiffAt_flow_levelTime hq hv hex).mdifferentiableAt (n := ∞) (by simp)
  -- the two components come back
  have e1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ)
      (fun y => levelTime D.height Θ 0 (flowMap D Θ y)) x
      (-ContinuousLinearMap.fst ℝ ℝ ℂ) := by
    rw [show (fun y => levelTime D.height Θ 0 (flowMap D Θ y)) = fun y : ℝ × D.Surface => -y.1 from
      funext fun y => (h.levelTime_flowMap y).1]
    exact (hasMFDerivAt_fst x).neg
  have e2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3)
      (fun y => levelPoint D.height Θ 0 (flowMap D Θ y)) x
      ((mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion x.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) := by
    rw [show (fun y => levelPoint D.height Θ 0 (flowMap D Θ y)) = D.inclusion ∘ Prod.snd from
      funext fun y => (h.levelTime_flowMap y).2]
    exact ((D.contMDiff x.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp x (hasMFDerivAt_snd x)
  have d1 := hasMFDerivAt_unique (hτ.hasMFDerivAt.comp x hJ.hasMFDerivAt) e1
  have d2 := hasMFDerivAt_unique (HasMFDerivAt.comp x
    (g := fun q => Θ (levelTime D.height Θ 0 q) q) hπ.hasMFDerivAt hJ.hasMFDerivAt) e2
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  have h1 : -u.1 = (0 : ℝ) := by
    refine (DFunLike.congr_fun d1 u).symm.trans ?_
    exact (congrArg _ hu).trans (ContinuousLinearMap.map_zero _)
  have h2 : mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion x.2 u.2 = 0 := by
    refine (DFunLike.congr_fun d2 u).symm.trans ?_
    exact (congrArg _ hu).trans (ContinuousLinearMap.map_zero _)
  exact Prod.ext (neg_eq_zero.1 h1)
    (D.injective_mfderiv x.2 (h2.trans (ContinuousLinearMap.map_zero _).symm))

/-- The points of a lower circle are those that flow back to its zero. -/
theorem mem_lower_iff (i : Fin D.size) (p : D.Surface) :
    p ∈ range (D.lower i) ↔
      Tendsto (fun t => flowMap D Θ (t, p)) atBot (𝓝 (D.lowerZero i)) := by
  have heq := h.flow.ascendingTrace_eq h.pos.le h.eq_field
    (fun c t hc => D.isGradientLike.mfderiv_nonneg_of_curve hc)
    (h.abs_height_lt _ ((D.isGradientLike.2.2.2.1 _).2 (Or.inl ⟨i, rfl⟩))).le
  rw [← D.isEmbedding.injective.mem_set_image, D.range_lower i, D.range_inclusion]
  constructor
  · rintro ⟨⟨h1, h2⟩, hc⟩
    exact (heq.subset ⟨h1, h2, hc⟩).2.2
  · intro ht
    have := heq.symm.subset ⟨(inclusion_mem p).1, (inclusion_mem p).2, ht⟩
    exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩

/-- The points of an upper circle are those that flow to its zero. -/
theorem mem_upper_iff (j : Fin D.size) (p : D.Surface) :
    p ∈ range (D.upper j) ↔
      Tendsto (fun t => flowMap D Θ (-t, p)) atBot (𝓝 (D.upperZero j)) := by
  have heq := h.flow.neg.ascendingTrace_eq (w := fun q => -D.field q) h.pos.le
    (fun q hq => congrArg Neg.neg (h.eq_field q (by simpa using hq)))
    (fun c t hc => D.isGradientLike.mfderiv_nonneg_of_curve_neg hc) (p := D.upperZero j)
    (by simpa using (h.abs_height_lt _ ((D.isGradientLike.2.2.2.1 _).2 (Or.inr ⟨j, rfl⟩))).le)
  rw [← D.isEmbedding.injective.mem_set_image, D.range_upper j, D.range_inclusion]
  constructor
  · rintro ⟨⟨h1, h2⟩, hc⟩
    exact (heq.subset (mem_ascendingTrace_neg.2 ⟨h1, h2, hc⟩)).2.2
  · intro ht
    have := mem_ascendingTrace_neg.1
      (heq.symm.subset ⟨(inclusion_mem p).1, neg_eq_zero.2 (inclusion_mem p).2, ht⟩)
    exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩

/-- A lower circle flows back uniformly to its zero. -/
theorem eventually_flowMap_lower_mem (i : Fin D.size) {U : Set M} (hU : U ∈ 𝓝 (D.lowerZero i)) :
    ∀ᶠ t in atBot, ∀ z : Circle, flowMap D Θ (t, D.lower i z) ∈ U := by
  refine h.flow.eventually_forall_flow_mem (c := ⟨fun z => D.inclusion (D.lower i z),
    D.isEmbedding.continuous.comp (D.isCurveFamily_lower.continuous i)⟩)
    (fun z => (h.mem_lower_iff i _).1 (mem_range_self z)) ?_ hU
  refine ((finite_range D.lowerZero).union (finite_range D.upperZero)).subset fun q hq => ?_
  rcases (h.eq_zero_iff q).1 hq.1 with h1 | h1
  · exact absurd h1 (not_le.2 (hq.2 ▸ D.isGradientLike.abs_lt_one_of_zero
      ((D.isGradientLike.2.2.2.1 _).2 (Or.inl ⟨i, rfl⟩))))
  · exact (D.isGradientLike.2.2.2.1 q).1 h1

/-- An upper circle flows uniformly to its zero. -/
theorem eventually_flowMap_upper_mem (j : Fin D.size) {U : Set M} (hU : U ∈ 𝓝 (D.upperZero j)) :
    ∀ᶠ t in atTop, ∀ z : Circle, flowMap D Θ (t, D.upper j z) ∈ U := by
  have hback := h.flow.neg.eventually_forall_flow_mem (c := ⟨fun z => D.inclusion (D.upper j z),
    D.isEmbedding.continuous.comp (D.isCurveFamily_upper.continuous j)⟩)
    (fun z => (h.mem_upper_iff j _).1 (mem_range_self z)) ?_ hU
  · filter_upwards [tendsto_neg_atTop_atBot.eventually hback] with t ht z
    simpa [flowMap] using ht z
  refine ((finite_range D.lowerZero).union (finite_range D.upperZero)).subset fun q hq => ?_
  rcases (h.eq_zero_iff q).1 (neg_eq_zero.1 hq.1) with h1 | h1
  · exact absurd h1 (not_le.2 (neg_injective hq.2 ▸ D.isGradientLike.abs_lt_one_of_zero
      ((D.isGradientLike.2.2.2.1 _).2 (Or.inr ⟨j, rfl⟩))))
  · exact (D.isGradientLike.2.2.2.1 q).1 h1

/-- A point of a lower circle stays strictly between the levels while it flows back. -/
theorem abs_height_lower_lt (i : Fin D.size) {p : D.Surface} (hp : p ∈ range (D.lower i)) {t : ℝ}
    (ht : t ≤ 0) : |D.height (flowMap D Θ (t, p))| < s := by
  have h1 := (h.flow.monotone_height (D.inclusion p)).le_of_tendsto
    ((h.flow.contMDiff_height.continuous.tendsto _).comp ((h.mem_lower_iff i p).1 hp)) t
  have h2 := h.flow.monotone_height (D.inclusion p) ht
  simp only [h.flow.map_zero, (inclusion_mem p).2] at h2
  have h3 := abs_lt.1 (h.abs_height_lt _ ((D.isGradientLike.2.2.2.1 _).2 (Or.inl ⟨i, rfl⟩)))
  exact abs_lt.2 ⟨by linarith [show D.height (D.lowerZero i) ≤ D.height (flowMap D Θ (t, p)) from h1],
    lt_of_le_of_lt h2 h.pos⟩

/-- A point of an upper circle stays strictly between the levels while it flows on. -/
theorem abs_height_upper_lt (j : Fin D.size) {p : D.Surface} (hp : p ∈ range (D.upper j)) {t : ℝ}
    (ht : 0 ≤ t) : |D.height (flowMap D Θ (t, p))| < s := by
  have h1 := (h.flow.neg.monotone_height (D.inclusion p)).le_of_tendsto
    ((h.flow.contMDiff_height.neg.continuous.tendsto _).comp ((h.mem_upper_iff j p).1 hp)) (-t)
  simp only [neg_neg] at h1
  have h2 := h.flow.monotone_height (D.inclusion p) ht
  simp only [h.flow.map_zero, (inclusion_mem p).2] at h2
  have h3 := abs_lt.1 (h.abs_height_lt _ ((D.isGradientLike.2.2.2.1 _).2 (Or.inr ⟨j, rfl⟩)))
  exact abs_lt.2 ⟨lt_of_lt_of_le (neg_lt_zero.2 h.pos) h2,
    by linarith [show -D.height (D.upperZero j) ≤ -D.height (flowMap D Θ (t, p)) from h1]⟩

/-- The moved crossing of a lower and an upper circle is the trajectory of the diagram. -/
theorem isMIntegralCurve_flowMap {i j : Fin D.size} {p : D.Surface} (hi : p ∈ range (D.lower i))
    (hj : p ∈ range (D.upper j)) :
    IsMIntegralCurve (fun t => flowMap D Θ (t, p)) D.field := fun t => by
  have hlt : |D.height (flowMap D Θ (t, p))| < s := by
    rcases le_total t 0 with ht | ht
    exacts [h.abs_height_lower_lt i hi ht, h.abs_height_upper_lt j hj ht]
  rw [← h.eq_field _ hlt.le]
  exact h.flow.isMIntegralCurve (D.inclusion p) t

end IsDiagramFlow

/-- A compact piece of the coordinates that lands in an open set has a neighbourhood of points
that lands there in the same times. -/
theorem exists_isOpen_flowMap_subset {Θ : ℝ → M → M} (hc : Continuous (flowMap D Θ)) {T : Set ℝ}
    (hT : IsCompact T) {C : Set D.Surface} (hC : IsCompact C) {O : Set M} (hO : IsOpen O)
    (hsub : ∀ t ∈ T, ∀ p ∈ C, flowMap D Θ (t, p) ∈ O) :
    ∃ V, IsOpen V ∧ C ⊆ V ∧ ∀ t ∈ T, ∀ p ∈ V, flowMap D Θ (t, p) ∈ O := by
  obtain ⟨A, V, -, hV, hA, hCV, hAV⟩ := generalized_tube_lemma hT hC (hO.preimage hc)
    fun x hx => hsub x.1 hx.1 x.2 hx.2
  exact ⟨V, hV, hCV, fun t ht p hp => hAV (mk_mem_prod (hA ht) hp)⟩

end Sutured.CountedSpinc
