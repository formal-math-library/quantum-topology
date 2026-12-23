/-
The punctured torus that joins a meridian disc to a parallel of the torus it meets.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.PlanePush
import Canon.Lemmas.Surface.PlanarPoint
import Canon.Lemmas.Surface.TypeUnion
import Canon.TopManifold.FramedSurface
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# A resolved intersection point in the disc times a torus

In the product of the closed disc with a torus `X`, the disc `D × x₀` and the torus `0 × X` meet
once.  Resolving the point gives a punctured torus bounded by a curve near `∂D × x₀`: in a chart
`ι` at `x₀` it is the graph of `ω ↦ ω⁻¹`, cut off, and its translates in the disc direction are
disjoint copies, so it is framed.  On the boundary the copy shifted by `v` runs through
`(z, ι (z - v)⁻¹)`, and so turns twice against the product framing.  The torus `1/2 × X` meets it
once, transversely.

## Main results

* `FarTopology.Rank.Base.isOfType_compl_chartBall`: the punctured torus and its boundary.
* `FarTopology.Rank.Base.isOpenEmbedding_graphTube`: the translates form a tube.
* `FarTopology.Rank.Base.graphTube_edgePoint`: the tube over the boundary.
* `FarTopology.Rank.Base.meetOnce_graphTube`,
  `FarTopology.Rank.Base.exists_crossingChart_graphTube`: the dual torus meets it once,
  transversely.
-/

open Metric Set Topology Function Filter
open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Rank.Base

variable {X : Type*} [TopologicalSpace X]

/-- The map of `X` that is `c` in the chart `ι` and `d` outside it. -/
def chartExtend {Y : Type*} (ι : ℂ → X) (c : ℂ → Y) (d : X → Y) : X → Y := extend ι c d

/-- The parameter of a translate: a point of the open disc of radius `1/2`. -/
def halfBall (v : ℂ) : ℂ := (2 : ℝ)⁻¹ • (Homeomorph.unitBall v : ℂ)

/-- The parameter of a translate has norm less than one half. -/
theorem norm_halfBall_lt (v : ℂ) : ‖halfBall v‖ < 1 / 2 := by
  have h := mem_ball_zero_iff.1 (Homeomorph.unitBall v).2
  rw [halfBall, norm_smul, norm_inv, Real.norm_two]
  linarith

/-- The parameter map of the translates fixes the origin. -/
theorem halfBall_zero : halfBall 0 = 0 := by simp [halfBall]

/-- The plane is carried by an open embedding onto the parameters. -/
theorem isOpenEmbedding_halfBall : IsOpenEmbedding halfBall :=
  ((Homeomorph.smulOfNeZero (2 : ℝ)⁻¹ (by norm_num)).isOpenEmbedding.comp
    ((isOpen_ball (x := (0 : ℂ)) (ε := 1)).isOpenEmbedding_subtypeVal.comp
      Homeomorph.unitBall.isOpenEmbedding))

/-- The parameters of the translates fill the open disc of radius one half. -/
theorem range_halfBall : range halfBall = ball 0 (1 / 2) := by
  ext u
  refine ⟨fun ⟨v, hv⟩ => hv ▸ mem_ball_zero_iff.2 (norm_halfBall_lt v), fun h => ?_⟩
  have h2 : (2 : ℝ) • u ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at h ⊢
    rw [norm_smul, Real.norm_two]
    linarith
  exact ⟨Homeomorph.unitBall.symm ⟨_, h2⟩, by simp [halfBall]⟩

variable {ι : ℂ → X} (hι : IsOpenEmbedding ι)
include hι

/-- In the chart an extended map is the map given there. -/
theorem chartExtend_chart {Y : Type*} (c : ℂ → Y) (d : X → Y) (ω : ℂ) :
    chartExtend ι c d (ι ω) = c ω :=
  hι.injective.extend_apply _ _ _

omit hι [TopologicalSpace X] in
/-- Outside the chart an extended map is the map given outside. -/
theorem chartExtend_of_notMem {Y : Type*} (c : ℂ → Y) (d : X → Y) {x : X}
    (hx : x ∉ range ι) : chartExtend ι c d x = d x :=
  extend_apply' _ _ _ hx

/-- A family that is continuous in the chart and is the given map outside the ball of radius `3`
extends continuously. -/
theorem continuousOn_chartExtend [T2Space X] {A Y : Type*} [TopologicalSpace A]
    [TopologicalSpace Y] {c : A → ℂ → Y} {d : X → Y} (hd : Continuous d) {S : Set (A × X)}
    (hc : ContinuousOn (fun p : A × ℂ => c p.1 p.2) {p | (p.1, ι p.2) ∈ S})
    (hfar : ∀ a ω, 3 ≤ ‖ω‖ → c a ω = d (ι ω)) :
    ContinuousOn (fun p : A × X => chartExtend ι (c p.1) d p.2) S := by
  rintro ⟨a, x⟩ hp
  by_cases hx : x ∈ range ι
  · obtain ⟨ω, rfl⟩ := hx
    let e := hι.toOpenPartialHomeomorph ι
    have he : ContinuousAt (fun p : A × X => (p.1, e.symm p.2)) (a, ι ω) :=
      continuousAt_fst.prodMk
        ((e.continuousAt_symm (show ι ω ∈ e.target by simp [e])).comp
          (f := fun p : A × X => p.2) (x := (a, ι ω)) continuous_snd.continuousAt)
    have hsymm : ∀ ω', e.symm (ι ω') = ω' := fun ω' =>
      hι.toOpenPartialHomeomorph_left_inv (x := ω')
    have hpre : S ∩ univ ×ˢ range ι ⊆
        (fun p : A × X => (p.1, e.symm p.2)) ⁻¹' {p | (p.1, ι p.2) ∈ S} := by
      rintro ⟨a', x'⟩ ⟨hs, -, ω', rfl⟩
      show (a', ι (e.symm (ι ω'))) ∈ S
      rw [hsymm]; exact hs
    rw [← continuousWithinAt_inter ((isOpen_univ.prod hι.isOpen_range).mem_nhds
      ⟨mem_univ a, mem_range_self ω⟩)]
    refine ((hc (a, ω) hp).comp_of_eq he.continuousWithinAt hpre (by rw [hsymm])).congr
      (fun p hp' => ?_) ?_
    · obtain ⟨ω', hω'⟩ := hp'.2.2
      show chartExtend ι (c p.1) d p.2 = c p.1 (e.symm p.2)
      rw [← hω', chartExtend_chart hι, hsymm]
    · show chartExtend ι (c a) d (ι ω) = c a (e.symm (ι ω))
      rw [chartExtend_chart hι, hsymm]
  · have hK : IsClosed (ι '' closedBall 0 3) :=
      ((isCompact_closedBall _ _).image hι.continuous).isClosed
    refine ((hd.comp continuous_snd).continuousAt.congr ?_).continuousWithinAt
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      (hK.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h))] with p hp'
    by_cases h : p.2 ∈ range ι
    · obtain ⟨ω, hω⟩ := h
      rw [comp_apply, ← hω, chartExtend_chart hι]
      refine (hfar _ _ (not_lt.1 fun hlt => hp' ⟨ω, mem_closedBall_zero_iff.2 hlt.le, hω⟩)).symm
    · exact (chartExtend_of_notMem _ _ h).symm

/-- The torus without the chart image of the open unit ball has type `(1, 1, 0)`, and its boundary
is the image of the circle. -/
theorem isOfType_compl_chartBall [T2Space X] (h : X ≃ₜ Surface.standard 1) :
    Surface.IsOfType ↥(ι '' ball 0 1)ᶜ 1 1 0 ∧
      ∀ x : ↥(ι '' ball 0 1)ᶜ, (x : X) ∈ ι '' sphere 0 1 → ¬ Surface.IsPlanarAt x := by
  classical
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  have he : e '' ball 0 1 = ball 0 1 := by
    show Complex.orthonormalBasisOneI.repr.symm '' ball 0 1 = ball 0 1
    rw [LinearIsometryEquiv.image_ball, map_zero]
  have hD : IsOpenEmbedding (h ∘ ι ∘ e) :=
    h.isOpenEmbedding.comp (hι.comp e.isOpenEmbedding)
  have hset : ((⋃ _ : Fin 1, (h ∘ ι ∘ e) '' ball 0 1) ∪
      ((∅ : Finset (Surface.standard 1)) : Set (Surface.standard 1)))ᶜ = h '' (ι '' ball 0 1)ᶜ := by
    rw [Finset.coe_empty, union_empty, iUnion_const, image_compl_eq h.bijective, image_comp,
      image_comp, he]
  have htype : Surface.IsOfType ↥(ι '' ball 0 1)ᶜ 1 1 0 :=
    ⟨fun _ => h ∘ ι ∘ e, ∅, fun _ => hD, fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun _ => by simp, Finset.card_empty,
      ⟨(h.image _).trans (Homeomorph.setCongr hset.symm)⟩⟩
  refine ⟨htype, fun x hx => ?_⟩
  obtain ⟨ω, hω, hωx⟩ := hx
  have hX : ∀ y : X, Surface.IsPlanarAt y := fun y =>
    (Surface.isPlanarAt_homeomorph_iff h).1 (Surface.StandardModel.exists_chart 1 (h y))
  let c : Circle → X := fun z => ι z
  have hcL : range c ⊆ (ι '' ball 0 1)ᶜ := by
    rintro _ ⟨z, rfl⟩ ⟨ω', hω', e'⟩
    rw [hι.injective e', mem_ball_zero_iff, Circle.norm_coe] at hω'
    exact lt_irrefl _ hω'
  have hrange : range c = ι '' sphere 0 1 := by
    ext y
    exact ⟨fun ⟨z, hz⟩ => ⟨z, z.2, hz⟩, fun ⟨w, hw, hy⟩ => ⟨⟨w, hw⟩, hy⟩⟩
  have hopen : IsOpen ((ι '' ball 0 1)ᶜ \ range c) := by
    rw [hrange, sdiff_eq_compl_inter, ← compl_union, ← image_union, union_comm, ball_union_sphere]
    exact (((isCompact_closedBall _ _).image hι.continuous).isClosed).isOpen_compl
  have key := htype.not_isPlanarAt_of_isOpen_diff hX (c := c)
    (hι.continuous.comp continuous_subtype_val) (fun _ _ e' => Subtype.ext (hι.injective e'))
    hcL hopen ⟨ω, hω⟩
  rwa [show x = ⟨c ⟨ω, hω⟩, hcL (mem_range_self _)⟩ from Subtype.ext hωx.symm]

/-- The graph on the torus, zero outside the chart. -/
def torusGraph (ι : ℂ → X) : X → ℂ := chartExtend ι graphFun 0

/-- The move from the model domain onto the domain of the translate by `u`. -/
def pushTorus (ι : ℂ → X) (u : ℂ) : X → X := chartExtend ι (fun ω => ι (pushPlane u ω)) id

/-- The move from the domain of the translate by `u` onto the model domain. -/
def pullTorus (ι : ℂ → X) (u : ℂ) : X → X := chartExtend ι (fun ω => ι (pullPlane u ω)) id

/-- A chart point lies off the removed ball exactly when its parameter has norm at least one. -/
theorem mem_compl_chartBall_iff {ω : ℂ} : ι ω ∈ (ι '' ball 0 1)ᶜ ↔ 1 ≤ ‖ω‖ := by
  rw [mem_compl_iff, hι.injective.mem_set_image, mem_ball_zero_iff, not_lt]

/-- In the chart the domain of the translate by `u` is the outside of its edge curve. -/
theorem graph_chart_iff {u ω : ℂ} (hu : ‖u‖ < 1 / 2) :
    (ι ω ≠ ι 0 ∧ ‖torusGraph ι (ι ω) + u‖ ≤ 1) ↔ ω ≠ 0 ∧ edgeRadius u ω ≤ ‖ω‖ := by
  rw [hι.injective.ne_iff]
  refine and_congr_right fun hω => ?_
  rw [torusGraph, chartExtend_chart hι]
  exact norm_graph_le_one_iff hu hω

omit hι [TopologicalSpace X] in
/-- A point outside the chart lies in the domain of every translate. -/
theorem graph_far {u : ℂ} (hu : ‖u‖ < 1 / 2) {x : X} (hx : x ∉ range ι) :
    x ≠ ι 0 ∧ ‖torusGraph ι x + u‖ ≤ 1 :=
  ⟨fun e => hx ⟨0, e.symm⟩, by
    simp only [torusGraph, chartExtend_of_notMem _ _ hx, Pi.zero_apply, zero_add]
    linarith⟩

/-- The push lands in the domain of the translate, and the pull undoes it. -/
theorem pushTorus_spec {u : ℂ} (hu : ‖u‖ < 1 / 2) {x : X} (hx : x ∈ (ι '' ball 0 1)ᶜ) :
    (pushTorus ι u x ≠ ι 0 ∧ ‖torusGraph ι (pushTorus ι u x) + u‖ ≤ 1) ∧
      pullTorus ι u (pushTorus ι u x) = x := by
  by_cases hr : x ∈ range ι
  · obtain ⟨ω, rfl⟩ := hr
    obtain ⟨h0, h1, h2⟩ := pushPlane_spec hu ((mem_compl_chartBall_iff hι).1 hx)
    rw [pushTorus, chartExtend_chart hι, graph_chart_iff hι hu, pullTorus, chartExtend_chart hι, h2]
    exact ⟨⟨h0, h1⟩, rfl⟩
  · have e : pushTorus ι u x = x := chartExtend_of_notMem _ _ hr
    exact ⟨e.symm ▸ graph_far hu hr, by rw [e]; exact chartExtend_of_notMem _ _ hr⟩

/-- The pull lands in the model domain, and the push undoes it. -/
theorem pullTorus_spec {u : ℂ} (hu : ‖u‖ < 1 / 2) {x : X}
    (hx : x ≠ ι 0 ∧ ‖torusGraph ι x + u‖ ≤ 1) :
    pullTorus ι u x ∈ (ι '' ball 0 1)ᶜ ∧ pushTorus ι u (pullTorus ι u x) = x := by
  by_cases hr : x ∈ range ι
  · obtain ⟨ω, rfl⟩ := hr
    obtain ⟨hω, hle⟩ := (graph_chart_iff hι hu).1 hx
    obtain ⟨h1, h2⟩ := pullPlane_spec hu hω hle
    rw [pullTorus, chartExtend_chart hι, mem_compl_chartBall_iff hι, pushTorus,
      chartExtend_chart hι, h2]
    exact ⟨h1, rfl⟩
  · have e : pullTorus ι u x = x := chartExtend_of_notMem _ _ hr
    rw [e]
    exact ⟨fun hh => hr (image_subset_range _ _ hh), chartExtend_of_notMem _ _ hr⟩

/-- The graph is continuous off the centre of the chart. -/
theorem continuousOn_torusGraph [T2Space X] : ContinuousOn (torusGraph ι) {x | x ≠ ι 0} := by
  have key := continuousOn_chartExtend hι (A := Unit) (c := fun _ => graphFun)
    (d := fun _ => (0 : ℂ)) continuous_const (S := {p : Unit × X | p.2 ≠ ι 0})
    (continuousOn_graphFun.comp continuous_snd.continuousOn fun p hp e => hp (congrArg ι e))
    fun _ ω hω => graphFun_of_three_le hω
  exact key.comp (f := fun x => (((), x) : Unit × X)) (by fun_prop) fun x hx => hx

/-- The push depends continuously on the point and on the translate. -/
theorem continuous_pushTorus [T2Space X] :
    Continuous fun p : ↥(ι '' ball 0 1)ᶜ × ball (0 : ℂ) (1 / 2) => pushTorus ι p.2 p.1 := by
  have hmap : MapsTo (fun p : ball (0 : ℂ) (1 / 2) × ℂ => ((p.1 : ℂ), p.2))
      {p | (p.1, ι p.2) ∈ {q : ball (0 : ℂ) (1 / 2) × X | q.2 ∈ (ι '' ball 0 1)ᶜ}}
      {p | ‖p.1‖ < 1 / 2 ∧ 1 ≤ ‖p.2‖} := fun p hp =>
    ⟨mem_ball_zero_iff.1 p.1.2, (mem_compl_chartBall_iff hι).1 hp⟩
  have hc := hι.continuous.comp_continuousOn
    (continuousOn_pushPlane.comp (by fun_prop) hmap)
  have key := continuousOn_chartExtend hι (A := ball (0 : ℂ) (1 / 2))
    (c := fun u ω => ι (pushPlane u ω)) continuous_id hc
    fun u ω hω => by rw [pushPlane_of_three_le (mem_ball_zero_iff.1 u.2) hω]; rfl
  exact key.comp_continuous (f := fun p : ↥(ι '' ball 0 1)ᶜ × ball (0 : ℂ) (1 / 2) =>
    (p.2, (p.1 : X))) (by fun_prop) fun p => p.1.2

/-- The pull is continuous on the domains of the translates. -/
theorem continuousOn_pullTorus [T2Space X] :
    ContinuousOn (fun p : ball (0 : ℂ) (1 / 2) × X => pullTorus ι p.1 p.2)
      {p | p.2 ≠ ι 0 ∧ ‖torusGraph ι p.2 + p.1‖ ≤ 1} := by
  have hu : ∀ u : ball (0 : ℂ) (1 / 2), ‖(u : ℂ)‖ < 1 / 2 := fun u => mem_ball_zero_iff.1 u.2
  have hmap : MapsTo (fun p : ball (0 : ℂ) (1 / 2) × ℂ => ((p.1 : ℂ), p.2))
      {p | (p.1, ι p.2) ∈ {q : ball (0 : ℂ) (1 / 2) × X |
        q.2 ≠ ι 0 ∧ ‖torusGraph ι q.2 + q.1‖ ≤ 1}}
      {p | ‖p.1‖ < 1 / 2 ∧ p.2 ≠ 0 ∧ edgeRadius p.1 p.2 ≤ ‖p.2‖} := fun p hp =>
    ⟨hu p.1, (graph_chart_iff hι (hu p.1)).1 hp⟩
  have hc := hι.continuous.comp_continuousOn
    (continuousOn_pullPlane.comp (by fun_prop) hmap)
  exact continuousOn_chartExtend hι (A := ball (0 : ℂ) (1 / 2))
    (c := fun u ω => ι (pullPlane u ω)) continuous_id hc
    fun u ω hω => by rw [pullPlane_of_three_le (hu u) hω]; rfl

/-- The points near the translates. -/
def graphBand (ι : ℂ → X) : Set (closedBall (0 : ℂ) 1 × X) :=
  {q | q.2 ≠ ι 0 ∧ ‖(q.1 : ℂ) - torusGraph ι q.2‖ < 1 / 2}

/-- The points near the translates form an open set. -/
theorem isOpen_graphBand [T2Space X] : IsOpen (graphBand ι) := by
  have h : IsOpen {q : closedBall (0 : ℂ) 1 × X | q.2 ≠ ι 0} := isOpen_ne.preimage continuous_snd
  have h1 : ContinuousOn (fun q : closedBall (0 : ℂ) 1 × X => (q.1 : ℂ)) {q | q.2 ≠ ι 0} := by
    fun_prop
  have h2 : ContinuousOn (fun q : closedBall (0 : ℂ) 1 × X => torusGraph ι q.2) {q | q.2 ≠ ι 0} :=
    (continuousOn_torusGraph hι).comp continuous_snd.continuousOn fun q hq => hq
  exact (h1.sub h2).norm.isOpen_inter_preimage h isOpen_Iio

omit hι [TopologicalSpace X] in
/-- A point near the translates lies in the domain of the translate through it. -/
theorem band_mem {q : closedBall (0 : ℂ) 1 × X} (hq : q ∈ graphBand ι) :
    q.2 ≠ ι 0 ∧ ‖torusGraph ι q.2 + ((q.1 : ℂ) - torusGraph ι q.2)‖ ≤ 1 :=
  ⟨hq.1, by simpa using mem_closedBall_zero_iff.1 q.1.2⟩

/-- The point of the translate by `u` over a point of the model domain. -/
def bandPoint (p : ↥(ι '' ball 0 1)ᶜ × ball (0 : ℂ) (1 / 2)) : graphBand ι :=
  ⟨(⟨torusGraph ι (pushTorus ι p.2 p.1) + p.2,
      mem_closedBall_zero_iff.2 (pushTorus_spec hι (mem_ball_zero_iff.1 p.2.2) p.1.2).1.2⟩,
      pushTorus ι p.2 p.1),
    (pushTorus_spec hι (mem_ball_zero_iff.1 p.2.2) p.1.2).1.1, by
      simpa using mem_ball_zero_iff.1 p.2.2⟩

/-- The model point and the shift of a point near the translates. -/
def bandCoord (q : graphBand ι) : ↥(ι '' ball 0 1)ᶜ × ball (0 : ℂ) (1 / 2) :=
  (⟨pullTorus ι ((q.1.1 : ℂ) - torusGraph ι q.1.2) q.1.2,
      (pullTorus_spec hι q.2.2 (band_mem q.2)).1⟩,
    ⟨(q.1.1 : ℂ) - torusGraph ι q.1.2, mem_ball_zero_iff.2 q.2.2⟩)

/-- The point of a translate depends continuously on the model point and the shift. -/
theorem continuous_bandPoint [T2Space X] : Continuous (bandPoint hι) := by
  have h := continuous_pushTorus hι
  have h' : Continuous fun p : ↥(ι '' ball 0 1)ᶜ × ball (0 : ℂ) (1 / 2) =>
      torusGraph ι (pushTorus ι p.2 p.1) :=
    (continuousOn_torusGraph hι).comp_continuous h fun p =>
      (pushTorus_spec hι (mem_ball_zero_iff.1 p.2.2) p.1.2).1.1
  have h1 : Continuous fun p : ↥(ι '' ball 0 1)ᶜ × ball (0 : ℂ) (1 / 2) =>
      ((bandPoint hι p).1.1 : ℂ) :=
    h'.add (continuous_subtype_val.comp continuous_snd)
  have h2 : Continuous fun p : ↥(ι '' ball 0 1)ᶜ × ball (0 : ℂ) (1 / 2) => (bandPoint hι p).1.1 :=
    continuous_induced_rng.2 h1
  exact continuous_induced_rng.2 (h2.prodMk h)

/-- The model point and the shift of a point near the translates are continuous. -/
theorem continuous_bandCoord [T2Space X] : Continuous (bandCoord hι) := by
  have h1 : Continuous fun q : graphBand ι => q.1.2 := continuous_snd.comp continuous_subtype_val
  have h2 : Continuous fun q : graphBand ι => (q.1.1 : ℂ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hu : Continuous fun q : graphBand ι => (⟨(q.1.1 : ℂ) - torusGraph ι q.1.2,
      mem_ball_zero_iff.2 q.2.2⟩ : ball (0 : ℂ) (1 / 2)) :=
    (h2.sub ((continuousOn_torusGraph hι).comp_continuous h1 fun q => q.2.1)).subtype_mk _
  exact (((continuousOn_pullTorus hι).comp_continuous
    (f := fun q : graphBand ι => (_, q.1.2)) (hu.prodMk h1) fun q => band_mem q.2).subtype_mk
      _).prodMk hu

/-- The translates as a homeomorphism onto the band about the graph. -/
def graphBandHomeomorph [T2Space X] :
    ↥(ι '' ball 0 1)ᶜ × ball (0 : ℂ) (1 / 2) ≃ₜ graphBand ι where
  toFun := bandPoint hι
  invFun := bandCoord hι
  left_inv := fun ⟨x, u⟩ => by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp [bandPoint, bandCoord, (pushTorus_spec hι (mem_ball_zero_iff.1 u.2) x.2).2]
    · simp [bandPoint, bandCoord]
  right_inv := fun q => by
    have e := (pullTorus_spec hι q.2.2 (band_mem q.2)).2
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_) <;> simp [bandPoint, bandCoord, e]
  continuous_toFun := continuous_bandPoint hι
  continuous_invFun := continuous_bandCoord hι

/-- **The tube of the resolved point.** -/
def graphTube (p : ↥(ι '' ball 0 1)ᶜ × ℂ) : closedBall (0 : ℂ) 1 × X :=
  (bandPoint hι (p.1, ⟨halfBall p.2, mem_ball_zero_iff.2 (norm_halfBall_lt p.2)⟩)).1

/-- The tube of the resolved point is an open embedding. -/
theorem isOpenEmbedding_graphTube [T2Space X] : IsOpenEmbedding (graphTube hι) := by
  have hb : IsOpenEmbedding fun v : ℂ =>
      (⟨halfBall v, mem_ball_zero_iff.2 (norm_halfBall_lt v)⟩ : ball (0 : ℂ) (1 / 2)) := by
    refine ⟨isOpenEmbedding_halfBall.isEmbedding.codRestrict _ _, ?_⟩
    convert isOpen_univ
    refine eq_univ_of_forall fun u => ?_
    obtain ⟨v, hv⟩ := range_halfBall.ge u.2
    exact ⟨v, Subtype.ext hv⟩
  exact (isOpen_graphBand hι).isOpenEmbedding_subtypeVal.comp
    ((graphBandHomeomorph hι).isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hb))

/-- The boundary point over `z`. -/
def edgePoint (z : Circle) : ↥(ι '' ball 0 1)ᶜ :=
  ⟨ι (conj (z : ℂ)), (mem_compl_chartBall_iff hι).2
    (by rw [Complex.norm_conj, Circle.norm_coe])⟩

/-- The edge points are boundary points of the punctured torus. -/
theorem not_isPlanarAt_edgePoint [T2Space X] (h : X ≃ₜ Surface.standard 1) (z : Circle) :
    ¬ Surface.IsPlanarAt (edgePoint hι z) :=
  (isOfType_compl_chartBall hι h).2 _
    ⟨conj (z : ℂ), by rw [mem_sphere_zero_iff_norm, Complex.norm_conj, Circle.norm_coe], rfl⟩

/-- The tube over a boundary point runs on the circle. -/
theorem graphTube_edgePoint (z : Circle) (v : ℂ) :
    ((graphTube hι (edgePoint hι z, v)).1 : ℂ) = z ∧
      (graphTube hι (edgePoint hι z, v)).2 = ι ((z : ℂ) - halfBall v)⁻¹ := by
  have hu := norm_halfBall_lt v
  have hz : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  have hpush : pushTorus ι (halfBall v) (edgePoint hι z) = ι ((z : ℂ) - halfBall v)⁻¹ := by
    rw [pushTorus, edgePoint, chartExtend_chart hι, pushPlane_conj hu hz]
  refine ⟨?_, hpush⟩
  show torusGraph ι (pushTorus ι (halfBall v) (edgePoint hι z)) + halfBall v = z
  set c := (z : ℂ) - halfBall v with hc
  have hn₁ : 1 / 2 < ‖c‖ := by linarith [norm_sub_norm_le (z : ℂ) (halfBall v)]
  have hn₂ : ‖c‖ < 3 / 2 := by linarith [norm_sub_le (z : ℂ) (halfBall v)]
  rw [hpush, torusGraph, chartExtend_chart hι,
    graphFun_eq_inv (by rw [norm_inv, le_inv_comm₀ (by norm_num) (by linarith)]; linarith)
      (by rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]; linarith),
    inv_inv, hc, sub_add_cancel]

/-- The points of the tube on the circle lie over the boundary. -/
theorem mem_range_edgePoint_of_norm (p : ↥(ι '' ball 0 1)ᶜ × ℂ)
    (hp : ‖((graphTube hι p).1 : ℂ)‖ = 1) : p.1 ∈ range (edgePoint hι) := by
  obtain ⟨⟨x, hx⟩, v⟩ := p
  have hu := norm_halfBall_lt v
  change ‖torusGraph ι (pushTorus ι (halfBall v) x) + halfBall v‖ = 1 at hp
  by_cases hr : x ∈ range ι
  · obtain ⟨ω, rfl⟩ := hr
    have h1 := (mem_compl_chartBall_iff hι).1 hx
    have hω : ω ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h1)
    have hω' := turnPhase_ne_zero hu hω
    have h1' : 1 ≤ ‖turnPhase (halfBall v) ω‖ := by rwa [norm_turnPhase hu hω]
    obtain ⟨hl, hh⟩ := edgeRadius_mem hu hω'
    have hb : 0 < edgeRadius (halfBall v) (turnPhase (halfBall v) ω) := by linarith
    rw [pushTorus, chartExtend_chart hι, torusGraph, chartExtend_chart hι,
      norm_graph_eq_one_iff hu (pushPlane_spec hu h1).1, pushPlane,
      radialShift_edge (by norm_num) hb hω' h1', norm_radialShift (by norm_num) hb hω' h1',
      norm_turnPhase hu hω] at hp
    have hone : ‖ω‖ = 1 := by
      rcases le_total 0 (3 - ‖ω‖) with hm | hm
      · rw [max_eq_right hm] at hp
        nlinarith
      · rw [max_eq_left hm] at hp
        linarith
    exact ⟨⟨conj ω, mem_sphere_zero_iff_norm.2 (by rw [Complex.norm_conj, hone])⟩,
      Subtype.ext (congrArg ι (Complex.conj_conj ω))⟩
  · simp only [pushTorus, torusGraph, chartExtend_of_notMem _ _ hr, id_eq, Pi.zero_apply,
      zero_add] at hp
    linarith

/-- The point where the dual torus meets the resolved point. -/
def dualPoint (ι : ℂ → X) : closedBall (0 : ℂ) 1 × X :=
  (⟨2⁻¹, by rw [mem_closedBall_zero_iff, norm_inv, Complex.norm_two]; norm_num⟩, ι 2)

/-- The core of the tube is the graph off the centre of the chart. -/
theorem mem_range_graphTube_zero_iff (q : closedBall (0 : ℂ) 1 × X) :
    q ∈ (range fun p => graphTube hι (p, 0)) ↔ q.2 ≠ ι 0 ∧ (q.1 : ℂ) = torusGraph ι q.2 := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(bandPoint hι (p, _)).2.1, by simp [graphTube, bandPoint, halfBall_zero]⟩
  · rintro ⟨h0, h1⟩
    have hq : q ∈ graphBand ι := ⟨h0, by rw [h1, sub_self, norm_zero]; norm_num⟩
    obtain ⟨hm, hb⟩ := pullTorus_spec hι (u := 0) (x := q.2) (by norm_num)
      ⟨h0, by rw [add_zero, ← h1]; exact mem_closedBall_zero_iff.1 q.1.2⟩
    refine ⟨⟨_, hm⟩, Prod.ext (Subtype.ext ?_) ?_⟩ <;>
      simp [graphTube, bandPoint, halfBall_zero, hb, h1]

/-- **The resolved point meets the dual torus once.** -/
theorem meetOnce_graphTube :
    (range fun p => graphTube hι (p, 0)) ∩
      {q : closedBall (0 : ℂ) 1 × X | (q.1 : ℂ) = 2⁻¹} = {dualPoint ι} := by
  have h2 : graphFun 2 = 2⁻¹ :=
    graphFun_eq_inv (by rw [Complex.norm_two]; norm_num) (by rw [Complex.norm_two]; norm_num)
  ext q
  rw [mem_inter_iff, mem_range_graphTube_zero_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, hq⟩
    refine Prod.ext (Subtype.ext hq) ?_
    rw [hq] at h1
    by_cases hr : q.2 ∈ range ι
    · obtain ⟨ω, hω⟩ := hr
      rw [← hω, torusGraph, chartExtend_chart hι] at h1
      have hω0 : ω ≠ 0 := fun e => h0 (by rw [← hω, e])
      have hn : (‖ω‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hω0)
      have hnorm : profile ‖ω‖ = 2⁻¹ := by
        have := congrArg norm h1
        rw [norm_inv, Complex.norm_two, graphFun, norm_mul, Complex.norm_real, Complex.norm_conj,
          Real.norm_of_nonneg (div_nonneg (profile_nonneg _) (norm_nonneg _)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 hω0)] at this
        exact this.symm
      have hr2 : ‖ω‖ = 2 := by
        simpa using (profile_eq_iff (norm_pos_iff.2 hω0) (by norm_num) (by norm_num)).1 hnorm
      rw [graphFun_eq_inv (by rw [hr2]; norm_num) (by rw [hr2]; norm_num), inv_inj] at h1
      show q.2 = ι 2
      rw [← hω, h1]
    · simp [torusGraph, chartExtend_of_notMem _ _ hr] at h1
  · rintro rfl
    exact ⟨⟨fun e => two_ne_zero (hι.injective e), by
      show (2 : ℂ)⁻¹ = torusGraph ι (ι 2)
      rw [torusGraph, chartExtend_chart hι, h2]⟩, rfl⟩

/-- **The crossing is transverse.** -/
theorem exists_crossingChart_graphTube [T2Space X] :
    ∃ Φ : OpenPartialHomeomorph (closedBall (0 : ℂ) 1 × X) (ℂ × ℂ), dualPoint ι ∈ Φ.source ∧
      (∀ q ∈ Φ.source, (q ∈ (range fun p => graphTube hι (p, 0)) ↔ (Φ q).2 = 0)) ∧
      ∀ q ∈ Φ.source, ((q.1 : ℂ) = 2⁻¹ ↔ (Φ q).1 = 0) := by
  classical
  let e := hι.toOpenPartialHomeomorph ι
  have hsymm : ∀ ω, e.symm (ι ω) = ω := fun ω => hι.toOpenPartialHomeomorph_left_inv (x := ω)
  let A : Set ℂ := {ω | 3 / 2 < ‖ω‖ ∧ ‖ω‖ < 5 / 2}
  have hA : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hA0 : ∀ ω ∈ A, ω ≠ 0 ∧ torusGraph ι (ι ω) = ω⁻¹ := fun ω hω =>
    ⟨norm_pos_iff.1 (by linarith [hω.1]), by
      rw [torusGraph, chartExtend_chart hι, graphFun_eq_inv (by linarith [hω.1]) hω.2.le]⟩
  have hinv : ∀ q : ℂ × ℂ, (q.1 + 2⁻¹ - q.2)⁻¹ ∈ A → q.1 + 2⁻¹ - q.2 ≠ 0 := fun q h e' => by
    rw [e', inv_zero] at h
    exact (hA0 0 h).1 rfl
  let Φ : OpenPartialHomeomorph (closedBall (0 : ℂ) 1 × X) (ℂ × ℂ) :=
    { toFun := fun q => ((q.1 : ℂ) - 2⁻¹, (q.1 : ℂ) - (e.symm q.2)⁻¹)
      invFun := fun y =>
        (if h : ‖y.1 + 2⁻¹‖ ≤ 1 then ⟨y.1 + 2⁻¹, mem_closedBall_zero_iff.2 h⟩
          else ⟨0, by simp⟩, ι (y.1 + 2⁻¹ - y.2)⁻¹)
      source := {q | ‖(q.1 : ℂ)‖ < 1 ∧ q.2 ∈ ι '' A}
      target := {y | ‖y.1 + 2⁻¹‖ < 1 ∧ y.1 + 2⁻¹ - y.2 ≠ 0 ∧ (y.1 + 2⁻¹ - y.2)⁻¹ ∈ A}
      map_source' := fun q hq => by
        obtain ⟨h1, ω, hω, h2⟩ := hq
        simp only [mem_ofPred_eq, ← h2, hsymm, sub_add_cancel, sub_sub_cancel, inv_inv]
        exact ⟨h1, inv_ne_zero (hA0 ω hω).1, hω⟩
      map_target' := fun y hy => by
        simp only [mem_ofPred_eq, dif_pos hy.1.le]
        exact ⟨hy.1, mem_image_of_mem ι hy.2.2⟩
      left_inv' := fun q hq => by
        obtain ⟨h1, ω, hω, h2⟩ := hq
        refine Prod.ext ?_ ?_
        · simp only [sub_add_cancel, dif_pos h1.le]
        · simp [← h2, hsymm]
      right_inv' := fun y hy => by
        simp only [dif_pos hy.1.le, hsymm, inv_inv, add_sub_cancel_right, sub_sub_cancel]
      open_source := (isOpen_lt (continuous_subtype_val.comp continuous_fst).norm
        continuous_const).inter ((hι.isOpenMap _ hA).preimage continuous_snd)
      open_target := by
        have h1 : IsOpen {y : ℂ × ℂ | y.1 + 2⁻¹ - y.2 ≠ 0} :=
          isOpen_ne.preimage (by fun_prop : Continuous fun y : ℂ × ℂ => y.1 + 2⁻¹ - y.2)
        have h2 := ((by fun_prop : Continuous fun y : ℂ × ℂ => y.1 + 2⁻¹ - y.2).continuousOn.inv₀
          fun y hy => hy).isOpen_inter_preimage h1 hA
        exact (isOpen_lt (continuous_fst.add continuous_const).norm continuous_const).inter h2
      continuousOn_toFun := by
        have hs : ContinuousOn (fun q : closedBall (0 : ℂ) 1 × X => e.symm q.2)
            {q | ‖(q.1 : ℂ)‖ < 1 ∧ q.2 ∈ ι '' A} :=
          e.continuousOn_symm.comp continuous_snd.continuousOn fun q hq => by
            simpa [e] using image_subset_range _ _ hq.2
        have hne : ∀ q ∈ {q : closedBall (0 : ℂ) 1 × X | ‖(q.1 : ℂ)‖ < 1 ∧ q.2 ∈ ι '' A},
            e.symm q.2 ≠ 0 := by
          rintro q ⟨-, ω, hω, h2⟩
          rw [← h2, hsymm]
          exact (hA0 ω hω).1
        have hv : Continuous fun q : closedBall (0 : ℂ) 1 × X => (q.1 : ℂ) := by fun_prop
        exact (hv.continuousOn.sub continuousOn_const).prodMk
          (hv.continuousOn.sub (hs.inv₀ hne))
      continuousOn_invFun := by
        refine ContinuousOn.prodMk (IsInducing.subtypeVal.continuousOn_iff.2 ?_)
          (hι.continuous.comp_continuousOn
            ((by fun_prop : Continuous fun y : ℂ × ℂ => y.1 + 2⁻¹ - y.2).continuousOn.inv₀
              fun y hy => hy.2.1))
        refine (by fun_prop : Continuous fun y : ℂ × ℂ => y.1 + 2⁻¹).continuousOn.congr
          fun y hy => ?_
        rw [comp_apply, dif_pos hy.1.le] }
  refine ⟨Φ, ⟨?_, mem_image_of_mem ι ⟨?_, ?_⟩⟩, fun q hq => ?_, fun q hq => sub_eq_zero.symm⟩
  · show ‖(2 : ℂ)⁻¹‖ < 1
    rw [norm_inv, Complex.norm_two]; norm_num
  · rw [Complex.norm_two]; norm_num
  · rw [Complex.norm_two]; norm_num
  · obtain ⟨-, ω, hω, h2⟩ := hq
    show _ ↔ (q.1 : ℂ) - (e.symm q.2)⁻¹ = 0
    rw [mem_range_graphTube_zero_iff, ← h2, hsymm, sub_eq_zero, (hA0 ω hω).2]
    exact ⟨And.right, fun h => ⟨fun e' => (hA0 ω hω).1 (hι.injective e'), h⟩⟩

end FarTopology.Rank.Base

end
