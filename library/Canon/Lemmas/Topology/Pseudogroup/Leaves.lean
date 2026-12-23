/-
Plaques and leaves of foliations, and the foliation of a product of two charted spaces.
-/
import Canon.Topology.Pseudogroup.Leaf
import Canon.Lemmas.Topology.Pseudogroup.Foliation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Plaques, leaves, and product foliations

* `Topology.Pseudogroup.eq_of_mem_leaf`: a map that near each point depends only
  on the transverse coordinate of every chart is constant on plaques, hence on leaves.
* `Topology.Pseudogroup.productFoliation L C`: the foliation of `L × C` by the slices `L × {c}`.
* `Topology.Pseudogroup.eventually_snd_eq_productFoliation`: in every chart of it the transverse
  coordinate is near each point an injective continuous function of the second factor, and
  conversely.
-/

namespace Topology.Pseudogroup

open Topology Set Filter OpenPartialHomeomorph

variable {E N M X : Type*} [TopologicalSpace E] [TopologicalSpace N] [TopologicalSpace M]

/-- A map that, near each point and in each chart, is a function of the transverse coordinate
alone is constant on each leaf. -/
theorem eq_of_mem_leaf {F : (horizontal E N).Manifold M} {D : M → X}
    (h : ∀ φ ∈ F.charts, ∀ z ∈ φ.source, ∀ᶠ w in 𝓝 z, (φ w).2 = (φ z).2 → D w = D z)
    {x y : M} (hy : y ∈ leaf F x) : D y = D x := by
  induction hy with
  | rel x y hxy =>
    obtain ⟨φ, hφ, hx, hy⟩ := hxy
    set P := connectedComponentIn (φ.source ∩ {z | (φ z).2 = (φ x).2}) x with hP
    have hPsub : P ⊆ φ.source ∩ {z | (φ z).2 = (φ x).2} := connectedComponentIn_subset _ _
    have hxP : x ∈ P := mem_connectedComponentIn ⟨hx, rfl⟩
    have hpre : PreconnectedSpace P :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
    have hloc : IsLocallyConstant (fun p : P => D p.1) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_
      have h1 := h φ hφ p.1 (hPsub p.2).1
      filter_upwards [continuous_subtype_val.continuousAt.eventually h1] with q hq
      exact hq ((hPsub q.2).2.trans (hPsub p.2).2.symm)
    exact hloc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨x, hxP⟩
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₂.trans ih₁

/-- A point is on its own leaf. -/
theorem mem_leaf_self (F : (horizontal E N).Manifold M) (x : M) : x ∈ leaf F x :=
  Relation.EqvGen.refl x

/-- Leaves are the classes of an equivalence relation. -/
theorem leaf_eq_of_mem {F : (horizontal E N).Manifold M} {x y : M} (h : y ∈ leaf F x) :
    leaf F y = leaf F x := by
  ext z
  exact ⟨fun hz => Relation.EqvGen.trans _ _ _ h hz,
    fun hz => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hz⟩

section Product

variable {L C : Type*} [TopologicalSpace L] [TopologicalSpace C]

/-- The transition between two products of charts is a member of the horizontal pseudogroup. -/
theorem prod_symm_trans_prod_mem_horizontal (f f' : OpenPartialHomeomorph L E)
    (g g' : OpenPartialHomeomorph C N) :
    (f.prod g).symm.trans (f'.prod g') ∈ horizontal E N := by
  rw [prod_symm, prod_trans]
  exact fun _ hz => ⟨_, mem_univ _, hz.2, Eventually.of_forall fun _ => rfl⟩

variable [ChartedSpace E L] [ChartedSpace N C] [T2Space L] [T2Space C]
  [SecondCountableTopology L] [SecondCountableTopology C]

variable (E N L C) in
/-- The atlas of `L × C` of all products of a homeomorphism between open subsets of `L` and `E`
and one between open subsets of `C` and `N`. -/
def productAtlas : (horizontal E N).Atlas (L × C) :=
  ⟨{φ | ∃ (f : OpenPartialHomeomorph L E) (g : OpenPartialHomeomorph C N), φ = f.prod g},
    fun p => ⟨(chartAt E p.1).prod (chartAt N p.2), ⟨_, _, rfl⟩,
      mem_chart_source E p.1, mem_chart_source N p.2⟩, by
    rintro _ ⟨f, g, rfl⟩ _ ⟨f', g', rfl⟩
    exact prod_symm_trans_prod_mem_horizontal f f' g g'⟩

variable (E N L C) in
/-- The foliation of `L × C` by the slices `L × {c}`. -/
def productFoliation : (horizontal E N).Manifold (L × C) :=
  (productAtlas E N L C).toManifold

/-- A product of charts is a chart of the product foliation. -/
theorem prod_mem_charts_productFoliation (f : OpenPartialHomeomorph L E)
    (g : OpenPartialHomeomorph C N) : f.prod g ∈ (productFoliation E N L C).charts :=
  Atlas.charts_subset_charts_toManifold _ ⟨f, g, rfl⟩

/-- Near each point of a chart of the product foliation, the transverse coordinate is a
continuous injective function of the second factor, and two points have the same transverse
coordinate exactly when they have the same second factor. -/
theorem eventually_snd_eq_productFoliation {φ : OpenPartialHomeomorph (L × C) (E × N)}
    (hφ : φ ∈ (productFoliation E N L C).charts) {z : L × C} (hz : z ∈ φ.source) :
    ∃ k : OpenPartialHomeomorph C N, z.2 ∈ k.source ∧
      ∀ᶠ w in 𝓝 z, w.2 ∈ k.source ∧ (φ w).2 = k w.2 := by
  set f := chartAt E z.1
  set g := chartAt N z.2
  have hfg : z ∈ (f.prod g).source := ⟨mem_chart_source E z.1, mem_chart_source N z.2⟩
  have hq : (f.prod g) z ∈ ((f.prod g).symm.trans φ).source := by
    rw [trans_source, symm_source]
    exact ⟨(f.prod g).map_source hfg, by rw [mem_preimage, (f.prod g).left_inv hfg]; exact hz⟩
  obtain ⟨h, -, hzh, e⟩ :=
    (productFoliation E N L C).symm_trans_mem (prod_mem_charts_productFoliation f g) hφ _ hq
  have hk : z.2 ∈ (g.trans h).source := ⟨mem_chart_source N z.2, hzh⟩
  refine ⟨g.trans h, hk, ?_⟩
  filter_upwards [((f.prod g).continuousAt hfg).eventually e,
    (f.prod g).open_source.mem_nhds hfg,
    continuous_snd.continuousAt.preimage_mem_nhds ((g.trans h).open_source.mem_nhds hk)]
    with w hw hw' hwk
  refine ⟨hwk, ?_⟩
  rw [coe_trans, Function.comp_apply, (f.prod g).left_inv hw'] at hw
  exact hw

end Product

section Leaves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L C : Type*} [TopologicalSpace L] [TopologicalSpace C]
  [ChartedSpace E L] [ChartedSpace N C] [T2Space L] [T2Space C]
  [SecondCountableTopology L] [SecondCountableTopology C]

/-- The leaves of the product foliation of `L × C`, for connected `L`, are the slices
`L × {c}`. -/
theorem leaf_productFoliation [PreconnectedSpace L] (p : L × C) :
    leaf (productFoliation E N L C) p = {q | q.2 = p.2} := by
  ext q
  refine ⟨fun hq => eq_of_mem_leaf (D := Prod.snd) (fun φ hφ z hz => ?_) hq, fun hq => ?_⟩
  · obtain ⟨k, hk, he⟩ := eventually_snd_eq_productFoliation hφ hz
    filter_upwards [he] with w hw heq
    rw [hw.2, he.self_of_nhds.2] at heq
    exact k.injOn hw.1 hk heq
  obtain ⟨l, c⟩ := p
  obtain ⟨l', c'⟩ := q
  obtain rfl : c' = c := hq
  suffices h : {m | (m, c') ∈ leaf (productFoliation E N L C) (l, c')} = univ by
    have h' : l' ∈ {m | (m, c') ∈ leaf (productFoliation E N L C) (l, c')} := h ▸ mem_univ l'
    exact h'
  have hnear : ∀ m : L, ∀ᶠ m' in 𝓝 m, InSamePlaque (productFoliation E N L C) (m, c') (m', c') := by
    intro m
    set f := chartAt E m
    set g := chartAt N c'
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 f.open_target (f m)
      (f.map_source (mem_chart_source E m))
    filter_upwards [(f.continuousAt (mem_chart_source E m)).preimage_mem_nhds
      (Metric.ball_mem_nhds _ hr), f.open_source.mem_nhds (mem_chart_source E m)] with m' hm' hms'
    refine ⟨f.prod g, prod_mem_charts_productFoliation f g,
      ⟨mem_chart_source E m, mem_chart_source N c'⟩, ?_⟩
    have hpre : IsPreconnected ((fun v => (f.symm v, c')) '' Metric.ball (f m) r) :=
      (convex_ball _ _).isPreconnected.image _
        ((f.continuousOn_symm.mono hball).prodMk continuousOn_const)
    refine hpre.subset_connectedComponentIn
      ⟨f m, Metric.mem_ball_self hr, show (f.symm (f m), c') = (m, c') by rw [f.left_inv (mem_chart_source E m)]⟩ ?_
      ⟨f m', hm', show (f.symm (f m'), c') = (m', c') by rw [f.left_inv hms']⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨⟨f.map_target (hball hv), mem_chart_source N c'⟩, rfl⟩
  refine IsClopen.eq_univ ⟨isOpen_compl_iff.1 ?_, ?_⟩ ⟨l, mem_leaf_self _ _⟩
  · refine isOpen_iff_eventually.2 fun m hm => (hnear m).mono fun m' h hm' => hm ?_
    exact Relation.EqvGen.trans _ _ _ hm' (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h))
  · exact isOpen_iff_eventually.2 fun m hm => (hnear m).mono fun m' h =>
      Relation.EqvGen.trans _ _ _ hm (Relation.EqvGen.rel _ _ h)

end Leaves

end Topology.Pseudogroup
