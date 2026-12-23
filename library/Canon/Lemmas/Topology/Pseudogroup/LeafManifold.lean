/-
The leaves of a foliation as immersed submanifolds.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafUniversalCover

/-!
# The leaves of a foliation as submanifolds

Let `F` be a foliation of a space `M` whose leaves are modelled on the locally connected space `E`.
The horizontal slices `E × {y}` of the charts of `F` piece together in `M` as the leaves: each leaf
has exactly one topology in which the parts of the slices that it contains are open and have the
first coordinates of the charts as charts.  In this topology the leaf is a connected Hausdorff
second countable space with charts in `E`, and its inclusion into `M` is continuous.  So the leaves
are immersed submanifolds, and `M` is their disjoint union.

## Main definitions

* `Topology.Pseudogroup.PlaqueSpace F`: the space `M` with the topology in which the plaques of `F`
  are open.
* `Topology.Pseudogroup.IsLeafInclusion F x i`: the map `i` is the inclusion of the leaf through
  `x`, with the slices of the charts of `F` as charts.

## Main results

* `Topology.Pseudogroup.leaf_eq_preimage_connectedComponent`: the leaves are the components of
  `PlaqueSpace F`.
* `Topology.Pseudogroup.exists_isLeafInclusion`: the leaf is a connected manifold.
* `Topology.Pseudogroup.IsLeafInclusion.exists_homeomorph`: it is so in one way only.
-/

namespace Topology.Pseudogroup

open Set Filter
open scoped _root_.Topology

universe v u

variable {E : Type v} {N : Type*} {M : Type u} [TopologicalSpace E] [TopologicalSpace N]
  [TopologicalSpace M] {F : (horizontal E N).Manifold M}

/-- Two charts of a foliation have the same horizontal slices near a common point. -/
theorem eventually_snd_eq_iff {φ ψ : OpenPartialHomeomorph M (E × N)} (hφ : φ ∈ F.charts)
    (hψ : ψ ∈ F.charts) {z : M} (hzφ : z ∈ φ.source) (hzψ : z ∈ ψ.source) :
    ∀ᶠ w in 𝓝 z, (φ w).2 = (φ z).2 ↔ (ψ w).2 = (ψ z).2 := by
  obtain ⟨g, -, hg, he⟩ := F.symm_trans_mem hφ hψ (φ z)
    ⟨φ.map_source hzφ, show φ.symm (φ z) ∈ ψ.source by rwa [φ.left_inv hzφ]⟩
  have he' : ∀ᶠ w in 𝓝 z, (ψ w).2 = g (φ w).2 := by
    filter_upwards [(φ.continuousAt hzφ).eventually he, φ.open_source.mem_nhds hzφ] with w hw hw'
    rwa [OpenPartialHomeomorph.coe_trans, Function.comp_apply, φ.left_inv hw'] at hw
  have hc : ContinuousAt (fun w => (φ w).2) z := (φ.continuousAt hzφ).snd
  filter_upwards [he', hc.eventually (g.open_source.mem_nhds hg)] with w hw hwg
  rw [hw, he'.self_of_nhds]
  exact ⟨congrArg g, fun h => g.injOn hwg hg h⟩

/-- The space `M` with the topology in which the plaques of the foliation `F` are open: a set is
open if with each of its points it contains the horizontal slices near this point. -/
def PlaqueSpace (_F : (horizontal E N).Manifold M) : Type u := M

namespace PlaqueSpace

variable (F) in
/-- The identity, from `M` to `M` with the topology in which the plaques of `F` are open. -/
def of : M ≃ PlaqueSpace F := Equiv.refl M

instance : TopologicalSpace (PlaqueSpace F) where
  IsOpen U := ∀ z, of F z ∈ U → ∀ φ ∈ F.charts, z ∈ φ.source →
    ∀ᶠ w in 𝓝 z, (φ w).2 = (φ z).2 → of F w ∈ U
  isOpen_univ _ _ _ _ _ := Eventually.of_forall fun _ _ => mem_univ _
  isOpen_inter _ _ hU hV z hz φ hφ hzφ := by
    filter_upwards [hU z hz.1 φ hφ hzφ, hV z hz.2 φ hφ hzφ] with w h1 h2 h
    exact ⟨h1 h, h2 h⟩
  isOpen_sUnion _ hs z := fun ⟨U, hU, hz⟩ φ hφ hzφ => by
    filter_upwards [hs U hU z hz φ hφ hzφ] with w h h'
    exact ⟨U, hU, h h'⟩

/-- A set is open if with each of its points it contains the horizontal slices near it. -/
theorem isOpen_iff {U : Set (PlaqueSpace F)} :
    IsOpen U ↔ ∀ z, of F z ∈ U → ∀ φ ∈ F.charts, z ∈ φ.source →
      ∀ᶠ w in 𝓝 z, (φ w).2 = (φ z).2 → of F w ∈ U :=
  Iff.rfl

/-- The topology in which the plaques are open is finer than the topology of the space. -/
theorem continuous_of_symm : Continuous (of F).symm :=
  continuous_def.2 fun _ hU _ hz _ _ _ => mem_of_superset (hU.mem_nhds hz) fun _ hw _ => hw

/-- The part of an open set in one horizontal slice of a chart is open. -/
theorem isOpen_slice {φ : OpenPartialHomeomorph M (E × N)} (hφ : φ ∈ F.charts) {W : Set M}
    (hW : IsOpen W) (hWφ : W ⊆ φ.source) (c : N) :
    IsOpen ((of F).symm ⁻¹' {w | w ∈ W ∧ (φ w).2 = c}) := by
  rintro z ⟨hz, rfl⟩ ψ hψ hzψ
  filter_upwards [hW.mem_nhds hz, eventually_snd_eq_iff hφ hψ (hWφ hz) hzψ] with w hw he h
  exact ⟨hw, he.2 h⟩

/-- The horizontal slice of the chart `φ` at `c`, as a chart. -/
def chart {φ : OpenPartialHomeomorph M (E × N)} (hφ : φ ∈ F.charts) (c : N) :
    OpenPartialHomeomorph (PlaqueSpace F) E where
  toFun z := (φ ((of F).symm z)).1
  invFun v := of F (φ.symm (v, c))
  source := (of F).symm ⁻¹' {w | w ∈ φ.source ∧ (φ w).2 = c}
  target := {v | (v, c) ∈ φ.target}
  map_source' := by
    rintro z ⟨hz, rfl⟩
    exact φ.map_source hz
  map_target' v hv := ⟨φ.map_target hv, by rw [Equiv.symm_apply_apply, φ.right_inv hv]⟩
  left_inv' := by
    rintro z ⟨hz, rfl⟩
    exact (of F).symm.injective (φ.left_inv hz)
  right_inv' v hv := by rw [Equiv.symm_apply_apply, φ.right_inv hv]
  open_source := isOpen_slice hφ φ.open_source Subset.rfl c
  open_target := φ.open_target.preimage (by fun_prop)
  continuousOn_toFun :=
    (φ.continuousOn.comp continuous_of_symm.continuousOn fun _ hz => hz.1).fst
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_def.2 fun U hU => isOpen_iff_mem_nhds.2 fun v hv => ?_
    have hc : Continuous fun v : {v : E | (v, c) ∈ φ.target} => φ.symm (v.1, c) :=
      φ.continuousOn_symm.comp_continuous (by fun_prop) fun v => v.2
    filter_upwards [hc.continuousAt.eventually (hU _ hv φ hφ (φ.map_target v.2))] with w hw
    exact hw (by rw [φ.right_inv w.2, φ.right_inv v.2])

noncomputable instance : ChartedSpace E (PlaqueSpace F) where
  atlas := {e | ∃ (φ : OpenPartialHomeomorph M (E × N)) (hφ : φ ∈ F.charts) (c : _), e = chart hφ c}
  chartAt z := chart (F.exists_mem_charts ((of F).symm z)).choose_spec.1
    ((F.exists_mem_charts ((of F).symm z)).choose ((of F).symm z)).2
  mem_chart_source z := ⟨(F.exists_mem_charts ((of F).symm z)).choose_spec.2, rfl⟩
  chart_mem_atlas _ := ⟨_, _, _, rfl⟩

end PlaqueSpace

open PlaqueSpace

/-- Near a point `z`, the points of the horizontal slice of a chart through `z` lie in the leaf
through `z`. -/
theorem eventually_mem_leaf [LocallyConnectedSpace E] {φ : OpenPartialHomeomorph M (E × N)}
    (hφ : φ ∈ F.charts) {z : M} (hz : z ∈ φ.source) :
    ∀ᶠ w in 𝓝 z, (φ w).2 = (φ z).2 → w ∈ leaf F z := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (φ.open_target.mem_nhds (φ.map_source hz))
  obtain ⟨C, hCU, hC, hzC, hCc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› _ U hU
  have hsub : C ×ˢ {(φ z).2} ⊆ φ.target := fun p hp =>
    hUV ⟨hCU hp.1, by rw [show p.2 = _ from hp.2]; exact mem_of_mem_nhds hV⟩
  have hpre : IsPreconnected (φ.symm '' C ×ˢ {(φ z).2}) :=
    (hCc.isPreconnected.prod isPreconnected_singleton).image _ (φ.continuousOn_symm.mono hsub)
  filter_upwards [(φ.continuousAt hz).fst.preimage_mem_nhds (hC.mem_nhds hzC),
    φ.open_source.mem_nhds hz] with w hw hwφ he
  refine Relation.EqvGen.rel _ _ ⟨φ, hφ, hz, hpre.subset_connectedComponentIn
    ⟨φ z, ⟨hzC, rfl⟩, φ.left_inv hz⟩ ?_ ⟨φ w, ⟨hw, he⟩, φ.left_inv hwφ⟩⟩
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨φ.map_target (hsub hp), by rw [mem_ofPred_eq, φ.right_inv (hsub hp)]; exact hp.2⟩

/-- **The leaves are the components** of the space with the topology in which the plaques are
open. -/
theorem leaf_eq_preimage_connectedComponent [LocallyConnectedSpace E] (x : M) :
    leaf F x = of F ⁻¹' connectedComponent (of F x) := by
  have := ChartedSpace.locallyConnectedSpace E (PlaqueSpace F)
  refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
  · have h : connectedComponent (of F y) = connectedComponent (of F x) :=
      eq_of_mem_leaf (D := fun y => connectedComponent (of F y)) (fun φ hφ z hz => by
        filter_upwards [isOpen_iff.1 isOpen_connectedComponent z mem_connectedComponent φ hφ hz]
          with w hw he
        exact (connectedComponent_eq (α := PlaqueSpace F) (hw he)).symm) hy
    rw [mem_preimage, ← h]
    exact mem_connectedComponent
  · have hL : IsClopen ((of F).symm ⁻¹' leaf F x) := by
      refine ⟨isOpen_compl_iff.1 (isOpen_iff.2 fun z hz φ hφ hzφ => ?_),
        isOpen_iff.2 fun z hz φ hφ hzφ => ?_⟩
      · filter_upwards [eventually_mem_leaf hφ hzφ] with w hw he hwx
        have hwx' : w ∈ leaf F x := hwx
        exact hz (show z ∈ leaf F x from
          (leaf_eq_of_mem hwx').symm.trans (leaf_eq_of_mem (hw he)) ▸ mem_leaf_self F z)
      · filter_upwards [eventually_mem_leaf hφ hzφ] with w hw he
        have hz' : z ∈ leaf F x := hz
        exact show w ∈ leaf F x from leaf_eq_of_mem hz' ▸ hw he
    exact hL.connectedComponent_subset (mem_leaf_self F x) hy

/-- The space with the topology in which the plaques are open is Hausdorff. -/
instance PlaqueSpace.t2Space : T2Space (PlaqueSpace F) :=
  have := F.t2Space
  .of_injective_continuous (of F).symm.injective continuous_of_symm

/-- **The leaves are second countable.** -/
theorem PlaqueSpace.secondCountableTopology [SecondCountableTopology E] {C : Set (PlaqueSpace F)}
    (hC : IsPreconnected C) : SecondCountableTopology C := by
  have := F.secondCountableTopology
  have := isPreconnected_iff_preconnectedSpace.1 hC
  choose φ hφ hz using F.exists_mem_charts
  obtain ⟨J, hJ, hJM⟩ := TopologicalSpace.countable_cover_nhds fun z =>
    (φ z).open_source.mem_nhds (hz z)
  have := hJ.to_subtype
  -- the slices of countably many charts
  let e (a : J × N) := chart (hφ a.1) a.2
  let U (a : J × N) : Set C := Subtype.val ⁻¹' (e a).source
  have hU (a) : IsOpen (U a) := (e a).open_source.preimage continuous_subtype_val
  have hsc (a) : SecondCountableTopology (U a) := by
    have h1 := (e a).toHomeomorphSourceTarget.secondCountableTopology
    have h2 : IsInducing fun u : U a => (u.1.1 : PlaqueSpace F) :=
      IsInducing.subtypeVal.comp .subtypeVal
    exact (IsInducing.of_comp (f := fun u : U a => (⟨u.1.1, u.2⟩ : (e a).source)) (by fun_prop)
      continuous_subtype_val h2).secondCountableTopology
  refine FurtherProofs.GraphManifold.secondCountableTopology_of_countable_inter hU (fun x => ?_)
    hsc fun a => ?_
  · obtain ⟨z, hzJ, hxz⟩ := mem_iUnion₂.1 (hJM.superset (mem_univ ((of F).symm x)))
    exact ⟨(⟨z, hzJ⟩, (φ z ((of F).symm x)).2), hxz, rfl⟩
  · have := hsc a
    have h1 (j : J) : {c | (U a ∩ U (j, c)).Nonempty}.Countable := by
      refine PairwiseDisjoint.countable_of_isOpen (s := fun c => (Subtype.val ⁻¹' U (j, c) :
        Set (U a))) (fun c _ c' _ hcc => disjoint_left.2 fun x hx hx' =>
          hcc (hx.2.symm.trans hx'.2)) (fun c _ => (hU _).preimage continuous_subtype_val) ?_
      rintro c ⟨x, hx, hx'⟩
      exact ⟨⟨x, hx⟩, hx'⟩
    refine (countable_iUnion fun j => (h1 j).image (Prod.mk j)).mono fun b hb => ?_
    exact mem_iUnion.2 ⟨b.1, b.2, hb, rfl⟩

/-- The injective map `i` of the space `L` to `M` is the **inclusion of the leaf** of the foliation
`F` through the point `x`, pieced together from horizontal slices: its image is the leaf, and for
every chart `φ` of `F` and every `c`, the points that `φ ∘ i` sends to the slice `E × {c}` form an
open set, which the first coordinate of `φ ∘ i` maps homeomorphically onto an open subset of
`E`. -/
structure IsLeafInclusion (F : (horizontal E N).Manifold M) (x : M) {L : Type*}
    [TopologicalSpace L] (i : L → M) : Prop where
  /-- The map is injective. -/
  injective : Function.Injective i
  /-- The image is the leaf. -/
  range_eq : range i = leaf F x
  /-- The parts of the leaf in horizontal slices of charts are open. -/
  isOpen_slice : ∀ φ ∈ F.charts, ∀ c, IsOpen {z | i z ∈ φ.source ∧ (φ (i z)).2 = c}
  /-- The first coordinates of the charts are charts of the leaf. -/
  isOpenEmbedding : ∀ φ ∈ F.charts, ∀ c, IsOpenEmbedding
    fun z : {z | i z ∈ φ.source ∧ (φ (i z)).2 = c} => (φ (i z)).1

namespace IsLeafInclusion

variable {x : M} {L L' : Type*} [TopologicalSpace L] [TopologicalSpace L'] {i : L → M}
  {i' : L' → M}

/-- The inclusion of a leaf is continuous. -/
theorem continuous (h : IsLeafInclusion F x i) : Continuous i := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨φ, hφ, hz⟩ := F.exists_mem_charts (i z)
  refine ContinuousOn.continuousAt ?_ ((h.isOpen_slice φ hφ (φ (i z)).2).mem_nhds ⟨hz, rfl⟩)
  have he (w : {w | i w ∈ φ.source ∧ (φ (i w)).2 = (φ (i z)).2}) :
      ((φ (i w)).1, (φ (i z)).2) = φ (i w) := Prod.ext rfl w.2.2.symm
  have h1 := φ.continuousOn_symm.comp_continuous
    ((h.isOpenEmbedding φ hφ (φ (i z)).2).continuous.prodMk continuous_const)
    fun w => (he w).symm ▸ φ.map_source w.2.1
  exact continuousOn_iff_continuous_domRestrict.2
    (h1.congr fun w => (congrArg φ.symm (he w)).trans (φ.left_inv w.2.1))

/-- A map between two inclusions of one leaf is continuous. -/
theorem continuous_of_comp_eq (h : IsLeafInclusion F x i) (h' : IsLeafInclusion F x i')
    {g : L → L'} (hg : ∀ z, i' (g z) = i z) : Continuous g := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨φ, hφ, hz⟩ := F.exists_mem_charts (i z)
  refine ContinuousOn.continuousAt ?_ ((h.isOpen_slice φ hφ (φ (i z)).2).mem_nhds ⟨hz, rfl⟩)
  have h1 : Continuous fun w : {w | i w ∈ φ.source ∧ (φ (i w)).2 = (φ (i z)).2} =>
      (⟨g w, by rw [mem_ofPred_eq, hg]; exact w.2⟩ :
        {w | i' w ∈ φ.source ∧ (φ (i' w)).2 = (φ (i z)).2}) := by
    refine (h'.isOpenEmbedding φ hφ _).isInducing.continuous_iff.2
      ((h.isOpenEmbedding φ hφ _).continuous.congr fun w => ?_)
    simp only [Function.comp_apply, hg]
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h1)

/-- **The leaf is a manifold in one way only**: two spaces that are pieced together from the
horizontal slices in one leaf are homeomorphic over `M`. -/
theorem exists_homeomorph (h : IsLeafInclusion F x i) (h' : IsLeafInclusion F x i') :
    ∃ e : L ≃ₜ L', ∀ z, i' (e z) = i z := by
  have h1 (z : L) : ∃ z', i' z' = i z := by
    rw [← mem_range, h'.range_eq, ← h.range_eq]
    exact mem_range_self z
  have h2 (z : L') : ∃ z', i z' = i' z := by
    rw [← mem_range, h.range_eq, ← h'.range_eq]
    exact mem_range_self z
  choose f hf using h1
  choose g hg using h2
  exact ⟨⟨⟨f, g, fun z => h.injective ((hg _).trans (hf z)),
    fun z => h'.injective ((hf _).trans (hg z))⟩, h.continuous_of_comp_eq h' hf,
      h'.continuous_of_comp_eq h hg⟩, hf⟩

end IsLeafInclusion

variable (F) in
/-- **The leaves are immersed submanifolds**: the leaf of a foliation through `x`, with the
horizontal slices of the charts as charts, is a connected Hausdorff second countable space with
charts in `E`, and its inclusion is continuous. -/
theorem exists_isLeafInclusion [LocallyConnectedSpace E] [SecondCountableTopology E] (x : M) :
    ∃ (L : Type u) (_ : TopologicalSpace L) (_ : ChartedSpace E L) (i : L → M),
      IsLeafInclusion F x i ∧ Continuous i ∧ ConnectedSpace L ∧ T2Space L ∧
        SecondCountableTopology L := by
  have := ChartedSpace.locallyConnectedSpace E (PlaqueSpace F)
  let L : TopologicalSpace.Opens (PlaqueSpace F) :=
    ⟨connectedComponent (of F x), isOpen_connectedComponent⟩
  have hi : IsLeafInclusion F x fun z : L => (of F).symm z :=
    { injective := (of F).symm.injective.comp Subtype.val_injective
      range_eq := by
        rw [leaf_eq_preimage_connectedComponent, range_comp' (of F).symm Subtype.val,
          Subtype.range_coe, (of F).symm.image_eq_preimage_symm]
        rfl
      isOpen_slice φ hφ c := (chart hφ c).open_source.preimage continuous_subtype_val
      isOpenEmbedding φ hφ c := (chart hφ c).isOpenEmbedding_restrict.comp
        (L.isOpen.isOpenEmbedding_subtypeVal.restrictPreimage _) }
  exact ⟨L, inferInstance, inferInstance, _, hi, hi.continuous,
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent, inferInstance,
    secondCountableTopology isPreconnected_connectedComponent⟩

end Topology.Pseudogroup
