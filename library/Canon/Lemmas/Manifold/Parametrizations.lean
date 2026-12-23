/-
Manifolds given by parametrizations.
-/
import Canon.Lemmas.Manifold.SphereBall

/-!
# Manifolds given by parametrizations

Let a set have injective maps from open subsets of a model space that cover it and differ, near any
two points with the same image, by a smooth map.  Then the set is a manifold on which these maps are
local diffeomorphisms.

## Main definitions

* `Manifold.Parametrizations`: such a family of maps.
* `Manifold.Parametrizations.Space`: the manifold.

## Main results

* `Manifold.Parametrizations.isLocalDiffeomorphAt`: the maps are local diffeomorphisms.
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- Parametrizations of a set by open subsets of a model space: injective maps that cover the set
and differ, near any two points with the same image, by a smooth map. -/
structure Parametrizations (I : ModelWithCorners ℝ E H) (B : Type*) where
  /-- The maps with their domains. -/
  maps : Set (Opens H × (H → B))
  injOn : ∀ p ∈ maps, InjOn p.2 p.1
  exists_eq : ∀ b, ∃ p ∈ maps, ∃ x ∈ p.1, p.2 x = b
  exists_transition : ∀ p ∈ maps, ∀ q ∈ maps, ∀ x ∈ p.1, ∀ y ∈ q.1, p.2 x = q.2 y →
    ∃ f : H → H, f x = y ∧ ContMDiffAt I I ∞ f x ∧ ∀ᶠ z in 𝓝 x, q.2 (f z) = p.2 z

namespace Parametrizations

variable {I : ModelWithCorners ℝ E H} {B : Type*} (P : Parametrizations I B)

/-- The inverse of a parametrization. -/
def chart (p : P.maps) : PartialEquiv B H :=
  have : Nonempty H := ⟨I.symm 0⟩
  ((P.injOn p.1 p.2).toPartialEquiv p.1.2 p.1.1).symm

theorem chart_apply (p : P.maps) {x : H} (hx : x ∈ p.1.1) : P.chart p (p.1.2 x) = x :=
  (P.chart p).right_inv hx

/-- A change of charts is smooth. -/
theorem exists_chart_eq (p q : P.maps) {x : H}
    (hx : x ∈ ((P.chart p).symm.trans (P.chart q)).source) :
    ∃ f : H → H, ContMDiffAt I I ∞ f x ∧ ∀ᶠ z in 𝓝 x,
      z ∈ ((P.chart p).symm.trans (P.chart q)).source ∧ P.chart q (p.1.2 z) = f z := by
  obtain ⟨hxp, y, hy, hyx⟩ := hx
  obtain ⟨f, hfx, hf, hfq⟩ := P.exists_transition p.1 p.2 q.1 q.2 x hxp y hy hyx.symm
  refine ⟨f, hf, ?_⟩
  filter_upwards [hfq, p.1.1.isOpen.mem_nhds hxp,
    hf.continuousAt.eventually_mem (q.1.1.isOpen.mem_nhds (hfx ▸ hy))] with z h1 h2 h3
  exact ⟨⟨h2, f z, h3, h1⟩, h1 ▸ P.chart_apply q h3⟩

/-- The charts. -/
def core : ChartedSpaceCore H B where
  atlas := range P.chart
  chartAt b := P.chart ⟨(P.exists_eq b).choose, (P.exists_eq b).choose_spec.1⟩
  mem_chart_source b := (P.exists_eq b).choose_spec.2
  chart_mem_atlas b := mem_range_self _
  open_source := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨f, -, h⟩ := P.exists_chart_eq p q hx
    exact h.mono fun z hz => hz.1
  continuousOn_toFun := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ x hx
    obtain ⟨f, hf, h⟩ := P.exists_chart_eq p q hx
    exact (hf.continuousAt.congr (h.mono fun z hz => hz.2.symm)).continuousWithinAt

/-- The manifold given by parametrizations. -/
def Space (_P : Parametrizations I B) : Type _ := B

instance : TopologicalSpace P.Space := P.core.toTopologicalSpace

instance : ChartedSpace H P.Space := P.core.toChartedSpace

instance : IsManifold I ∞ P.Space := by
  refine isManifold_of_contDiffOn I ∞ _ fun e e' he he' => ?_
  obtain ⟨_, he⟩ := mem_iUnion.1 he
  obtain ⟨⟨p, rfl⟩, rfl⟩ := mem_iUnion.1 he
  obtain ⟨_, he'⟩ := mem_iUnion.1 he'
  obtain ⟨⟨q, rfl⟩, rfl⟩ := mem_iUnion.1 he'
  rintro _ ⟨hx, x, rfl⟩
  rw [mem_preimage, I.left_inv] at hx
  obtain ⟨f, hf, h⟩ := P.exists_chart_eq p q hx
  have h1 : ContDiffWithinAt ℝ ∞ (I ∘ f ∘ I.symm) (range I) (I x) := by
    simpa [Function.comp_def, chartAt_self_eq] using (contMDiffAt_iff.1 hf).2
  have h2 : ∀ᶠ y in 𝓝 (I x), P.chart q (p.1.2 (I.symm y)) = f (I.symm y) := by
    have h3 := I.continuous_symm.tendsto (I x)
    rw [I.left_inv] at h3
    exact (h3.eventually h).mono fun y hy => hy.2
  exact (h1.mono inter_subset_right).congr_of_eventuallyEq
    (mem_nhdsWithin_of_mem_nhds (h2.mono fun y hy => congrArg I hy)) (congrArg I h2.self_of_nhds)

/-- The parametrizations are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt {p : Opens H × (H → B)} (hp : p ∈ P.maps) {x : H} (hx : x ∈ p.1) :
    IsLocalDiffeomorphAt (N := P.Space) I I ∞ p.2 x :=
  let e : OpenPartialHomeomorph P.Space H :=
    P.core.openPartialHomeomorph (P.chart ⟨p, hp⟩) ⟨_, rfl⟩
  isLocalDiffeomorphAt_chart_symm (e := e)
    (IsManifold.subset_maximalAtlas (mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨⟨_, rfl⟩, rfl⟩⟩)) hx

end Parametrizations

end Manifold

end
