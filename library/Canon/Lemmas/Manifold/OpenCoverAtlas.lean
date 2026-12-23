/-
A space covered by open parts of a manifold with smooth changes of parameters is a manifold.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The atlas of a covering by parametrisations

Let open subsets `U i` of a manifold `N` be mapped by open topological embeddings `f i` onto sets
covering a space `X`, such that near every pair of parameters of one point the change of
parameters is smooth.  Then `X` is a smooth manifold in which the parametrisations are
diffeomorphisms onto their images.

## Main results

* `Manifold.IsOpenCoverAtlas.chartedSpace`, `Manifold.IsOpenCoverAtlas.isManifold`.
* `Manifold.IsOpenCoverAtlas.isLocalDiffeomorphAt`: the parametrisations are local
  diffeomorphisms.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- Open parts of a manifold mapped onto open parts covering a space, with smooth changes of
parameters. -/
structure IsOpenCoverAtlas (I : ModelWithCorners 𝕜 E H) (n : WithTop ℕ∞) (U : ι → Set N)
    (f : ι → N → X) : Prop where
  isOpen : ∀ i, IsOpen (U i)
  injOn : ∀ i, InjOn (f i) (U i)
  continuousOn : ∀ i, ContinuousOn (f i) (U i)
  isOpenMap : ∀ i, IsOpenMap ((U i).domRestrict (f i))
  cover : ∀ x, ∃ i, ∃ a ∈ U i, f i a = x
  compatible : ∀ i j, ∀ a ∈ U i, ∀ b ∈ U j, f i a = f j b →
    ∃ φ : N → N, ContMDiffAt I I n φ a ∧ φ a = b ∧
      ∀ᶠ z in 𝓝 a, φ z ∈ U j ∧ f j (φ z) = f i z

namespace IsOpenCoverAtlas

variable {I : ModelWithCorners 𝕜 E H} {n : WithTop ℕ∞} {U : ι → Set N} {f : ι → N → X}
  (h : IsOpenCoverAtlas I n U f)

/-- The `i`-th parametrisation as an open partial homeomorphism. -/
def param [Nonempty N] (i : ι) : OpenPartialHomeomorph N X :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict ((h.injOn i).toPartialEquiv (f i) (U i))
    (h.continuousOn i) (h.isOpenMap i) (h.isOpen i)

/-- The chart at a point: a parametrisation backwards, then a chart of the manifold. -/
def chartAtPoint [Nonempty N] (x : X) : OpenPartialHomeomorph X H :=
  (h.param (h.cover x).choose).symm.trans
    (_root_.chartAt H ((h.param (h.cover x).choose).symm x))

theorem mem_chartAtPoint_source [Nonempty N] (x : X) : x ∈ (h.chartAtPoint x).source := by
  obtain ⟨a, ha, hax⟩ := (h.cover x).choose_spec
  exact ⟨⟨a, ha, hax⟩, mem_chart_source H _⟩

/-- The charted space structure. -/
@[instance_reducible]
def chartedSpace [Nonempty N] : ChartedSpace H X where
  atlas := range h.chartAtPoint
  chartAt := h.chartAtPoint
  mem_chart_source := h.mem_chartAtPoint_source
  chart_mem_atlas x := mem_range_self x

/-- A change of parameters is smooth. -/
theorem contMDiffAt_change [Nonempty N] {i j : ι} {a : N} (ha : a ∈ U i)
    (hj : f i a ∈ (h.param j).target) :
    ContMDiffAt I I n ((h.param j).symm ∘ f i) a := by
  obtain ⟨b, hb, hba⟩ := hj
  obtain ⟨φ, hφ, -, hev⟩ := h.compatible i j a ha b hb hba.symm
  refine hφ.congr_of_eventuallyEq ?_
  filter_upwards [hev] with z hz
  show (h.param j).symm (f i z) = φ z
  rw [← hz.2]
  exact (h.param j).left_inv hz.1

/-- The changes of charts are smooth. -/
theorem isManifold [Nonempty N] [IsManifold I n N] :
    @IsManifold 𝕜 _ E _ _ H _ I n X _ h.chartedSpace := by
  let _ : ChartedSpace H X := h.chartedSpace
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  rintro u ⟨hu, ⟨v, rfl⟩⟩
  set i := (h.cover x).choose
  set j := (h.cover y).choose
  set c := _root_.chartAt H ((h.param i).symm x)
  set c' := _root_.chartAt H ((h.param j).symm y)
  simp only [chartAtPoint, mfld_simps] at hu
  obtain ⟨⟨hv, ha⟩, hj, hc'⟩ := hu
  set a := c.symm v
  have hac : a ∈ c.source := c.map_target hv
  have hg := h.contMDiffAt_change (j := j) ha hj
  have key := ((contMDiffAt_iff_of_mem_source (x := (h.param i).symm x)
    (y := (h.param j).symm y) hac hc').1 hg).2
  have hv' : extChartAt I ((h.param i).symm x) a = I v := congrArg I (c.right_inv hv)
  rw [hv'] at key
  exact key.mono inter_subset_right

/-- The parametrisations are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt [Nonempty N] [IsManifold I n N] (i : ι) {a : N} (ha : a ∈ U i) :
    @IsLocalDiffeomorphAt 𝕜 _ E _ _ E _ _ H _ H _ I I N _ _ X _ h.chartedSpace n (f i) a := by
  let _ : ChartedSpace H X := h.chartedSpace
  have : IsManifold I n X := h.isManifold
  refine ⟨{ toPartialEquiv := (h.param i).toPartialEquiv
            open_source := (h.param i).open_source
            open_target := (h.param i).open_target
            contMDiffOn_toFun := fun z hz => ?_
            contMDiffOn_invFun := fun x hx => ?_ }, ha, fun _ _ => rfl⟩
  · refine ContMDiffAt.contMDiffWithinAt ?_
    set j := (h.cover (f i z)).choose
    have hzj : f i z ∈ (h.param j).target := (h.mem_chartAtPoint_source (f i z)).1
    refine contMDiffAt_iff.2 ⟨((h.param i).continuousAt hz :), ?_⟩
    exact (contMDiffAt_iff.1 (h.contMDiffAt_change hz hzj)).2
  · refine ContMDiffAt.contMDiffWithinAt ?_
    set j := (h.cover x).choose
    set b := (h.param j).symm x
    have hxj : x ∈ (h.param j).target := (h.mem_chartAtPoint_source x).1
    have hb : b ∈ U j := (h.param j).map_target hxj
    have hxb : f j b = x := (h.param j).right_inv hxj
    have hg := h.contMDiffAt_change (j := i) hb (by rw [hxb]; exact hx)
    refine contMDiffAt_iff.2 ⟨((h.param i).symm.continuousAt hx :), ?_⟩
    have key := (contMDiffAt_iff.1 hg).2
    rw [show ((h.param i).symm ∘ f j) b = (h.param i).symm x by
      rw [Function.comp_apply, hxb]] at key
    exact key

end IsOpenCoverAtlas

end Manifold
