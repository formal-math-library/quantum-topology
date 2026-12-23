/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Geometry/Manifold/ContMDiff/Constructions.lean
  Copyright (c) 2020 Sébastien Gouëzel. Authors: Sébastien Gouëzel, Floris van Doorn, Michael Rothgang
-/
/-
Disjoint copies of a manifold, indexed by a discrete space.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.LocallyConstant.Basic
import Canon.Manifold.Orientation

/-!
# Copies of a manifold

For a discrete space `ι` the product `ι × M` is the disjoint union of copies of the manifold `M`,
modelled on the same space as `M`.

## Main definitions

* `Manifold.copiesChartedSpace ι M`: the charts of `M` on each copy.
* `Manifold.Orientation.signed`: an orientation reversed on a clopen part.

## Main results

* `Manifold.isManifold_copies`: it is a manifold.
* `Manifold.isLocalDiffeomorphAt_copy`, `Manifold.contMDiff_snd_copies`: the inclusion of a copy is a
  local diffeomorphism and the projection to `M` is smooth.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable (ι : Type*) [TopologicalSpace ι] [DiscreteTopology ι]
  (H : Type*) [TopologicalSpace H] [Nonempty H] (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

variable {ι M} in
/-- The inclusion of a copy is an open embedding. -/
theorem isOpenEmbedding_copy (i : ι) : IsOpenEmbedding fun x : M => (i, x) :=
  .of_continuous_injective_isOpenMap (Continuous.prodMk_right i) (Prod.mk_right_injective i)
    fun U hU => by
      have h : (fun x => (i, x)) '' U = ({i} : Set ι) ×ˢ U := (singleton_prod).symm
      rw [h]
      exact (isOpen_discrete _).prod hU

/-- The charts of `M` on each of its copies. -/
@[instance_reducible]
def copiesChartedSpace : ChartedSpace H (ι × M) where
  atlas := ⋃ i : ι, (fun e => e.lift_openEmbedding (isOpenEmbedding_copy i)) '' atlas H M
  chartAt p := (chartAt H p.2).lift_openEmbedding (isOpenEmbedding_copy p.1)
  mem_chart_source p := ⟨p.2, mem_chart_source H p.2, rfl⟩
  chart_mem_atlas p := mem_iUnion.2 ⟨p.1, _, chart_mem_atlas H p.2, rfl⟩

variable {ι H M}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H}
  {k : WithTop ℕ∞}

/-- The copies form a manifold. -/
theorem isManifold_copies [IsManifold I k M] :
    letI := copiesChartedSpace ι H M
    IsManifold I k (ι × M) := by
  let _ := copiesChartedSpace ι H M
  refine { compatible := ?_ }
  intro e e' he he'
  obtain ⟨i, f, hf, rfl⟩ : ∃ i, ∃ f ∈ atlas H M,
      OpenPartialHomeomorph.lift_openEmbedding f (isOpenEmbedding_copy i) = e := mem_iUnion.1 he
  obtain ⟨j, f', hf', rfl⟩ : ∃ j, ∃ f ∈ atlas H M,
      OpenPartialHomeomorph.lift_openEmbedding f (isOpenEmbedding_copy j) = e' := mem_iUnion.1 he'
  by_cases h : i = j
  · subst h
    rw [f.lift_openEmbedding_trans f' (isOpenEmbedding_copy i)]
    exact HasGroupoid.compatible hf hf'
  · apply ContDiffGroupoid.mem_of_source_eq_empty
    refine eq_empty_of_forall_notMem ?_
    rintro x ⟨-, y, -, hy⟩
    exact h (congrArg Prod.fst hy).symm

/-- The inclusion of a copy is smooth. -/
theorem contMDiff_copy (i : ι) :
    letI := copiesChartedSpace ι H M
    ContMDiff I I k fun x : M => (i, x) := by
  let _ := copiesChartedSpace ι H M
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(Continuous.prodMk_right i).continuousAt, ?_⟩
  have hc : chartAt H (i, x) = (chartAt H x).lift_openEmbedding (isOpenEmbedding_copy i) := rfl
  apply contDiffWithinAt_id.congr_of_eventuallyEq; swap
  · simp [hc, (Prod.mk_right_injective i).extend_apply (chartAt H x)]
  set C := chartAt H x with hC
  have : I.symm ⁻¹' C.target ∩ range I ∈ 𝓝[range I] (extChartAt I x) x := by
    rw [← I.image_eq (chartAt H x).target]
    exact (chartAt H x).extend_image_target_mem_nhds (mem_chart_source _ x)
  filter_upwards [this] with y hy
  simp [extChartAt, hc, ← hC, (Prod.mk_right_injective i).extend_apply C, C.right_inv hy.1,
    I.right_inv hy.2]

/-- The projection of the copies to `M` is smooth. -/
theorem contMDiff_snd_copies :
    letI := copiesChartedSpace ι H M
    ContMDiff I I k (Prod.snd : ι × M → M) := by
  let _ := copiesChartedSpace ι H M
  rintro ⟨i, x⟩
  rw [contMDiffAt_iff]
  refine ⟨continuous_snd.continuousAt, ?_⟩
  have hc : chartAt H (i, x) = (chartAt H x).lift_openEmbedding (isOpenEmbedding_copy i) := rfl
  apply contDiffWithinAt_id.congr_of_eventuallyEq; swap
  · simp [hc, (Prod.mk_right_injective i).extend_apply (chartAt H x)]
  set C := chartAt H x with hC
  have : I.symm ⁻¹' C.target ∩ range I ∈ 𝓝[range I] (extChartAt I x) x := by
    rw [← I.image_eq (chartAt H x).target]
    exact (chartAt H x).extend_image_target_mem_nhds (mem_chart_source _ x)
  have hx : extChartAt I (i, x) (i, x) = extChartAt I x x := by
    simp [extChartAt, hc, ← hC, (Prod.mk_right_injective i).extend_apply C]
  rw [hx]
  filter_upwards [this] with y hy
  simp [extChartAt, hc, ← hC, C.right_inv hy.1, I.right_inv hy.2]

/-- The inclusion of a copy as a partial diffeomorphism. -/
def copyPartialDiffeomorph (i : ι) :
    letI := copiesChartedSpace ι H M
    PartialDiffeomorph I I M (ι × M) k :=
  letI := copiesChartedSpace ι H M
  { toFun := fun x => (i, x)
    invFun := Prod.snd
    source := univ
    target := range fun x : M => (i, x)
    map_source' := fun y _ => mem_range_self y
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun _ _ => rfl
    right_inv' := by rintro _ ⟨y, rfl⟩; rfl
    open_source := isOpen_univ
    open_target := (isOpenEmbedding_copy i).isOpen_range
    contMDiffOn_toFun := (contMDiff_copy i).contMDiffOn
    contMDiffOn_invFun := contMDiff_snd_copies.contMDiffOn }

/-- The inclusion of a copy is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_copy (i : ι) (x : M) :
    letI := copiesChartedSpace ι H M
    IsLocalDiffeomorphAt I I k (fun x : M => (i, x)) x := by
  let _ := copiesChartedSpace ι H M
  exact ⟨copyPartialDiffeomorph i, mem_univ x, eqOn_refl _ _⟩

/-- The projection of the copies to the manifold is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_snd_copies (p : ι × M) :
    letI := copiesChartedSpace ι H M
    IsLocalDiffeomorphAt I I k (Prod.snd : ι × M → M) p := by
  let _ := copiesChartedSpace ι H M
  exact ⟨(copyPartialDiffeomorph p.1).symm, ⟨p.2, rfl⟩, eqOn_refl _ _⟩

end Manifold

namespace Manifold.Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The orientation that agrees with `o` where the locally constant `ε` is true and is reversed
elsewhere. -/
def signed (o : Orientation I M) (ε : LocallyConstant M Bool) : Orientation I M where
  toFun x := if ε x then o.toFun x else (-o).toFun x
  locally_const x₀ := by
    filter_upwards [o.locally_const x₀, (-o).locally_const x₀,
      ε.isLocallyConstant.eventually_eq x₀] with x h h' he
    cases hb : ε x₀
    · have hx : ε x = false := he.trans hb
      simpa [hx] using h'
    · have hx : ε x = true := he.trans hb
      simpa [hx] using h

end Manifold.Orientation

end
