/-
A manifold with its preferred charts restricted to chosen neighbourhoods.
-/
import Canon.Lemmas.Manifold.Integral.ChartChange
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Topology.Sets.Opens

/-!
# Refined preferred charts

Given an open neighbourhood `U x` of every point `x` of a manifold `M`, the synonym
`Manifold.Refined H M U` is the same manifold, its preferred chart at `x` being that of `M`
restricted to `U x`.  So data given only over the neighbourhoods, like local frames of a bundle,
are given over the domains of the preferred charts.

## Main results

* `Manifold.Refined.extChartAt_source`: the domains are `(extChartAt I x).source ∩ U x`.
* `Manifold.Refined.chartJac_eq`: the Jacobians of the charts are unchanged.
* `Manifold.Refined.contMDiff_toBase`, `Manifold.Refined.contMDiff_ofBase`: it is diffeomorphic
  to `M` by the identity.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- A type synonym of `M` whose preferred chart at `x` is restricted to `U x`. -/
@[nolint unusedArguments]
def Refined (H : Type*) [TopologicalSpace H] (M : Type*) [TopologicalSpace M]
    (_U : ∀ x : M, TopologicalSpace.OpenNhdsOf x) : Type _ :=
  M

namespace Refined

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] {U : ∀ x : M, TopologicalSpace.OpenNhdsOf x}

instance : TopologicalSpace (Refined H M U) :=
  inferInstanceAs (TopologicalSpace M)

instance [T2Space M] : T2Space (Refined H M U) :=
  inferInstanceAs (T2Space M)

instance [CompactSpace M] : CompactSpace (Refined H M U) :=
  inferInstanceAs (CompactSpace M)

instance [Nonempty M] : Nonempty (Refined H M U) :=
  inferInstanceAs (Nonempty M)

/-- The identity to the manifold. -/
def toBase : Refined H M U ≃ₜ M :=
  Homeomorph.refl M

variable [ChartedSpace H M]

/-- The restricted charts. -/
instance instChartedSpace : ChartedSpace H (Refined H M U) where
  atlas := range fun x : M => (chartAt H x).restrOpen ((U x).toOpens : Set M) (U x).is_open'
  chartAt x := (chartAt H (toBase x)).restrOpen ((U (toBase x)).toOpens : Set M) (U (toBase x)).is_open'
  mem_chart_source x := ⟨mem_chart_source H (toBase x), (U (toBase x)).mem'⟩
  chart_mem_atlas x := mem_range_self (toBase x)

/-- The restricted charts form a manifold. -/
instance instIsManifold [IsManifold I ∞ M] : IsManifold I ∞ (Refined H M U) := by
  refine isManifold_of_contDiffOn I ∞ _ ?_
  rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
  refine ((contDiffGroupoid ∞ I).compatible (chart_mem_atlas H (x : M)) (chart_mem_atlas H (x' : M))).1.mono
    (inter_subset_inter_left _ (preimage_mono fun y hy => ?_))
  exact ⟨hy.1.1, hy.2.1⟩

/-- The domain of a preferred chart. -/
theorem extChartAt_source (x : Refined H M U) :
    (extChartAt I x).source = (extChartAt I (toBase x)).source ∩ ((U (toBase x)).toOpens : Set M) := by
  rw [_root_.extChartAt_source, _root_.extChartAt_source]
  rfl

/-- The preferred charts have the same values. -/
theorem extChartAt_apply (x y : Refined H M U) :
    extChartAt I x y = extChartAt I (toBase x) (toBase y) :=
  rfl

/-- The inverses of the preferred charts have the same values. -/
theorem toBase_extChartAt_symm (x : Refined H M U) (z : E) :
    toBase ((extChartAt I x).symm z) = (extChartAt I (toBase x)).symm z :=
  rfl

/-- The image of a preferred chart lies in the old one. -/
theorem extChartAt_target_subset (x : Refined H M U) :
    (extChartAt I x).target ⊆ (extChartAt I (toBase x)).target :=
  fun _ hz => ⟨hz.1, hz.2.1⟩

/-- In the image of a preferred chart one is inside the neighbourhood. -/
theorem toBase_symm_mem (x : Refined H M U) {z : E} (hz : z ∈ (extChartAt I x).target) :
    (extChartAt I (toBase x)).symm z ∈ ((U (toBase x)).toOpens : Set M) :=
  ((extChartAt_source x).subset ((extChartAt I x).map_target hz)).2

/-- The changes of the charts have the same derivatives. -/
theorem tangentCoordChange_eq [IsManifold I 1 (Refined H M U)] [IsManifold I 1 M]
    (x y z : Refined H M U) :
    tangentCoordChange I x y z = tangentCoordChange I (toBase x) (toBase y) (toBase z) :=
  rfl

/-- The Jacobians of the charts are unchanged. -/
theorem chartJac_eq [IsManifold I ∞ M] (c x : Refined H M U) :
    chartJac I c x = chartJac I (toBase c) (toBase x) :=
  rfl

/-- The identity to the manifold is smooth. -/
theorem contMDiff_toBase [IsManifold I ∞ M] :
    ContMDiff I I ∞ (toBase : Refined H M U → M) :=
  contMDiff_iff.2 ⟨toBase.continuous, fun x y =>
    (contDiffOn_ext_coord_change (I := I) (n := ∞) y (toBase x)).mono fun _ hz =>
      ⟨extChartAt_target_subset x hz.1, hz.2⟩⟩

/-- The identity from the manifold is smooth. -/
theorem contMDiff_ofBase [IsManifold I ∞ M] :
    ContMDiff I I ∞ ((toBase : Refined H M U ≃ₜ M).symm) :=
  contMDiff_iff.2 ⟨toBase.symm.continuous, fun x y =>
    (contDiffOn_ext_coord_change (I := I) (n := ∞) (toBase y) x).mono fun _ hz =>
      ⟨hz.1, ((extChartAt_source y).subset hz.2).1⟩⟩

end Refined

end Manifold
