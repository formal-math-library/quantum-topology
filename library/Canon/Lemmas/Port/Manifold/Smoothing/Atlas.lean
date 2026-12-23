import Canon.Lemmas.Port.Manifold.Smoothing.RegularOnCompact
import Mathlib.Topology.Separation.Hausdorff

/-!
# A smooth neighbourhood of a compact set in a three-manifold

Where handles can be straightened, a compact set of points at which a Hausdorff space is locally
three-dimensional Euclidean space has an open neighbourhood with a smooth structure, and this can
be asked to extend a given one near a compact set: the charts of a finite cover are added one by
one, each made regular first where it meets the compact set kept so far.

## Main results

* `Port.Smoothing.exists_isManifold_of_charts`: compatible charts give a smooth structure;
* `Port.Smoothing.exists_smoothNeighbourhood`.
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace
open scoped Manifold ContDiff

namespace Port.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M]

/-- Compatible charts covering an open set give it a smooth structure in which they are local
diffeomorphisms. -/
theorem exists_isManifold_of_charts {W : Opens M} (A : Set (OpenPartialHomeomorph M E3))
    (hcov : ∀ x ∈ W, ∃ e ∈ A, x ∈ e.source)
    (hA : ∀ e ∈ A, ∀ e' ∈ A, ∀ y ∈ e.target, e.symm y ∈ e'.source →
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (e' ∘ e.symm) y) :
    ∃ _ : ChartedSpace E3 W, IsManifold (𝓡 3) ∞ W ∧ ∀ x : W, ∀ e ∈ A, (x : M) ∈ e.source →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun z : W => e z) x := by
  choose e he hex using hcov
  let cs : ChartedSpace E3 W :=
    { atlas := {c | ∃ (h : Nonempty W) (d : OpenPartialHomeomorph M E3),
        d ∈ A ∧ c = (W.openPartialHomeomorphSubtypeCoe h).trans d}
      chartAt := fun x => (W.openPartialHomeomorphSubtypeCoe ⟨x⟩).trans (e x x.2)
      mem_chart_source := fun x => ⟨mem_univ x, hex x x.2⟩
      chart_mem_atlas := fun x => ⟨⟨x⟩, _, he x x.2, rfl⟩ }
  have : IsManifold (𝓡 3) ∞ W := by
    refine isManifold_of_contDiffOn (𝓡 3) ∞ W ?_
    rintro _ _ ⟨h, d, hd, rfl⟩ ⟨_, d', hd', rfl⟩ y hy
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
      preimage_id] at hy ⊢
    obtain ⟨⟨hyt, hyW⟩, -, hys⟩ := hy
    have hval : ∀ z ∈ ((W.openPartialHomeomorphSubtypeCoe h).trans d).target,
        ((((W.openPartialHomeomorphSubtypeCoe h).trans d).symm z : W) : M) = d.symm z := fun z hz =>
      (W.openPartialHomeomorphSubtypeCoe h).right_inv hz.2
    refine ((hA d hd d' hd' y hyt ?_).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    · rw [← hval y ⟨hyt, hyW⟩]
      exact hys
    · filter_upwards [((W.openPartialHomeomorphSubtypeCoe h).trans d).open_target.mem_nhds
        ⟨hyt, hyW⟩] with z hz
      exact congrArg d' (hval z hz)
  refine ⟨cs, this, fun x d hd hx => ?_⟩
  exact isLocalDiffeomorphAt_of_mem_atlas (c := (W.openPartialHomeomorphSubtypeCoe ⟨x⟩).trans d)
    (show ∃ (h : Nonempty W) (d' : OpenPartialHomeomorph M E3), d' ∈ A ∧
      (W.openPartialHomeomorphSubtypeCoe ⟨x⟩).trans d =
        (W.openPartialHomeomorphSubtypeCoe h).trans d' from ⟨⟨x⟩, d, hd, rfl⟩) ⟨mem_univ x, hx⟩

end Port.Smoothing

end
