/-
Pole sets chosen off a given finite set.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Pole sets on every component

Components of a compact Riemann surface are finitely many and infinite, so a pole set with any
number of points on each component avoids any given finite set.
-/

open Set
open scoped Topology

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Any number of points on each component may be chosen off a finite set. -/
theorem exists_finset_ncard_component [CompactSpace X] (A : Finset X) (N : ℕ) :
    ∃ P : Finset X, Disjoint P A ∧ ∀ x, N ≤ ((P : Set X) ∩ connectedComponent x).ncard := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ X
  have hinf : ∀ x : X, (connectedComponent x).Infinite := fun x => by
    set φ := chartAt ℂ x
    have hopen : IsOpen (φ '' (connectedComponent x ∩ φ.source)) :=
      φ.isOpen_image_of_subset_source (isOpen_connectedComponent.inter φ.open_source)
        inter_subset_right
    exact ((infinite_of_mem_nhds (φ x) (hopen.mem_nhds ⟨x, ⟨mem_connectedComponent,
      mem_chart_source ℂ x⟩, rfl⟩)).of_image φ).mono inter_subset_left
  choose S hS hScard using fun x => ((hinf x).sdiff A.finite_toSet).exists_subset_card_eq N
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X => connectedComponent x)
    (fun x => isOpen_connectedComponent)
    fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
  refine ⟨t.biUnion S, Finset.disjoint_left.2 fun y hy => ?_, fun x => ?_⟩
  · obtain ⟨z, -, hz⟩ := Finset.mem_biUnion.1 hy
    exact (hS z hz).2
  · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    rw [← hScard z, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun y hy => ⟨?_, ?_⟩) ((Finset.finite_toSet _).inter_of_left _)
    · exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_coe.1 hy⟩)
    · rw [← connectedComponent_eq hxz]
      exact (hS z hy).1

end StableMappingClass.Moduli
