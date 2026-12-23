/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Topology/CWComplex/Classical/Basic.lean
  Copyright (c) 2024 Floris van Doorn and Hannah Scholz. Authors: Floris van Doorn, Hannah Scholz
-/
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Homotopy.Contractible

/-!
# Cell structures by points

A space in which a set is closed as soon as it meets every one-point set in a closed set has a
cell structure, in the sense of `Topology.CWComplex`, with its points as cells of dimension zero
and no other cell.  Discrete spaces are of this kind, and so are the spaces with the indiscrete
topology, which are not Hausdorff when they have two points: a cell structure in this sense
makes a space a CW complex only when the space is Hausdorff.

## Main results

* `Topology.cwComplexOfPoints`: the cell structure by points.
* `Topology.nonempty_cwComplex_of_indiscreteTopology`: a space with the indiscrete topology has
  a cell structure.
* `Topology.contractibleSpace_of_indiscreteTopology`: a nonempty space with the indiscrete
  topology is contractible.
* `Topology.not_t2Space_of_indiscreteTopology`: a space with the indiscrete topology and two
  distinct points is not Hausdorff.
-/

open Metric Set

namespace Topology

variable {X : Type*} [TopologicalSpace X]

/-- The cell structure of a space by its points, as cells of dimension zero, when a set is
closed as soon as it meets every one-point set in a closed set. -/
@[instance_reducible]
def cwComplexOfPoints (h : ∀ A : Set X, (∀ x, IsClosed (A ∩ {x})) → IsClosed A) :
    CWComplex (univ : Set X) where
  cell n := match n with
    | 0 => X
    | (_ + 1) => PEmpty
  map n i := match n with
    | 0 => PartialEquiv.single ![] i
    | (_ + 1) => i.elim
  source_eq n i := match n with
    | 0 => by simp [ball, Matrix.empty_eq, eq_univ_iff_forall]
    | (_ + 1) => i.elim
  continuousOn n i := match n with
    | 0 => continuousOn_const
    | (_ + 1) => i.elim
  continuousOn_symm n i := match n with
    | 0 => continuousOn_const
    | (_ + 1) => i.elim
  pairwiseDisjoint' := by
    simp_rw [PairwiseDisjoint, Set.Pairwise, Function.onFun]
    rintro ⟨_ | n, j⟩ _ ⟨_ | m, i⟩ _ ne
    · have hji : j ≠ i := fun e => ne (by rw [e])
      simpa [Matrix.empty_eq] using hji
    · exact i.elim
    · exact j.elim
    · exact i.elim
  mapsTo' n i := match n with
    | 0 => by simp [Matrix.zero_empty, sphere_eq_empty_of_subsingleton]
    | (_ + 1) => i.elim
  closed' A _ hA := h A fun x => by
    have h0 := hA 0 x
    have e : (PartialEquiv.single (![] : Fin 0 → ℝ) x) '' closedBall 0 1 = {x} := by
      ext y
      simp [Matrix.empty_eq, eq_comm]
    rwa [e] at h0
  union' := by
    refine eq_univ_of_forall fun x => mem_iUnion₂.2 ⟨0, x, ![], ?_, rfl⟩
    simp [Matrix.empty_eq]

/-- A space with the indiscrete topology has a cell structure: its points are the cells. -/
theorem nonempty_cwComplex_of_indiscreteTopology [IndiscreteTopology X] :
    Nonempty (CWComplex (univ : Set X)) := by
  refine ⟨cwComplexOfPoints fun A hA => ?_⟩
  rw [IndiscreteTopology.isClosed_iff]
  rcases A.eq_empty_or_nonempty with hA' | ⟨x, hx⟩
  · exact Or.inl hA'
  · refine Or.inr (eq_univ_of_forall fun y => ?_)
    rcases (IndiscreteTopology.isClosed_iff _).1 (hA x) with h0 | h1
    · exact absurd (show x ∈ A ∩ {x} from ⟨hx, rfl⟩) (by rw [h0]; exact notMem_empty x)
    · have hy : y ∈ A ∩ {x} := by
        rw [h1]
        exact mem_univ y
      exact hy.1

/-- A nonempty space with the indiscrete topology is contractible: every map to it is
continuous. -/
theorem contractibleSpace_of_indiscreteTopology [IndiscreteTopology X] [Nonempty X] :
    ContractibleSpace X := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  classical
  exact (contractible_iff_id_nullhomotopic X).2 ⟨x₀,
    ⟨{ toFun := fun p => if p.1 = 0 then p.2 else x₀
       continuous_toFun := continuous_of_indiscreteTopology
       map_zero_left := fun x => if_pos rfl
       map_one_left := fun x => if_neg one_ne_zero }⟩⟩

/-- A space with the indiscrete topology and two distinct points is not Hausdorff. -/
theorem not_t2Space_of_indiscreteTopology [IndiscreteTopology X] {x y : X} (hxy : x ≠ y) :
    ¬ T2Space X := by
  intro h
  rcases (IndiscreteTopology.isClosed_iff _).1 (isClosed_singleton (x := x)) with h0 | h1
  · exact singleton_ne_empty x h0
  · have hy : y ∈ ({x} : Set X) := by
      rw [h1]
      exact mem_univ y
    exact hxy hy.symm

end Topology
