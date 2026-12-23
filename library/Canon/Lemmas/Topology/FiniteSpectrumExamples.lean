/-
Formal suspensions which are not objects of the Spanier–Whitehead category.
-/
import Canon.Topology.StableSpace
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Formal suspensions which are not finite

A finite CW complex which is totally disconnected is a finite set.  Hence the formal suspensions
of an infinite totally disconnected space, such as the Cantor space `ℕ → Bool`, which is a
compact Hausdorff space, are not finite.

## Main results

* `Topology.CWComplex.finite_of_totallyDisconnectedSpace`: a totally disconnected space with a
  finite CW structure is finite.
* `Topology.FormalSuspension.not_isFinite_of_infinite`: the formal suspensions of an infinite
  totally disconnected space are not finite.
-/

open CategoryTheory

namespace Topology

/-- A totally disconnected space with the structure of a finite CW complex is a finite set: its
closed cells are connected, hence points, and there are finitely many of them. -/
theorem CWComplex.finite_of_totallyDisconnectedSpace {X : Type*} [TopologicalSpace X]
    [TotallyDisconnectedSpace X] [CWComplex (Set.univ : Set X)]
    [RelCWComplex.Finite (Set.univ : Set X)] : _root_.Finite X := by
  have hfin : _root_.Finite (Σ n, RelCWComplex.cell (Set.univ : Set X) n) :=
    RelCWComplex.finite_cells_of_finite
  have hcell : ∀ (n : ℕ) (j : RelCWComplex.cell (Set.univ : Set X) n),
      (RelCWComplex.closedCell (C := (Set.univ : Set X)) n j).Subsingleton := fun n j =>
    ((convex_closedBall (0 : Fin n → ℝ) 1).isPreconnected.image _
      (RelCWComplex.continuousOn n j)).subsingleton
  have hunion : (Set.univ : Set X) =
      ⋃ p : Σ n, RelCWComplex.cell (Set.univ : Set X) n,
        RelCWComplex.closedCell (C := (Set.univ : Set X)) p.1 p.2 := by
    rw [Set.iUnion_sigma]
    exact (CWComplex.union (C := (Set.univ : Set X))).symm
  refine Set.finite_univ_iff.1 ?_
  rw [hunion]
  exact Set.finite_iUnion fun p => (hcell p.1 p.2).finite

namespace FormalSuspension

/-- The formal suspensions of an infinite totally disconnected space are not finite. -/
theorem not_isFinite_of_infinite (X : Type) [TopologicalSpace X] [TotallyDisconnectedSpace X]
    [Infinite X] (x : X) (k : ℤ) :
    ¬ (⟨PointedTopCat.of X x, k⟩ : FormalSuspension.{0}).IsFinite := by
  rintro ⟨-, C, hC⟩
  have : Finite X := @CWComplex.finite_of_totallyDisconnectedSpace X _ _ C hC
  exact not_finite X

end FormalSuspension

end Topology
