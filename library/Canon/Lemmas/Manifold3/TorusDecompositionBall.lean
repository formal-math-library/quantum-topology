/-
A torus decomposition with an atoroidal piece that is not Seifert fibred.
-/
import Canon.Manifold3.TorusDecomposition
import Canon.Lemmas.Manifold3.CircleLoop
import Canon.Lemmas.Manifold3.Retract
import Canon.Lemmas.Manifold3.SeifertBall
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Mathlib.Analysis.Convex.Contractible

/-!
# A ball as a piece of a torus decomposition

A closed three-ball is atoroidal, being simply connected, and has no Seifert fibration.  So the
empty family is a torus decomposition of every manifold homeomorphic to it, whose only piece
qualifies as atoroidal alone.

## Main results

* `Manifold3.IsAtoroidal.of_simplyConnectedSpace`: simply connected spaces are atoroidal.
* `Manifold3.isTorusDecomposition_empty_of_ball`: the empty family is a torus decomposition.
* `Manifold3.isEmpty_seifertFibration_piece_of_ball`: no piece is Seifert fibred.
-/

open Set Topology Metric
open scoped Manifold ContDiff

namespace Manifold3

/-- A simply connected space is atoroidal: no torus in it is injective on fundamental groups. -/
theorem IsAtoroidal.of_simplyConnectedSpace (X : Type*) [TopologicalSpace X]
    [SimplyConnectedSpace X] : IsAtoroidal X := by
  intro f hf
  let loop : Path ((1, 1) : Circle × Circle) (1, 1) :=
    { toFun := fun t => (1, Circle.exp (2 * Real.pi * t))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  exact absurd (hf (1, 1)) (FundamentalGroup.not_injective_map_of_path f loop
    (Path.not_homotopic_refl_of_circle_exp loop ⟨Prod.snd, continuous_snd⟩ fun _ => rfl)
    (SimplyConnectedSpace.paths_homotopic _ _))

variable {M : Type*} [TopologicalSpace M]
  (e : M ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)

include e

/-- A space homeomorphic to the closed ball is contractible. -/
theorem contractibleSpace_of_ball : ContractibleSpace M :=
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
      (nonempty_closedBall.2 zero_le_one)
  e.contractibleSpace

/-- A ball cut along no torus is itself, in one piece. -/
theorem connectedComponentIn_univ_of_ball (x : M) :
    connectedComponentIn (univ : Set M) x = univ :=
  have := contractibleSpace_of_ball e
  isPreconnected_univ.connectedComponentIn (mem_univ x)

/-- No piece of a ball cut along no torus is Seifert fibred. -/
theorem isEmpty_seifertFibration_piece_of_ball (x : M) :
    IsEmpty (SeifertFibration ↥(connectedComponentIn (univ : Set M) x)) := by
  rw [connectedComponentIn_univ_of_ball e x]
  exact ⟨fun S =>
    isEmpty_seifertFibration_closedBall.false (S.map ((Homeomorph.Set.univ _).trans e))⟩

/-- **The empty family is a torus decomposition of a ball**: the only piece is atoroidal, and it is
not Seifert fibred (`isEmpty_seifertFibration_piece_of_ball`). -/
theorem isTorusDecomposition_empty_of_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M] :
    IsTorusDecomposition I (∅ : Set (Set M)) := by
  refine ⟨finite_empty, pairwiseDisjoint_empty, fun T hT => absurd hT (notMem_empty T), univ,
    ?_, fun x _ => Or.inr ?_⟩
  · rw [sUnion_empty]
    exact ⟨fun p => p.1.1,
      ⟨⟨⟨Subsingleton.elim _ _⟩, fun p => isEmptyElim p⟩,
        by rw [range_eq_empty]; exact isOpen_empty⟩,
      fun _ => rfl, by simp [eq_empty_of_isEmpty], by simp [eq_empty_of_isEmpty]⟩
  · rw [connectedComponentIn_univ_of_ball e x]
    have := contractibleSpace_of_ball e
    have := (Homeomorph.Set.univ M).contractibleSpace
    exact .of_simplyConnectedSpace _

end Manifold3
