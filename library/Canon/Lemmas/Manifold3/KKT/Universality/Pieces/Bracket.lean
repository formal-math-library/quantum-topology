/-
The manifolds of the alternating sum of a family of Y-graphs, in pieces.
-/
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.Transfer
import Canon.Manifold3.FiniteType

/-!
# The manifolds of an alternating sum, in pieces

The solid tori of all members of a family of Y-graphs are one family indexed by member and
component.

## Main definitions and results

* `Manifold3.memberCores`, `Manifold3.memberSet`: the indices.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3

variable {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
  {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}

/-- The components of all members of a family. -/
abbrev memberCores (S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)) : Type :=
  Σ i, Fin (S i).numEdges × Bool

/-- The components of the members in `s`. -/
def memberSet (S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (s : Finset (Fin d)) : Set (memberCores S) :=
  {p | p.1 ∈ s}

theorem mem_memberSet {s : Finset (Fin d)} {p : memberCores S} :
    p ∈ memberSet S s ↔ p.1 ∈ s := Iff.rfl

variable (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier)

/-- The solid tori of all members as one family. -/
def memberTubes : memberCores S → ℝ × ℂ → M.carrier := fun p => κ p.1 p.2

variable {κ} {U : Fin d → Set M.carrier}

/-- A surgery along the members in `s` has gluing maps on the common index. -/
theorem exists_memberGluing {s : Finset (Fin d)} {N : BordismB.ClosedOrientedManifold 3}
    [Nonempty N.carrier] (h : Clasper.IsTubeSurgery M.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) N.orientation) :
    Nonempty (ParallelGluing M.orientation (memberTubes κ) (memberSet S s) N.orientation) := by
  let σ : (Σ i : s, Fin (S i).numEdges × Bool) ↪ memberCores S :=
    ⟨fun p => ⟨p.1, p.2⟩, by rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨j, hj⟩, b⟩ e; cases e; rfl⟩
  have hσ : range σ = memberSet S s := by
    ext ⟨i, a⟩
    exact ⟨by rintro ⟨⟨⟨j, hj⟩, b⟩, e⟩; cases e; exact hj, fun hi => ⟨⟨⟨i, hi⟩, a⟩, rfl⟩⟩
  exact hσ ▸ exists_parallelGluing σ h

variable (hS : ∀ i, (S i).IsSurgeryTube (U i) (κ i))
include hS

/-- The closed solid tori of a member lie in its neighbourhood. -/
theorem memberTubes_mem (p : memberCores S) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    memberTubes κ p (t, w) ∈ U p.1 :=
  (hS p.1).apply_mem p.2 t hw

end Manifold3

end
