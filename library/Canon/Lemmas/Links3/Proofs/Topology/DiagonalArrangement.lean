import Canon.Lemmas.Khovanov.ArcAlgebra.DiagonalCollapse
import Canon.Published3.Topology.DiagonalArrangement

/-!
# Unions of diagonals in a set of families of numbers

The points of a set that satisfy one of several lists of equalities between coordinates are the
points of that set on an official union of diagonal subspaces of the power of the line.  Every such
union arises, from the lists of the related pairs.

## Main results

* `Published3.Links.DiagonalArrangement.diagonalSet_eq`: lists of equalities.
* `Published3.Links.DiagonalArrangement.inter_diagonalUnion`: equivalence relations.
-/

open DiagonalCollapse

namespace Published3.Links.DiagonalArrangement

variable {ι κ : Type*} (X : Set (ι → ℝ))

/-- A list of equalities between coordinates cuts out the diagonal subspace of the equivalence
relation that the list generates. -/
theorem mem_diagonalSubspace_iff {R : Set (ι × ι)} {x : ι → ℝ} :
    x ∈ diagonalSubspace ℝ (Relation.EqvGen.setoid fun i j => (i, j) ∈ R) ↔
      ∀ p ∈ R, x p.1 = x p.2 :=
  ⟨fun h p hp => h p.1 p.2 (.rel _ _ hp), fun h _ _ hij =>
    Setoid.eqvGen_le (s := Setoid.ker x) (fun i j hp => h (i, j) hp) hij⟩

/-- **Union of diagonals.** The points of a set on a union of diagonals, each given by a list of
equalities between coordinates, are those on the official union of the diagonal subspaces of the
equivalence relations that the lists generate. -/
theorem diagonalSet_eq (R : κ → Set (ι × ι)) :
    diagonalSet X R = X ∩ diagonalUnion ℝ
      (Set.range fun k => Relation.EqvGen.setoid fun i j => (i, j) ∈ R k) := by
  ext x
  simp only [diagonalSet, diagonalUnion, Set.biUnion_range, Set.mem_inter_iff, Set.mem_iUnion,
    mem_diagonalSubspace_iff, Set.mem_ofPred_eq]

/-- **Every official union.** The points of a set on the official union of the diagonal subspaces
of a family of equivalence relations are those on the union of the diagonals given by the lists of
the related pairs. -/
theorem inter_diagonalUnion (A : Set (Setoid ι)) :
    X ∩ diagonalUnion ℝ A = diagonalSet X fun r : A => {p | r.1 p.1 p.2} := by
  ext x
  rw [diagonalUnion, Set.biUnion_eq_iUnion]
  simp only [diagonalSet, diagonalSubspace, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
    Prod.forall]

end Published3.Links.DiagonalArrangement
