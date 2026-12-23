import Canon.Other.Proofs.FiniteType.Clasper.Surgery

/-!
# A_k-equivalence of links

An `A_k`-move is surgery on an admissible graph clasper of A-degree `k`, whose disk-leaves may
cross the link any number of times. Together with isotopy these moves generate `A_k`-equivalence.

## Main definitions

* `Canon.ProperLink.IsAkEquivalent`: `A_k`-equivalence.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}

namespace ProperLink

/-- An `A_k`-move: surgery on an admissible graph clasper of A-degree `k` for `L` gives `L'`. -/
def IsAkMove (o : ManifoldOrientation J M) (k : ℕ) (L L' : ProperLink J M c a) : Prop :=
  ∃ G : GraphClasper o, G.IsAdmissible ∧ G.aDegree = k ∧
    G.IsSurgeryResult L L'

/-- `A_k`-equivalence of links: finitely many isotopies relative to the end points and `A_k`-moves
or their inverses lead from one link to the other.

-/
def IsAkEquivalent (o : ManifoldOrientation J M) (k : ℕ) (L L' : ProperLink J M c a) : Prop :=
  Relation.EqvGen (fun g g' => IsAkMove o k g g' ∨ g.IsIsotopic g') L L'

end ProperLink

end Canon
