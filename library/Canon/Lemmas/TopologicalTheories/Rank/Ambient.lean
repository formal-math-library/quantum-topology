/-
The ambient data of one step of the depth argument.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Interface
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Linking
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.RationalDerivedSeries

open CategoryTheory AlgebraicTopology Simplicial Opposite GroupRing TopologicalFour
  TopologicalFour.InfiniteRank
open TopManifold TopManifold.IsEquivariantL2Signature

/-!
# The ambient data of one step

## Main definitions

* `FarTopology.Rank.LoopIn t β`: the free loop `β` lies in the rational derived term `t`.
* `FarTopology.Rank.HasSupportedFamily e z a`: classes that span, inside or outside a piece.

This file contains helper definitions only.
-/

noncomputable section

namespace FarTopology.Rank


/-- The free loop `β` lies in the `t`-th term of the rational derived series. -/
def LoopIn (t : ℕ) {Y : Type} [TopologicalSpace Y] (β : C(Circle, Y)) : Prop :=
  loopClass β ∈ rationalDerivedSeries (FundamentalGroup Y (β 1)) t

/-- The system `a` on the closed manifold `Y` has twisted cocycles with invertible intersection
matrix that span the twisted cohomology of degree two up to torsion, each supported in a compact
set that is inside the piece `e` or misses it. -/
def HasSupportedFamily {Y P : Type} [TopologicalSpace Y] [TopologicalSpace P] (e : C(P, Y))
    (z : singularChain Y 4) {Γ : Type} [Group Γ] (a : singularCochain Y Γ 1) : Prop :=
  ∃ (N : ℕ) (C : Fin N → singularCochain Y (MonoidAlgebra ℂ Γ) 2) (K : Fin N → Set Y)
    (B : Matrix (Fin N) (Fin N) (MonoidAlgebra ℂ Γ)),
    (∀ i, IsCompact (K i) ∧ C i ∈ equivariantCocycles a (K i)ᶜ ∧
      (Disjoint (K i) (Set.range e) ∨ K i ⊆ e '' (boundary 4 P)ᶜ)) ∧
    Matrix.of (fun i j => equivariantPairing a z (C i) (C j)) * B = 1 ∧
    B * Matrix.of (fun i j => equivariantPairing a z (C i) (C j)) = 1 ∧
    ∀ φ : Fin (N + 1) → singularCochain Y (MonoidAlgebra ℂ Γ) 2,
      (∀ i, equivariantCoboundary a (φ i) = 0) →
        ∃ r : Fin (N + 1) → MonoidAlgebra ℂ Γ, r ≠ 0 ∧
          ∃ w, equivariantCoboundary a w = ∑ i, MulOpposite.op (r i) • φ i

end FarTopology.Rank

end
