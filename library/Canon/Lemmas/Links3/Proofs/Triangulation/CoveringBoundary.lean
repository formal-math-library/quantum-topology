import Canon.Lemmas.Triangulation.TwistedCellular
import Canon.Published3.Triangulation.CoveringBoundary

/-!
# The boundary matrices of an abelian covering

The boundary matrix over a group ring that the proofs on the torsion of abelian coverings use is the
official one.

## Main results

* `Published3.Links.groupRingBoundary_eq_coveringBoundary`: the two matrices are equal.
-/

namespace Published3.Links

/-- **Boundary matrices of coverings.**  For a homomorphism `β` from the fundamental group of a
triangulated space to a commutative group, the matrix `TriangulationB.groupRingBoundary` is the
official matrix `Published3.coveringBoundary`. -/
theorem groupRingBoundary_eq_coveringBoundary {X : Type} [TopologicalSpace X]
    (T : TriangulationB X) {x₀ : X} {G : Type} [CommGroup G] (β : FundamentalGroup X x₀ →* G)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) :
    T.groupRingBoundary β γ n = coveringBoundary T β γ n := by
  ext1 p q
  rw [T.groupRingBoundary_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · subst h
    rw [MonoidAlgebra.of_apply]
    rcases Nat.even_or_odd (i : ℕ) with hi | hi <;> simp [hi.neg_one_pow, MonoidAlgebra.single_neg]
  · rfl

end Published3.Links
