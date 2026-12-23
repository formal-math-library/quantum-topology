import Canon.Lemmas.TemperleyLieb.FussCatalan.TangleValues

/-!
# The diagram of a Fuss–Catalan generator

`TemperleyLiebB.FussCatalan.blockGen` is the generator with `r` nested arcs at the boundary of two
blocks, an element of the Fuss–Catalan algebra; `TemperleyLiebB.FussCatalan.blockDiagram` is the
diagram behind it, which the tangle calculus uses. The generator is the basis vector of this
diagram and, over a nontrivial ring, of no other one.
-/

namespace SharedLemmasB.BlockDiagram

open TemperleyLiebB.FussCatalan

variable {K : Type*} [CommRing K] [Nontrivial K] {k : ℕ} [NeZero k] (a : Fin k → K)
  {n j r : ℕ} (hj : 1 ≤ j) (hjn : j < n) (hr : r ≤ k)

/-- A diagram has the generator as its basis vector exactly when it is the diagram of the
generator. -/
theorem basis_eq_blockGen_iff (D : AdmissibleDiagram k n) :
    basis K a n D = blockGen a n j r hj hjn hr ↔ D = blockDiagram n j r hj hjn hr := by
  rw [blockGen_eq_basis]
  exact (basis K a n).injective.eq_iff

end SharedLemmasB.BlockDiagram
