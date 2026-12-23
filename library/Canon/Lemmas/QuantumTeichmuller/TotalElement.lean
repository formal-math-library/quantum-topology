import Canon.Lemmas.Skein.ChekhovFock
import Canon.QuantumTeichmuller.Representation

/-!
# The product of all the edge generators

The central element `H` of the Chekhov–Fock algebra of an ideal triangulation is the product of the
generators of all the edges, in any order, with the factor of the Weyl quantum ordering.

## Main result

* `Surface.PuncturedIdealTriangulation.totalElement_eq`
-/

namespace Surface.PuncturedIdealTriangulation

variable {Sbar : Type*} [TopologicalSpace Sbar] {P : Set Sbar} {F E : Type*} [Fintype F]
  [DecidableEq E] {R : Type*} [CommRing R] (T : PuncturedIdealTriangulation Sbar P F E) (q : Rˣ)

/-- **The element `H`** is `q ^ (-∑ j < l, σ j l) • (X 0 * ⋯ * X (n - 1))` for the generators `X j`
of the edges, listed in any order. -/
theorem totalElement_eq {n : ℕ} {i : Fin n → E} (hi : Function.Bijective i) :
    T.totalElement q =
      ((q ^ (-∑ j, ∑ l ∈ Finset.Ioi j,
        edgeForm T.side (Pi.single (i j) 1) (Pi.single (i l) 1) : ℤ) : Rˣ) : R) •
        (List.ofFn fun j =>
          (Skein.ChekhovFock.gen q T.side (i j) : Skein.ChekhovFock R q T.side)).prod := by
  rw [totalElement, Skein.ChekhovFock.monomial_eq_weylOrdering_of_bijective q T.side i hi,
    Skein.weylOrdering]
  simp

end Surface.PuncturedIdealTriangulation
