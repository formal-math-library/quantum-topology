import Canon.Lemmas.Soergel.RouquierBraid
import Canon.Published3.Soergel.BraidComplex

/-!
# The Rouquier complex of a braid

Some proofs choose a word for every braid and take `Soergel.rouquierBraid`, the Rouquier complex of
this word.  Officially the Rouquier complex of a braid is a class of complexes under homotopy
equivalence.  The chosen complex belongs to this class.
-/

open Soergel

namespace Published3.Links

/-- **The Rouquier complex of a braid** that the proofs choose represents the official one. -/
theorem mk_rouquierBraid (k : Type) [CommRing k] {n : ℕ} (b : Braid.BraidGroup n) :
    Quotient.mk (bimoduleHomotopySetoid k n) (rouquierBraid k n b) = rouquierClass k b := by
  obtain ⟨w, rfl⟩ := exists_mk_mk_eq n b
  rw [rouquierClass_mk]
  exact Quotient.sound (htpyEquiv_rouquierBraid_mk k n w).homotopyEquivalent

end Published3.Links
