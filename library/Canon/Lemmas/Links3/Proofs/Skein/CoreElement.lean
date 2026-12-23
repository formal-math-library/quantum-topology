import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.CollarPairing
import Canon.Skein.Bracelet.Quantum
import Mathlib.RingTheory.Polynomial.Tower

/-!
# The coloured core of the torus and quantum bands

The colours of the core in the skein algebra of the torus are the quantum bands of the longitude.
For negative colours they are given by the symmetry of the Chebyshev polynomials.

## Main results

* `Published3.Links.CoreElement.coreElement_eq_quantumBand`
-/

open Polynomial Canon.Skein Canon.KnotPolynomial

namespace Published3.Links.CoreElement

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The colour `m` of the core is the `m`-th quantum band of the longitude, the colour `-m - 2` is
its opposite, and the colour `-1` is zero. -/
theorem coreElement_eq_quantumBand (m : ℕ) :
    coreElement A m = Kauffman.quantumBand (Torus.threaded A 1 0) m ∧
      coreElement A (-m - 2) = -Kauffman.quantumBand (Torus.threaded A 1 0) m ∧
        coreElement A (-1) = 0 := by
  have h : coreElement A m = Kauffman.quantumBand (Torus.threaded A 1 0) m := by
    rw [coreElement, Kauffman.quantumBand, ← Chebyshev.map_S (algebraMap ℤ R),
      aeval_map_algebraMap]
  refine ⟨h, ?_, ?_⟩
  · rw [← h, coreElement, coreElement, Chebyshev.S_neg_sub_two, map_neg]
  · rw [coreElement, Chebyshev.S_neg_one, map_zero]

end Published3.Links.CoreElement
