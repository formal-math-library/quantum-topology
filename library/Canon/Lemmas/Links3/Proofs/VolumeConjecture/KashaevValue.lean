import Canon.QuantumHyperbolic.StateSum.JonesValue
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.KashaevSum.PathSum

/-!
# The Kashaev invariant of a small knot

The proofs of the expansion of the Kashaev invariants of small knots take the coloured Jones
polynomial at the root `exp (-2πi / N)`, the complex conjugate of the official one, and write the
entries of Kashaev's R-matrix in terms of the jumps of the labels.

## Main results

* `Published3.Links.KashaevValue.kashaevValue_eq_conj_jonesValue`: the invariant.
* `Published3.Links.KashaevValue.rMatrix_apply_eq_rawWeight`,
  `Published3.Links.KashaevValue.rawWeight_eq_rMatrix_apply`: the R-matrix.
-/

open VolumeConjecture.Expansion LaurentPolynomial
open scoped Manifold Real ComplexConjugate

namespace Published3.Links.KashaevValue

/-- **The Kashaev invariant** of the proofs is the complex conjugate of the official value of the
coloured Jones polynomial. -/
theorem kashaevValue_eq_conj_jonesValue
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : ℕ) :
    kashaevValue K N = conj (QuantumHyperbolic.jonesValue K N) := by
  rw [kashaevValue, QuantumHyperbolic.jonesValue, ← ColoredJones.eval₂_conj]
  congr 2
  ext
  rw [Units.coe_map, Units.val_mk0, Units.val_mk0]
  change _ = conj _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat,
    Complex.conj_natCast]
  ring

variable {N : ℕ} [NeZero N]

/-- **The entries of Kashaev's R-matrix** are the weights at the jumps of the labels. -/
theorem rMatrix_apply_eq_rawWeight (a b c d : Fin N) :
    Kashaev.rMatrix N (c, d) (a, b) =
      rawWeight N (c - d : Fin N) (a - c : Fin N) (d - b : Fin N) := by
  rw [← rMatrix_apply_eq_raw, add_sub_cancel, sub_sub_cancel]
  rfl

/-- **The weights of the positive crossings** are entries of Kashaev's R-matrix. -/
theorem rawWeight_eq_rMatrix_apply (C B D : Fin N) :
    rawWeight N C B D = Kashaev.rMatrix N (C, 0) (C + B, -D) := by
  simp [rMatrix_apply_eq_rawWeight]

end Published3.Links.KashaevValue
