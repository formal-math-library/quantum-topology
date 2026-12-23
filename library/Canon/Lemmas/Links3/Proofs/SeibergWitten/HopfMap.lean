import Canon.Lemmas.SeibergWitten.HalfClassFibre.PhaseForm
import Canon.Lemmas.SeibergWitten.SpinRotation
import Canon.Published3.Seifert.HopfMap

/-!
# The Hopf map in the proofs on spinors

Two maps from spinors to directions in three-space are the official Hopf map in other coordinates.

## Main results

* `Published3.Links.rotatedAxis_eq_hopfMap`: the image of the third axis under the rotation of a
  quaternion.
* `Published3.Links.spinorDirection_eq_hopfMap`: the direction of a pair of complex numbers.
-/

open ComplexConjugate Quaternion SeibergWitten

namespace Published3.Links

/-- **The image of the third axis** under the rotation of the quaternion `a + b i + c j + d k` is
the official Hopf map at `(a - d i, -c - b i)`. -/
theorem rotatedAxis_eq_hopfMap (G : ℍ[ℝ]) :
    rotatedAxis G = (hopfMap !₂[⟨G.re, -G.imK⟩, ⟨-G.imJ, -G.imI⟩]).ofLp := by
  funext i
  fin_cases i <;>
    simp [rotatedAxis, hopfMap, imQ_re, imQ_imI, imQ_imJ, imQ_imK, Complex.sq_norm,
      Complex.normSq_apply] <;>
    ring

/-- **The direction of a spinor** `(z, w)` is the official Hopf map at `(z̄, w̄)`, with the
coordinates of three-space permuted cyclically. -/
theorem spinorDirection_eq_hopfMap (p : ℂ × ℂ) (i : Fin 3) :
    spinorDirection p i = hopfMap !₂[conj p.1, conj p.2] (i + 2) := by
  fin_cases i <;> simp [spinorDirection, hopfMap, Complex.sq_norm, Complex.normSq_apply]
  ring

end Published3.Links
