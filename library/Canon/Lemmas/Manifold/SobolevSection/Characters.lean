/-
The characters of the torus in the Sobolev spaces.
-/
import Canon.Lemmas.Manifold.DifferentialOperator.Torus
import Canon.Lemmas.Manifold.SobolevSection.Extension

/-!
# The characters of the torus in the Sobolev spaces

The characters of the flat torus are orthonormal for the `L²` product, so the pairing of a Sobolev
space of functions takes them to the Kronecker symbol.

## Main results

* `Manifold.FlatTorus.sectionInner_phaseSection`: the characters are orthonormal.
* `Manifold.FlatTorus.sobolevPairing_phaseSection`: their pairing.
-/

open Bundle MeasureTheory Manifold
open scoped Manifold ContDiff InnerProductSpace ComplexConjugate

noncomputable section

namespace Manifold.FlatTorus

variable {d : ℕ}

/-- The characters of the torus are orthonormal for the `L²` product. -/
theorem sectionInner_phaseSection (m n : Fin d → ℤ) :
    sectionInner (metric d) (phaseSection m) (phaseSection n) = if m = n then 1 else 0 := by
  have h := orthonormal_iff_ite.1 (UnitAddTorus.orthonormal_mFourier (d := Fin d)) m n
  rw [UnitAddTorus.mFourierLp, UnitAddTorus.mFourierLp, ContinuousMap.inner_toLp] at h
  rw [← h, sectionInner, volumeMeasure_metric]
  rfl

/-- The characters of the torus are orthonormal for the pairing of Sobolev spaces. -/
theorem sobolevPairing_phaseSection (k : ℕ) (m n : Fin d → ℤ) :
    sobolevPairing (metric d) k (phaseSection m) (toSobolevSections (metric d) k (phaseSection n)) =
      if m = n then 1 else 0 := by
  rw [sobolevPairing_toSobolevSections, sectionInner_phaseSection]

end Manifold.FlatTorus

end
