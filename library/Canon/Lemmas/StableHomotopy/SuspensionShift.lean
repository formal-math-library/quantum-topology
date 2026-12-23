import Canon.Lemmas.StableHomotopy.LoopShift
import Canon.Lemmas.StableHomotopy.LoopSuspension

/-!
# The homotopy groups of a suspension

Suspension shifts the homotopy groups of a spectrum by one:
`π_n (X) ≃ π_{n+1} (X ∧ S¹)`.  The isomorphism is the map induced by the weak equivalence
`X → Ω(X ∧ S¹)` followed by the shift `π_n (ΩZ) ≃ π_{n+1} (Z)` for `Z = X ∧ S¹`.
-/

universe u

open CategoryTheory

noncomputable section

namespace SequentialSpectrum

variable (X : SequentialSpectrum.{u})

/-- Suspension shifts the homotopy groups of a spectrum by one:
`π_n (X) ≃ π_{n+1} (X ∧ S¹)`. -/
def suspensionHomotopyGroupEquiv (n : ℤ) :
    X.homotopyGroup n ≃* X.suspension.homotopyGroup (n + 1) :=
  (MulEquiv.ofBijective (X.loopUnit.homotopyGroupMap n) (X.weakEquivalences_loopUnit n)).trans
    (X.suspension.loopHomotopyGroupEquiv n)

/-- The suspension isomorphism is the map induced by `X → Ω(X ∧ S¹)` followed by the shift for
loop spectra. -/
theorem suspensionHomotopyGroupEquiv_apply (n : ℤ) (x : X.homotopyGroup n) :
    X.suspensionHomotopyGroupEquiv n x =
      X.suspension.loopHomotopyGroupEquiv n (X.loopUnit.homotopyGroupMap n x) :=
  rfl

end SequentialSpectrum
