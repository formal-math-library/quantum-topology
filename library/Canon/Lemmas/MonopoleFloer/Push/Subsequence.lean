/-
Some of the hills of a sequence.
-/
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.MonopoleFloer.Push.GaugeLimits

/-!
# Subsequences of hills

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.comp`: some of the hills of a sequence.
-/

open MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ}

/-- Some of the hills of a sequence. -/
def Push.comp (P : D.Push p σ k) {φ : ℕ → ℕ} (hφ : StrictMono φ) : D.Push p σ k where
  radius n := P.radius (φ n)
  hill n := P.hill (φ n)
  isPush := P.isPush.comp hφ
  radius_le n := P.radius_le (φ n)
  family := P.family
  small n := P.small (φ n)
  tendsto_small := P.tendsto_small.comp hφ.tendsto_atTop
  isTame n := P.isTame (φ n)
  isAdmissiblePerturbation n := P.isAdmissiblePerturbation (φ n)
  isCriticalPoint_iff n := P.isCriticalPoint_iff (φ n)
  fieldDerivative_family := P.fieldDerivative_family
  sections := P.sections
  isSectionFamily := P.isSectionFamily
  sections_zero := P.sections_zero
  parameter n := P.parameter (φ n)
  tendsto_parameter := P.tendsto_parameter.comp hφ.tendsto_atTop
  isGenericSection n := P.isGenericSection (φ n)

end FurtherProofs.MonopoleKnot.SliceDatum
