/-
The perturbations of data with hills.
-/
import Canon.Lemmas.MonopoleFloer.Limits.Basic
import Canon.Lemmas.MonopoleFloer.Push.Datum

/-!
# The perturbations of data with hills

The perturbations of a sequence of data with hills tend to that of the datum without them.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.tendsToPerturbation`
-/

open MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **The perturbations of the data with hills** tend to that of `D`. -/
theorem Push.tendsToPerturbation {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ}
    {k : ℝ → ℝ} (P : D.Push p σ k) {C K : ℝ} (hk : IsHillProfile k C K) :
    TendsToPerturbation P.family k D.perturbation P.small P.radius
      fun n => (P.datum n).perturbation where
  contDiff := hk.contDiff
  eq_zero := hk.eq_zero
  tendsto_parameter := P.tendsto_small
  pos := P.isPush.pos
  tendsto_radius := P.isPush.tendsto
  eq_add n := (congrArg (· + _) (P.isPush.eq_add n)).trans (add_right_comm _ _ _)

end FurtherProofs.MonopoleKnot.SliceDatum
