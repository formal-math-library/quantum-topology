import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Beads
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.DrinfeldSeries
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.HumpValue
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.RoundCircle
import Canon.Other.Proofs.Lemmas.FiniteType.Zigzag.Framing

/-!
# The zigzag as a bead

The value of the zigzag, read on one strand, closes to the inverse of the deframed correction by
which the modified Kontsevich integral multiplies every component.

## Main results

* `Canon.FiniteType.deframe_mul_glueCircle_kzZigzag`,
  `Canon.FiniteType.deframe_mul_glueCircle_single_join_kzZigzag`
-/

noncomputable section

namespace Canon.FiniteType

open StrandBlocks Gluing
open Kontsevich

variable {ν : UnframedCircleSeries ℂ} {H : ∀ m, ChordSpace ℂ Skeleton.circle m}

/-- The correction by the hump inverts the glued KZ zigzag. -/
theorem deframe_mul_glueCircle_kzZigzag (hH : hump.IsKontsevichIntegral H)
    (hν : ν * UnframedCircleSeries.mk H = 1) :
    ν.deframe * ChordSeries.glueCircle zigzagLoop.isGluing_path
      (toChordSeries (assoc {0} {1} {2} kzSeries)) = 1 := by
  obtain rfl := isKontsevichIntegral_unique hH isKontsevichIntegral_hump
  rw [show (UnframedCircleSeries.mk fun m =>
      UnframedCircleSeries.component ℂ m (zigzagValue kzSeries)) = zigzagValue kzSeries from
    UnframedCircleSeries.ext fun _ => UnframedCircleSeries.component_mk _ _] at hν
  exact deframe_mul_glueCircle_zigzag isDrinfeldSeries_kzSeries hν

/-- The correction by the hump inverts the bead of the KZ zigzag read on one strand. -/
theorem deframe_mul_glueCircle_single_join_kzZigzag (hH : hump.IsKontsevichIntegral H)
    (hν : ν * UnframedCircleSeries.mk H = 1) :
    ν.deframe * ChordSeries.glueCircle (isGluing_single true)
      (ChordSeries.join zigzagLoop.isGluing_path
        (toChordSeries (assoc {0} {1} {2} kzSeries))) = 1 := by
  rw [ChordSeries.glueCircle_single_join, deframe_mul_glueCircle_kzZigzag hH hν]

end Canon.FiniteType
