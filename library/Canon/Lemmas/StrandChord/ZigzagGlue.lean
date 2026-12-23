/-
The local stabilisation identities of the braid representation of an associator.
-/
import Canon.Lemmas.StrandChord.Fold.RI3
import Canon.Lemmas.StrandChord.Fold.Transport
import Canon.Lemmas.StrandChord.ZigzagDoubling
import Canon.Lemmas.StrandChord.ZigzagStabilise
import Canon.Lemmas.StrandChord.ZigzagUnit

/-!
# The local stabilisation identities on three strands

Gluing the last of three strands below the middle one turns the image of the last generator of
the braid group into `R_11`, up to the inverse of the zigzag of the associator.

## Main results

* `StrandChord.BraidRep.glue_braidRep_σ_mul_pull_inverse_zigzag` and
  `StrandChord.BraidRep.glue_braidRep_σ_inv_mul_pull_inverse_zigzag`: the identities for a
  positive and for a negative crossing.
-/

namespace StrandChord

open CompletedChordAlgebra Braid BraidGroup MarkedWord ChordDiagram

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

namespace BraidRep

/-- **The local stabilisation identity on three strands.**  The image of the last generator of
the braid group on three strands under the braid representation of an associator `Φ`, times the
inverse of the zigzag of `Φ` cabled on the three strands, with the last strand glued below the
middle one, is `R_11` times the inverse of the zigzag cabled on the two strands. -/
theorem glue_braidRep_σ_mul_pull_inverse_zigzag (h : IsAssociator R Φ) :
    glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, false]
        ((braidRep h 3 (σ (1 : Fin 2))).left.val *
          pull R (fun _ => some 0) (Ring.inverse (zigzag R Φ))) =
      (rMatrix R (1 : Fin 2) 1).val * pull R (fun _ => some 0) (Ring.inverse (zigzag R Φ)) :=
  glue_mul_pull_of_doubling (Ring.inverse_mul_cancel _ (isUnit_zigzag h))
    (Ring.mul_inverse_cancel _ (isUnit_zigzag h)) (cupFold_mul_capFold h) _ _
    (glue_mul_pull_capFold Φ) (glue_capFold_gen_cupFold h)

/-- **The local stabilisation identity on three strands, for a negative crossing.**  The image
of the inverse of the last generator of the braid group on three strands, times the inverse of
the zigzag of `Φ` cabled on the three strands, with the last strand glued below the middle one,
is the inverse of `R_11` times the inverse of the zigzag cabled on the two strands. -/
theorem glue_braidRep_σ_inv_mul_pull_inverse_zigzag (h : IsAssociator R Φ) :
    glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, false]
        ((braidRep h 3 (σ (1 : Fin 2))⁻¹).left.val *
          pull R (fun _ => some 0) (Ring.inverse (zigzag R Φ))) =
      ((rMatrix R (1 : Fin 2) 1)⁻¹).val * pull R (fun _ => some 0) (Ring.inverse (zigzag R Φ)) :=
  glue_mul_pull_of_doubling (Ring.inverse_mul_cancel _ (isUnit_zigzag h))
    (Ring.mul_inverse_cancel _ (isUnit_zigzag h)) (cupFold_mul_capFold h) _ _
    (glue_mul_pull_capFold Φ) (glue_capFold_gen_inv_cupFold h)

end BraidRep

end StrandChord
