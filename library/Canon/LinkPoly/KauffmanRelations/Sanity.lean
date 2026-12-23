import Canon.LinkPoly.KauffmanRelations
import Canon.LinkPoly.Kauffman
import Canon.Lemmas.LinkPoly.KauffmanWitness
import Canon.Lemmas.LinkPoly.NormalisedBracket

/-!
# Tests for Kauffman's relations of regular isotopy

* Kauffman's invariant is exactly a function with the relations and the value `1` on a circle.
* Multiples keep the relations; so does the normalised Kauffman bracket at `a = -A ^ 3`,
  `z = A + A⁻¹`.
* A positive curl multiplies by `a`; the constant `1` at `a = 1`, `z = 0` breaks the skein
  relation.
-/

namespace LinkPoly.KauffmanRelationsTest

open Diagram KauffmanWitness

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R} {Λ : PD → R}

/-- Kauffman's invariant is a function with the relations and the value `1` on a circle. -/
theorem isKauffmanLambda_iff_relations :
    IsKauffmanLambda a z Λ ↔ SatisfiesKauffmanRelations a z Λ ∧
      ∀ D : PD, D.numCrossings = 0 → D.loops = 1 → Λ D = 1 :=
  ⟨fun h => ⟨⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, h.2.1⟩,
    fun h => ⟨h.1.1, h.2, h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩⟩

/-- Multiples of a function with the relations have them too. -/
theorem satisfies_const_mul (h : SatisfiesKauffmanRelations a z Λ) (c : R) :
    SatisfiesKauffmanRelations a z (fun D => c * Λ D) :=
  ⟨fun D D' p q hm => congrArg (c * ·) (h.1 D D' p q hm),
    fun D D' p q hc => (congrArg (c * ·) (h.2.1 D D' p q hc)).trans (mul_left_comm _ _ _),
    fun D D' p q hc => (congrArg (c * ·) (h.2.2.1 D D' p q hc)).trans (mul_left_comm _ _ _),
    fun Dp Dm D0 Di p q r s hq => by
      dsimp only
      rw [← mul_add, h.2.2.2 Dp Dm D0 Di p q r s hq]
      ring⟩

/-- The zero function has the relations: no value on a circle is asked. -/
theorem satisfies_zero {R : Type*} [CommRing R] (a : Rˣ) (z : R) :
    SatisfiesKauffmanRelations a z (fun _ : PD => (0 : R)) :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => (mul_zero _).symm, fun _ _ _ _ _ => (mul_zero _).symm,
    fun _ _ _ _ _ _ _ _ _ => by simp⟩

/-- The Kauffman bracket divided by the value of a circle has the relations. -/
theorem satisfies_normBracket {R : Type} [CommRing R] (A : Rˣ) :
    SatisfiesKauffmanRelations (-A ^ 3) ((A : R) + ((A⁻¹ : Rˣ) : R)) (normBracket A) :=
  ⟨fun _ _ _ _ h => normBracket_eq_of_moves A h,
    fun _ _ _ _ h => (normBracket_of_addsCurl_true A h).trans
      (by rw [Units.val_neg, Units.val_pow_eq_pow_val]),
    fun _ _ _ _ h => (normBracket_of_addsCurl_false A h).trans (by rw [val_inv_neg_pow_three]),
    fun _ _ _ _ _ _ _ _ h => normBracket_add_of_isKauffmanQuadruple A h⟩

/-- The diagram of the unknot with one positive curl has `a` times the value of the circle. -/
theorem apply_kink (h : SatisfiesKauffmanRelations a z Λ) : Λ kink = a * Λ unknot :=
  h.2.1 unknot kink unknot.planar.out kink.planar.out addsCurl_unknot_kink

/-- The constant `1` breaks the skein relation at `a = 1`, `z = 0`. -/
theorem not_satisfies_const_one :
    ¬ SatisfiesKauffmanRelations (1 : ℤˣ) 0 (fun _ : PD => (1 : ℤ)) := by
  rintro ⟨-, -, -, h4⟩
  have h := (skein_values (fun _ : PD => (1 : ℤ)) 1 1 0 1 (fun _ _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => (one_mul _).symm) (fun _ _ _ _ _ => (one_mul _).symm)
    fun Dp Dm D0 Di _ _ _ _ hq => by
      simpa using h4 Dp Dm D0 Di Dp.planar.out Dm.planar.out D0.planar.out Di.planar.out hq).2.2.1
  norm_num at h

end LinkPoly.KauffmanRelationsTest
