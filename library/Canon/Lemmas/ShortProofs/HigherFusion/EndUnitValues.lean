import Canon.Lemmas.ShortProofs.HigherFusion.EndMapBraiding
import Mathlib.Algebra.Group.Prod

/-!
# Values of the braiding of endomorphisms of units

For a scalar model the double braiding of two endomorphisms of the unit is the inverse of the
symmetrised bicharacter.  With a bicharacter that is not symmetric the two orders of two
generators braid by different scalars, so the order of the arguments of the braiding is seen in
the values.

## Main statements

* `ShortProofs.HigherFusion.braiding_comp_braiding_val`: the double braiding.
* `ShortProofs.HigherFusion.exists_braiding_ne_swap`: two generators with braidings `1` and `1/2`.
-/

universe v

open CategoryTheory MonoidalCategory HigherFusion

namespace ShortProofs.HigherFusion

section Scalar

variable {K : Type v} [Field K] {M A : Type v} [Monoid M] [AddCommMonoid A]
  {c : A → A → Kˣ} {hl : ∀ a a' b, c (a + a') b = c a b * c a' b}
  {hr : ∀ a b b', c a (b + b') = c a b * c a b'}

/-- In a scalar model the double braiding of two endomorphisms of the unit is the inverse of the
product of the two values of the bicharacter at their degrees. -/
theorem braiding_comp_braiding_val (z z' : (ScalarTwoCat.gray K M A c hl hr).EndUnit 0) :
    ScalarTwoCat.Cell.val ((β_ z z').hom ≫ (β_ z' z).hom) =
      ((c z.val z'.val * c z'.val z.val)⁻¹ : Kˣ) := by
  erw [ScalarTwoCat.comp_val, braiding_hom_val, braiding_hom_val]
  rw [← Units.val_mul, mul_inv_rev, mul_comm]

end Scalar

section Asymmetric

/-- The bicharacter `q ^ (a.1 * b.2)` of pairs of natural numbers is additive on the left. -/
theorem pow_fst_mul_snd_add_left (q : ℚˣ) (a a' b : ℕ × ℕ) :
    q ^ ((a + a').1 * b.2) = q ^ (a.1 * b.2) * q ^ (a'.1 * b.2) := by
  rw [Prod.fst_add, add_mul, pow_add]

/-- The bicharacter `q ^ (a.1 * b.2)` of pairs of natural numbers is additive on the right. -/
theorem pow_fst_mul_snd_add_right (q : ℚˣ) (a b b' : ℕ × ℕ) :
    q ^ (a.1 * (b + b').2) = q ^ (a.1 * b.2) * q ^ (a.1 * b'.2) := by
  rw [Prod.snd_add, mul_add, pow_add]

/-- Two kinds of lines with interchange `q ^ (a.1 * b.2)`. -/
abbrev twoLines (q : ℚˣ) : LinearGrayCat.{0, 0} ℚ (Fin 1) :=
  ScalarTwoCat.gray ℚ PUnit (ℕ × ℕ) (fun a b => q ^ (a.1 * b.2)) (pow_fst_mul_snd_add_left q)
    (pow_fst_mul_snd_add_right q)

/-- With interchange `2 ^ (a.1 * b.2)` the first generator braids past the second by `1` and the
second past the first by `1/2`. -/
theorem exists_braiding_ne_swap :
    ∃ z w : (twoLines (Units.mk0 2 two_ne_zero)).EndUnit 0, z.val = (1, 0) ∧ w.val = (0, 1) ∧
      ScalarTwoCat.Cell.val (β_ z w).hom = (1 : ℚ) ∧
      ScalarTwoCat.Cell.val (β_ w z).hom = (1 / 2 : ℚ) := by
  let z : (twoLines (Units.mk0 2 two_ne_zero)).EndUnit 0 :=
    (⟨(1, 0), rfl⟩ :
      ScalarTwoCat.Arrow (k := ℚ) (A := ℕ × ℕ) ⟨(1 : PUnit)⟩ ⟨(1 : PUnit)⟩)
  let w : (twoLines (Units.mk0 2 two_ne_zero)).EndUnit 0 :=
    (⟨(0, 1), rfl⟩ :
      ScalarTwoCat.Arrow (k := ℚ) (A := ℕ × ℕ) ⟨(1 : PUnit)⟩ ⟨(1 : PUnit)⟩)
  refine ⟨z, w, rfl, rfl, ?_, ?_⟩
  · rw [braiding_hom_val]
    change (((Units.mk0 (2 : ℚ) two_ne_zero ^ (0 * 0))⁻¹ : ℚˣ) : ℚ) = 1
    norm_num
  · rw [braiding_hom_val]
    change (((Units.mk0 (2 : ℚ) two_ne_zero ^ (1 * 1))⁻¹ : ℚˣ) : ℚ) = 1 / 2
    norm_num

end Asymmetric

end ShortProofs.HigherFusion
