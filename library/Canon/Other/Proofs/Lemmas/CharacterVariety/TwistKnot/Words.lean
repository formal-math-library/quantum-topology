import Canon.Other.Proofs.Lemmas.CharacterVariety.TwistKnot.Representation
import Mathlib.Tactic.Group

/-!
# Words in the group of a twist knot

The relation `w ^ n x = y w ^ n` is symmetric in the two generators, holds of their inverses, and
makes the longitude commute with `x`.
-/

namespace Canon.CharacterVariety.TwistKnot

variable {G : Type*} [Group G] {n : ℤ} {a b : G}

/-- The two words are conjugate up to inversion. -/
theorem word_swap (a b : G) : word b a = (b⁻¹ * a) * (word a b)⁻¹ * (b⁻¹ * a)⁻¹ := by
  simp only [word]
  group

/-- The powers of the word read backwards. -/
theorem word_swap_zpow (a b : G) (n : ℤ) :
    word b a ^ n = b⁻¹ * a * (word a b ^ n)⁻¹ * a⁻¹ * b := by
  rw [word_swap, conj_zpow, inv_zpow]
  group

/-- The relation is symmetric in the generators. -/
theorem relation_swap (h : word a b ^ n * a = b * word a b ^ n) :
    word b a ^ n * b = a * word b a ^ n := by
  have hW : (word a b ^ n)⁻¹ * b = a * (word a b ^ n)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, inv_mul_eq_iff_eq_mul, h]
  have hc : (word a b)⁻¹ * (word a b ^ n)⁻¹ = (word a b ^ n)⁻¹ * (word a b)⁻¹ :=
    ((Commute.self_zpow (word a b) n).inv_inv).eq
  have hb : b * a⁻¹ * b = b * (word a b)⁻¹ * b * a⁻¹ := by simp only [word]; group
  have key : word b a ^ n = a * (word b a ^ n * b⁻¹) := by
    calc word b a ^ n = b⁻¹ * a * (word a b ^ n)⁻¹ * a⁻¹ * b := word_swap_zpow a b n
      _ = b⁻¹ * (word a b ^ n)⁻¹ * (b * a⁻¹ * b) := by rw [mul_assoc b⁻¹ a, ← hW]; group
      _ = b⁻¹ * ((word a b ^ n)⁻¹ * b) * (word a b)⁻¹ * b * a⁻¹ := by rw [hb]; group
      _ = b⁻¹ * a * ((word a b ^ n)⁻¹ * (word a b)⁻¹) * b * a⁻¹ := by rw [hW]; group
      _ = b⁻¹ * a * (word a b)⁻¹ * ((word a b ^ n)⁻¹ * b) * a⁻¹ := by rw [← hc]; group
      _ = a * (b⁻¹ * a * (word a b ^ n)⁻¹ * a⁻¹) := by rw [hW]; simp only [word]; group
      _ = a * (word b a ^ n * b⁻¹) := by rw [word_swap_zpow a b n]; group
  conv_lhs => rw [key]
  group

/-- The longitude commutes with the first generator. -/
theorem commute_longitude (h : word a b ^ n * a = b * word a b ^ n) :
    Commute (longitude n a b) a := by
  show longitude n a b * a = a * longitude n a b
  rw [longitude, mul_assoc, h, ← mul_assoc, relation_swap h, mul_assoc]

/-- The inverses of the generators satisfy the relation, with the inverse longitude. -/
theorem relation_inv (h : word a b ^ n * a = b * word a b ^ n) :
    word a⁻¹ b⁻¹ ^ n * a⁻¹ = b⁻¹ * word a⁻¹ b⁻¹ ^ n ∧
      longitude n a⁻¹ b⁻¹ = (longitude n a b)⁻¹ := by
  have e : ∀ a b : G, word a⁻¹ b⁻¹ = (word b a)⁻¹ := fun a b => by simp only [word]; group
  refine ⟨?_, by simp only [longitude, e, inv_zpow, mul_inv_rev]⟩
  rw [e, inv_zpow, ← mul_inv_rev, ← mul_inv_rev, relation_swap h]

end Canon.CharacterVariety.TwistKnot
