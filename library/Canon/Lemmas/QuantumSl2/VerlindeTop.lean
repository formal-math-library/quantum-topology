/-
The double braiding with the last simple object of the Verlinde category of quantum `sl₂`.
-/
import Canon.Lemmas.CraneYetter.TwistScalar
import Canon.Lemmas.QuantumSl2.TiltingInvertible
import Canon.Lemmas.QuantumSl2.VerlindeFusion
import Canon.Lemmas.QuantumSl2.WeylObject

/-!
# The last simple object of the Verlinde category

Let `q ^ 2 = s ^ 4` be a primitive root of unity of order `ℓ = m + 2` with `s ^ (2 ℓ) = -1`.
The balancing axiom gives the double braidings from the twists `s ^ (n (n + 2))`.

* `QuantumSl2.VerlindeCat.twist_hom_app_weylSeq`: the twist of `W_n`.
* `QuantumSl2.VerlindeCat.pow_eq_mul_of_centralize`: if `W_a` and `W_b` centralize each other,
  the twists multiply along every non-zero morphism `W_c ⟶ W_a ⊗ W_b`.
* `QuantumSl2.VerlindeCat.centralize_weylSeq_top_iff`: `W_a` centralizes `W_m` exactly when `a`
  is even.
-/

namespace QuantumSl2.VerlindeCat

open CategoryTheory MonoidalCategory TensorCat

universe u

variable {k : Type u} [Field k] {s : kˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
  (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)

/-- The twist of `W_n`, `n < ℓ`, is the scalar `s ^ (n (n + 2))`. -/
theorem twist_hom_app_weylSeq {n : ℕ} (hn : n < ℓ) :
    (twist s).hom.app (weylSeq hℓ hs n) =
      ((s ^ (n * (n + 2)) : kˣ) : k) • 𝟙 (weylSeq hℓ hs n) := by
  rw [weylSeq_eq hℓ hs hn (isTilting_weyl hℓ hs hn), Units.val_pow_eq_pow_val]
  exact twist_hom_app_functor_obj_weyl s (isTilting_weyl hℓ hs hn)

/-- If `W_a` centralizes `W_b`, the twist of a simple constituent `W_c` of their product is the
product of their twists. -/
theorem pow_eq_mul_of_centralize {a b c : ℕ} (ha : a < ℓ) (hb : b < ℓ) (hc : c < ℓ)
    (h : Centralize (weylSeq hℓ hs a) (weylSeq hℓ hs b))
    {g : weylSeq hℓ hs c ⟶ weylSeq hℓ hs a ⊗ weylSeq hℓ hs b} (hg : g ≠ 0) :
    (s : k) ^ (c * (c + 2)) = (s : k) ^ (a * (a + 2)) * (s : k) ^ (b * (b + 2)) := by
  have h1 := CraneYetter.comp_doubleBraiding_of_twist (isTwist_twist s)
    (twist_hom_app_weylSeq hℓ hs ha) (twist_hom_app_weylSeq hℓ hs hb)
    (twist_hom_app_weylSeq hℓ hs hc) g
  rw [centralize_iff.1 h, Category.comp_id] at h1
  have h2 := smul_left_injective k hg (h1.symm.trans (one_smul k g).symm)
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] at h2
  field_simp at h2
  exact h2

/-- Let `ℓ = m + 2` and `s ^ (2 ℓ) = -1 ≠ 1`.  Then `W_a`, `a ≤ m`, centralizes the last simple
object `W_m` exactly when `a` is even. -/
theorem centralize_weylSeq_top_iff {m : ℕ} (hm : m + 2 = ℓ) (h2 : (2 : k) ≠ 0)
    (hq : (s : k) ^ (2 * ℓ) = -1) {a : ℕ} (ha : a ≤ m) :
    Centralize (weylSeq hℓ hs a) (weylSeq hℓ hs m) ↔ Even a := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨e⟩ := nonempty_weylSeq_tensor_weylSeq_iso_of_add_eq hℓ hs hm a c (by omega)
  have i : weylSeq hℓ hs a ⊗ weylSeq hℓ hs m ≅ weylSeq hℓ hs c := β_ _ _ ≪≫ e
  have hex : c * (c + 2) + 2 * ℓ * a = a * (a + 2) + m * (m + 2) := by
    subst hm hc
    ring
  have hsimple := simple_weylSeq hℓ hs c (by omega)
  refine ⟨fun h => ?_, fun hev => ?_⟩
  · have hg : i.inv ≠ 0 := fun h0 => id_nonzero (weylSeq hℓ hs c) (by
      rw [← i.inv_hom_id, h0, Limits.zero_comp])
    have hpow := pow_eq_mul_of_centralize hℓ hs (by omega) (by omega) (by omega) h hg
    rw [← pow_add, ← hex, pow_add, pow_mul (s : k) (2 * ℓ) a, hq] at hpow
    refine (neg_one_pow_eq_one_iff_even ?_).1
      ((mul_right_eq_self₀.1 hpow.symm).resolve_right (pow_ne_zero _ s.ne_zero))
    intro h'
    exact h2 (by linear_combination -h')
  · have h1 := CraneYetter.doubleBraiding_comp_of_twist (isTwist_twist s)
      (twist_hom_app_weylSeq hℓ hs (show a < ℓ by omega))
      (twist_hom_app_weylSeq hℓ hs (show m < ℓ by omega))
      (twist_hom_app_weylSeq hℓ hs (show c < ℓ by omega)) i.hom
    have hone : (s ^ (c * (c + 2)) * (s ^ (a * (a + 2)))⁻¹ * (s ^ (m * (m + 2)))⁻¹ : kˣ) = 1 := by
      have h3 : s ^ (2 * ℓ * a) = 1 := Units.ext (by
        rw [Units.val_pow_eq_pow_val, pow_mul, hq, hev.neg_one_pow, Units.val_one])
      rw [mul_assoc, ← mul_inv, ← pow_add, ← hex, pow_add, h3, mul_one, mul_inv_cancel]
    rw [hone, Units.val_one, one_smul] at h1
    rw [centralize_iff, ← cancel_mono i.hom, Category.assoc, h1, Category.id_comp]

end QuantumSl2.VerlindeCat
