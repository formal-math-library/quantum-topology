import Canon.Other.Proofs.Algebra.FractionDivisionRing
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.RingTheory.SimpleRing.Basic

/-!
# Uniqueness of division rings of fractions

An injective homomorphism into a division ring extends to a division ring of fractions, so two
division rings of fractions of one algebra are isomorphic over it.

## Main results

* `Canon.IsFractionDivisionRing.exists_algHom`;
* `Canon.IsFractionDivisionRing.exists_algEquiv`.
-/

namespace Canon.IsFractionDivisionRing

variable {R A D D' : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [DivisionRing D]
  [Algebra R D] [DivisionRing D'] [Algebra R D'] {ι : A →ₐ[R] D} {ι' : A →ₐ[R] D'}

/-- The left Ore condition in an algebra with a division ring of fractions. -/
theorem exists_mul_eq_mul (hι : IsFractionDivisionRing ι) (c : A) {d : A} (hd : ι d ≠ 0) :
    ∃ p q, ι q ≠ 0 ∧ q * c = p * d := by
  obtain ⟨p, q, hq, hx⟩ := hι.2 (ι c * (ι d)⁻¹)
  rw [eq_inv_mul_iff_mul_eq₀ hq, ← mul_assoc, mul_inv_eq_iff_eq_mul₀ hd] at hx
  exact ⟨p, q, hq, hι.1 (by rw [map_mul, map_mul, hx])⟩

/-- An injective homomorphism into a division ring extends to a division ring of fractions. -/
theorem exists_algHom (hι : IsFractionDivisionRing ι) (hι' : Function.Injective ι') :
    ∃ f : D →ₐ[R] D', f.comp ι = ι' := by
  choose a b hb hx using hι.2
  have hne : ∀ {q}, ι q ≠ 0 → ι' q ≠ 0 := fun {q} hq h =>
    hq (by rw [hι' (h.trans (map_zero ι').symm), map_zero])
  let f : D → D' := fun x => (ι' (b x))⁻¹ * ι' (a x)
  have hbx : ∀ x, ι (b x) * x = ι (a x) := fun x => (eq_inv_mul_iff_mul_eq₀ (hb x)).1 (hx x)
  have hfx : ∀ x, ι' (b x) * f x = ι' (a x) := fun x => mul_inv_cancel_left₀ (hne (hb x)) _
  -- every representation of a fraction gives the same value
  have key : ∀ {x p q}, ι q ≠ 0 → ι q * x = ι p → ι' q * f x = ι' p := fun {x p q} hq h => by
    obtain ⟨t, s, hs, hst⟩ := hι.exists_mul_eq_mul q (hb x)
    have hsp : s * p = t * a x :=
      hι.1 (by rw [map_mul, map_mul, ← h, ← hbx, ← mul_assoc, ← map_mul, hst, map_mul, mul_assoc])
    refine mul_left_cancel₀ (hne hs) ?_
    rw [← mul_assoc, ← map_mul ι' s q, hst, map_mul, mul_assoc, hfx, ← map_mul, ← map_mul, hsp]
  have hmap : ∀ c, f (ι c) = ι' c := fun c => by
    have hone : ι (1 : A) ≠ 0 := by rw [map_one]; exact one_ne_zero
    simpa using key hone (show ι 1 * ι c = ι c by rw [map_one, one_mul])
  refine ⟨{ toFun := f
            map_one' := ?_
            map_mul' := fun x y => ?_
            map_zero' := ?_
            map_add' := fun x y => ?_
            commutes' := fun r => ?_ }, AlgHom.ext hmap⟩
  · simpa using hmap 1
  · obtain ⟨p, q, hq, hpq⟩ := hι.exists_mul_eq_mul (a x) (hb y)
    have hne' : ι (q * b x) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq (hb x)
    have h : ι (q * b x) * (x * y) = ι (p * a y) := by
      rw [map_mul, mul_assoc, ← mul_assoc (ι (b x)), hbx, ← mul_assoc, ← map_mul, hpq, map_mul,
        mul_assoc, hbx, map_mul]
    refine mul_left_cancel₀ (hne hne') ?_
    rw [key hne' h, map_mul ι' q, mul_assoc, ← mul_assoc (ι' (b x)), hfx, ← mul_assoc (ι' q),
      ← map_mul, hpq, map_mul ι' p (b y), mul_assoc, hfx, map_mul]
  · simpa using hmap 0
  · obtain ⟨p, q, hq, hpq⟩ := hι.exists_mul_eq_mul (b x) (hb y)
    have hne' : ι (q * b x) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq (hb x)
    have h : ι (q * b x) * (x + y) = ι (q * a x + p * a y) := by
      rw [mul_add, map_add, map_mul, mul_assoc, hbx, map_mul ι q (a x), ← map_mul ι q (b x), hpq,
        map_mul, mul_assoc, hbx, map_mul]
    refine mul_left_cancel₀ (hne hne') ?_
    rw [key hne' h, mul_add, map_add, map_mul ι' q (b x), mul_assoc, hfx, ← map_mul ι' q (b x),
      hpq, map_mul ι' p (b y), mul_assoc, hfx, map_mul, map_mul]
  · simpa using hmap (algebraMap R A r)

/-- Two division rings of fractions of an algebra are isomorphic over it. -/
theorem exists_algEquiv (hι : IsFractionDivisionRing ι) (hι' : IsFractionDivisionRing ι') :
    ∃ e : D ≃ₐ[R] D', e.toAlgHom.comp ι = ι' := by
  obtain ⟨f, hf⟩ := hι.exists_algHom hι'.1
  refine ⟨AlgEquiv.ofBijective f ⟨f.toRingHom.injective, fun y => ?_⟩, hf⟩
  obtain ⟨a, b, -, rfl⟩ := hι'.2 y
  exact ⟨(ι b)⁻¹ * ι a, by rw [map_mul, map_inv₀, ← AlgHom.comp_apply, ← AlgHom.comp_apply, hf]⟩

end Canon.IsFractionDivisionRing
