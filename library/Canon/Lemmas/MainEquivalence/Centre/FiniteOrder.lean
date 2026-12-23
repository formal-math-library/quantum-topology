import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.FieldTheory.Separable

/-!
# Endomorphisms of finite order

Let an endomorphism `f` of an object have finite order, and let `c` be a scalar.  If idempotents
split, the object has a greatest summand on which `f` is not `c`: the difference `f - c` lives on it
and is invertible there.

## Main results

* `MainEquivalence.exists_isIdempotentElem_of_pow_eq_one`
* `MainEquivalence.exists_retract_of_pow_eq_one`: the summand.
* `MainEquivalence.map_comp_eq_smul_of_retract`: objects without maps from it see the scalar.
-/

noncomputable section

open CategoryTheory

namespace MainEquivalence

open Polynomial in
/-- An element `f` of finite order is a scalar `c` on the complement of an idempotent that is a
multiple of `f - c`. -/
theorem exists_isIdempotentElem_of_pow_eq_one {k A : Type*} [Field k] [CharZero k] [Ring A]
    [Algebra k A] {f : A} {n : ℕ} (hn : n ≠ 0) (hf : f ^ n = 1) (c : k) :
    ∃ e s : A, IsIdempotentElem e ∧ (f - algebraMap k A c) * e = f - algebraMap k A c ∧
      (f - algebraMap k A c) * s = e := by
  obtain ⟨q, hq, a, b, h⟩ : ∃ q : k[X], aeval f ((X - C c) * q) = 0 ∧ IsCoprime (X - C c) q := by
    have hp : aeval f (X ^ n - 1 : k[X]) = 0 := by simp [hf]
    by_cases hc : (X - C c) ∣ (X ^ n - 1 : k[X])
    · obtain ⟨q, hq⟩ := hc
      have hs : (X ^ n - 1 : k[X]).Separable :=
        separable_X_pow_sub_C 1 (Nat.cast_ne_zero.2 hn) one_ne_zero
      exact ⟨q, hq ▸ hp, (hq ▸ hs).isCoprime⟩
    · exact ⟨X ^ n - 1, by rw [map_mul, hp, mul_zero],
        ((irreducible_X_sub_C c).coprime_iff_not_dvd).2 hc⟩
  have hX : aeval f (X - C c) = f - algebraMap k A c := by simp
  have h' : aeval f (a * (X - C c)) = 1 - aeval f (b * q) := by
    rw [← map_one (aeval (R := k) f), ← map_sub, ← h, add_sub_cancel_right]
  refine ⟨aeval f (a * (X - C c)), aeval f a, ?_, ?_, ?_⟩
  · have : aeval f (a * (X - C c)) * aeval f (b * q) = 0 := by
      rw [← map_mul, show a * (X - C c) * (b * q) = (a * b) * ((X - C c) * q) by ring, map_mul, hq,
        mul_zero]
    rw [IsIdempotentElem]
    nth_rw 2 [h']
    rw [mul_sub, mul_one, this, sub_zero]
  · have : aeval f (X - C c) * aeval f (b * q) = 0 := by
      rw [← map_mul, show (X - C c) * (b * q) = b * ((X - C c) * q) by ring, map_mul, hq, mul_zero]
    rw [h', ← hX, mul_sub, mul_one, this, sub_zero]
  · rw [← hX, ← map_mul, mul_comm]

variable {k C : Type*} [Field k] [Category* C] [Preadditive C] [Linear k C] {y : C} {f : y ⟶ y}

/-- **The summand on which an endomorphism of finite order is not a scalar `c`.**  It has no maps to
the objects that see only the scalar. -/
theorem exists_retract_of_pow_eq_one [CharZero k] [IsIdempotentComplete C] {n : ℕ} (hn : n ≠ 0)
    (hf : End.of f ^ n = 1) (c : k) : ∃ (B : C) (r : Retract B y),
      r.r ≫ r.i ≫ (f - c • 𝟙 y) = f - c • 𝟙 y ∧
        ∀ Z : C, (∀ a : y ⟶ Z, f ≫ a = c • a) → ∀ b : B ⟶ Z, b = 0 := by
  obtain ⟨e, s, he, h, hs⟩ := exists_isIdempotentElem_of_pow_eq_one hn hf c
  obtain ⟨B, i, r, hi, hr⟩ := IsIdempotentComplete.idempotents_split y e he
  have hc : algebraMap k (End y) c = c • 𝟙 y := Algebra.algebraMap_eq_smul_one c
  rw [hc] at h hs
  refine ⟨B, ⟨i, r, hi⟩, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hr).trans h),
    fun Z hZ b => ?_⟩
  have h₁ : (f - c • 𝟙 y) ≫ r ≫ b = 0 := by simp [hZ]
  have h₂ : r ≫ i = s ≫ (f - c • 𝟙 y) := hr.trans hs.symm
  calc b = i ≫ (r ≫ i) ≫ r ≫ b := by simp [reassoc_of% hi]
    _ = 0 := by rw [h₂, Category.assoc, h₁, Limits.comp_zero, Limits.comp_zero]

/-- An object without maps from the image of the summand on which `f` is not `c` sees only the
scalar `c`. -/
theorem map_comp_eq_smul_of_retract {D : Type*} [Category* D] [Preadditive D] [Linear k D] {B : C}
    {c : k} {r : Retract B y} (hr : r.r ≫ r.i ≫ (f - c • 𝟙 y) = f - c • 𝟙 y) {l : C ⥤ D}
    [l.Additive] [l.Linear k] {Z : D} (h : ∀ g : l.obj B ⟶ Z, g = 0) (a : l.obj y ⟶ Z) :
    l.map f ≫ a = c • a := by
  have h' : l.map (f - c • 𝟙 y) ≫ a = 0 := by
    rw [← hr, l.map_comp, Category.assoc, h (l.map _ ≫ a), Limits.comp_zero]
  rwa [l.map_sub, l.map_smul, l.map_id, Preadditive.sub_comp, Linear.smul_comp, Category.id_comp,
    sub_eq_zero] at h'

end MainEquivalence

end
