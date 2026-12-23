import Canon.Other.Proofs.Lemmas.Skein.Torus.Independence
import Mathlib.Algebra.Regular.SMul

/-!
# The operators of a peripheral pairing

A linear map from the skein algebra of the torus to two-sided sequences which turns a meridian on
the left into the multiplication of the vacuum representation and a longitude on the left into
its shift turns every threaded curve on the left into the symmetric element of exponents turned
by a right angle.

## Main results

* `Canon.KnotPolynomial.IsPeripheralPairing.apply_threaded_mul`
* `Canon.KnotPolynomial.IsPeripheralPairing.apply_meridian_mul`
-/

noncomputable section

open Canon.Skein Canon.Skein.Torus Canon.Skein.Torus.Vacuum

namespace Canon.KnotPolynomial

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- The conditions under which a map from the skein algebra of the torus to sequences is the
pairing of a collar of a knot exterior with the colours of the knot: the left factor lies next
to the knot, where a meridian multiplies the colour `n` by `-(A ^ (2 n) + A ^ (-2 n))` and a
longitude moves it to its two neighbours, the signs being those of the coloured Jones function. -/
structure IsPeripheralPairing (Φ : SkeinAlgebra Torus.orientation R A →ₗ[R] ℤ → R) : Prop where
  meridian_mul : ∀ x, Φ (threaded A 0 1 * x) = symm A (1, 0) (Φ x)
  longitude_mul : ∀ x, Φ (threaded A 1 0 * x) = symm A (0, 1) (Φ x)

/-- Exponents turned by a right angle. -/
def turned (v : ℤ × ℤ) : ℤ × ℤ := (v.2, -v.1)

/-- Three vectors and the two basic steps reach the whole lattice. -/
lemma lattice_induction {P : ℤ × ℤ → Prop} (h₀ : P (0, 0)) (h₁ : P (1, 0)) (h₂ : P (0, 1))
    (h₃ : P (1, 1))
    (row : ∀ p q, P (p, q) → (P (p + 1, q) ↔ P (p - 1, q)))
    (col : ∀ p q, P (p, q) → (P (p, q + 1) ↔ P (p, q - 1)))
    (v : ℤ × ℤ) : P v := by
  have two_step : ∀ f : ℤ → Prop, f 0 → f 1 → (∀ k, f k → (f (k + 1) ↔ f (k - 1))) → ∀ k, f k := by
    intro f f0 f1 step k
    suffices f k ∧ f (k + 1) from this.1
    induction k using Int.induction_on with
    | zero => exact ⟨f0, by simpa using f1⟩
    | succ k ih => exact ⟨ih.2, (step _ ih.2).2 (by simpa using ih.1)⟩
    | pred k ih => exact ⟨(step _ ih.1).1 ih.2, by simpa using ih.1⟩
  exact two_step (fun q => P (v.1, q)) (two_step (fun p => P (p, 0)) h₀ h₁ (fun p => row p 0) v.1)
    (two_step (fun p => P (p, 1)) h₂ h₃ (fun p => row p 1) v.1) (col v.1) v.2

namespace IsPeripheralPairing

variable {Φ : SkeinAlgebra Torus.orientation R A →ₗ[R] ℤ → R}

/-- The curve of exponents `v` acts on the left as the turned symmetric element. -/
def Acts (Φ : SkeinAlgebra Torus.orientation R A →ₗ[R] ℤ → R) (v : ℤ × ℤ) : Prop :=
  ∀ x, Φ (threaded A v.1 v.2 * x) = symm A (turned v) (Φ x)

lemma acts_neg_iff (v : ℤ × ℤ) : Acts Φ (-v) ↔ Acts Φ v := by
  simp only [Acts, Prod.fst_neg, Prod.snd_neg, threaded_neg,
    show turned (-v) = -turned v from rfl, Vacuum.symm_neg]

/-- If two curves act as they should then so does either term of their product if the other
does. -/
lemma acts_add_iff {u v : ℤ × ℤ} (hu : Acts Φ u) (hv : Acts Φ v) :
    Acts Φ (u + v) ↔ Acts Φ (u - v) := by
  have key : ∀ x,
      ((A ^ (u.1 * v.2 - u.2 * v.1) : Rˣ) : R) •
          (Φ (threaded A (u + v).1 (u + v).2 * x) - symm A (turned (u + v)) (Φ x)) +
        ((A ^ (-(u.1 * v.2 - u.2 * v.1)) : Rˣ) : R) •
          (Φ (threaded A (u - v).1 (u - v).2 * x) - symm A (turned (u - v)) (Φ x)) = 0 := by
    intro x
    have h := (hu (threaded A v.1 v.2 * x)).trans (congrArg (symm A (turned u)) (hv x))
    rw [← mul_assoc, threaded_mul_threaded_pair, add_mul, smul_mul_assoc, smul_mul_assoc, map_add,
      map_smul, map_smul, symm_symm,
      show turned u + turned v = turned (u + v) from Prod.ext rfl (by simp [turned]; ring),
      show turned u - turned v = turned (u - v) from Prod.ext rfl (by simp [turned]; ring),
      show (turned u).1 * (turned v).2 - (turned u).2 * (turned v).1 =
        u.1 * v.2 - u.2 * v.1 by simp [turned]; ring] at h
    rw [smul_sub, smul_sub, sub_add_sub_comm, h, sub_self]
  constructor
  · intro h x
    have e := key x
    rwa [h x, sub_self, smul_zero, zero_add, (Units.isUnit _).smul_eq_zero, sub_eq_zero] at e
  · intro h x
    have e := key x
    rwa [h x, sub_self, smul_zero, add_zero, (Units.isUnit _).smul_eq_zero, sub_eq_zero] at e

/-- The diagonal acts as it should, being a commutator of the two generators. -/
lemma acts_diagonal (hΦ : IsPeripheralPairing Φ)
    (hA : IsSMulRegular R ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2)) : Acts Φ (1, 1) := by
  intro x
  have hl : Acts Φ (1, 0) := fun y => by
    have := hΦ.longitude_mul y
    rw [← Vacuum.symm_neg] at this
    simpa [turned] using this
  have hm : Acts Φ (0, 1) := fun y => by simpa [turned] using hΦ.meridian_mul y
  have h₁ := (hl (threaded A 0 1 * x)).trans (congrArg (symm A (turned (1, 0))) (hm x))
  have h₂ := (hm (threaded A 1 0 * x)).trans (congrArg (symm A (turned (0, 1))) (hl x))
  rw [← mul_assoc, threaded_mul_threaded, add_mul, smul_mul_assoc, smul_mul_assoc, map_add,
    map_smul, map_smul, symm_symm] at h₁ h₂
  simp only [turned, Prod.mk_add_mk, Prod.mk_sub_mk, mul_zero, mul_one,
    neg_zero, sub_zero, zero_sub, sub_neg_eq_add, add_zero, zero_add, neg_neg, zpow_one,
    zpow_neg_one, mul_neg] at h₁ h₂
  have hcurve : threaded A (-1) 1 = threaded A 1 (-1) := by
    simpa using (threaded_neg A 1 (-1))
  have hsymm : symm A ((-1, -1) : ℤ × ℤ) = symm A ((1, 1) : ℤ × ℤ) := Vacuum.symm_neg A (1, 1)
  rw [hcurve] at h₂
  funext n
  have g₁ := congrFun h₁ n
  have g₂ := congrFun h₂ n
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsymm] at g₁ g₂
  refine sub_eq_zero.1 ((isSMulRegular_iff_right_eq_zero_of_smul.1 hA) _ ?_)
  simp only [smul_eq_mul, turned]
  linear_combination (A : R) * g₁ - (↑A⁻¹ : R) * g₂

/-- Every threaded curve on the left acts as the turned symmetric element. -/
theorem apply_threaded_mul (hΦ : IsPeripheralPairing Φ)
    (hA : IsSMulRegular R ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2)) (v : ℤ × ℤ)
    (x : SkeinAlgebra Torus.orientation R A) :
    Φ (threaded A v.1 v.2 * x) = symm A (turned v) (Φ x) := by
  have h₁ : Acts Φ (1, 0) := fun y => by
    have := hΦ.longitude_mul y
    rw [← Vacuum.symm_neg] at this
    simpa [turned] using this
  have h₂ : Acts Φ (0, 1) := fun y => by simpa [turned] using hΦ.meridian_mul y
  refine lattice_induction (P := Acts Φ) (fun y => ?_) h₁ h₂ (acts_diagonal hΦ hA)
    (fun p q h => ?_) (fun p q h => ?_) v x
  · show Φ (threaded A 0 0 * y) = symm A (turned (0, 0)) (Φ y)
    rw [threaded_zero_zero, two_mul, map_add]
    funext n
    simp [symm_apply, turned, factor, two_mul]
  · rw [add_comm p, ← acts_neg_iff (p - 1, q)]
    simpa using acts_add_iff h₁ h
  · rw [add_comm q, ← acts_neg_iff (p, q - 1)]
    simpa using acts_add_iff h₂ h

/-- A meridian on the left multiplies the sequence. -/
lemma apply_meridian_mul (hΦ : IsPeripheralPairing Φ) (x : SkeinAlgebra Torus.orientation R A)
    (n : ℤ) :
    Φ (threaded A 0 1 * x) n =
      -(((A ^ (2 * n) : Rˣ) : R) + ((A ^ (-(2 * n)) : Rˣ) : R)) * Φ x n := by
  rw [hΦ.meridian_mul, symm_longitude_apply, zpow_one, mul_one, Units.val_mul, Units.val_mul,
    Units.val_neg, Units.val_one]
  ring

end IsPeripheralPairing

end Canon.KnotPolynomial

end
