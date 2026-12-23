/-
Divided powers of a quantum group that act through quantum Frobenius on an algebra of functions.
-/
import Canon.Lemmas.QuantumGroup.Classical.Exp
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeEquivariant

/-!
# Divided powers that act through quantum Frobenius

Let `φ : Z → A` be a homomorphism to an algebra with an action of a quantum group, and let `D` be a
derivation of `Z`.  The elements `z` for which the `n`-th divided power of a root vector takes `φ z`
to `φ (D^(n/ℓ) z)` if `ℓ` divides `n`, and to zero otherwise, form a subalgebra, which contains the
inverses of its elements.

## Main definitions and results

* `Supplements.frobeniusPower`: the operators `φ D^(n/ℓ)`.
* `Supplements.frobeniusSubalgebra`: the subalgebra.
* `Supplements.mem_frobeniusSubalgebra_of_mul_eq_one`: inverses.
-/

noncomputable section

namespace Supplements

open Finset QuantumGroup QuantumGroup.QuiverFrobenius

variable {H A Z : Type*} [Ring H] [Bialgebra ℂ H] [Ring A] [Algebra ℂ A] [Ring Z] [Algebra ℂ Z]

/-- The `n`-th operator is `φ D^(n/ℓ)`, with the divided power, if `ℓ` divides `n`, and zero
otherwise. -/
def frobeniusPower (ℓ : ℕ) (φ : Z →ₐ[ℂ] A) (D : Module.End ℂ Z) (n : ℕ) : Z →ₗ[ℂ] A :=
  if ℓ ∣ n then φ.toLinearMap ∘ₗ (((n / ℓ).factorial : ℂ)⁻¹ • D ^ (n / ℓ)) else 0

variable {ℓ : ℕ} {φ : Z →ₐ[ℂ] A} {D : Module.End ℂ Z}

/-- The operator of degree zero is `φ`. -/
theorem frobeniusPower_zero (z : Z) : frobeniusPower ℓ φ D 0 z = φ z := by
  simp [frobeniusPower]

/-- The operators on a product. -/
theorem frobeniusPower_mul (hℓ : ℓ ≠ 0) (hD : ∀ x y, D (x * y) = D x * y + x * D y) (n : ℕ)
    (x y : Z) : frobeniusPower ℓ φ D n (x * y) =
      ∑ p ∈ antidiagonal n, frobeniusPower ℓ φ D p.1 x * frobeniusPower ℓ φ D p.2 y := by
  by_cases hn : ℓ ∣ n
  · obtain ⟨m, rfl⟩ := hn
    have e : ∀ k z, frobeniusPower ℓ φ D (ℓ * k) z =
        φ ((k.factorial : ℂ)⁻¹ • (D ^ k) z) := fun k z => by
      simp [frobeniusPower, Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hℓ)]
    rw [e, Classical.inv_factorial_smul_pow_apply_mul D hD, map_sum]
    refine sum_of_injOn (fun p => (ℓ * p.1, ℓ * p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
      simpa [hℓ] using h
    · rintro ⟨a, b⟩ h
      simpa [← mul_add] using Or.inl (mem_antidiagonal.1 h)
    · rintro ⟨a, b⟩ h hab
      have h' : a + b = ℓ * m := mem_antidiagonal.1 h
      by_cases ha : ℓ ∣ a
      · obtain ⟨i, rfl⟩ := ha
        obtain ⟨j, rfl⟩ : ℓ ∣ b := (Nat.dvd_add_right (dvd_mul_right ℓ i)).1 (h' ▸ dvd_mul_right ℓ m)
        refine absurd ⟨(i, j), ?_, rfl⟩ hab
        exact mem_antidiagonal.2 (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hℓ)
          ((mul_add ℓ i j).trans h'))
      · simp [frobeniusPower, ha]
    · rintro ⟨a, b⟩ -
      simp [e]
  · refine Eq.trans (by simp [frobeniusPower, hn]) (sum_eq_zero fun p hp => ?_).symm
    by_cases h₁ : ℓ ∣ p.1
    · have h₂ : ¬ ℓ ∣ p.2 := fun h₂ => hn (mem_antidiagonal.1 hp ▸ dvd_add h₁ h₂)
      simp [frobeniusPower, h₂]
    · simp [frobeniusPower, h₁]

/-- The operators on the unit. -/
theorem frobeniusPower_one (hℓ : ℓ ≠ 0) (hD : ∀ x y, D (x * y) = D x * y + x * D y) (n : ℕ) :
    frobeniusPower ℓ φ D n 1 = if n = 0 then 1 else 0 := by
  have h1 : D 1 = 0 := by simpa using hD 1 1
  by_cases hn : ℓ ∣ n
  · obtain ⟨_ | m, rfl⟩ := hn
    · simp [frobeniusPower]
    · simp [frobeniusPower, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hℓ), pow_succ, h1, hℓ]
  · have h0 : n ≠ 0 := fun h0 => hn (h0.symm ▸ dvd_zero ℓ)
    simp [frobeniusPower, hn, h0]

variable {ι : Type*} {h : ι → ℕ → H} {u : ℕ → ℕ → ℂ} {l r : ι → ℕ → ℕ → ι}
  (hh : IsDividedPowerFamily ℓ h u l r) (M : Bialgebra.ModuleAlgebra ℂ H A)

include hh in
/-- A family of divided powers on a product. -/
theorem act_mul_of_isDividedPowerFamily (ν : ι) (n : ℕ) (x y : A) : M.act (h ν n) (x * y) =
    ∑ p ∈ antidiagonal n, u p.1 p.2 •
      (M.act (h (l ν p.1 p.2) p.1) x * M.act (h (r ν p.1 p.2) p.2) y) := by
  rw [moduleAlgebra_act_mul, hh.comul_eq]
  simp [map_sum]

include hh in
/-- A family of divided powers on a product with an element on which it acts through `D`. -/
theorem act_mul_of_eq_frobeniusPower (ν : ι) (n : ℕ) {x : Z}
    (hx : ∀ ν n, M.act (h ν n) (φ x) = frobeniusPower ℓ φ D n x) (y : A) :
    M.act (h ν n) (φ x * y) = ∑ p ∈ antidiagonal n,
      frobeniusPower ℓ φ D p.1 x * M.act (h (r ν p.1 p.2) p.2) y := by
  rw [act_mul_of_isDividedPowerFamily hh]
  refine sum_congr rfl fun p _ => ?_
  rw [hx]
  by_cases h₁ : ℓ ∣ p.1
  · rw [hh.coeff_eq_one _ _ (.inl h₁), one_smul]
  · simp [frobeniusPower, h₁]

/-- **The elements on which the divided powers act through `D`** form a subalgebra. -/
def frobeniusSubalgebra (hℓ : ℓ ≠ 0) (φ : Z →ₐ[ℂ] A)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y) : Subalgebra ℂ Z where
  carrier := {z | ∀ ν n, M.act (h ν n) (φ z) = frobeniusPower ℓ φ D n z}
  mul_mem' {x y} hx hy ν n := by
    rw [map_mul, act_mul_of_eq_frobeniusPower hh M ν n hx, frobeniusPower_mul hℓ hD]
    exact sum_congr rfl fun p _ => congrArg _ (hy _ _)
  add_mem' {x y} hx hy ν n := by rw [map_add, map_add, map_add, hx, hy]
  algebraMap_mem' c ν n := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, map_one, M.act_one,
      hh.counit_eq, frobeniusPower_one hℓ hD]
    split_ifs <;> simp

/-- The subalgebra contains the inverses of its elements. -/
theorem mem_frobeniusSubalgebra_of_mul_eq_one (hℓ : ℓ ≠ 0)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y) {x y : Z}
    (hx : x ∈ frobeniusSubalgebra hh M hℓ φ hD) (hxy : x * y = 1) (hyx : y * x = 1) :
    y ∈ frobeniusSubalgebra hh M hℓ φ hD := by
  intro ν n
  induction n using Nat.strong_induction_on generalizing ν with
  | _ n ih =>
    have e : ∑ p ∈ antidiagonal n, frobeniusPower ℓ φ D p.1 x *
        (M.act (h (r ν p.1 p.2) p.2) (φ y) - frobeniusPower ℓ φ D p.2 y) = 0 := by
      simp only [mul_sub, sum_sub_distrib]
      rw [← act_mul_of_eq_frobeniusPower hh M ν n hx, ← frobeniusPower_mul hℓ hD, ← map_mul, hxy,
        map_one, M.act_one, hh.counit_eq, frobeniusPower_one hℓ hD]
      split_ifs <;> simp
    rw [sum_eq_single (0, n) (fun p hp hne => ?_) (fun h => absurd (by simp) h),
      frobeniusPower_zero, hh.right_zero] at e
    · have := congrArg (φ y * ·) e
      rw [mul_zero, ← mul_assoc, ← map_mul, hyx, map_one, one_mul] at this
      exact sub_eq_zero.1 this
    · rw [ih p.2 ?_, sub_self, mul_zero]
      have h1 := mem_antidiagonal.1 hp
      have h2 : p.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by omega))
      omega

end Supplements

end
