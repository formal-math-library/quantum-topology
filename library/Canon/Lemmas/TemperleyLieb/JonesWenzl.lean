import Canon.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.Clasp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

section

/-!
# The Jones–Wenzl elements

Properties of the elements `jonesWenzl k δ n` given by Wenzl's recursion: they have coefficient
`1` at the identity diagram and differ from `1` by an element of the ideal of the generators for
every loop value; when the Chebyshev values `Δ 0, …, Δ (n - 1)` at the loop value are invertible,
the `n`-th element is an idempotent annihilated by the generators and by every basis diagram
other than the identity, it absorbs products, it is an internal clasp and a Jones–Wenzl
idempotent, and every internal clasp equals it.
-/

namespace TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- The Jones–Wenzl element on no strands is `1`. -/
theorem jonesWenzl_zero : jonesWenzl k δ 0 = 1 := rfl

/-- The Jones–Wenzl element on one strand is `1`. -/
theorem jonesWenzl_one : jonesWenzl k δ 1 = 1 := rfl

/-- Wenzl's recursion, as a rewriting rule. -/
theorem jonesWenzl_add_two (n : ℕ) :
    jonesWenzl k δ (n + 2) = TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1)) -
      ((Polynomial.Chebyshev.S k n).eval δ *
          Ring.inverse ((Polynomial.Chebyshev.S k (n + 1)).eval δ)) •
        (TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1)) *
          TL.gen k δ n (Nat.lt_succ_self (n + 1)) *
          TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1))) :=
  rfl

/-- The elements of Wenzl's recursion differ from `1` by an element of the ideal of the
generators, whatever the loop value. -/
theorem jonesWenzl_sub_one_mem_span (δ : k) (n : ℕ) :
    jonesWenzl k δ n - 1 ∈ TwoSidedIdeal.span {x : TL k δ n | ∃ i hi, x = TL.gen k δ i hi} :=
  TL.wenzl_sub_one_mem_span (jonesWenzl k δ)
    (fun j : ℕ => (Polynomial.Chebyshev.S k j).eval δ *
      Ring.inverse ((Polynomial.Chebyshev.S k (j + 1)).eval δ)) rfl rfl (fun _ => rfl) n

/-- The elements of Wenzl's recursion have coefficient `1` at the identity diagram, whatever the
loop value. -/
theorem eps_jonesWenzl (δ : k) (n : ℕ) : TL.eps k δ n (jonesWenzl k δ n) = 1 :=
  TL.wenzl_eps (jonesWenzl k δ)
    (fun j : ℕ => (Polynomial.Chebyshev.S k j).eval δ *
      Ring.inverse ((Polynomial.Chebyshev.S k (j + 1)).eval δ)) rfl rfl (fun _ => rfl) n

section Invertible

variable (hΔ : ∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval δ))

include hΔ

/-- Wenzl's recursion gives idempotents annihilated by the generators as long as the
denominators are invertible. -/
theorem jonesWenzl_idempotent_and_annihilated :
    jonesWenzl k δ n * jonesWenzl k δ n = jonesWenzl k δ n ∧
      ∀ i hi, jonesWenzl k δ n * TL.gen k δ i hi = 0 ∧ TL.gen k δ i hi * jonesWenzl k δ n = 0 :=
  TL.wenzl_idempotent_and_annihilated (jonesWenzl k δ)
    (fun j : ℕ => (Polynomial.Chebyshev.S k j).eval δ *
      Ring.inverse ((Polynomial.Chebyshev.S k (j + 1)).eval δ)) rfl rfl (fun _ => rfl) n
    (fun j hj => by
      have hu : IsUnit ((Polynomial.Chebyshev.S k ((j + 1 : ℕ) : ℤ)).eval δ) := hΔ (j + 1) hj
      refine ⟨hu, ?_⟩
      have e : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; exact rfl
      rw [e] at hu ⊢
      rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one])

/-- The Jones–Wenzl element is an idempotent. -/
theorem jonesWenzl_mul_self : jonesWenzl k δ n * jonesWenzl k δ n = jonesWenzl k δ n :=
  (jonesWenzl_idempotent_and_annihilated hΔ).1

/-- The Jones–Wenzl element is annihilated on the right by every generator. -/
theorem jonesWenzl_mul_gen (i : ℕ) (hi : i + 1 < n) : jonesWenzl k δ n * TL.gen k δ i hi = 0 :=
  ((jonesWenzl_idempotent_and_annihilated hΔ).2 i hi).1

/-- The Jones–Wenzl element is annihilated on the left by every generator. -/
theorem gen_mul_jonesWenzl (i : ℕ) (hi : i + 1 < n) : TL.gen k δ i hi * jonesWenzl k δ n = 0 :=
  ((jonesWenzl_idempotent_and_annihilated hΔ).2 i hi).2

/-- The Jones–Wenzl element is annihilated on the right by every basis diagram other than the
identity. -/
theorem jonesWenzl_mul_basis {D : Diagram n n} (hD : D ≠ Diagram.id n) :
    jonesWenzl k δ n * TL.basis k δ n D = 0 :=
  TL.mul_basis_eq_zero_of_mul_gen (jonesWenzl_mul_gen hΔ) hD

/-- The Jones–Wenzl element is annihilated on the left by every basis diagram other than the
identity. -/
theorem basis_mul_jonesWenzl {D : Diagram n n} (hD : D ≠ Diagram.id n) :
    TL.basis k δ n D * jonesWenzl k δ n = 0 :=
  TL.basis_mul_eq_zero_of_gen_mul (gen_mul_jonesWenzl hΔ) hD

/-- The Jones–Wenzl element absorbs right multiplication. -/
theorem jonesWenzl_mul (x : TL k δ n) : jonesWenzl k δ n * x = TL.eps k δ n x • jonesWenzl k δ n :=
  TL.clasp_mul (fun _ hD => jonesWenzl_mul_basis hΔ hD) x

/-- The Jones–Wenzl element absorbs left multiplication. -/
theorem mul_jonesWenzl (x : TL k δ n) : x * jonesWenzl k δ n = TL.eps k δ n x • jonesWenzl k δ n :=
  TL.mul_clasp (fun _ hD => basis_mul_jonesWenzl hΔ hD) x

/-- The Jones–Wenzl element is fixed by the reflection. -/
theorem flip_jonesWenzl : TL.flip (jonesWenzl k δ n) = jonesWenzl k δ n :=
  TL.flip_clasp (eps_jonesWenzl δ n) (fun _ hD => jonesWenzl_mul_basis hΔ hD)

/-- The Jones–Wenzl element is an internal clasp. -/
theorem isInternalClasp_jonesWenzl : IsInternalClasp (jonesWenzl k δ n) :=
  ⟨eps_jonesWenzl δ n, fun _ hD => jonesWenzl_mul_basis hΔ (TL.ne_id_of_basis_ne_one hD)⟩

/-- The Jones–Wenzl element is a Jones–Wenzl idempotent. -/
theorem isJonesWenzlIdempotent_jonesWenzl : IsJonesWenzlIdempotent (jonesWenzl k δ n) :=
  ⟨jonesWenzl_mul_self hΔ, jonesWenzl_sub_one_mem_span δ n,
    fun i hi => ⟨gen_mul_jonesWenzl hΔ i hi, jonesWenzl_mul_gen hΔ i hi⟩⟩

end Invertible

/-- An internal clasp is annihilated on the right by every basis diagram other than the
identity (also when the ring of scalars is trivial). -/
theorem IsInternalClasp.mul_basis {P : TL k δ n} (hP : IsInternalClasp P) {D : Diagram n n}
    (hD : D ≠ Diagram.id n) : P * TL.basis k δ n D = 0 :=
  TL.mul_basis_eq_zero_of_ne_one hP.2 hD

/-- Internal clasps and Jones–Wenzl idempotents are the same elements. -/
theorem isInternalClasp_iff_isJonesWenzlIdempotent (P : TL k δ n) :
    IsInternalClasp P ↔ IsJonesWenzlIdempotent P :=
  TL.clasp_iff P

/-- Two internal clasps of the same size are equal. -/
theorem IsInternalClasp.eq {P Q : TL k δ n} (hP : IsInternalClasp P) (hQ : IsInternalClasp Q) :
    Q = P :=
  TL.clasp_unique hP.1 (fun _ hD => hP.mul_basis hD) hQ.1 (fun _ hD => hQ.mul_basis hD)

end TemperleyLiebB


end

section

/-!
# Values of the rescaled Chebyshev polynomials `S` at `2 cos (π / m)`

`S k (2 cos θ) * sin θ = sin ((k + 1) θ)`, so `S k (2 cos (π / m))` does not vanish while
`k + 1 < m`. These are, up to sign, the quantum integers `[k + 1]` at `q = exp (π i / m)`.
-/

namespace TemperleyLiebB
namespace ChebyshevValues

open Polynomial

/-- `S k (2 cos θ) ≠ 0` over the reals when `0 < θ` and `(k + 1) θ < π`. -/
theorem eval_S_two_mul_cos_ne_zero (θ : ℝ) (k : ℕ) (h0 : 0 < θ) (h1 : (k + 1) * θ < Real.pi) :
    (Chebyshev.S ℝ k).eval (2 * Real.cos θ) ≠ 0 := by
  intro h
  have key := Chebyshev.S_two_mul_real_cos θ (k : ℤ)
  rw [h, zero_mul] at key
  have hpos : 0 < Real.sin (((k : ℤ) + 1 : ℝ) * θ) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · push_cast; positivity
    · push_cast; exact h1
  rw [← key] at hpos
  exact lt_irrefl _ hpos

/-- `S k (2 cos (π / m)) ≠ 0` over the reals when `k + 1 < m`. -/
theorem eval_S_real_ne_zero (m k : ℕ) (h : k + 1 < m) :
    (Chebyshev.S ℝ k).eval (2 * Real.cos (Real.pi / m)) ≠ 0 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  apply eval_S_two_mul_cos_ne_zero
  · positivity
  · have : ((k : ℝ) + 1) < m := by exact_mod_cast h
    calc ((k : ℝ) + 1) * (Real.pi / m) = Real.pi * (((k : ℝ) + 1) / m) := by ring
      _ < Real.pi * 1 := by
        apply mul_lt_mul_of_pos_left _ Real.pi_pos
        rw [div_lt_one hm]; exact this
      _ = Real.pi := mul_one _

/-- `S k (2 cos (π / m)) ≠ 0` over the complex numbers when `k + 1 < m`. -/
theorem eval_S_complex_ne_zero (m k : ℕ) (h : k + 1 < m) :
    (Chebyshev.S ℂ k).eval (((2 * Real.cos (Real.pi / m) : ℝ)) : ℂ) ≠ 0 := by
  rw [← Chebyshev.complex_ofReal_eval_S]
  exact_mod_cast eval_S_real_ne_zero m k h

/-- `S k (2 cos (π / m))` is a unit of `ℂ` when `k + 1 < m`. -/
theorem isUnit_eval_S_complex (m k : ℕ) (h : k + 1 < m) :
    IsUnit ((Chebyshev.S ℂ k).eval (((2 * Real.cos (Real.pi / m) : ℝ)) : ℂ)) :=
  isUnit_iff_ne_zero.2 (eval_S_complex_ne_zero m k h)

end ChebyshevValues
end TemperleyLiebB


end
