import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.LaurentTrace
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.MortonSum

/-!
# The quantum trace of the torus braid

For `q` prime to `n + 1`, the trace of the `q`th power of the torus braid on `n + 1` strands of
colour `N`, weighted by the powers `(-A²) ^ μ` at the weights `μ`, times `-A² + A⁻²` is Morton's
sum up to sign.

## Main results

* `Canon.TorusKnotJones.quantumTrace_eq_mortonSum`
-/

noncomputable section

open Finset LaurentPolynomial Canon.QHolonomicity

namespace Canon.TorusKnotJones

/-- The value of an integral power of `-A²`. -/
theorem val_negSq_zpow (k : ℤ) :
    (((-laurentVariable ^ 2) ^ k : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) =
      ((k.negOnePow : ℤˣ) : ℤ) • T (2 * k) := by
  rw [show (-laurentVariable ^ 2 : (ℤ[T;T⁻¹])ˣ) = -1 * laurentVariable ^ (2 : ℤ) by
    rw [neg_one_mul]; rfl, mul_zpow, ← zpow_mul, Units.val_mul, val_laurentVariable_zpow]
  rcases Int.even_or_odd k with h | h
  · rw [Int.negOnePow_even _ h, Even.neg_one_zpow h]; simp
  · rw [Int.negOnePow_odd _ h, Odd.neg_one_zpow h]; simp

/-- The weighted trace of a power of the torus braid prime to the number of strands is Morton's
sum up to sign. -/
theorem quantumTrace_eq_mortonSum (N n q : ℕ) (hq : Nat.Coprime q (n + 1)) :
    (((-laurentVariable ^ 2 : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) -
        (((-laurentVariable ^ 2)⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹])) *
        ∑ w, (((-laurentVariable ^ 2) ^ labelWeight N n w : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) *
          (colourProd laurentVariable N n ^ q) w w =
      (((((n : ℤ) + 1) * ((N : ℤ) - 1) + 1).negOnePow : ℤˣ) : ℤ) •
        mortonSum ((n : ℤ) + 1) q N := by
  set a : (ℤ[T;T⁻¹])ˣ := -laurentVariable ^ 2
  set S : Finset ℤ := (univ.image (labelWeight N n)) ∪
    univ.image fun w : Fin (n + 1) → Fin N => labelWeight N n w - 2
  have h₀ : ∀ w, labelWeight N n w ∈ S := fun w =>
    mem_union_left _ (mem_image_of_mem _ (mem_univ w))
  have h₂ : ∀ w, labelWeight N n w - 2 ∈ S := fun w =>
    mem_union_right _ (mem_image_of_mem (fun w => labelWeight N n w - 2) (mem_univ w))
  have hsum := sum_mul_fiber_sub (labelWeight N n) h₀ h₂
    (fun μ => ((a ^ (μ + 1) : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]))
    fun w => (colourProd laurentVariable N n ^ q) w w
  have hL : ((a : ℤ[T;T⁻¹]) - ((a⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹])) *
      ∑ w, ((a ^ labelWeight N n w : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) *
        (colourProd laurentVariable N n ^ q) w w =
      ∑ μ ∈ S, ((a ^ (μ + 1) : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) *
        (fiberTrace N n q μ - fiberTrace N n q (μ + 2)) := by
    rw [mul_sum]
    refine (sum_congr rfl fun w _ => ?_).trans hsum.symm
    rw [← mul_assoc, sub_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_one_add, ← zpow_neg_one,
      ← zpow_add]
    ring_nf
  rw [hL]
  apply powerSubst_injective n.succ_ne_zero
  set ψ := powerSubst (n + 1)
  set M : ℤ := ((N : ℤ) ^ 2 - 1) * ((n * q : ℕ) : ℤ)
  refine mul_left_cancel₀ (((isUnit_T M).map ψ).ne_zero) ?_
  set g : ℤ → ℂ[T;T⁻¹] := fun μ => ψ ((a ^ (μ + 1) : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) *
    T ((μ * (μ + 2) - ((n : ℤ) + 1) * ((N : ℤ) ^ 2 - 1)) * q)
  have hR : ψ (T M) * ψ (∑ μ ∈ S, ((a ^ (μ + 1) : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) *
      (fiberTrace N n q μ - fiberTrace N n q (μ + 2))) =
      ∑ j : Fin N, (g (labelWeight N n fun _ => j) - g (labelWeight N n (fun _ => j) - 2)) := by
    have hd := sum_mul_fiber_sub (fun j : Fin N => labelWeight N n fun _ => j)
      (fun j => h₀ _) (fun j => h₂ _) g (fun _ => (1 : ℂ[T;T⁻¹]))
    simp only [mul_one] at hd
    rw [← hd, map_sum, mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    rw [map_mul, mul_left_comm, ← map_mul, powerSubst_fiberTrace_sub, map_sub,
      atOne_fiberTrace N n q hq, atOne_fiberTrace N n q hq]
    simp only [g, Int.cast_sub, Int.cast_sum, Int.cast_one, map_sub, map_sum, map_one]
    ring
  rw [hR]
  have hpar : ∀ j : ℕ, ∀ ε : ℤ, Even (ε - 1) →
      ((((n : ℤ) + 1) * weightAt N j + ε).negOnePow : ℤˣ) =
        (((n : ℤ) + 1) * ((N : ℤ) - 1) + 1).negOnePow := fun j ε hε => by
    rw [Int.negOnePow_eq_iff,
      show ((n : ℤ) + 1) * weightAt N j + ε - (((n : ℤ) + 1) * ((N : ℤ) - 1) + 1) =
        2 * (((n : ℤ) + 1) * ((j : ℤ) + 1 - N)) + (ε - 1) by simp only [weightAt]; ring]
    exact (even_two_mul _).add hε
  have hg₁ : ∀ j : ℕ, g (((n : ℤ) + 1) * weightAt N j) =
      ψ (T M) * ψ (((((((n : ℤ) + 1) * ((N : ℤ) - 1) + 1).negOnePow : ℤˣ) : ℤ)) •
        (T (-(((n : ℤ) + 1) * q * ((N : ℤ) ^ 2 - 1))) *
          T (((n : ℤ) + 1) * q * weightAt N j ^ 2 +
            2 * (((n : ℤ) + 1) + q) * weightAt N j + 2))) := fun j => by
    simp only [g, a, val_negSq_zpow, map_zsmul, hpar j 1 (by simp), mul_smul_comm, smul_mul_assoc,
      ψ, powerSubst_T, ← T_add]
    congr 2
    simp only [M]
    push_cast
    ring
  have hg₂ : ∀ j : ℕ, g (((n : ℤ) + 1) * -weightAt N j - 2) =
      ψ (T M) * ψ (((((((n : ℤ) + 1) * ((N : ℤ) - 1) + 1).negOnePow : ℤˣ) : ℤ)) •
        (T (-(((n : ℤ) + 1) * q * ((N : ℤ) ^ 2 - 1))) *
          T (((n : ℤ) + 1) * q * weightAt N j ^ 2 +
            2 * ((q : ℤ) - ((n : ℤ) + 1)) * weightAt N j - 2))) := fun j => by
    have hp : ((((n : ℤ) + 1) * -weightAt N j - 2 + 1).negOnePow : ℤˣ) =
        (((n : ℤ) + 1) * ((N : ℤ) - 1) + 1).negOnePow := by
      rw [← hpar j 1 (by simp), Int.negOnePow_eq_iff]
      exact ⟨-(((n : ℤ) + 1) * weightAt N j) - 1, by ring⟩
    simp only [g, a, val_negSq_zpow, map_zsmul, hp, mul_smul_comm, smul_mul_assoc,
      ψ, powerSubst_T, ← T_add]
    congr 2
    simp only [M]
    push_cast
    ring
  rw [mortonSum, mul_sum, smul_sum, map_sum, mul_sum, sum_sub_distrib]
  have hterm : ∀ j ∈ range N, ψ (T M) * ψ _ =
      g (((n : ℤ) + 1) * weightAt N j) - g (((n : ℤ) + 1) * -weightAt N j - 2) := fun j _ => by
    rw [hg₁, hg₂, ← mul_sub, ← map_sub, ← smul_sub, ← mul_sub]
  rw [sum_congr rfl hterm, sum_sub_distrib]
  simp only [labelWeight_const]
  congr 1
  · rw [Fin.sum_univ_eq_sum_range fun j : ℕ => g (((n : ℤ) + 1) * ((N : ℤ) - 1 - 2 * (j : ℤ))),
      ← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [weightAt, show ((N - 1 - j : ℕ) : ℤ) = (N : ℤ) - 1 - j by omega]
    ring_nf
  · rw [Fin.sum_univ_eq_sum_range fun j : ℕ => g (((n : ℤ) + 1) * ((N : ℤ) - 1 - 2 * (j : ℤ)) - 2)]
    refine sum_congr rfl fun j _ => ?_
    rw [weightAt]
    ring_nf

end Canon.TorusKnotJones

end
