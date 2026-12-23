import Canon.Lemmas.QHolonomic.FigureEightRecurrence
import Canon.Lemmas.QHolonomic.RecurrenceGenerators
import Canon.Published3.JonesFunction.FigureEight
import Canon.Published3.JonesFunction.Trefoil
import Canon.Published3.JonesFunction.Unknot

/-!
# The coloured Jones functions of the unknot, the trefoil and the figure-eight knot

Proofs about recurrences of coloured Jones functions work with explicit sequences and recurrence
polynomials for three knots. They are the official ones, over every commutative ring and for every
unit `t`.
-/

namespace Published3.Links.JonesFunctions

open Finset Polynomial

variable {R : Type*} [CommRing R] (t : Rˣ)

/-- **The unknot.** The sequence of the proofs is the official quantum integer in the variable
`t²`. -/
theorem unknotSeq_eq : QHolonomic.unknotSeq t = QuantumGroup.qInt (t ^ 2) :=
  rfl

/-- **The unknot.** The recurrence polynomials agree. -/
theorem unknotPoly_eq : QHolonomic.unknotPoly t = JonesFunction.unknotRecurrence t := by
  simp only [QHolonomic.unknotPoly, JonesFunction.unknotRecurrence, Units.val_pow_eq_pow_val]

/-- **The trefoil.** The recurrence polynomials agree. -/
theorem trefoilPoly_eq : QHolonomic.trefoilPoly t = JonesFunction.trefoilRecurrence t :=
  rfl

/-- **The trefoil.** The coloured Jones functions agree. -/
theorem trefoilSeq_eq : QHolonomic.trefoilSeq t = JonesFunction.trefoil t := by
  have hx : ∀ j : ℕ, (((t⁻¹ : Rˣ) : R) ^ 4) ^ j = ((t ^ (-(4 * (j : ℤ))) : Rˣ) : R) := fun j => by
    rw [← pow_mul, ← Units.val_pow_eq_pow_val, inv_pow, ← zpow_natCast, ← zpow_neg]
    push_cast
    rfl
  have key : ∀ m : ℕ, QHolonomic.trefoilSeq t m = JonesFunction.trefoil t m := fun m => by
    have h1 : ((t ^ 2 : Rˣ) : R) * ((t⁻¹ : Rˣ) : R) ^ (2 * m) *
        ∑ j ∈ range m, (((t⁻¹ : Rˣ) : R) ^ 4) ^ j =
          ((t ^ (4 - 4 * (m : ℤ)) : Rˣ) : R) * QuantumGroup.qInt (t ^ 2) m := by
      rw [QuantumGroup.qInt_natCast, mul_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [hx, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
      congr 1
      rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add, ← zpow_add,
        ← zpow_add]
      congr 1
      push_cast
      ring
    have h2 : QHolonomic.trefoilSum (((t⁻¹ : Rˣ) : R) ^ 4) m =
        ∑ k ∈ range m, ((t ^ (-(4 * k * (m : ℤ))) : Rˣ) : R) *
          ∏ i ∈ range k, (1 - ((t ^ (4 * ((i : ℤ) + 1) - 4 * (m : ℤ)) : Rˣ) : R)) := by
      refine sum_congr rfl fun k hk => ?_
      rw [QHolonomic.trefoilTerm, hx]
      congr 1
      · rw [show -(4 * ((m * k : ℕ) : ℤ)) = -(4 * k * (m : ℤ)) by push_cast; ring]
      · refine prod_congr rfl fun i hi => ?_
        have h3 := mem_range.1 hk
        have h4 := mem_range.1 hi
        rw [hx, show -(4 * ((m - 1 - i : ℕ) : ℤ)) = 4 * ((i : ℤ) + 1) - 4 * (m : ℤ) by omega]
    rw [QHolonomic.trefoilSeq_natCast, QHolonomic.trefoilCore, JonesFunction.trefoil,
      ← mul_assoc, h1, h2, Nat.abs_cast, Int.natAbs_natCast]
  funext n
  rcases Int.natAbs_eq n with h | h
  · rw [h, key]
  · rw [h, QHolonomic.trefoilSeq_neg, key]
    simp [JonesFunction.trefoil, QuantumGroup.qInt_neg]

/-- **Habiro's factors.** The summand of Habiro's formula at units `x` and `q` is the official
cyclotomic factor. -/
theorem habiroTerm_eq (q x : Rˣ) (k : ℕ) :
    QHolonomic.habiroTerm (x : R) (x⁻¹ : Rˣ) q (q⁻¹ : Rˣ) k =
      JonesFunction.cyclotomicFactor q x k := by
  rw [JonesFunction.cyclotomicFactor, ColoredJones.sigma, eval_prod]
  refine prod_congr rfl fun i _ => ?_
  simp only [ColoredJones.qSum, Int.natAbs_natCast, eval_sub, eval_X, eval_C]
  ring

/-- **The figure-eight knot.** The coloured Jones functions agree. -/
theorem figureEightSeq_eq : QHolonomic.figureEightSeq t = JonesFunction.figureEight t := by
  funext n
  rw [QHolonomic.figureEightSeq, JonesFunction.figureEight, QuantumGroup.qInt, ← mul_assoc]
  congr 1
  · congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_mul]
    rfl
  · refine sum_congr rfl fun k _ => ?_
    have h1 : ∏ i ∈ range k, (((t ^ (4 * (n.natAbs : ℤ)) : Rˣ) : R) +
        ((t ^ (-(4 * (n.natAbs : ℤ))) : Rˣ) : R) - ((t ^ (4 * ((i : ℤ) + 1)) : Rˣ) : R) -
          ((t ^ (-(4 * ((i : ℤ) + 1))) : Rˣ) : R)) =
        JonesFunction.cyclotomicFactor (t ^ 4) (t ^ (4 * (n.natAbs : ℤ))) k := by
      rw [← habiroTerm_eq]
      refine prod_congr rfl fun i _ => ?_
      have h2 : (t ^ (4 * ((i : ℤ) + 1)) : Rˣ) = (t ^ 4) ^ (i + 1) := by
        rw [← pow_mul, ← zpow_natCast]
        norm_cast
      rw [zpow_neg, zpow_neg, h2, ← inv_pow]
      simp only [Units.val_pow_eq_pow_val]
    rw [h1]
    rcases Int.natAbs_eq n with h | h
    · rw [← h]
    · rw [← habiroTerm_eq, QHolonomic.habiroTerm_comm, ← habiroTerm_eq]
      conv_rhs => rw [h]
      rw [mul_neg, zpow_neg, inv_inv]

end Published3.Links.JonesFunctions
