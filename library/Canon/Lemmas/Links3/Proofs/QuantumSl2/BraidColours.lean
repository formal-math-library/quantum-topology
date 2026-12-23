import Canon.Lemmas.Links3.Proofs.QuantumSl2.CrossingMatrix
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidMatrix
import Canon.Published3.ColoredJones.LargeColour

/-!
# The state sum of a closed braid in several colours

The proof of the cyclotomic expansion of the coloured Jones polynomials writes them as a state sum
over a braid word whose strands carry irreducible modules of several dimensions.  A crossing has the
entries of the official crossing matrix in another basis, with labels that are counted from the
lowest weight, and a strand that closes up has the scalar of the inverse of the official pivotal
element.

## Main results

* `Published3.Links.BraidColours.crossingEntry_mul_qFactorial`
* `Published3.Links.BraidColours.colourWeight_eq`
* `Published3.Links.BraidColours.colourWeight_eq_zero`
* `Published3.Links.BraidColours.pivot_eq`
-/

open QuantumGroup (qFactorial)

namespace Published3.Links.BraidColours

section Ring

variable {R : Type*} [CommRing R]

/-- The falling products `{m + k} ⋯ {m + 1}` as quotients of factorials. -/
theorem qBraceProd_mul_qFactorial (v : Rˣ) (m k : ℕ) :
    Canon.qBraceProd v ((m : ℤ) + k) k * qFactorial v m =
      ((v : R) - ((v⁻¹ : Rˣ) : R)) ^ k * qFactorial v (m + k) := by
  rw [← QuantumGroup.otherQFactorial_eq, ← QuantumGroup.otherQFactorial_eq]
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Canon.qBrace_natCast v (m + k + 1)
    rw [Canon.qBraceProd_succ', ← add_assoc m, Canon.qFactorial_succ,
      show (m : ℤ) + (k + 1 : ℕ) = (m + k + 1 : ℕ) by push_cast; ring, h,
      show ((m + k + 1 : ℕ) : ℤ) - 1 = m + k by push_cast; ring]
    linear_combination ((v : R) - ((v⁻¹ : Rˣ) : R)) * Canon.qNat v (m + k + 1) * ih

variable (A : Rˣ)

/-- **The entries of a crossing** of strands of dimensions `N + 1` and `M + 1` are those of the
official crossing matrix, up to the factorials by which the change of basis acts. -/
theorem crossingEntry_mul_qFactorial (pos : Bool) {N M k : ℕ} {a a' : Fin (N + 1)}
    {b b' : Fin (M + 1)} (ha : (a : ℕ) = a' + k) (hb : (b' : ℕ) = b + k) :
    Canon.crossingEntry A pos (N + 1) (M + 1) (a : ℕ) (b : ℕ) k *
        (qFactorial (A ^ 2) a.rev * qFactorial (A ^ 2) b.rev) =
      SlTwoCrossing.matrix A (if pos then 1 else -1) N M (a.rev, b.rev) (a'.rev, b'.rev) *
        (qFactorial (A ^ 2) a'.rev * qFactorial (A ^ 2) b'.rev) := by
  have ha' := a.isLt
  have hb' := b'.isLt
  have hu : (a'.rev : ℕ) = a.rev + k := by simp only [Fin.val_rev]; omega
  have hl : (b.rev : ℕ) = b'.rev + k := by simp only [Fin.val_rev]; omega
  have hN : (N : ℤ) = a + (a.rev : ℕ) := by simp only [Fin.val_rev]; omega
  have hM : (M : ℤ) = b' + (b'.rev : ℕ) := by simp only [Fin.val_rev]; omega
  have hc : (k : ℤ) * (k - 1) = 2 * (k.choose 2 : ℕ) := by
    have h := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self k)
    rw [← Nat.choose_two_right] at h
    rcases k with _ | k
    · rfl
    · push_cast at h ⊢
      lia
  have h₁ := qBraceProd_mul_qFactorial (A ^ 2) a.rev k
  rw [← hu] at h₁
  have h₂ := QuantumGroup.qBinomial_mul_qFactorial (A ^ 2) (n := b.rev) (k := k) (by omega)
  rw [show (b.rev : ℕ) - k = b'.rev by omega] at h₂
  rw [SlTwoCrossing.matrix, if_pos ⟨Fin.le_def.2 (by simp only []; omega), by simp only []; omega⟩,
    Canon.crossingEntry, Canon.fallFactor, Canon.qChoose_natCast, QuantumGroup.otherQBinom_eq,
    show (N : ℤ) + 1 - 1 - (a : ℕ) + k = (a.rev : ℕ) + k by omega]
  simp only [show (a'.rev : ℕ) - a.rev = k by omega, show N - (a.rev : ℕ) = a by omega]
  have h₃ : ∀ e : ℤ, ((A ^ (e + (k : ℤ) * (k - 1)) : Rˣ) : R) =
      ((A ^ e : Rˣ) : R) * ((A ^ 2 : Rˣ) : R) ^ k.choose 2 := fun e => by
    rw [hc, zpow_add, zpow_mul, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
    rfl
  have h₄ : ∀ e : ℤ, ((A ^ (e - (k : ℤ) * (k - 1)) : Rˣ) : R) =
      ((A ^ e : Rˣ) : R) * (((A ^ 2)⁻¹ : Rˣ) : R) ^ k.choose 2 := fun e => by
    rw [hc, sub_eq_add_neg, zpow_add, ← mul_neg, zpow_mul, zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_mul, Units.val_pow_eq_pow_val]
    rfl
  cases pos
  · have e : -(((N : ℤ) + 1 - 1 - 2 * ((a : ℕ) - k)) * ((M : ℤ) + 1 - 1 - 2 * ((b : ℕ) + k))) =
        SlTwoCrossing.cartanExponent (-1) N M a'.rev b'.rev := by
      rw [SlTwoCrossing.cartanExponent, hN, hM, hu, ha, hb]
      push_cast
      ring
    have hs : ((((A ^ 2)⁻¹ : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) ^ k =
        (-1) ^ k * (((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R)) ^ k := by
      rw [← mul_pow, neg_one_mul, neg_sub]
    simp only [Canon.QHolonomicity.entryExponent, SlTwoCrossing.coeff, Bool.false_eq_true, if_false,
      h₄, e, Units.val_neg, Units.val_one, neg_neg, zpow_neg_one, zpow_one, hs,
      show ¬(-1 : ℤˣ) = 1 by decide]
    generalize ((A ^ SlTwoCrossing.cartanExponent (-1) N M a'.rev b'.rev : Rˣ) : R) = U
    generalize (((A ^ 2)⁻¹ : Rˣ) : R) ^ k.choose 2 = Q
    generalize (((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R)) ^ k = L at h₁ ⊢
    linear_combination (-1) ^ k * U * Q * QuantumGroup.qBinomial (A ^ 2) a k *
      (qFactorial (A ^ 2) b.rev * h₁ - L * qFactorial (A ^ 2) a'.rev * h₂)
  · have e : ((N : ℤ) + 1 - 1 - 2 * (a : ℕ)) * ((M : ℤ) + 1 - 1 - 2 * (b : ℕ)) =
        SlTwoCrossing.cartanExponent 1 N M a.rev b.rev := by
      rw [SlTwoCrossing.cartanExponent, hN, hM, hl, hb]
      push_cast
      ring
    simp only [Canon.QHolonomicity.entryExponent, SlTwoCrossing.coeff, if_true, h₃, e,
      Units.val_one, zpow_neg_one, zpow_one, one_pow, one_mul]
    generalize ((A ^ SlTwoCrossing.cartanExponent 1 N M a.rev b.rev : Rˣ) : R) = U
    generalize ((A ^ 2 : Rˣ) : R) ^ k.choose 2 = Q
    generalize (((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R)) ^ k = L at h₁ ⊢
    linear_combination U * Q * QuantumGroup.qBinomial (A ^ 2) a k *
      (qFactorial (A ^ 2) b.rev * h₁ - L * qFactorial (A ^ 2) a'.rev * h₂)

/-- **The weight of a position round the axis** in the label `a` is the scalar of the inverse of the
official pivotal element on the module of dimension `N`. -/
theorem pivot_eq (N a : ℕ) :
    Canon.BraidWord.pivot A N a = LargeColour.pivotalWeight (A ^ 2) ((A ^ 2) ^ N) (-1) a := by
  rw [Canon.BraidWord.pivot, LargeColour.pivotalWeight, ← zpow_natCast (A ^ 2) N, ← zpow_add,
    ← zpow_mul]
  congr 2
  ring

end Ring

section Field

variable {K : Type*} [Field K] {A : Kˣ} {C : Type*} [DecidableEq C] [Fintype C]

/-- **The weight of a crossing** keeps the colours of the strands. -/
theorem colourWeight_eq_zero (n : C → ℕ) (pos : Bool) {i j i' j' : C} (h : ¬(i' = i ∧ j' = j))
    (a : Fin (n i)) (b : Fin (n j)) (a' : Fin (n i')) (b' : Fin (n j')) :
    Canon.BraidWord.colourWeight A n pos ⟨i, a⟩ ⟨j, b⟩ ⟨i', a'⟩ ⟨j', b'⟩ = 0 :=
  (Canon.QHolonomicity.WeightModule.braiding_sum A pos _ _ _ _ _ _ _ _ _ _).trans (dif_neg h)

/-- **The weight of a crossing** of two strands of dimensions `N i + 1` and `N j + 1`, for `A` of
infinite order, is the entry of the official crossing matrix, up to the factorials by which the
change of basis acts. -/
theorem colourWeight_eq (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) (N : C → ℕ) (pos : Bool) (i j : C)
    (a a' : Fin (N i + 1)) (b b' : Fin (N j + 1)) :
    Canon.BraidWord.colourWeight A (fun c => N c + 1) pos ⟨i, a⟩ ⟨j, b⟩ ⟨i, a'⟩ ⟨j, b'⟩ =
      SlTwoCrossing.matrix A (if pos then 1 else -1) (N i) (N j) (a.rev, b.rev) (a'.rev, b'.rev) *
        (qFactorial (A ^ 2) a'.rev * qFactorial (A ^ 2) b'.rev /
          (qFactorial (A ^ 2) a.rev * qFactorial (A ^ 2) b.rev)) := by
  have hF : ∀ k, qFactorial (A ^ 2) k ≠ 0 := fun k => by
    rw [← QuantumGroup.otherQFactorial_eq]
    exact Canon.QHolonomicity.qFactorial_quantumUnit_ne_zero hA k
  rw [← mul_div_assoc, eq_div_iff (mul_ne_zero (hF _) (hF _)),
    Canon.BraidWord.colourWeight_apply hA]
  by_cases h : (a' : ℕ) ≤ a ∧ (a' : ℕ) + b' = a + b
  · have e := crossingEntry_mul_qFactorial A pos (k := a - a') (a := a) (a' := a') (b := b)
      (b' := b') (by omega) (by omega)
    rw [if_pos ⟨rfl, rfl, h⟩, ← e]
    push_cast
    rfl
  · have ha := a.isLt
    have hb := b.isLt
    rw [if_neg fun h' => h h'.2.2, SlTwoCrossing.matrix, if_neg, zero_mul, zero_mul]
    simp only [Fin.le_def, Fin.val_rev]
    omega

end Field

end Published3.Links.BraidColours
