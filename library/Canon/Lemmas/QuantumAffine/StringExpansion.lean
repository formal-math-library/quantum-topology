import Canon.Lemmas.QuantumAffine.Expansion
import Canon.Lemmas.QuantumAffine.StringCharacter

/-!
# The expansion of a string for `𝔰𝔩₂`

The q-character of a Kirillov–Reshetikhin module of quantum affine `𝔰𝔩₂` is the chain of its
string, so the expansion of a string at the only node has the monomials of the chain, each once.

## Main statements

* `QuantumGroup.QuantumAffine.IsSl2Expansion.apply_string`.
* `QuantumGroup.QuantumAffine.exists_expansion_start_string`.
-/

open AddMonoidAlgebra

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {q : ℂˣ}

/-- The expansion of the string `Y_b Y_{b q²}` has the coefficient one at both monomials below it,
`Y_b Y_{b q⁴}⁻¹` and `Y_{b q²}⁻¹ Y_{b q⁴}⁻¹`. -/
theorem IsSl2Expansion.apply_string (hq : ¬ IsOfFinOrder q) (b : ℂˣ)
    {L : (Fin 1 × ℂˣ →₀ ℤ) →₀ ℕ}
    (hL : IsSl2Expansion (CartanDatum.typeA 1) q 0
      (Finsupp.single (0, b) 1 + Finsupp.single (0, b * q ^ 2) 1) L) :
    L (Finsupp.single (0, b) 1 + Finsupp.single (0, b * q ^ 4) (-1)) = 1 ∧
      L (Finsupp.single (0, b * q ^ 2) (-1) + Finsupp.single (0, b * q ^ 4) (-1)) = 1 := by
  classical
  set top : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, b) 1 + Finsupp.single (0, b * q ^ 2) 1 with htop
  have hr : qPow (CartanDatum.typeA 1) q 0 = q := by
    simp [qPow, CartanDatum.typeA, CartanDatum.ofSymm]
  have hpart : ∀ m : Fin 1 × ℂˣ →₀ ℤ, nodePart 0 m = m := fun m =>
    Finsupp.ext fun ⟨i, c⟩ => by rw [Fin.eq_zero i]; rfl
  obtain ⟨-, W, hW, ⟨v, hv⟩, T, hχ, rfl⟩ := hL
  have hneq : b ≠ b * q ^ 2 := fun h => hq (isOfFinOrder_iff_pow_eq_one.2
    ⟨2, two_pos, mul_eq_left.1 h.symm⟩)
  have hpoly : nodePolynomial top =
      krPolynomial CartanDatum.slTwo (qPow (CartanDatum.typeA 1) q 0) 0 2 b := by
    rw [htop, nodePolynomial, Finsupp.prod_of_support_subset _ (s := {(0, b), (0, b * q ^ 2)})
      (fun x hx => ?_) _ (fun _ _ => by simp), Finset.prod_pair (by simpa using hneq), krPolynomial,
      Finset.prod_range_succ, Finset.prod_range_one,
      show qPow CartanDatum.slTwo (qPow (CartanDatum.typeA 1) q 0) 0 = q by
        rw [hr]; exact hr]
    · simp [hneq, hneq.symm, Prod.ext_iff]
    · have := Finsupp.support_add hx
      simp only [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.single_apply] at this
      grind
  have hV : IsKirillovReshetikhin CartanDatum.slTwo (qPow (CartanDatum.typeA 1) q 0) W 0 2 b :=
    ⟨W.finite, W.typeOne, hW, v, by
      convert hv using 2 with z
      rw [if_pos (Fin.eq_zero z), hpart, hpoly]⟩
  have hchain := qCharacter_slTwo_string (by rw [hr]; exact hq) hV
  have hsum := hχ.symm.trans hchain
  rw [hr] at hsum
  have key : ∀ n, ((T.sum fun β t => Finsupp.single
      (top - β.sum fun c k => k • aExponent (CartanDatum.typeA 1) q 0 c) t) n : ℤ) =
      (chainSum CartanDatum.slTwo q 0 2 b).coeff n := fun n => by
    rw [← hsum]
    simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single, Nat.cast_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hpart, Finsupp.single_apply, Finsupp.single_apply, show CartanDatum.slTwo =
      CartanDatum.typeA 1 from rfl]
    split_ifs <;> simp
  simp only [← Nat.cast_inj (R := ℤ), key]
  have hA : ∀ c : ℂˣ, aExponent CartanDatum.slTwo q 0 c =
      Finsupp.single (0, c * q⁻¹) 1 + Finsupp.single (0, c * q) 1 := fun c => by
    simp [aExponent, rootExponent, CartanDatum.slTwo, CartanDatum.typeA, CartanDatum.ofSymm]
  have hr' : qPow CartanDatum.slTwo q 0 = q := hr
  simp only [chainSum, chainExponent, rootString, stringExponent, Finset.sum_range_succ,
    Finset.sum_range_zero, hr', hA, zero_add, coeff_add, Finsupp.add_apply, coeff_single,
    Nat.cast_one]
  have e1 : b * q * q⁻¹ = b := mul_inv_cancel_right b q
  have e2 : b * q * q = b * q ^ 2 := by rw [pow_two, mul_assoc]
  have e3 : b * q ^ (2 * 1) * q * q⁻¹ = b * q ^ 2 := by simp
  have e4 : b * q ^ (2 * 1) * q * q = b * q ^ 4 := by
    rw [mul_assoc, mul_assoc, ← pow_two, ← pow_add]
  have e5 : b * q ^ (2 * 0) = b := by simp
  have h24 : b * q ^ 2 ≠ b * q ^ 4 := fun h => hneq (mul_right_cancel (b := q ^ 2)
    (by rw [mul_assoc b (q ^ 2) (q ^ 2), ← pow_add]; exact h))
  have h04 : b ≠ b * q ^ 4 := fun h => hq (isOfFinOrder_iff_pow_eq_one.2
    ⟨4, by norm_num, mul_eq_left.1 h.symm⟩)
  simp only [e5, e1, e2, e3, e4, Finsupp.single_neg]
  set A : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, b) 1 with hA'
  set B : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, b * q ^ 2) 1 with hB'
  set D : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, b * q ^ 4) 1 with hD'
  rw [show A + B - (A + B + (B + D)) + 0 = -B + -D by abel,
    show A + B - (A + B + (B + D)) + (A + B) = A + -D by abel,
    show A + B - (A + B + (B + D)) + (A + B + (B + D)) = A + B by abel]
  have h1 : A + -D ≠ -B + -D := fun h => by
    simpa [hA', hB', hD', Finsupp.single_apply, hneq, hneq.symm, h04, h04.symm] using
      DFunLike.congr_fun h (0, b)
  have h2 : A + -D ≠ A + B := fun h => by
    have := DFunLike.congr_fun h (0, b * q ^ 2)
    simp only [hA', hB', hD', Finsupp.add_apply, Finsupp.neg_apply, Finsupp.single_apply,
      Prod.mk.injEq, true_and, ↓reduceIte, if_neg hneq, if_neg h24.symm] at this
    omega
  have h3 : -B + -D ≠ A + B := fun h => by
    have := DFunLike.congr_fun h (0, b * q ^ 2)
    simp only [hA', hB', hD', Finsupp.add_apply, Finsupp.neg_apply, Finsupp.single_apply,
      Prod.mk.injEq, true_and, ↓reduceIte, if_neg hneq, if_neg h24.symm] at this
    omega
  constructor
  · rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h2]
    rfl
  · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h1.symm, Finsupp.single_eq_of_ne h3]
    rfl

open _root_.QuantumAffine.Algorithm in
/-- The first step of the algorithm from `Y_b Y_{b q²}` exists; after it both lower monomials of
the chain occur once, with full colours, and are left to expand. -/
theorem exists_expansion_start_string (hq : ¬ IsOfFinOrder q) (b : ℂˣ) :
    (∃ S, IsExpansion (CartanDatum.typeA 1) q
      (start (Finsupp.single ((0 : Fin 1), b) 1 + Finsupp.single (0, b * q ^ 2) 1))
      (Finsupp.single (0, b) 1 + Finsupp.single (0, b * q ^ 2) 1) S) ∧
    ∀ S, IsExpansion (CartanDatum.typeA 1) q
      (start (Finsupp.single ((0 : Fin 1), b) 1 + Finsupp.single (0, b * q ^ 2) 1))
      (Finsupp.single (0, b) 1 + Finsupp.single (0, b * q ^ 2) 1) S →
      S.done = {Finsupp.single (0, b) 1 + Finsupp.single (0, b * q ^ 2) 1} ∧
      ∀ n, n = Finsupp.single (0, b) 1 + Finsupp.single (0, b * q ^ 4) (-1) ∨
          n = Finsupp.single (0, b * q ^ 2) (-1) + Finsupp.single (0, b * q ^ 4) (-1) →
        n ∉ S.done ∧ S.s n = 1 ∧ ∀ j, S.c j n = 1 := by
  classical
  set top : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, b) 1 + Finsupp.single (0, b * q ^ 2) 1 with htop
  have hdom : IsDominantAt 0 top := fun c => by
    simp only [htop, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> simp
  obtain ⟨L, hL⟩ := exists_isSl2Expansion (C := CartanDatum.typeA 1) hq hdom
  have hs : (start top : State (Fin 1)).s top = 1 := Finsupp.single_eq_same
  refine ⟨⟨_, fun j _ => Fin.eq_zero j ▸ hdom, by rw [hs]; exact one_ne_zero, fun _ => L,
    fun j _ => Fin.eq_zero j ▸ hL, rfl⟩, fun S hS => ?_⟩
  obtain ⟨-, hm, L', hL', rfl⟩ := hS
  have hd : insert top (start top : State (Fin 1)).done = {top} := by simp [start]
  refine ⟨hd, fun n hn => ?_⟩
  have h := (hL' 0 (by rw [hs]; exact one_pos)).apply_string hq b
  have hne : n ≠ top := fun e => by
    have := congrArg monomialWeight e
    rcases hn with rfl | rfl <;> simp [htop, monomialWeight_single] at this <;>
      simpa using congrFun this 0
  have hLn : L' 0 n = 1 := hn.elim (· ▸ h.1) (· ▸ h.2)
  have hsn : (start top : State (Fin 1)).s n = 0 := Finsupp.single_eq_of_ne hne
  have hc : ∀ j, (start top : State (Fin 1)).newColour L' top j n = 1 := fun j => by
    rw [Fin.eq_zero j]
    simp [State.newColour, hne, start, hLn]
  refine ⟨by simp [State.process, start, hne], ?_, hc⟩
  simp [State.process, hne, hsn, hc]

end QuantumGroup.QuantumAffine
