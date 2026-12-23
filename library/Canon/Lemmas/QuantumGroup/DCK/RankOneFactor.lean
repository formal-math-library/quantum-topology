/-
The quantum factorial `[l]!` and the products of the `[K; c]` near a primitive root of unity.
-/
import Canon.Lemmas.QuantumGroup.DCK.BracketPos
import Canon.Lemmas.QuantumGroup.DCK.Central
import Canon.Lemmas.QuantumGroup.KBinomial
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.QNumberRootOfUnity
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.KummerExtension

/-!
# `[l]_i!` and `[l]_i! [K; c choose l]` near `ζ`

At a primitive root of unity `ζ` of odd order `l`, prime to the `d_i`, the factorial `[l]_i!` has
a simple zero, and `[t]_i! [K; c choose t]` is a product of `t` elements `[K; c']` of the form.

## Main results

* `Uq.exists_qFactorial_eq_paramSub_mul`: `[l]_i! = (v - ζ) s` with `s` regular, `s(ζ) ≠ 0`.
* `Uq.exists_kBracketProd`: the product of the `[K; c - j]`, `j < t`, in the form and its class.
* `Uq.kBracketProd_root_of_unity`: at a primitive root of odd order `l` the product of the
  `[K; -j]`, `j < l`, is `(K ^ l - K ^ (-l)) / (v - v⁻¹) ^ l`.
-/

noncomputable section

namespace QuantumGroup

/-- The product of the `[K; c - j]` for `j < t`, in increasing order of `j`. -/
def kBracketProd {k U : Type*} [Field k] [Ring U] [Algebra k U] (v : kˣ) (K K' : U) (c : ℤ)
    (t : ℕ) : U :=
  ((List.range t).map fun j : ℕ => kBracket v K K' (c - (j : ℤ))).prod

/-- The product with one more factor. -/
theorem kBracketProd_succ {k U : Type*} [Field k] [Ring U] [Algebra k U] (v : kˣ) (K K' : U)
    (c : ℤ) (t : ℕ) :
    kBracketProd v K K' c (t + 1) = kBracketProd v K K' c t * kBracket v K K' (c - (t : ℤ)) := by
  rw [kBracketProd, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, kBracketProd]

/-- `[t]! [K; c choose t]` is the product of the brackets. -/
theorem qFactorial_smul_kBinom {k U : Type*} [Field k] [Ring U] [Algebra k U] {v : kˣ}
    (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (K K' : U) (c : ℤ) (t : ℕ) :
    qFactorial v t • kBinom v K K' c t = kBracketProd v K K' c t := by
  induction t with
  | zero => rw [qFactorial_zero, one_smul]; rfl
  | succ t ih =>
    rw [qFactorial_succ, kBracketProd_succ, ← ih, kBinom, mul_smul_comm, smul_smul,
      smul_mul_assoc, mul_assoc, mul_inv_cancel₀ (KBinomial.qInt_ne_zero hv (by omega)),
      mul_one]

/-- **The product over a full period of a primitive root of odd order.** -/
theorem kBracketProd_root_of_unity {k U : Type*} [Field k] [Ring U] [Algebra k U] (v : kˣ)
    {l : ℕ} (hodd : Odd l) (hv : IsPrimitiveRoot (v : k) l) (K : ℤ → U) (h0 : K 0 = 1)
    (hadd : ∀ a b, K (a + b) = K a * K b) :
    kBracketProd v (K 1) (K (-1)) 0 l =
      ((((v : k) - (v : k)⁻¹)⁻¹) ^ l) • (K (l : ℤ) - K (-(l : ℤ))) := by
  let f : Multiplicative ℤ →* U :=
    { toFun := fun a => K a.toAdd, map_one' := h0, map_mul' := fun a b => hadd _ _ }
  let φ : LaurentPolynomial k →ₐ[k] U := AddMonoidAlgebra.lift k U ℤ f
  have hT : ∀ a : ℤ, φ (LaurentPolynomial.T a) = K a := fun a => by
    refine (AddMonoidAlgebra.lift_single f a (1 : k)).trans ?_
    rw [one_smul]
    rfl
  have hl : 0 < l := hodd.pos
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have hω : IsPrimitiveRoot ((v : k) ^ 2) l :=
    hv.pow_of_coprime 2 (Nat.coprime_two_left.2 hodd)
  let ψ : Polynomial k →ₐ[k] LaurentPolynomial k :=
    Polynomial.aeval (LaurentPolynomial.T (2 : ℤ))
  have hid := congrArg ψ (X_pow_sub_C_eq_prod hω hl (α := 1) (a := 1) (one_pow l))
  simp only [map_sub, map_pow, map_prod, Polynomial.aeval_X, Polynomial.aeval_C, map_one,
    mul_one, ψ, LaurentPolynomial.T_pow, ← pow_mul] at hid
  simp only [← map_pow] at hid
  have hconst : ∏ j ∈ Finset.range l, ((v : k) ^ (-(j : ℤ))) = 1 := by
    obtain ⟨m, hm⟩ := hodd
    have hsum : ∏ j ∈ Finset.range l, ((v : k) ^ (j : ℕ)) = 1 := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]
      obtain ⟨e, he⟩ : l ∣ l * (l - 1) / 2 := ⟨m, by
        rw [hm, Nat.add_sub_cancel, mul_comm 2 m, ← mul_assoc]
        omega⟩
      rw [he, pow_mul, hv.pow_eq_one, one_pow]
    rw [Finset.prod_congr rfl fun j _ => by rw [zpow_neg, zpow_natCast], Finset.prod_inv_distrib,
      hsum, inv_one]
  have key : ∏ j ∈ Finset.range l,
      (((v : k) ^ (-(j : ℤ))) • LaurentPolynomial.T (1 : ℤ) -
        ((v : k) ^ (j : ℤ)) • LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial k) =
      LaurentPolynomial.T (l : ℤ) - LaurentPolynomial.T (-(l : ℤ)) := by
    have e : ∀ j ∈ Finset.range l,
        (((v : k) ^ (-(j : ℤ))) • LaurentPolynomial.T (1 : ℤ) -
          ((v : k) ^ (j : ℤ)) • LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial k) =
        (algebraMap k (LaurentPolynomial k) ((v : k) ^ (-(j : ℤ))) * LaurentPolynomial.T (-1)) *
          (LaurentPolynomial.T (2 : ℤ) - algebraMap k (LaurentPolynomial k) ((v : k) ^ (2 * j))) :=
      fun j _ => by
        rw [mul_sub, mul_assoc, ← LaurentPolynomial.T_add, Algebra.smul_def, Algebra.smul_def,
          mul_right_comm, ← map_mul, zpow_neg, zpow_natCast, pow_mul', sq,
          inv_mul_cancel_left₀ (pow_ne_zero _ hv0)]
        norm_num
    rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← map_prod,
      hconst, map_one, one_mul, Finset.prod_const, Finset.card_range, LaurentPolynomial.T_pow,
      ← hid, mul_sub, mul_one, ← LaurentPolynomial.T_add]
    congr 2 <;> ring
  have hmain : kBracketProd v (K 1) (K (-1)) 0 l =
      φ (∏ j ∈ Finset.range l, ((((v : k) - (v : k)⁻¹)⁻¹) •
        (((v : k) ^ (-(j : ℤ))) • LaurentPolynomial.T (1 : ℤ) -
          ((v : k) ^ (j : ℤ)) • LaurentPolynomial.T (-1 : ℤ)) : LaurentPolynomial k)) := by
    have h : ∀ t : ℕ, kBracketProd v (K 1) (K (-1)) 0 t =
        φ (∏ j ∈ Finset.range t, ((((v : k) - (v : k)⁻¹)⁻¹) •
          (((v : k) ^ (-(j : ℤ))) • LaurentPolynomial.T (1 : ℤ) -
            ((v : k) ^ (j : ℤ)) • LaurentPolynomial.T (-1 : ℤ)) : LaurentPolynomial k)) := by
      intro t
      induction t with
      | zero => rw [Finset.prod_range_zero, map_one]; rfl
      | succ t ih =>
        rw [Finset.prod_range_succ, map_mul, ← ih, kBracketProd_succ, kBracket, zero_sub,
          neg_neg, map_smul, map_sub, map_smul, map_smul, hT, hT]
    exact h l
  rw [hmain, Finset.prod_smul, key, map_smul, map_sub, hT, hT, Finset.prod_const,
    Finset.card_range]

namespace Uq

variable {I : Type*} {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}

/-- A power of the parameter in the regular functions, in `k(v)` and at `ζ`. -/
theorem map_regularAtParameter_pow (ζ : kˣ) (d : ℕ) :
    Units.map ((algebraMap (regularAt k (ζ : k)) (RatFunc k) : regularAt k (ζ : k) →+* RatFunc k) :
        regularAt k (ζ : k) →* RatFunc k) (regularAtParameter ζ ^ d) = genericParameter k ^ d ∧
      Units.map ((evalAt k (ζ : k) : regularAt k (ζ : k) →+* k) : regularAt k (ζ : k) →* k)
        (regularAtParameter ζ ^ d) = ζ ^ d := by
  rw [map_pow, map_pow, map_regularAtParameter, eval_regularAtParameter]
  exact ⟨rfl, rfl⟩

/-- The quantum factorials of the parameter are regular, with the factorials at `ζ` as values. -/
theorem exists_regularAt_qFactorial (ζ : kˣ) (d n : ℕ) :
    ∃ s : regularAt k (ζ : k), (s : RatFunc k) = qFactorial (genericParameter k ^ d) n ∧
      evalAt k (ζ : k) s = qFactorial (ζ ^ d) n := by
  refine ⟨qFactorial (regularAtParameter ζ ^ d) n, ?_, ?_⟩
  · rw [← (map_regularAtParameter_pow ζ d).1, ← map_qFactorial]
    rfl
  · rw [← (map_regularAtParameter_pow ζ d).2, ← map_qFactorial]
    rfl

/-- `1 / (v_i - v_i⁻¹)` as a regular function, with its value. -/
theorem exists_regularAt_inv_sub_inv (hgood : IsGoodValue C ζ) (i : I) :
    ∃ s : regularAt k (ζ : k),
      (s : RatFunc k) = (((genericParameter k ^ C.d i : (RatFunc k)ˣ) : RatFunc k) -
        ((genericParameter k ^ C.d i : (RatFunc k)ˣ) : RatFunc k)⁻¹)⁻¹ ∧
      evalAt k (ζ : k) s = (((ζ ^ C.d i : kˣ) : k) - ((ζ ^ C.d i : kˣ) : k)⁻¹)⁻¹ := by
  obtain ⟨a, ha, ha'⟩ := exists_regularAt_zpow_d ζ (C.d i) 1
  obtain ⟨b, hb, hb'⟩ := exists_regularAt_zpow_d ζ (C.d i) (-1)
  rw [zpow_one] at ha ha'
  rw [zpow_neg_one, Units.val_inv_eq_inv_val] at hb hb'
  have hne : evalAt k (ζ : k) (a - b) ≠ 0 := by
    rw [map_sub, ha', hb', ← Units.val_inv_eq_inv_val]
    exact hgood.sub_inv_ne_zero i
  obtain ⟨t, ht, ht'⟩ := exists_regularAt_inv _ hne
  rw [map_sub, ha', hb'] at ht'
  rw [AddSubgroupClass.coe_sub, ha, hb] at ht
  exact ⟨t, ht, ht'⟩

/-- **`[K_i; c - j]`, `j < t`: their product in the form, with its class.** -/
theorem exists_kBracketProd (hgood : IsGoodValue C ζ) (i : I) (c : ℤ) (t : ℕ) :
    ∃ P : dckLocalForm k C ζ,
      (P : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
        kBracketProd (genericParameter k ^ C.d i)
          (K (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) (Finsupp.single i 1))
          (K (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) (Finsupp.single i (-1)))
          c t ∧
      dckLocalMk k C ζ P = kBracketProd (ζ ^ C.d i)
          (deConciniKacSpecialization.K k C ζ (Finsupp.single i 1))
          (deConciniKacSpecialization.K k C ζ (Finsupp.single i (-1)))
          c t := by
  induction t with
  | zero => exact ⟨1, rfl, map_one _⟩
  | succ t ih =>
    obtain ⟨P, hP, hP'⟩ := ih
    obtain ⟨u, hu, hu'⟩ := exists_regularAt_inv_sub_inv hgood i
    obtain ⟨a, ha, ha'⟩ := exists_regularAt_zpow_d ζ (C.d i) (c - t)
    obtain ⟨b, hb, hb'⟩ := exists_regularAt_zpow_d ζ (C.d i) (-(c - t))
    rw [Units.val_zpow_eq_zpow_val] at ha ha' hb hb'
    refine ⟨P * localSMul u (localSMul a (localK C ζ (Finsupp.single i 1)) -
      localSMul b (localK C ζ (Finsupp.single i (-1)))), ?_, ?_⟩
    · rw [kBracketProd_succ, ← hP, MulMemClass.coe_mul, coe_localSMul, AddSubgroupClass.coe_sub,
        coe_localSMul, coe_localSMul, coe_localK, coe_localK, hu, ha, hb, kBracket]
    · rw [kBracketProd_succ, ← hP', map_mul, dckLocalMk_localSMul, map_sub, dckLocalMk_localSMul,
        dckLocalMk_localSMul, dckLocalMk_localK, dckLocalMk_localK, hu', ha', hb', kBracket]

variable [Finite I] [CharZero k] {l : ℕ} (hl : 1 < l) (hd : ∀ i, l.Coprime (C.d i))
  (hodd : Odd l) (hζ : IsPrimitiveRoot (ζ : k) l) (hgood : IsGoodValue C ζ)

include hd hζ in
omit [Finite I] [CharZero k] in
/-- `ζ_i` is a primitive root of order `l`. -/
theorem isPrimitiveRoot_val_pow_d (i : I) : IsPrimitiveRoot ((ζ ^ C.d i : kˣ) : k) l := by
  rw [Units.val_pow_eq_pow_val]
  exact hζ.pow_of_coprime _ (hd i).symm

include hl hd hodd hζ hgood in
omit [Finite I] in
/-- **`[l]_i!` has a simple zero at `ζ`.** -/
theorem exists_qFactorial_eq_paramSub_mul (i : I) :
    ∃ s : regularAt k (ζ : k),
      qFactorial (genericParameter k ^ C.d i) l = paramSub ζ * (s : RatFunc k) ∧
      evalAt k (ζ : k) s ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have hpow : ζ ^ ((C.d i : ℤ) * (m + 1 : ℕ)) = 1 := by
    rw [mul_comm, zpow_mul, zpow_natCast, zpow_natCast,
      (IsPrimitiveRoot.coe_units_iff.1 hζ).pow_eq_one, one_pow]
  obtain ⟨s₁, h₁, e₁⟩ := exists_regularAt_one_sub_zpow hpow
  obtain ⟨s₂, h₂, e₂⟩ := exists_regularAt_one_sub_zpow
    (ζ := ζ) (n := -((C.d i : ℤ) * (m + 1 : ℕ))) (by rw [zpow_neg, hpow, inv_one])
  obtain ⟨u, hu, hu'⟩ := exists_regularAt_inv_sub_inv hgood i
  obtain ⟨f, hf, hf'⟩ := exists_regularAt_qFactorial ζ (C.d i) m
  set V : (RatFunc k)ˣ := genericParameter k ^ C.d i with hV
  have hne : ((V : RatFunc k) - (V : RatFunc k)⁻¹) ≠ 0 := fun h => by
    have := congrArg (evalAt k (ζ : k)) (show u = 0 from Subtype.ext (by
      rw [hu, h, inv_zero]; rfl))
    rw [hu', map_zero, inv_eq_zero, ← Units.val_inv_eq_inv_val] at this
    exact hgood.sub_inv_ne_zero i this
  refine ⟨f * (u * (s₂ - s₁)), ?_, ?_⟩
  · have hz : ∀ n : ℤ, ((genericParameter k ^ ((C.d i : ℤ) * n) : (RatFunc k)ˣ) : RatFunc k) =
        ((V ^ n : (RatFunc k)ˣ) : RatFunc k) := fun n => by
      rw [hV, zpow_mul, zpow_natCast]
    have hq : qInt V ((m : ℤ) + 1) =
        ((V : RatFunc k) - (V : RatFunc k)⁻¹)⁻¹ * (paramSub ζ * (s₂ - s₁ : RatFunc k)) := by
      rw [eq_inv_mul_iff_mul_eq₀ hne, ← Units.val_inv_eq_inv_val, sub_inv_mul_qInt, mul_sub,
        ← h₁, ← h₂, ← mul_neg, hz, hz]
      push_cast
      ring
    rw [qFactorial_succ, hq, MulMemClass.coe_mul, MulMemClass.coe_mul, AddSubgroupClass.coe_sub,
      hf, hu]
    ring
  · rw [map_mul, map_mul, map_sub, hf', hu', e₁, e₂]
    refine mul_ne_zero (qFactorial_ne_zero_of_isPrimitiveRoot _ hodd
      (IsPrimitiveRoot.coe_units_iff.1 (isPrimitiveRoot_val_pow_d hd hζ i)) (Nat.lt_succ_self m))
      (mul_ne_zero (inv_ne_zero ?_) ?_)
    · rw [← Units.val_inv_eq_inv_val]
      exact hgood.sub_inv_ne_zero i
    · rw [Int.cast_neg, neg_neg, neg_mul, sub_neg_eq_add, ← add_mul]
      refine mul_ne_zero ?_ (Units.ne_zero _)
      rw [← Int.cast_add, Int.cast_ne_zero]
      have := C.d_pos i
      positivity

end Uq

end QuantumGroup
