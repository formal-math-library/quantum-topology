/-
Powers of the elements `K_i` of the restricted quantum group at a root of unity.
-/
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Canon.Lemmas.QuantumGroup.RestrictedRelations

/-!
# The elements `K_i` at a root of unity

In the restricted quantum group at `ζ`, Lusztig's binomial elements satisfy
`(ζ_i ^ (t + 1) - ζ_i ^ (-(t + 1))) [K_i; c choose t + 1] =
  [K_i; c choose t] (ζ_i ^ (c - t) K_i - ζ_i ^ (-(c - t)) K_i⁻¹)` with `ζ_i = ζ ^ d_i`.
Hence, if `ζ_i ^ p = 1`, the product of the `p` elements `ζ_i ^ (-s) K_i - ζ_i ^ s K_i⁻¹`,
`0 ≤ s < p`, vanishes; if moreover `ζ_i` is a primitive `p`-th root of unity of a domain and `p`
is odd, this says that `K_i ^ (2 p) = 1`.
-/

namespace QuantumGroup.RestrictedUq

open Polynomial

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The recursion of the binomial elements with the denominators cleared:
`(ζ_i ^ (t + 1) - ζ_i ^ (-(t + 1))) [K_i; c choose t + 1] =
  [K_i; c choose t] (ζ_i ^ (c - t) K_i - ζ_i ^ (-(c - t)) K_i⁻¹)`, with `ζ_i = ζ ^ d_i`. -/
theorem sub_inv_smul_kBinomial_succ (i : I) (c : ℤ) (t : ℕ) :
    ((((ζ ^ C.d i) ^ ((t : ℤ) + 1) : Bˣ) : B) - (((ζ ^ C.d i) ^ (-((t : ℤ) + 1)) : Bˣ) : B)) •
        kBinomial R B ζ i c (t + 1) =
      kBinomial R B ζ i c t * ((((ζ ^ C.d i) ^ (c - t) : Bˣ) : B) • K R B ζ (R.root i) -
        (((ζ ^ C.d i) ^ (-(c - t)) : Bˣ) : B) • K R B ζ (-R.root i)) := by
  have hgen : ∀ n : ℤ, (genericParameter ℚ ^ C.d i) ^ n = 1 → n = 0 :=
    pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one (C.d_pos i).ne'
  have hv : ((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      ((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹ ≠ 0 := by
    rw [← Units.val_inv_eq_inv_val]
    exact val_sub_val_inv_ne_zero _ hgen
  have hq : qInt (genericParameter ℚ ^ C.d i) ((t : ℤ) + 1) ≠ 0 :=
    qInt_ne_zero _ hgen (by omega)
  have hmem := Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i
    (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne') c
  have h : ((((parameterUnit ^ C.d i) ^ ((t : ℤ) + 1) : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) -
        (((parameterUnit ^ C.d i) ^ (-((t : ℤ) + 1)) : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ)) •
      (⟨kBinom (genericParameter ℚ ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c (t + 1), hmem (t + 1)⟩ :
        Uq.lusztigForm ℤ ℚ R) =
      ⟨kBinom (genericParameter ℚ ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c t, hmem t⟩ *
      ((((parameterUnit ^ C.d i) ^ (c - t) : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) •
        ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i),
          Algebra.subset_adjoin (Or.inr ⟨R.root i, rfl⟩)⟩ -
      (((parameterUnit ^ C.d i) ^ (-(c - t)) : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) •
        ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i),
          Algebra.subset_adjoin (Or.inr ⟨-R.root i, rfl⟩)⟩) := by
    apply Subtype.ext
    change (((((parameterUnit ^ C.d i) ^ ((t : ℤ) + 1) : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) : RatFunc ℚ) -
        ((((parameterUnit ^ C.d i) ^ (-((t : ℤ) + 1)) : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) : RatFunc ℚ)) •
      kBinom (genericParameter ℚ ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c (t + 1) =
      kBinom (genericParameter ℚ ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c t *
      (((((parameterUnit ^ C.d i) ^ (c - t) : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) : RatFunc ℚ) •
        Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i) -
      ((((parameterUnit ^ C.d i) ^ (-(c - t)) : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) : RatFunc ℚ) •
        Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i))
    have e3 : ∀ a : ℤ, ((((parameterUnit ^ C.d i) ^ a : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) : RatFunc ℚ) =
          ((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ a := by
      intro a
      have := coe_unitOfMem_zpow (genericParameter ℚ) (laurentSubalgebra ℤ ℚ)
        genericParameter_mem_laurentSubalgebra genericParameter_inv_mem_laurentSubalgebra
        ((C.d i : ℤ) * a)
      rwa [zpow_mul, zpow_natCast, zpow_mul, zpow_natCast, Units.val_zpow_eq_zpow_val] at this
    have hsub := sub_inv_mul_qInt (genericParameter ℚ ^ C.d i) ((t : ℤ) + 1)
    rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val]
      at hsub
    rw [e3, e3, e3, e3, ← hsub]
    change _ • (kBinom (genericParameter ℚ ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c t *
      ((qInt (genericParameter ℚ ^ C.d i) ((t : ℤ) + 1))⁻¹ •
        kBracket (genericParameter ℚ ^ C.d i)
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) (c - t))) = _
    rw [kBracket, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul]
    have hone : (((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        ((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹) *
          qInt (genericParameter ℚ ^ C.d i) ((t : ℤ) + 1) *
        (qInt (genericParameter ℚ ^ C.d i) ((t : ℤ) + 1))⁻¹ *
        (((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          ((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹)⁻¹ = 1 := by
      rw [mul_assoc _ (qInt _ _), mul_inv_cancel₀ hq, mul_one, mul_inv_cancel₀ hv]
    rw [hone, one_smul]
  have h2 := congrArg (ofLusztigForm R B ζ) h
  rw [ofLusztigForm_smul, map_mul, map_sub (ofLusztigForm R B ζ), ofLusztigForm_smul,
    ofLusztigForm_smul, map_sub (specializationHom B ζ)] at h2
  simp only [← zpow_natCast parameterUnit, ← zpow_mul, map_val_zpow, map_parameterUnit] at h2
  rw [← zpow_natCast ζ (C.d i), ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
  exact h2

/-- `K_i K_i⁻¹ = 1`. -/
theorem K_root_mul_K_neg_root (i : I) : K R B ζ (R.root i) * K R B ζ (-R.root i) = 1 := by
  rw [K_mul_K, add_neg_cancel, K_zero]

/-- `K_i⁻¹ K_i = 1`. -/
theorem K_neg_root_mul_K_root (i : I) : K R B ζ (-R.root i) * K R B ζ (R.root i) = 1 := by
  rw [K_mul_K, neg_add_cancel, K_zero]

/-- The binomial element `[K_i; c choose t]`, multiplied by `K_i ^ t` and by the product of the
`ζ_i ^ s - ζ_i ^ (-s)` with `1 ≤ s ≤ t`, is the product of the `ζ_i ^ (c - s) K_i ^ 2 -
ζ_i ^ (-(c - s))` with `0 ≤ s < t`, a polynomial in `K_i ^ 2`. -/
theorem prod_smul_kBinomial_mul_pow (i : I) (c : ℤ) (t : ℕ) :
    (∏ s ∈ Finset.range t, ((((ζ ^ C.d i) ^ ((s : ℤ) + 1) : Bˣ) : B) -
        (((ζ ^ C.d i) ^ (-((s : ℤ) + 1)) : Bˣ) : B))) •
        (kBinomial R B ζ i c t * K R B ζ (R.root i) ^ t) =
      aeval (K R B ζ (R.root i) ^ 2) (∏ s ∈ Finset.range t,
        (Polynomial.C (((ζ ^ C.d i) ^ (c - s) : Bˣ) : B) * X -
          Polynomial.C (((ζ ^ C.d i) ^ (-(c - s)) : Bˣ) : B))) := by
  induction t with
  | zero =>
    rw [Finset.prod_range_zero, Finset.prod_range_zero, one_smul, pow_zero, mul_one,
      kBinomial_zero, map_one]
  | succ t ih =>
    have hL : aeval (K R B ζ (R.root i) ^ 2)
        (Polynomial.C (((ζ ^ C.d i) ^ (c - t) : Bˣ) : B) * X -
          Polynomial.C (((ζ ^ C.d i) ^ (-(c - t)) : Bˣ) : B)) =
        ((((ζ ^ C.d i) ^ (c - t) : Bˣ) : B) • K R B ζ (R.root i) -
          (((ζ ^ C.d i) ^ (-(c - t)) : Bˣ) : B) • K R B ζ (-R.root i)) * K R B ζ (R.root i) := by
      rw [map_sub, map_mul, aeval_C, aeval_C, aeval_X, sub_mul, smul_mul_assoc, smul_mul_assoc,
        ← pow_two, K_neg_root_mul_K_root, Algebra.smul_def, Algebra.smul_def, mul_one]
    have hcomm : Commute ((((ζ ^ C.d i) ^ (c - t) : Bˣ) : B) • K R B ζ (R.root i) -
        (((ζ ^ C.d i) ^ (-(c - t)) : Bˣ) : B) • K R B ζ (-R.root i))
        (K R B ζ (R.root i) ^ t) := by
      refine Commute.pow_right (Commute.sub_left ?_ ?_) t
      · exact (Commute.refl _).smul_left _
      · exact Commute.smul_left
          ((K_neg_root_mul_K_root R B ζ i).trans (K_root_mul_K_neg_root R B ζ i).symm) _
    rw [Finset.prod_range_succ, Finset.prod_range_succ, map_mul, ← ih, hL, mul_smul,
      ← smul_mul_assoc _ (kBinomial R B ζ i c (t + 1)), sub_inv_smul_kBinomial_succ, pow_succ,
      smul_mul_assoc]
    congr 1
    rw [mul_assoc, ← mul_assoc _ (K R B ζ (R.root i) ^ t), hcomm.eq, mul_assoc, mul_assoc]

/-- For a primitive `n`-th root of unity `ω` of a domain, `X ^ n - 1` is the product of the
`X - ω ^ s` with `0 ≤ s < n`. -/
theorem X_pow_sub_one_eq_prod_range [IsDomain B] {ω : B} {n : ℕ} (hpos : 0 < n)
    (h : IsPrimitiveRoot ω n) :
    (X ^ n - 1 : B[X]) = ∏ s ∈ Finset.range n, (X - Polynomial.C (ω ^ s)) := by
  classical
  have himg : (Finset.range n).image (ω ^ ·) = nthRootsFinset n (1 : B) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
      rw [mem_nthRootsFinset hpos, ← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
    · rw [h.card_nthRootsFinset, Finset.card_image_of_injOn h.injOn_pow, Finset.card_range]
  rw [X_pow_sub_one_eq_prod hpos h, ← himg, Finset.prod_image h.injOn_pow]

/-- At a root of unity the elements `K_i` have finite order: if `ζ_i = ζ ^ d_i` is a primitive
`p`-th root of unity of a domain and `p` is odd, then `K_i ^ (2 p) = 1` in the restricted
quantum group. -/
theorem K_root_pow_eq_one [IsDomain B] (i : I) {p : ℕ} (hodd : Odd p)
    (hζ : IsPrimitiveRoot (ζ ^ C.d i) p) : K R B ζ (R.root i) ^ (2 * p) = 1 := by
  have hpos : 0 < p := hodd.pos
  have h := prod_smul_kBinomial_mul_pow R B ζ i 0 p
  have hzero : (∏ s ∈ Finset.range p, ((((ζ ^ C.d i) ^ ((s : ℤ) + 1) : Bˣ) : B) -
      (((ζ ^ C.d i) ^ (-((s : ℤ) + 1)) : Bˣ) : B))) = 0 := by
    refine Finset.prod_eq_zero (i := p - 1) (Finset.mem_range.mpr (by omega)) ?_
    have e : ((p - 1 : ℕ) : ℤ) + 1 = (p : ℤ) := by omega
    rw [e, zpow_neg, zpow_natCast, hζ.pow_eq_one, inv_one, sub_self]
  have hω : IsPrimitiveRoot (((ζ ^ C.d i) ^ 2 : Bˣ) : B) p :=
    IsPrimitiveRoot.coe_units_iff.mpr (hζ.pow_of_coprime 2 hodd.coprime_two_left)
  have hpoly : (∏ s ∈ Finset.range p,
      (Polynomial.C (((ζ ^ C.d i) ^ ((0 : ℤ) - s) : Bˣ) : B) * X -
        Polynomial.C (((ζ ^ C.d i) ^ (-((0 : ℤ) - s)) : Bˣ) : B))) =
      Polynomial.C ((∏ s ∈ Finset.range p, (ζ ^ C.d i) ^ ((0 : ℤ) - s) : Bˣ) : B) *
        (X ^ p - 1) := by
    rw [X_pow_sub_one_eq_prod_range B hpos hω, Units.coe_prod, map_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [mul_sub, ← C_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 4
    rw [← zpow_natCast ((ζ ^ C.d i) ^ 2) s, ← zpow_natCast (ζ ^ C.d i) 2, ← zpow_mul,
      ← zpow_add]
    congr 1
    push_cast
    ring
  rw [hzero, zero_smul, hpoly, map_mul, aeval_C, map_sub, map_pow, aeval_X, map_one] at h
  have h2 := congrArg (algebraMap B (RestrictedUq R B ζ)
    (((∏ s ∈ Finset.range p, (ζ ^ C.d i) ^ ((0 : ℤ) - s))⁻¹ : Bˣ) : B) * ·) h
  simp only [mul_zero, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at h2
  rw [pow_mul]
  exact (sub_eq_zero.mp h2.symm)

end QuantumGroup.RestrictedUq
