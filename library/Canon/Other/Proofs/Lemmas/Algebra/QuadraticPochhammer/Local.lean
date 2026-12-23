import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Quadratic exponents near a root of unity

Let `u = ω (1 + ε)` be a unit of a complex algebra with `ω` a root of unity and let `Q` be a
polynomial of degree at most two on integer vectors with `d i * c ∣ Q (x + c eᵢ) - Q x`. The
linear functional `X ^ x ↦ u ^ Q x` sends multiples of
`∏ᵢ ∏_{j < n i} (1 - u ^ (d i * (m i + j)) Xᵢ)`
to multiples of `ε ^ ⌈e/2⌉`, with `e = ∑ᵢ ⌊n i / orderOf (ω ^ d i)⌋`: every block of
`orderOf (ω ^ d i)` consecutive factors is `1 - Xᵢ ^ orderOf (ω ^ d i)` up to a multiple of `ε`,
and the iterated differences of total order `l` of a polynomial of degree below `l` vanish.

## Main definitions

* `Canon.QuadraticPochhammer.IsExponent`: the hypotheses on `Q`.
* `Canon.QuadraticPochhammer.functional`: the linear functional.

## Main statements

* `Canon.QuadraticPochhammer.dvd_functional_prod`: the divisibility by powers of `ε`.
-/

open Finset

namespace Canon.QuadraticPochhammer

variable {σ : Type*}

/-- `Q` is a polynomial of degree at most two on integer vectors and changes by a multiple of
`d i * c` when `c` is added to the `i`-th coordinate. -/
structure IsExponent [DecidableEq σ] (d : σ → ℕ) (Q : (σ → ℤ) → ℤ) : Prop where
  exists_polynomial : ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ 2 ∧
    ∀ x, MvPolynomial.eval (fun i ↦ (x i : ℂ)) P = Q x
  dvd_shift : ∀ (x : σ → ℤ) (i : σ) (c : ℤ), (d i : ℤ) * c ∣ Q (x + Pi.single i c) - Q x

theorem IsExponent.dvd_sub [Fintype σ] [DecidableEq σ] {d : σ → ℕ} {Q : (σ → ℤ) → ℤ}
    (hQ : IsExponent d Q) {k : ℕ} (x z : σ → ℤ) (hz : ∀ i, (k : ℤ) ∣ (d i : ℤ) * z i) :
    (k : ℤ) ∣ Q (x + z) - Q x := by
  have h : ∀ s : Finset σ, (k : ℤ) ∣ Q (x + ∑ i ∈ s, Pi.single i (z i)) - Q x := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [sum_insert hi, add_comm (Pi.single i (z i) : σ → ℤ), ← add_assoc]
      have h1 := (hz i).trans (hQ.dvd_shift (x + ∑ j ∈ s, Pi.single j (z j)) i (z i))
      simpa using dvd_add h1 ih
  simpa [Finset.univ_sum_single] using h univ

/-- The linear functional `X ^ x ↦ q ^ Q x`. -/
noncomputable def functional {R : Type*} [CommRing R] (q : Rˣ) (Q : (σ → ℤ) → ℤ) :
    MvPolynomial σ R →ₗ[R] R :=
  (MvPolynomial.basisMonomials σ R).constr R fun x ↦ ((q ^ Q (fun i ↦ (x i : ℤ)) : Rˣ) : R)

section Functional

variable {R : Type*} [CommRing R] (q : Rˣ) (Q : (σ → ℤ) → ℤ)

theorem functional_monomial (x : σ →₀ ℕ) (r : R) :
    functional q Q (MvPolynomial.monomial x r) =
      r * ((q ^ Q (fun i ↦ (x i : ℤ)) : Rˣ) : R) := by
  have h : functional q Q (MvPolynomial.monomial x 1) =
      ((q ^ Q (fun i ↦ (x i : ℤ)) : Rˣ) : R) := by
    rw [functional, ← (MvPolynomial.basisMonomials σ R).constr_basis R
      (fun x ↦ ((q ^ Q (fun i ↦ (x i : ℤ)) : Rˣ) : R)) x, MvPolynomial.coe_basisMonomials]
  rw [← smul_eq_mul, ← h, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

theorem functional_C_mul (r : R) (p : MvPolynomial σ R) :
    functional q Q (MvPolynomial.C r * p) = r * functional q Q p := by
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

theorem map_functional {S : Type*} [CommRing S] (f : R →+* S) (p : MvPolynomial σ R) :
    f (functional q Q p) = functional (Units.map f.toMonoidHom q) Q (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, map_add, map_add, hp, hr]
  | monomial x r =>
    rw [functional_monomial, MvPolynomial.map_monomial, functional_monomial, map_mul,
      ← map_zpow]
    rfl

end Functional

/-- An affine substitution does not increase the total degree. -/
theorem totalDegree_aeval_affine_le [Fintype σ] (a b : σ → ℂ) (P : MvPolynomial σ ℂ) :
    (MvPolynomial.aeval (fun i ↦ MvPolynomial.C (a i) * MvPolynomial.X i + MvPolynomial.C (b i))
      P : MvPolynomial σ ℂ).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [show algebraMap ℂ (MvPolynomial σ ℂ) = MvPolynomial.C from rfl,
    MvPolynomial.totalDegree_C, zero_add]
  refine ((MvPolynomial.totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ ↦ ?_)).trans
    (MvPolynomial.le_totalDegree hs)
  refine (MvPolynomial.totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ ?_).trans_eq (mul_one _))
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

/-- The alternating binomial sum of a polynomial of degree below the order vanishes. -/
theorem sum_choose_eval_eq_zero [Fintype σ] [DecidableEq σ] (l : σ → ℕ) (P : MvPolynomial σ ℂ)
    (hP : P.totalDegree < ∑ i, l i) :
    ∑ x ∈ Fintype.piFinset (fun i ↦ range (l i + 1)),
      (∏ i, (-1 : ℂ) ^ x i * ((l i).choose (x i) : ℂ)) *
        MvPolynomial.eval (fun i ↦ (x i : ℂ)) P = 0 := by
  have one : ∀ n s : ℕ, s < n →
      ∑ r ∈ range (n + 1), (-1 : ℂ) ^ r * (n.choose r : ℂ) * (r : ℂ) ^ s = 0 := fun n s hs ↦ by
    have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℂ) hs) 0
    rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply] at h
    calc _ = (-1 : ℂ) ^ n * ∑ r ∈ range (n + 1),
          ((-1 : ℤ) ^ (n - r) * n.choose r) • (0 + r • (1 : ℂ)) ^ s := by
          rw [mul_sum]
          refine sum_congr rfl fun r hr ↦ ?_
          have hr' : r ≤ n := by simpa [Nat.lt_succ_iff] using hr
          rw [zero_add, nsmul_one, zsmul_eq_mul]
          push_cast
          have hs : (-1 : ℂ) ^ n * (-1) ^ (n - r) = (-1) ^ r := by
            conv_lhs => arg 1; rw [show n = (n - r) + r by omega]
            rw [pow_add, mul_right_comm, ← mul_pow]
            simp
          linear_combination ((n.choose r : ℂ) * (r : ℂ) ^ s) * hs.symm
      _ = 0 := by rw [h, mul_zero]
  simp only [MvPolynomial.eval_eq', mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun s hs ↦ ?_
  obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt (s := (univ : Finset σ)) (f := fun i ↦ s i) (g := l)
    (lt_of_le_of_lt (le_trans (le_of_eq (Finsupp.sum_fintype s (fun _ e ↦ e) (fun _ ↦ rfl)).symm)
      (MvPolynomial.le_totalDegree hs)) hP)
  calc _ = P.coeff s * ∑ x ∈ Fintype.piFinset (fun i ↦ range (l i + 1)),
        ∏ i, (-1 : ℂ) ^ x i * ((l i).choose (x i) : ℂ) * (x i : ℂ) ^ s i := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [prod_mul_distrib (f := fun i ↦ (-1 : ℂ) ^ x i * ((l i).choose (x i) : ℂ))]
        ring
    _ = 0 := by
        rw [← prod_univ_sum (fun i ↦ range (l i + 1))
          (fun i r ↦ (-1 : ℂ) ^ r * ((l i).choose r : ℂ) * (r : ℂ) ^ s i),
          prod_eq_zero (mem_univ i) (one _ _ hi), mul_zero]

/-- The alternating binomial sum of powers of a unipotent element with quadratic exponents. -/
theorem dvd_sum_unipotent [Fintype σ] [DecidableEq σ] {S : Type*} [CommRing S] [Algebra ℂ S]
    (w : Sˣ) (ε : S) (hw : ε ∣ (w : S) - 1) (G : (σ → ℕ) → ℤ) (P : MvPolynomial σ ℂ)
    (hP : P.totalDegree ≤ 2) (hG : ∀ x, MvPolynomial.eval (fun i ↦ (x i : ℂ)) P = G x)
    (l : σ → ℕ) (t : ℕ) (ht : 2 * t ≤ (∑ i, l i) + 1) :
    ε ^ t ∣ ∑ x ∈ Fintype.piFinset (fun i ↦ range (l i + 1)),
      (∏ i, (-1 : S) ^ x i * ((l i).choose (x i) : S)) * ((w ^ G x : Sˣ) : S) := by
  set B := Fintype.piFinset (fun i ↦ range (l i + 1)) with hB
  set S₀ : ℕ := ∑ x ∈ B, (G x).natAbs with hS₀
  have hnn : ∀ x ∈ B, 0 ≤ G x + S₀ := fun x hx ↦ by
    have h := single_le_sum_of_canonicallyOrdered (f := fun y ↦ (G y).natAbs) hx
    simp only [← hS₀] at h
    omega
  set δ : S := (w : S) - 1 with hδ
  have hpow : ∀ x ∈ B, ((w ^ G x : Sˣ) : S) =
      ((w ^ (-(S₀ : ℤ)) : Sˣ) : S) * (1 + δ) ^ (G x + S₀).toNat := fun x hx ↦ by
    rw [hδ, add_sub_cancel, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      Int.toNat_of_nonneg (hnn x hx), ← zpow_add]
    congr 2
    ring
  have htail : ∀ M : ℕ, δ ^ t ∣ (1 + δ) ^ M - ∑ j ∈ range t, δ ^ j * (M.choose j : S) := fun M ↦ by
    have h : (1 + δ) ^ M = ∑ j ∈ range (t + (M + 1)), δ ^ j * (M.choose j : S) := by
      rw [add_comm 1 δ, add_pow]
      simp only [one_pow, mul_one]
      refine sum_subset (range_mono (by omega)) fun j _ hj ↦ ?_
      rw [mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    rw [h, sum_range_add, add_sub_cancel_left]
    exact dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (pow_dvd_pow δ (by omega)) _
  have hdiff : ∀ j ∈ range t, ∑ x ∈ B, (∏ i, (-1 : S) ^ x i * ((l i).choose (x i) : S)) *
      (((G x + S₀).toNat.choose j : ℕ) : S) = 0 := fun j hj ↦ by
    set P' : MvPolynomial σ ℂ := MvPolynomial.C ((j.factorial : ℂ)⁻¹) *
      ∏ r ∈ range j, (P + MvPolynomial.C ((S₀ : ℂ) - r)) with hP'
    have hdeg : P'.totalDegree < ∑ i, l i := by
      rw [mem_range] at hj
      refine lt_of_le_of_lt ((MvPolynomial.totalDegree_mul _ _).trans ?_)
        (show j * 2 < ∑ i, l i by omega)
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans
        ((sum_le_sum fun r _ ↦ (MvPolynomial.totalDegree_add _ _).trans
          (max_le hP ((MvPolynomial.totalDegree_C _).le.trans (Nat.zero_le _)))).trans ?_)
      simp
    have hev : ∀ x ∈ B, MvPolynomial.eval (fun i ↦ (x i : ℂ)) P' =
        ((G x + S₀).toNat.choose j : ℂ) := fun x hx ↦ by
      have hc : (((G x + S₀).toNat : ℕ) : ℂ) = (G x : ℂ) + S₀ := by
        have := congrArg (fun z : ℤ ↦ (z : ℂ)) (Int.toNat_of_nonneg (hnn x hx))
        push_cast at this
        exact this
      rw [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range, hc, hP']
      simp only [map_mul, MvPolynomial.eval_C, map_prod, map_add, hG, div_eq_inv_mul]
      refine congrArg _ (prod_congr rfl fun r _ ↦ ?_)
      ring
    have hC : ∑ x ∈ B, (∏ i, (-1 : ℂ) ^ x i * ((l i).choose (x i) : ℂ)) *
        ((G x + S₀).toNat.choose j : ℂ) = 0 := by
      rw [← sum_choose_eval_eq_zero l P' hdeg]
      exact sum_congr rfl fun x hx ↦ by rw [hev x hx]
    simpa [map_prod] using congrArg (algebraMap ℂ S) hC
  have key : δ ^ t ∣ ∑ x ∈ B,
      (∏ i, (-1 : S) ^ x i * ((l i).choose (x i) : S)) * (1 + δ) ^ (G x + S₀).toNat := by
    have hmain : ∑ x ∈ B, (∏ i, (-1 : S) ^ x i * ((l i).choose (x i) : S)) *
        ∑ j ∈ range t, δ ^ j * ((G x + S₀).toNat.choose j : S) = 0 := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun j hj ↦ ?_
      rw [← mul_zero (δ ^ j), ← hdiff j hj, mul_sum]
      exact sum_congr rfl fun x _ ↦ by ring
    rw [← sub_zero (∑ x ∈ B, _), ← hmain, ← sum_sub_distrib]
    exact dvd_sum fun x _ ↦ by
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (htail _) _
  refine (pow_dvd_pow_of_dvd hw t).trans ?_
  refine (key.mul_left ((w ^ (-(S₀ : ℤ)) : Sˣ) : S)).trans (dvd_of_eq ?_)
  rw [mul_sum]
  exact sum_congr rfl fun x hx ↦ by rw [hpow x hx]; ring

section Local

variable {S : Type*} [CommRing S] [Algebra ℂ S] {k : ℕ} {ω : ℂ} (hk : 0 < k)
  (hω : IsPrimitiveRoot ω k) {ε : S} {u : Sˣ} (hu : (u : S) = algebraMap ℂ S ω * (1 + ε))

include hk hω hu

/-- A block of `orderOf (ω ^ d)` consecutive factors in the variable `X i` is
`1 - X i ^ orderOf (ω ^ d)` up to a multiple of `ε`. -/
theorem exists_block (i : σ) (d : ℕ) (m : ℤ) :
    ∃ g : MvPolynomial σ S, ∏ j ∈ range (orderOf (ω ^ d)),
        (1 - MvPolynomial.C ((u ^ ((d : ℤ) * (m + (j : ℤ))) : Sˣ) : S) * MvPolynomial.X i) =
      1 - MvPolynomial.X i ^ orderOf (ω ^ d) + MvPolynomial.C ε * g := by
  set ξ : ℂ := ω ^ d with hξ
  set K := orderOf ξ
  have hK : 0 < K := by
    refine orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, ?_⟩)
    rw [hξ, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hξ0 : ξ ≠ 0 := pow_ne_zero d (hω.ne_zero hk.ne')
  have hC : ∏ j ∈ range K, (1 - Polynomial.C (ξ ^ (m + (j : ℤ))) * Polynomial.X) =
      (1 - Polynomial.X ^ K : Polynomial ℂ) := by
    refine Polynomial.funext fun x ↦ ?_
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    rcases eq_or_ne x 0 with rfl | hx
    · simp [zero_pow hK.ne']
    have hα : (ξ ^ m) ^ K = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
        one_zpow]
    have h := congrArg (Polynomial.eval x⁻¹)
      (X_pow_sub_C_eq_prod (IsPrimitiveRoot.orderOf ξ) hK hα)
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at h
    calc ∏ j ∈ range K, (1 - ξ ^ (m + (j : ℤ)) * x)
        = ∏ j ∈ range K, x * (x⁻¹ - ξ ^ j * ξ ^ m) := prod_congr rfl fun j _ ↦ by
          rw [zpow_add₀ hξ0, zpow_natCast, mul_sub, mul_inv_cancel₀ hx]
          ring
      _ = x ^ K * (x⁻¹ ^ K - 1) := by rw [prod_mul_distrib, prod_const, card_range, h]
      _ = 1 - x ^ K := by rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hx, one_pow]
  set φ := Ideal.Quotient.mk (Ideal.span {ε}) with hφ
  have hε : φ ε = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ε)
  set ω' : ℂˣ := Units.mk0 ω (hω.ne_zero hk.ne')
  have hu' : Units.map φ.toMonoidHom u =
      Units.map (φ.comp (algebraMap ℂ S)).toMonoidHom ω' := by
    ext
    simp [hu, hε, ω']
  have hpow : ∀ j : ℕ, φ ((u ^ ((d : ℤ) * (m + (j : ℤ))) : Sˣ) : S) =
      φ (algebraMap ℂ S (ξ ^ (m + (j : ℤ)))) := fun j ↦ by
    calc _ = ((Units.map φ.toMonoidHom u ^ ((d : ℤ) * (m + (j : ℤ))) : _) :
          S ⧸ Ideal.span {ε}) := by
          rw [← map_zpow]
          rfl
      _ = _ := by
          rw [hu', ← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val, hξ, ← zpow_natCast ω d,
            ← zpow_mul]
          rfl
  have hdvd : MvPolynomial.C ε ∣ ∏ j ∈ range K, (1 - MvPolynomial.C
        ((u ^ ((d : ℤ) * (m + (j : ℤ))) : Sˣ) : S) * MvPolynomial.X i) -
      (1 - MvPolynomial.X i ^ K) := by
    rw [MvPolynomial.C_dvd_iff_dvd_coeff]
    intro s
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← MvPolynomial.coeff_map,
      map_sub]
    have h := congrArg (Polynomial.eval₂
      (MvPolynomial.C.comp (φ.comp (algebraMap ℂ S))) (MvPolynomial.X i)) hC
    simp only [Polynomial.eval₂_finsetProd, Polynomial.eval₂_sub, Polynomial.eval₂_one,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_pow,
      RingHom.comp_apply] at h
    simp only [map_prod, map_sub, map_one, map_mul, map_pow, MvPolynomial.map_C,
      MvPolynomial.map_X, hpow, ← hφ, h, sub_self, MvPolynomial.coeff_zero]
  obtain ⟨g, hg⟩ := hdvd
  exact ⟨g, by rw [← hg, add_sub_cancel]⟩

/-- The values of the functional on multiples of products of binomials. -/
theorem dvd_functional_binomials [Fintype σ] [DecidableEq σ] {d : σ → ℕ} {Q : (σ → ℤ) → ℤ}
    (hQ : IsExponent d Q) (l : σ → ℕ) (p : MvPolynomial σ S) :
    ε ^ (((∑ i, l i) + 1) / 2) ∣ functional u Q
      ((∏ i, (1 - MvPolynomial.X i ^ orderOf (ω ^ d i)) ^ l i) * p) := by
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr => rw [mul_add, map_add]; exact dvd_add hp hr
  | monomial y r =>
    set K : σ → ℕ := fun i ↦ orderOf (ω ^ d i) with hK
    obtain ⟨P, hPdeg, hPeval⟩ := hQ.exists_polynomial
    set y' : σ → ℤ := fun i ↦ (y i : ℤ) with hy'
    have hdiv : ∀ x : σ → ℕ,
        (k : ℤ) ∣ Q (y' + fun i ↦ (K i : ℤ) * x i) - Q y' := fun x ↦ by
      refine hQ.dvd_sub y' _ fun i ↦ ?_
      rw [← mul_assoc, ← Nat.cast_mul]
      refine dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (hω.dvd_of_pow_eq_one _ ?_)) _
      rw [pow_mul, hK, pow_orderOf_eq_one]
    choose G hG using hdiv
    set P' : MvPolynomial σ ℂ := MvPolynomial.C (k : ℂ)⁻¹ *
      (MvPolynomial.aeval (fun i ↦ MvPolynomial.C (K i : ℂ) * MvPolynomial.X i +
        MvPolynomial.C (y' i : ℂ)) P - MvPolynomial.C (Q y' : ℂ)) with hP'
    have hP'deg : P'.totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_
          ((MvPolynomial.totalDegree_C _).le.trans (Nat.zero_le _)))
      exact (totalDegree_aeval_affine_le _ _ P).trans hPdeg
    have hP'eval : ∀ x : σ → ℕ, MvPolynomial.eval (fun i ↦ (x i : ℂ)) P' = (G x : ℂ) := fun x ↦ by
      have h := congrArg (fun z : ℤ ↦ (z : ℂ)) (hG x)
      push_cast at h
      rw [← hPeval] at h
      rw [hP', map_mul, MvPolynomial.eval_C, map_sub, MvPolynomial.eval_C,
        MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, ← MvPolynomial.eval_assoc, ← hPeval y']
      have hfun : (MvPolynomial.eval (fun i ↦ (x i : ℂ)) ∘ fun i ↦
          MvPolynomial.C (K i : ℂ) * MvPolynomial.X i + MvPolynomial.C (y' i : ℂ)) =
          fun i ↦ (((y' + fun i ↦ (K i : ℤ) * x i) i : ℤ) : ℂ) := by
        funext i
        simp [add_comm]
      rw [hfun, hPeval, hPeval, inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.2 hk.ne')]
      rw [hPeval] at h
      exact h
    have hw : ε ∣ ((u ^ k : Sˣ) : S) - 1 := by
      rw [Units.val_pow_eq_pow_val, hu, mul_pow, ← map_pow, hω.pow_eq_one, map_one, one_mul]
      simpa using sub_dvd_pow_sub_pow (1 + ε) 1 k
    refine (dvd_mul_of_dvd_right (dvd_sum_unipotent (u ^ k) ε hw G P' hP'deg hP'eval l
      (((∑ i, l i) + 1) / 2) (by omega)) (r * ((u ^ Q y' : Sˣ) : S))).trans (dvd_of_eq ?_)
    have hexp : (∏ i, (1 - MvPolynomial.X i ^ K i : MvPolynomial σ S) ^ l i) *
          MvPolynomial.monomial y r =
        ∑ x ∈ Fintype.piFinset (fun i ↦ range (l i + 1)), MvPolynomial.monomial
          ((∑ i, Finsupp.single i (K i * x i)) + y)
          ((∏ i, (-1 : S) ^ x i * ((l i).choose (x i) : S)) * r) := by
      have h1 : ∀ i, (1 - MvPolynomial.X i ^ K i : MvPolynomial σ S) ^ l i =
          ∑ j ∈ range (l i + 1), MvPolynomial.monomial (Finsupp.single i (K i * j))
            ((-1 : S) ^ j * ((l i).choose j : S)) := fun i ↦ by
        rw [sub_eq_neg_add, add_pow]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [one_pow, mul_one, neg_pow, ← pow_mul, MvPolynomial.X_pow_eq_monomial,
          show (-1 : MvPolynomial σ S) ^ j = MvPolynomial.C ((-1 : S) ^ j) by simp,
          ← map_natCast (MvPolynomial.C (σ := σ) (R := S)), MvPolynomial.C_mul_monomial,
          mul_one, mul_comm, MvPolynomial.C_mul_monomial, mul_comm (_ : S)]
      simp only [h1, prod_univ_sum, sum_mul]
      refine sum_congr rfl fun x _ ↦ ?_
      have hm : ∀ t : Finset σ,
          ∏ i ∈ t, MvPolynomial.monomial (Finsupp.single i (K i * x i))
              ((-1 : S) ^ x i * ((l i).choose (x i) : S)) =
            MvPolynomial.monomial (∑ i ∈ t, Finsupp.single i (K i * x i))
              (∏ i ∈ t, (-1 : S) ^ x i * ((l i).choose (x i) : S)) := fun t ↦ by
        induction t using Finset.induction with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert i t hi ih =>
          rw [prod_insert hi, sum_insert hi, prod_insert hi, ih, MvPolynomial.monomial_mul]
      rw [hm, MvPolynomial.monomial_mul]
    rw [hexp, map_sum, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [functional_monomial]
    have hQx : Q (fun i ↦ (((∑ i, Finsupp.single i (K i * x i)) + y) i : ℤ)) =
        Q y' + (k : ℤ) * G x := by
      rw [← hG x, add_sub_cancel]
      congr 1
      funext i
      simp [hy', Finsupp.single_apply, add_comm]
    rw [hQx, zpow_add, zpow_mul, zpow_natCast, Units.val_mul]
    ring

/-- The functional on multiples of `∏ᵢ ∏_{j < n i} (1 - u ^ (d i * (m i + j)) Xᵢ)` is divisible
by `ε ^ ⌈e / 2⌉`, where `e` is the sum of the `⌊n i / orderOf (ω ^ d i)⌋`. -/
theorem dvd_functional_prod [Fintype σ] [DecidableEq σ] {d : σ → ℕ} {Q : (σ → ℤ) → ℤ}
    (hQ : IsExponent d Q) (n : σ → ℕ) (m : σ → ℤ) (p : MvPolynomial σ S) :
    ε ^ (((∑ i, n i / orderOf (ω ^ d i)) + 1) / 2) ∣ functional u Q
      ((∏ i, ∏ j ∈ range (n i), (1 - MvPolynomial.C
        ((u ^ ((d i : ℤ) * (m i + (j : ℤ))) : Sˣ) : S) * MvPolynomial.X i)) * p) := by
  set K : σ → ℕ := fun i ↦ orderOf (ω ^ d i) with hK
  set F : σ → ℕ → MvPolynomial σ S := fun i j ↦
    1 - MvPolynomial.C ((u ^ ((d i : ℤ) * (m i + (j : ℤ))) : Sˣ) : S) * MvPolynomial.X i with hF
  let Good : ℕ → MvPolynomial σ S → Prop := fun M f ↦ ∀ (l : σ → ℕ) (p : MvPolynomial σ S),
    ε ^ ((M + (∑ i, l i) + 1) / 2) ∣
      functional u Q (f * ((∏ i, (1 - MvPolynomial.X i ^ K i) ^ l i) * p))
  have mul : ∀ {M f} (g : MvPolynomial σ S), Good M f → Good M (f * g) := fun g h l p ↦ by
    have := h l (g * p)
    convert this using 2
    ring
  have blocks : ∀ {M f} (i : σ) (N : ℕ), Good M f →
      Good (M + N) (f * ∏ j ∈ range (N * K i), F i j) := by
    intro M f i N h
    induction N with
    | zero => simpa using h
    | succ N ih =>
      intro l p
      obtain ⟨g, hg⟩ := exists_block hk hω hu i (d i) (m i + ((N * K i : ℕ) : ℤ))
      have hsplit : ∏ j ∈ range ((N + 1) * K i), F i j =
          (∏ j ∈ range (N * K i), F i j) *
            (1 - MvPolynomial.X i ^ K i + MvPolynomial.C ε * g) := by
        rw [Nat.succ_mul, prod_range_add, ← hg]
        refine congrArg _ (prod_congr rfl fun j _ ↦ ?_)
        simp only [hF, Nat.cast_add]
        rw [add_assoc (m i)]
      have hl : (∑ j, (l + Pi.single i 1 : σ → ℕ) j) = (∑ j, l j) + 1 := by
        simp [sum_add_distrib]
      have hprod : ∏ j, (1 - MvPolynomial.X j ^ K j : MvPolynomial σ S) ^
          (l + Pi.single i 1 : σ → ℕ) j = (∏ j, (1 - MvPolynomial.X j ^ K j) ^ l j) *
            (1 - MvPolynomial.X i ^ K i) := by
        simp only [Pi.add_apply, pow_add, prod_mul_distrib]
        congr 1
        rw [prod_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
        simp
      have h1 := ih (l + Pi.single i 1) p
      have h2 := mul_dvd_mul_left ε (ih l (g * p))
      rw [hl, hprod] at h1
      rw [← pow_succ'] at h2
      rw [hsplit]
      set A := f * ∏ j ∈ range (N * K i), F i j
      set D := ∏ j, (1 - MvPolynomial.X j ^ K j : MvPolynomial σ S) ^ l j
      rw [show f * ((∏ j ∈ range (N * K i), F i j) *
            (1 - MvPolynomial.X i ^ K i + MvPolynomial.C ε * g)) * (D * p) =
          A * (D * (1 - MvPolynomial.X i ^ K i) * p) + MvPolynomial.C ε * (A * (D * (g * p))) by
        ring, map_add, functional_C_mul]
      exact dvd_add ((pow_dvd_pow ε (by omega)).trans h1) ((pow_dvd_pow ε (by omega)).trans h2)
  have all : ∀ s : Finset σ, Good (∑ i ∈ s, n i / K i) (∏ i ∈ s, ∏ j ∈ range (n i), F i j) :=
    fun s ↦ by
    induction s using Finset.induction with
    | empty => intro l p; simpa using dvd_functional_binomials hk hω hu hQ l p
    | insert i s hi ih =>
      rw [sum_insert hi, prod_insert hi, add_comm]
      have h := mul (∏ j ∈ range (n i % K i), F i (n i / K i * K i + j)) (blocks i (n i / K i) ih)
      rw [mul_assoc, ← prod_range_add, Nat.mul_comm, Nat.div_add_mod] at h
      rwa [mul_comm]
  simpa using all univ 0 p

end Local

end Canon.QuadraticPochhammer
