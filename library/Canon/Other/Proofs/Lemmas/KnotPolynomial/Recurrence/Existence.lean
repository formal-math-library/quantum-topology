import Canon.Other.Proofs.KnotPolynomial.AJProperty
import Canon.Other.Proofs.Lemmas.KnotPolynomial.NormPolynomial
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Recurrence.Division
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Integral recurrence polynomials

An integral sequence annihilated by a nonzero operator over `ℂ[t^±1]` has a recurrence polynomial
with coefficients in `ℤ[t^±1, M]`: a rational linear form on `ℂ` turns an annihilator of least
degree into one with rational coefficients, and the common denominator and the content are
removed.

## Main results

* `Canon.exists_isRecurrencePolynomial`
-/

noncomputable section

open Polynomial LaurentPolynomial

namespace Canon

open QuantumTorus

/-- The colour `n` as a power of `t`. -/
lemma variableSquare_zpow_eq_T (n : ℤ) :
    ((variableSquare ^ n : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = T (2 * n) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one, Units.val_mul, ih, variableSquare, IsUnit.unit_spec, ← T_add,
      mul_add, mul_one]
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih, Units.mul_inv_eq_iff_eq_mul, variableSquare,
      IsUnit.unit_spec, ← T_add]
    ring_nf

/-- A nonzero operator moves to the degrees from `0` on, annihilating the same sequences, with
nonzero coefficients at both ends. -/
lemma exists_inWindow_of_ne_zero {f : ℤ → ℂ[T;T⁻¹]} {P : QuantumTorus ℂ[T;T⁻¹] variableSquare}
    (hP : P ≠ 0) (hf : act variableSquare P f = 0) :
    ∃ (e : ℕ) (P' : QuantumTorus ℂ[T;T⁻¹] variableSquare), P' ≠ 0 ∧
      InWindow variableSquare (e + 1) P' ∧ P'.coeff 1 ≠ 0 ∧
      P'.coeff (QShift.of variableSquare (e : ℤ)) ≠ 0 ∧ act variableSquare P' f = 0 ∧
      ∀ d : ℕ, InWindow variableSquare d P → e < d := by
  classical
  have hs : P.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, SkewMonoidAlgebra.support_eq_empty]
  obtain ⟨t, ht, htmax⟩ := P.support.exists_max_image QShift.exp hs
  obtain ⟨b, hb, hbmin⟩ := P.support.exists_min_image QShift.exp hs
  set P' := term variableSquare 1 (-b.exp) * P
  have hco : ∀ g, P'.coeff g = laurentScale (variableSquare ^ (-b.exp))
      (P.coeff ((QShift.of variableSquare (-b.exp))⁻¹ * g)) := fun g => by
    rw [SkewMonoidAlgebra.coeff_mul_left, term, SkewMonoidAlgebra.sum_single_index (by simp),
      QShift.smul_laurent_def, QShift.exp_of, one_mul]
  have hinj : Function.Injective (laurentScale (R := ℂ[T;T⁻¹]) (variableSquare ^ (-b.exp))) :=
    fun x y h => by
      have h' := congrArg (laurentScale (variableSquare ^ b.exp)) h
      simpa [← laurentScale_mul, laurentScale_one] using h'
  have hat : ∀ x ∈ P.support, P'.coeff (QShift.of variableSquare (x.exp - b.exp)) ≠ 0 :=
    fun x hx => by
      rw [hco, map_ne_zero_iff _ hinj]
      convert SkewMonoidAlgebra.mem_support_iff.1 hx using 2
      conv_rhs => rw [← QShift.of_exp x]
      change QShift.of variableSquare (- -b.exp + (x.exp - b.exp)) = _
      ring_nf
  have hle : b.exp ≤ t.exp := hbmin t ht
  refine ⟨(t.exp - b.exp).toNat, P', fun h => ?_, fun g hg => ?_, ?_, ?_, ?_, fun d hd => ?_⟩
  · exact hat b hb (by rw [h]; rfl)
  · have h := hco g ▸ hg
    rw [map_ne_zero_iff _ hinj, ← SkewMonoidAlgebra.mem_support_iff] at h
    have h1 := htmax _ h
    have h2 := hbmin _ h
    have e : ((QShift.of variableSquare (-b.exp))⁻¹ * g).exp = b.exp + g.exp := by
      change - -b.exp + g.exp = _
      ring
    omega
  · simpa [QShift.of_zero] using hat b hb
  · rw [Int.toNat_of_nonneg (by omega)]
    exact hat t ht
  · rw [map_mul, Module.End.mul_apply, hf, map_zero]
  · have h1 := hd t (SkewMonoidAlgebra.mem_support_iff.1 ht)
    have h2 := hd b (SkewMonoidAlgebra.mem_support_iff.1 hb)
    omega

/-- An operator in the degrees `0, …, d` is, up to a power of `M`, that of polynomials in `M`. -/
lemma exists_polynomial_coefficients {f : ℤ → ℂ[T;T⁻¹]}
    {P : QuantumTorus ℂ[T;T⁻¹] variableSquare} {d : ℕ} (hP : P ≠ 0)
    (hwin : InWindow variableSquare (d + 1) P) (hf : act variableSquare P f = 0) :
    ∃ a : Fin (d + 1) → (ℂ[T;T⁻¹])[X], a ≠ 0 ∧
      ∀ n, ∑ k, (a k).eval (T (2 * n)) * f (n + (k : ℕ)) = 0 := by
  classical
  choose m p hp using fun k : Fin (d + 1) =>
    LaurentPolynomial.exists_T_pow (P.coeff (QShift.of variableSquare ((k : ℕ) : ℤ)))
  set N := ∑ k, m k
  have hN : ∀ k, toLaurent (p k * Polynomial.X ^ (N - m k)) =
      T (N : ℤ) * P.coeff (QShift.of variableSquare ((k : ℕ) : ℤ)) := fun k => by
    rw [map_mul, hp, toLaurent_X_pow, mul_assoc, ← T_add, mul_comm, ← Nat.cast_add,
      Nat.add_sub_cancel' (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))]
  have hsum : P = ∑ k : Fin (d + 1),
      term variableSquare (P.coeff (QShift.of variableSquare ((k : ℕ) : ℤ))) ((k : ℕ) : ℤ) := by
    refine SkewMonoidAlgebra.ext fun g => ?_
    rw [← SkewMonoidAlgebra.coeffAddEquiv_apply, ← SkewMonoidAlgebra.coeffAddEquiv_apply,
      _root_.map_sum, Finsupp.finsetSum_apply]
    simp only [SkewMonoidAlgebra.coeffAddEquiv_apply, term, SkewMonoidAlgebra.coeff_single_apply]
    by_cases hg : P.coeff g = 0
    · rw [hg, Finset.sum_eq_zero]
      intro k _
      split_ifs with h
      · rw [h, hg]
      · rfl
    · obtain ⟨h1, h2⟩ := hwin g hg
      have hk : QShift.of variableSquare ((g.exp.toNat : ℕ) : ℤ) = g := by
        rw [Int.toNat_of_nonneg h1, QShift.of_exp]
      rw [Finset.sum_eq_single ⟨g.exp.toNat, by omega⟩ (fun k _ hne => if_neg fun h => hne
        (Fin.ext (by
          have := congrArg QShift.exp h
          simp only [QShift.exp_of] at this
          show (k : ℕ) = g.exp.toNat
          omega))) (by simp), if_pos hk, hk]
  refine ⟨fun k => p k * Polynomial.X ^ (N - m k), fun h => hP ?_, fun n => ?_⟩
  · rw [hsum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := (hN k).symm.trans (by rw [show p k * Polynomial.X ^ (N - m k) = 0 from congrFun h k,
      map_zero])
    rw [(isUnit_T (N : ℤ)).mul_right_eq_zero.1 hk]
    simp [term]
  · have hn := congrFun hf n
    rw [hsum, map_sum, LinearMap.sum_apply, Finset.sum_apply, Pi.zero_apply] at hn
    rw [← mul_zero (LaurentPolynomial.eval₂ (RingHom.id _) (variableSquare ^ n)
      (T (N : ℤ) : (ℂ[T;T⁻¹])[T;T⁻¹])), ← hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [act_term, smul_eq_mul, ← mul_assoc, ← map_mul, ← hN, LaurentPolynomial.eval₂_toLaurent,
      variableSquare_zpow_eq_T]
    rfl

/-- The inclusion of `ℤ[t^±1]` in `ℂ[t^±1]` is injective. -/
lemma laurentComplexification_injective : Function.Injective laurentComplexification :=
  fun p q hpq => by
    ext i
    simpa [laurentComplexification] using congrArg (fun x : ℂ[T;T⁻¹] => x.coeff i) hpq

/-- A linear relation over `ℂ[t^±1]` between values of an integral sequence gives one over
`ℤ[t^±1]`. -/
lemma exists_integral_coefficients {J : ℤ → ℤ[T;T⁻¹]} {d : ℕ}
    {a : Fin (d + 1) → (ℂ[T;T⁻¹])[X]} (ha : a ≠ 0)
    (h : ∀ n, ∑ k, (a k).eval (T (2 * n)) * laurentComplexification (J (n + (k : ℕ))) = 0) :
    ∃ b : Fin (d + 1) → (ℤ[T;T⁻¹])[X], b ≠ 0 ∧
      ∀ n, ∑ k, (b k).eval (T (2 * n)) * J (n + (k : ℕ)) = 0 := by
  classical
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 ha
  obtain ⟨i₀, hi₀⟩ : ∃ i, (a k₀).coeff i ≠ 0 := by
    by_contra! h0
    exact hk₀ (Polynomial.ext (by simpa using h0))
  obtain ⟨e₀, he₀⟩ : ∃ e, ((a k₀).coeff i₀).coeff e ≠ 0 := by
    by_contra! h0
    exact hi₀ (AddMonoidAlgebra.ext (Finsupp.ext fun e => h0 e))
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ →ₗ[ℚ] ℚ, φ (((a k₀).coeff i₀).coeff e₀) ≠ 0 := by
    by_contra! h0
    exact he₀ ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h0)
  let qc : ℤ[T;T⁻¹] →+* ℚ[T;T⁻¹] := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
  let Φ : ℂ[T;T⁻¹] →+ ℚ[T;T⁻¹] :=
    { toFun := fun x => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ (map_zero φ) x.coeff)
      map_zero' := by simp
      map_add' := fun x y => by ext; simp }
  have hΦ : ∀ x r, Φ (x * laurentComplexification r) = Φ x * qc r := fun x r => by
    induction r using LaurentPolynomial.induction_on' with
    | add r s hr hs => simp only [map_add, mul_add, hr, hs]
    | C_mul_T j c =>
      induction x using LaurentPolynomial.induction_on' with
      | add x y hx hy => simp only [map_add, add_mul, hx, hy]
      | C_mul_T i z =>
        have hs : ∀ i z, Φ (AddMonoidAlgebra.single i z) = AddMonoidAlgebra.single i (φ z) :=
          fun i z => by simp [Φ, -LaurentPolynomial.single_eq_C_mul_T]
        simp only [← LaurentPolynomial.single_eq_C_mul_T, laurentComplexification, qc,
          AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.single_mul_single, hs]
        congr 1
        rw [eq_intCast, eq_intCast]
        rw [mul_comm z, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  let a' : Fin (d + 1) → (ℚ[T;T⁻¹])[X] := fun k =>
    (a k).sum fun i x => Polynomial.monomial i (Φ x)
  have heval : ∀ k n r, (a' k).eval (qc (T n)) * qc r =
      Φ ((a k).eval (laurentComplexification (T n)) * laurentComplexification r) := fun k n r => by
    rw [Polynomial.eval_eq_sum (p := a k), Polynomial.sum_def, Finset.sum_mul, map_sum]
    simp only [a', Polynomial.sum_def, Polynomial.eval_finsetSum, Finset.sum_mul,
      Polynomial.eval_monomial, mul_assoc, ← map_pow, ← map_mul, hΦ]
  have hT : ∀ n, laurentComplexification (T n) = T n ∧ qc (T n) = T n := fun n =>
    ⟨(AddMonoidAlgebra.mapRingHom_single _ _ _).trans (by rw [map_one]; rfl),
      (AddMonoidAlgebra.mapRingHom_single _ _ _).trans (by rw [map_one]; rfl)⟩
  have hden : ∀ x : (ℚ[T;T⁻¹])[X], ∃ N : ℤ, N ≠ 0 ∧
      ∃ y : (ℤ[T;T⁻¹])[X], y.map qc = N • x := fun x => by
    induction x using Polynomial.induction_on' with
    | add x y hx hy =>
      obtain ⟨N, hN, u, hu⟩ := hx
      obtain ⟨M, hM, v, hv⟩ := hy
      exact ⟨M * N, mul_ne_zero hM hN, M • u + N • v, by
        rw [Polynomial.map_add, ← Polynomial.coe_mapRingHom, map_zsmul, map_zsmul,
          Polynomial.coe_mapRingHom, hu, hv, smul_add, smul_smul, smul_smul, mul_comm N M]⟩
    | monomial i r =>
      obtain ⟨N, hN, s, hs⟩ : ∃ N : ℤ, N ≠ 0 ∧ ∃ s, qc s = N • r := by
        induction r using LaurentPolynomial.induction_on' with
        | add r r' hr hr' =>
          obtain ⟨N, hN, u, hu⟩ := hr
          obtain ⟨M, hM, v, hv⟩ := hr'
          exact ⟨M * N, mul_ne_zero hM hN, M • u + N • v, by
            rw [map_add, map_zsmul, map_zsmul, hu, hv, smul_add, smul_smul, smul_smul,
              mul_comm N M]⟩
        | C_mul_T j z =>
          refine ⟨(z.den : ℤ), Int.natCast_ne_zero.2 z.den_nz, AddMonoidAlgebra.single j z.num, ?_⟩
          rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.smul_single]
          refine (AddMonoidAlgebra.mapRingHom_single _ _ _).trans (congrArg _ ?_)
          rw [eq_intCast, zsmul_eq_mul, mul_comm, Int.cast_natCast, Rat.mul_den_eq_num]
      exact ⟨N, hN, Polynomial.monomial i s, by rw [Polynomial.map_monomial, hs, map_zsmul]⟩
  choose N hN y hy using fun k => hden (a' k)
  let M : Fin (d + 1) → ℤ := fun k => ∏ j ∈ Finset.univ.erase k, N j
  have hMN : ∀ k, M k * N k = ∏ j, N j := fun k =>
    Finset.prod_erase_mul _ _ (Finset.mem_univ k)
  refine ⟨fun k => M k • y k, fun h0 => hφ ?_, fun n => ?_⟩
  · have h1 := congrArg (Polynomial.map qc) (congrFun h0 k₀)
    rw [Pi.zero_apply, Polynomial.map_zero, ← Polynomial.coe_mapRingHom, map_zsmul,
      Polynomial.coe_mapRingHom, hy, smul_smul, hMN, smul_eq_zero] at h1
    have h2 := h1.resolve_left (Finset.prod_ne_zero_iff.2 fun j _ => hN j)
    have h3 := congrArg (fun p : (ℚ[T;T⁻¹])[X] => (p.coeff i₀).coeff e₀) h2
    simp only [a', Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', Polynomial.coeff_zero, if_pos (Polynomial.mem_support_iff.2 hi₀)] at h3
    simpa [Φ] using h3
  · refine (map_eq_zero_iff qc fun p q hpq => ?_).1 ?_
    · ext i
      simpa [qc] using congrArg (fun x : ℚ[T;T⁻¹] => x.coeff i) hpq
    calc qc (∑ k, (M k • y k).eval (T (2 * n)) * J (n + (k : ℕ)))
        = ∑ k, (∏ j, N j) • ((a' k).eval (qc (T (2 * n))) * qc (J (n + (k : ℕ)))) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, ← Polynomial.eval_map_apply, ← Polynomial.coe_mapRingHom, map_zsmul,
            Polynomial.coe_mapRingHom, hy, smul_smul, hMN, Polynomial.eval_smul, smul_mul_assoc]
      _ = 0 := by
          rw [← Finset.smul_sum]
          simp only [heval, ← map_sum]
          rw [(hT _).1, h n, map_zero, smul_zero]

/-- An integral sequence that some nonzero operator annihilates has a recurrence polynomial with
integral coefficients. -/
theorem exists_isRecurrencePolynomial {J : ℤ → ℤ[T;T⁻¹]}
    {P : QuantumTorus ℂ[T;T⁻¹] variableSquare} (hP : P ≠ 0)
    (hann : act variableSquare P (fun n => laurentComplexification (J n)) = 0) :
    ∃ α : (ℤ[T;T⁻¹])[X][X], IsRecurrencePolynomial laurentComplexification variableSquare
      (fun n => laurentComplexification (J n)) α := by
  classical
  set f := fun n => laurentComplexification (J n)
  have hex : ∃ (d : ℕ) (P : QuantumTorus ℂ[T;T⁻¹] variableSquare), P ≠ 0 ∧
      InWindow variableSquare (d + 1) P ∧ act variableSquare P f = 0 := by
    obtain ⟨e, P', h1, h2, -, -, h5, -⟩ := exists_inWindow_of_ne_zero hP hann
    exact ⟨e, P', h1, h2, h5⟩
  set d := Nat.find hex with hd
  obtain ⟨P₀, hP₀, hwin₀, hann₀⟩ := Nat.find_spec hex
  have hmin : ∀ Q : QuantumTorus ℂ[T;T⁻¹] variableSquare, InWindow variableSquare d Q →
      act variableSquare Q f = 0 → Q = 0 := fun Q hQ hQf => by_contra fun hne => by
    obtain ⟨e, Q', h1, h2, -, -, h5, h6⟩ := exists_inWindow_of_ne_zero hne hQf
    exact absurd (Nat.find_min' hex ⟨Q', h1, h2, h5⟩) (not_le.2 (h6 d hQ))
  obtain ⟨a, ha, hrel⟩ := exists_polynomial_coefficients hP₀ hwin₀ hann₀
  obtain ⟨b, hb, hbrel⟩ := exists_integral_coefficients ha hrel
  let β : (ℤ[T;T⁻¹])[X][X] := ∑ k : Fin (d + 1), Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)
  have hβc : ∀ k : Fin (d + 1), β.coeff (k : ℕ) = b k := fun k => by
    simp only [β, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k (fun j _ hj => if_neg fun e => hj (Fin.ext e.symm)) (by simp),
      if_pos rfl]
  have hβ0 : β ≠ 0 := fun h => hb (funext fun k => by rw [← hβc, h]; rfl)
  have hβd : β.natDegree ≤ d := Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 k.2)
  set E := normalOrdered variableSquare laurentComplexification β
  have hEcoeff : ∀ g : QShift variableSquare ℤ, E.coeff g ≠ 0 → 0 ≤ g.exp ∧ g.exp ≤ d := fun g hg =>
      by
    rw [coeff_normalOrdered] at hg
    split_ifs at hg with h
    · refine ⟨h, le_of_not_gt fun hlt => hg ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.map_zero, map_zero]
    · exact absurd rfl hg
  have hEact : act variableSquare E f = 0 := funext fun n => by
    have h := congrArg laurentComplexification (hbrel n)
    simp only [map_sum, map_mul, map_zero] at h
    have hE : E = ∑ k : Fin (d + 1), term variableSquare
        (toLaurent ((b k).map laurentComplexification)) ((k : ℕ) : ℤ) := by
      simp only [E, normalOrdered, ← hβc]
      rw [Polynomial.sum_over_range' _ (fun i => by simp [term]) (d + 1) (Nat.lt_succ_of_le hβd),
        Finset.sum_range]
    rw [hE, map_sum, LinearMap.sum_apply, Finset.sum_apply, Pi.zero_apply, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [act_term, smul_eq_mul, LaurentPolynomial.eval₂_toLaurent, variableSquare_zpow_eq_T,
      Polynomial.eval₂_map, RingHom.id_comp, ← Polynomial.eval₂_at_apply]
    rw [show laurentComplexification (T (2 * n)) = T (2 * n) from
      (AddMonoidAlgebra.mapRingHom_single _ _ _).trans (by rw [map_one]; rfl)]
  have hβ0c : (β.coeff 0).map laurentComplexification ≠ 0 := by
    intro h
    have hw : InWindow variableSquare d (term variableSquare 1 (-1) * E) := fun g hg => by
      rw [SkewMonoidAlgebra.coeff_mul_left, term, SkewMonoidAlgebra.sum_single_index (by simp),
        QShift.smul_laurent_def, QShift.exp_of, one_mul] at hg
      have hg' : E.coeff ((QShift.of variableSquare (-1))⁻¹ * g) ≠ 0 :=
        fun h0 => hg (by rw [h0, map_zero])
      have e : ((QShift.of variableSquare (-1))⁻¹ * g).exp = 1 + g.exp := by
        change - -1 + g.exp = _
        ring
      have hb := hEcoeff _ hg'
      have hne : ((QShift.of variableSquare (-1))⁻¹ * g).exp ≠ 0 := fun h0 => hg' (by
        rw [coeff_normalOrdered, h0, if_pos le_rfl, Int.toNat_zero, h, map_zero])
      omega
    have hz := hmin _ hw (by rw [map_mul, Module.End.mul_apply, hEact, map_zero])
    have hz' : E = 0 := by
      have h' := congrArg (term variableSquare 1 1 * ·) hz
      simpa [← mul_assoc, term_mul_term, term, ← QShift.of_add, QShift.of_zero,
        ← SkewMonoidAlgebra.one_def] using h'
    refine hβ0 (Polynomial.ext fun k => ?_)
    have hk := congrArg (fun X => SkewMonoidAlgebra.coeff X (QShift.of variableSquare (k : ℤ))) hz'
    simp only [E, coeff_normalOrdered, QShift.exp_of, Int.natCast_nonneg, if_pos, Int.toNat_natCast,
      SkewMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, Polynomial.toLaurent_eq_zero]
      at hk
    exact (Polynomial.map_eq_zero_iff laurentComplexification_injective).1 hk
  have := NormPolynomial.uniqueFactorizationMonoid
  have := Classical.arbitrary (NormalizedGCDMonoid (ℤ[T;T⁻¹])[X])
  set α := β.primPart
  have hsplit : β = Polynomial.C β.content * α := β.eq_C_content_mul_primPart
  have hc : (β.content.map laurentComplexification) ≠ 0 :=
    (Polynomial.map_ne_zero_iff laurentComplexification_injective).2
      (Polynomial.content_eq_zero_iff.not.2 hβ0)
  refine ⟨α, isRecurrencePolynomial_of_mem_of_minimal variableSquare f laurentComplexification
    β.isPrimitive_primPart (fun h => hβ0c ?_) ?_ fun Q hQ => hmin Q fun g hg => ?_⟩
  · rw [hsplit, Polynomial.coeff_C_mul, Polynomial.map_mul, h, mul_zero]
  · refine (mem_extendedRecurrenceIdeal_iff variableSquare f _).2
      ⟨β.content.map laurentComplexification, E, hc, hEact, ?_⟩
    rw [← toLocalized_polynomial, ← map_mul]
    refine congrArg _ (SkewMonoidAlgebra.ext fun g => ?_)
    rw [term, QShift.of_zero, SkewMonoidAlgebra.coeff_single_one_mul, coeff_normalOrdered,
      coeff_normalOrdered]
    split_ifs
    · conv_lhs => rw [hsplit, Polynomial.coeff_C_mul, Polynomial.map_mul, map_mul]
    · rw [mul_zero]
  · have := hQ g hg
    have h1 : (α.map (Polynomial.mapRingHom laurentComplexification)).natDegree ≤ d :=
      Polynomial.natDegree_map_le.trans (β.natDegree_primPart.le.trans hβd)
    omega

end Canon

end
