import Canon.NumberTheory.PAdicHodge.Sen.CyclotomicTower
import Mathlib.Algebra.DualNumber
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Trace.Basic

universe u

noncomputable section

namespace IntermediateField

variable (p : ℕ) (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- `K(μ_{p^∞}) = ⋃ₙ K(μ_{p^n})`: the cyclotomic extension is the union of the layers `K_n`. -/
theorem pPowCyclotomic_eq_iSup_layer :
    pPowCyclotomic p K L = ⨆ n, pPowCyclotomicLayer p K L n := by
  show adjoin K _ = ⨆ n, adjoin K {x : L | x ^ p ^ n = 1}
  rw [← adjoin_iUnion]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]

/-- The bottom layer is `K_0 = K(μ_1) = K`. -/
theorem pPowCyclotomicLayer_zero : pPowCyclotomicLayer p K L 0 = ⊥ := by
  rw [pPowCyclotomicLayer, adjoin_eq_bot_iff]
  intro x hx
  simp only [pow_zero, pow_one, Set.mem_ofPred_eq] at hx
  rw [hx]
  exact one_mem _

/-- In characteristic `p` there are no nontrivial `p`-power roots of unity: `K(μ_{p^∞}) = K`. -/
theorem pPowCyclotomic_eq_bot_of_charP [Fact p.Prime] [CharP L p] : pPowCyclotomic p K L = ⊥ := by
  rw [pPowCyclotomic, adjoin_eq_bot_iff]
  rintro x ⟨n, hx⟩
  have h : (x - 1) ^ p ^ n = 0 := by rw [sub_pow_char_pow, one_pow, hx, sub_self]
  rw [sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.1 h)]
  exact one_mem _

/-- `i ∈ ℚ(μ_{2^∞}) ⊆ ℂ` (`i` is a primitive fourth root of unity, and is not in `ℚ(μ_2) = ℚ`). -/
theorem I_mem_pPowCyclotomic_two : Complex.I ∈ pPowCyclotomic 2 ℚ ℂ :=
  subset_adjoin _ _ ⟨2, by rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; exact Complex.I_pow_four⟩

end IntermediateField

namespace RingHom

variable {A : Type*} [CommRing A] (φ : A →+* A) (u : A) (p : ℕ) [NeZero p]
  (h : Function.Bijective (frobeniusExpansion φ u p))

omit [NeZero p] in
private theorem frobeniusExpansion_single (i : Fin p) (x : A) :
    frobeniusExpansion φ u p (Pi.single i x) = u ^ (i : ℕ) * φ x := by
  show ∑ j : Fin p, u ^ (j : ℕ) * φ ((Pi.single i x : Fin p → A) j) = _
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
    (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same]

omit [NeZero p] in
private theorem symm_frobeniusExpansion (a : Fin p → A) :
    (AddEquiv.ofBijective _ h).symm (frobeniusExpansion φ u p a) = a :=
  (AddEquiv.ofBijective _ h).symm_apply_apply a

/-- `ψ ∘ φ = id`, `ψ(φ(x)) = x` (Fontaine–Ouyang, Proposition 4.28(1)). -/
theorem fontainePsi_frobenius (x : A) : fontainePsi φ u p h (φ x) = x := by
  have hx : φ x = frobeniusExpansion φ u p (Pi.single 0 x) := by
    rw [frobeniusExpansion_single, Fin.val_zero, pow_zero, one_mul]
  show ((AddEquiv.ofBijective _ h).symm (φ x)) 0 = x
  rw [hx, symm_frobeniusExpansion, Pi.single_eq_same]

/-- `ψ` kills the other basis directions: `ψ(uⁱ φ(x)) = 0` for `0 < i < p`. -/
theorem fontainePsi_pow_mul_frobenius (i : Fin p) (hi : i ≠ 0) (x : A) :
    fontainePsi φ u p h (u ^ (i : ℕ) * φ x) = 0 := by
  show ((AddEquiv.ofBijective _ h).symm (u ^ (i : ℕ) * φ x)) 0 = 0
  rw [← frobeniusExpansion_single, symm_frobeniusExpansion, Pi.single_apply, if_neg hi.symm]

/-- The projection formula `ψ(φ(a) b) = a ψ(b)`. -/
theorem fontainePsi_frobenius_mul (a b : A) :
    fontainePsi φ u p h (φ a * b) = a * fontainePsi φ u p h b := by
  obtain ⟨c, rfl⟩ := h.2 b
  have hc : φ a * frobeniusExpansion φ u p c = frobeniusExpansion φ u p (fun i => a * c i) := by
    show φ a * ∑ i : Fin p, u ^ (i : ℕ) * φ (c i) = ∑ i : Fin p, u ^ (i : ℕ) * φ (a * c i)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
  show ((AddEquiv.ofBijective _ h).symm (φ a * _)) 0 =
    a * ((AddEquiv.ofBijective _ h).symm (frobeniusExpansion φ u p c)) 0
  rw [hc, symm_frobeniusExpansion, symm_frobeniusExpansion]

end RingHom

namespace Algebra

/-- The trivial extension `M/M` is almost étale, for every valuation (`x = 1`). -/
theorem isAlmostEtale_self (M : Type*) [Field M] (v : AddValuation M (WithTop ℝ)) :
    IsAlmostEtale M M v := by
  intro a ha
  refine ⟨1, ?_, ?_⟩
  · rw [AddValuation.map_one, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    linarith
  · have := trace_algebraMap (R := M) (S := M) 1
    rwa [map_one, Module.finrank_self, one_smul] at this

/-- The `2`-adic valuation of `ℚ`, real-valued (helper for the non-instance below). -/
private def padicValTwo : AddValuation ℚ (WithTop ℝ) :=
  AddValuation.of (fun q => if q = 0 then ⊤ else (((padicValRat 2 q : ℤ) : ℝ) : WithTop ℝ))
    (by simp)
    (by simp)
    (fun x y => by
      by_cases hx : x = 0
      · subst hx
        simp
      by_cases hy : y = 0
      · subst hy
        simp
      by_cases hxy : x + y = 0
      · simp [hxy]
      simp only [hx, hy, hxy, ↓reduceIte]
      rw [← WithTop.coe_min, WithTop.coe_le_coe, ← Int.cast_min, Int.cast_le]
      exact padicValRat.min_le_padicValRat_add hxy)
    (fun x y => by
      by_cases hx : x = 0
      · subst hx
        simp
      by_cases hy : y = 0
      · subst hy
        simp
      simp only [hx, hy, mul_ne_zero hx hy, ↓reduceIte, padicValRat.mul hx hy, Int.cast_add,
        WithTop.coe_add])

instance : Module.Finite ℚ (DualNumber ℚ) := inferInstanceAs (Module.Finite ℚ (ℚ × ℚ))

private theorem trace_dualNumber (x : DualNumber ℚ) :
    trace ℚ (DualNumber ℚ) x = 2 * x.fst := by
  have hfin : Module.finrank ℚ (DualNumber ℚ) = 2 := by
    show Module.finrank ℚ (ℚ × ℚ) = 2
    rw [Module.finrank_prod, Module.finrank_self]
  have hnil : IsNilpotent (TrivSqZeroExt.inr x.snd : DualNumber ℚ) :=
    ⟨2, by rw [pow_two, TrivSqZeroExt.inr_mul_inr]⟩
  conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x, map_add,
    ← TrivSqZeroExt.algebraMap_eq_inl, trace_algebraMap,
    (isNilpotent_trace_of_isNilpotent hnil).eq_zero, hfin, add_zero]
  rw [nsmul_eq_mul, Nat.cast_ofNat]

/-- Non-instance: the dual numbers `ℚ[δ]/δ²` over `ℚ`, with the `2`-adic valuation of the
constant term, are not almost étale, although the trace is onto: `Tr(x) = 1` forces
`x = 1/2 + bδ`, of valuation `-1`. -/
theorem not_isAlmostEtale_dualNumber :
    ¬ IsAlmostEtale ℚ (DualNumber ℚ)
      (padicValTwo.comap (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom) := by
  intro hae
  obtain ⟨x, hv, htr⟩ := hae (1 / 2) (by norm_num)
  have hfst : x.fst = 1 / 2 := by
    rw [trace_dualNumber] at htr
    linarith
  change (((-(1 / 2 : ℝ)) : ℝ) : WithTop ℝ) < padicValTwo x.fst at hv
  have h2 : padicValRat 2 (1 / 2 : ℚ) = -1 := by
    rw [one_div, padicValRat.inv, show ((2 : ℚ)) = ((2 : ℕ) : ℚ) by norm_num,
      padicValRat.self (by norm_num)]
  rw [hfst, padicValTwo, AddValuation.of_apply, if_neg (by norm_num), h2,
    WithTop.coe_lt_coe] at hv
  norm_num at hv

end Algebra

namespace PreTilt

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]

/-- `ε♯ = ζ_0`: the untilt of `ε` is the bottom term of the compatible system (so `ε ∈ ℤ_p(1)*`,
`ε♯ = 1`, for a system of `p^n`-th roots of unity). -/
theorem untilt_ofCompatibleSystem [IsAdicComplete (Ideal.span {(p : O)}) O]
    (ζ : Perfection O p) :
    (ofCompatibleSystem O p ζ).untilt = Perfection.coeffMonoidHom O p 0 ζ := by
  refine Perfection.teichmuller_spec fun n => ⟨Perfection.coeffMonoidHom O p n ζ, rfl, ?_⟩
  rw [Perfection.coeffMonoidHom_pow_p_pow_self]

/-- The trivial system `ζ = (1, 1, …)` gives `ε = 1`. -/
theorem ofCompatibleSystem_one : ofCompatibleSystem O p 1 = 1 :=
  map_one _

/-- The coordinates of `π = ε - 1` are `π⁽ⁿ⁾ = ζ_n - 1 mod p`. -/
theorem coeff_cyclotomicPi (ζ : Perfection O p) (n : ℕ) :
    PreTilt.coeff n (cyclotomicPi O p ζ) =
      Ideal.Quotient.mk _ (Perfection.coeffMonoidHom O p n ζ) - 1 := by
  rw [cyclotomicPi, map_sub, map_one]
  rfl

/-- The trivial system gives `π = 0`. -/
theorem cyclotomicPi_one : cyclotomicPi O p 1 = 0 := by
  rw [cyclotomicPi, ofCompatibleSystem_one, sub_self]

end PreTilt

namespace ACrys

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

private theorem dpow_zero_of_ne_zero {A : Type*} [CommRing A] {I : Ideal A} {n : ℕ} (hn : n ≠ 0)
    (y : I) (hy : (y : A) = 0) : DividedPowerEnvelope.dpow n y = 0 := by
  obtain rfl : y = 0 := Subtype.ext hy
  rw [DividedPowerEnvelope.dpow, DividedPowerAlgebra.dp_null_of_ne_zero hn, map_zero]

private theorem dpow_mem_pdFil_one {A : Type*} [CommRing A] {I : Ideal A} {n : ℕ} (hn : 1 ≤ n)
    (y : I) : DividedPowerEnvelope.dpow n y ∈ DividedPowerEnvelope.pdFil I 1 :=
  Ideal.subset_span ⟨{(n, y)}, by simpa using hn, by simp⟩

/-- `log [1] = 0`: the trivial compatible system goes to `0 ∈ A_cris`. -/
theorem logTeichmuller_one : logTeichmuller O p 1 = 0 := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [logTeichmuller, ACrys.logOneAdd, AdicCompletion.evalₐ_mk]
  refine Eq.trans ?_ (map_zero _).symm
  refine Eq.trans (congrArg (Ideal.Quotient.mk _) ?_) (map_zero _)
  show ((Finset.range (p ^ n)).sum fun k =>
    (_ : DividedPowerEnvelope (RingHom.ker (WittVector.fontaineTheta O p)))) = _
  refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ij hij => ?_)
  rcases Nat.eq_zero_or_pos ij.2 with hj | hj
  · have hi : ij.1 ≠ 0 := by
      have := Finset.mem_antidiagonal.1 hij
      omega
    refine mul_eq_zero_of_left (mul_eq_zero_of_left (dpow_zero_of_ne_zero hi _ ?_) _) _
    simp
  · exact mul_eq_zero_of_right _ (by rw [map_zero, zero_pow hj.ne'])

/-- `log [x] ∈ Fil¹ A_cris`: Fontaine's map lands in the first step of the PD filtration
(`θ(log [x]) = 0`; for `x = ε` this is `t ∈ Fil¹`). -/
theorem logTeichmuller_mem_fil_one (x : PreTilt.tateTwistUnits O p) :
    logTeichmuller O p x ∈ ACrys.fil O p 1 := by
  rw [ACrys.fil, Ideal.mem_iInf]
  intro n
  rw [Ideal.mem_comap, logTeichmuller, ACrys.logOneAdd, AdicCompletion.evalₐ_mk]
  refine Ideal.mem_map_of_mem _ ?_
  show ((Finset.range (p ^ n)).sum fun k =>
    (_ : DividedPowerEnvelope (RingHom.ker (WittVector.fontaineTheta O p)))) ∈ _
  refine sum_mem fun k _ => Ideal.mul_mem_left _ _ (sum_mem fun ij hij => ?_)
  rcases Nat.eq_zero_or_pos ij.2 with hj | hj
  · have hi : 1 ≤ ij.1 := by
      have := Finset.mem_antidiagonal.1 hij
      omega
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (dpow_mem_pdFil_one hi _))
  · rw [map_zero, zero_pow hj.ne', mul_zero]
    exact zero_mem _

local notation "𝒟" => DividedPowerEnvelope (RingHom.ker (WittVector.fontaineTheta O p))

private theorem sum_antidiagonal_dpow_zero (y : RingHom.ker (WittVector.fontaineTheta O p))
    (k n : ℕ) :
    ∑ ij ∈ Finset.antidiagonal (k + 1), DividedPowerEnvelope.dpow ij.1 y *
        ((PadicInt.toZModPow (n + 1) ((p : ℤ_[p]) ^ (ij.2 - padicValNat p ij.2.factorial) *
          Ring.inverse ((ij.2.factorial / p ^ padicValNat p ij.2.factorial : ℕ) : ℤ_[p]))).val :
            𝒟) * algebraMap (WittVector p (PreTilt O p)) 𝒟 0 ^ ij.2 =
      DividedPowerEnvelope.dpow (k + 1) y := by
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt⟩
  rw [Finset.sum_eq_single (k + 1, 0) (fun ij hij hne => ?_)
    (fun h => absurd (Finset.mem_antidiagonal.mpr (add_zero _)) h)]
  · simp only [Nat.factorial_zero, padicValNat_one_right, Nat.sub_zero, pow_zero, Nat.div_one,
      Nat.cast_one, Ring.inverse_one, mul_one, map_one, ZMod.val_one]
  · have h2 : ij.2 ≠ 0 := fun h2 => hne (Prod.ext (show ij.1 = k + 1 by
      have := Finset.mem_antidiagonal.mp hij; omega) h2)
    rw [map_zero, zero_pow h2, mul_zero]

private theorem evalₐ_logOneAdd (y : RingHom.ker (WittVector.fontaineTheta O p)) (n : ℕ) :
    AdicCompletion.evalₐ (Ideal.span {(p : 𝒟)}) n (ACrys.logOneAdd O p y 0) =
      Ideal.Quotient.mk _ (∑ k ∈ Finset.range (p ^ n),
        (-1) ^ k * (k.factorial : 𝒟) * DividedPowerEnvelope.dpow (k + 1) y) := by
  rw [ACrys.logOneAdd, AdicCompletion.evalₐ_mk]
  show Ideal.Quotient.mk _ (∑ k ∈ Finset.range (p ^ n), (-1) ^ k * (k.factorial : 𝒟) * _) = _
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  exact congrArg ((-1) ^ k * (k.factorial : 𝒟) * ·) (sum_antidiagonal_dpow_zero O p y k n)

private theorem evalₐ_algebraMap (z : 𝒟) (n : ℕ) :
    AdicCompletion.evalₐ (Ideal.span {(p : 𝒟)}) n (algebraMap 𝒟 (ACrys O p) z) =
      Ideal.Quotient.mk _ z := by
  rw [AdicCompletion.algebraMap_apply]
  exact AdicCompletion.evalₐ_of _ _ _

private theorem evalₐ_logOneAdd_sub (y : RingHom.ker (WittVector.fontaineTheta O p)) (z : 𝒟)
    (n : ℕ) :
    AdicCompletion.evalₐ (Ideal.span {(p : 𝒟)}) n
        (ACrys.logOneAdd O p y 0 - algebraMap 𝒟 (ACrys O p) z) =
      Ideal.Quotient.mk _ ((∑ k ∈ Finset.range (p ^ n),
        (-1) ^ k * (k.factorial : 𝒟) * DividedPowerEnvelope.dpow (k + 1) y) - z) := by
  rw [map_sub (AdicCompletion.evalₐ (Ideal.span {(p : 𝒟)}) n), evalₐ_algebraMap,
    evalₐ_logOneAdd, map_sub (Ideal.Quotient.mk (Ideal.span {(p : 𝒟)} ^ n))]

private theorem sum_sub_mem_pdFil_three (y : RingHom.ker (WittVector.fontaineTheta O p))
    (n : ℕ) (hn : 0 < n) :
    (∑ k ∈ Finset.range (p ^ n),
      (-1) ^ k * (k.factorial : 𝒟) * DividedPowerEnvelope.dpow (k + 1) y) -
        (DividedPowerEnvelope.dpow 1 y - DividedPowerEnvelope.dpow 2 y) ∈
      DividedPowerEnvelope.pdFil (RingHom.ker (WittVector.fontaineTheta O p)) 3 := by
  obtain ⟨k, hk⟩ : ∃ k, p ^ n = k + 2 := ⟨p ^ n - 2, by
    have := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le n
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hn
    simp only [pow_one] at this
    omega⟩
  rw [hk, Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul, one_mul, mul_one, zero_add,
    show (-1 : 𝒟) * DividedPowerEnvelope.dpow (1 + 1) y = -DividedPowerEnvelope.dpow 2 y by
      rw [neg_one_mul],
    add_assoc, neg_add_eq_sub, add_sub_cancel_right]
  refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span
    ⟨{(j + 1 + 1 + 1, y)}, ?_, ?_⟩)
  · rw [Multiset.map_singleton, Multiset.sum_singleton]; omega
  · rw [Multiset.map_singleton, Multiset.prod_singleton]

/-- `log [x] ≡ γ₁(y) - γ₂(y) mod Fil³ A_cris` for `y = [x] - 1 ∈ ker θ`: the second-order
expansion of Fontaine's logarithm. It separates `log [·]` from `x ↦ 0` and from `x ↦ [x] - 1`
(for `O = 𝒪_C` and `x = ε`, `γ₂([ε] - 1) ∉ Fil³`).
Catalogue: nt-con-fontaine-s-identification-of-z-p-1-inside-the-period-ring. -/
theorem logTeichmuller_sub_mem_fil_three (x : PreTilt.tateTwistUnits O p)
    (y : RingHom.ker (WittVector.fontaineTheta O p))
    (hy : (y : WittVector p (PreTilt O p)) =
      WittVector.teichmuller p ((x : (PreTilt O p)ˣ) : PreTilt O p) - 1) :
    logTeichmuller O p x - algebraMap 𝒟 (ACrys O p)
        (DividedPowerEnvelope.dpow 1 y - DividedPowerEnvelope.dpow 2 y) ∈ ACrys.fil O p 3 := by
  have hlog : logTeichmuller O p x = ACrys.logOneAdd O p y 0 := by
    rw [logTeichmuller]
    congr 1
    exact Subtype.ext hy.symm
  rw [hlog]
  show _ ∈ ⨅ n, _
  rw [Ideal.mem_iInf]
  intro n
  rw [Ideal.mem_comap]
  by_cases hn0 : n = 0
  · have : Subsingleton (𝒟 ⧸ Ideal.span {(p : 𝒟)} ^ n) :=
      Ideal.Quotient.subsingleton_iff.2 (by rw [hn0, pow_zero, Ideal.one_eq_top])
    rw [Subsingleton.elim (AdicCompletion.evalₐ (Ideal.span {(p : 𝒟)}) n _) 0]
    exact zero_mem _
  rw [evalₐ_logOneAdd_sub]
  exact Ideal.mem_map_of_mem _ (sum_sub_mem_pdFil_three O p y n (Nat.pos_of_ne_zero hn0))

end ACrys

end
