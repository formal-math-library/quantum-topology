import Canon.Lemmas.ComplementaryLemmas.PAdicHodge.CrystallineFrobenius
import Canon.Lemmas.ComplementaryLemmas.PAdicHodge.PadicComplexIntegers
import Canon.NumberTheory.PAdicHodge.CrystallinePeriodRing.Acris
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.PowerSeries.Inverse

universe u

open WittVector Filter

noncomputable section

section IwasawaLog

variable {C : Type*} [NormedField C] (p : ℕ)

/-- The logarithm of the principal unit `1` is `0`.
Catalogue: nt-con-p-adic-logarithm-iwasawa-logarithm. -/
theorem padicLogOneUnit_one : padicLogOneUnit p (1 : C) = 0 := by
  simp only [padicLogOneUnit, one_pow, sub_self, zero_div]
  exact tendsto_const_nhds.limUnder_eq

/-- `log_p 1 = 0`.
Catalogue: nt-con-p-adic-logarithm-iwasawa-logarithm. -/
theorem iwasawaLog_one : iwasawaLog p (1 : C) = 0 := by
  simp only [iwasawaLog, one_pow, norm_one, Real.logb_one, mul_zero, round_zero, zpow_zero,
    div_one, padicLogOneUnit_one, zero_div]
  exact tendsto_const_nhds.limUnder_eq

/-- The Iwasawa branch: `log_p p = 0` (when `0 < ‖p‖ < 1` or `‖p‖ > 1`, i.e. `‖p‖ ≠ 1`).
Catalogue: nt-con-p-adic-logarithm-iwasawa-logarithm. -/
theorem iwasawaLog_natCast_self (hp0 : (p : C) ≠ 0) (hp1 : ‖(p : C)‖ ≠ 1) :
    iwasawaLog p (p : C) = 0 := by
  have hlog : Real.logb ‖(p : C)‖ ‖(p : C)‖ = 1 := by
    rw [Real.logb, div_self (Real.log_ne_zero_of_pos_of_ne_one (norm_pos_iff.mpr hp0) hp1)]
  have h : (fun m : ℕ => padicLogOneUnit p ((p : C) ^ m.factorial /
      (p : C) ^ round ((m.factorial : ℝ) * Real.logb ‖(p : C)‖ ‖(p : C)‖)) / m.factorial) =
      fun _ => 0 := by
    funext m
    rw [hlog, mul_one, round_natCast, zpow_natCast, div_self (pow_ne_zero _ hp0),
      padicLogOneUnit_one, zero_div]
  rw [iwasawaLog, h]
  exact tendsto_const_nhds.limUnder_eq

/-- `log_p` kills every root of unity (of any order, prime to `p` or a power of `p`).
Catalogue: nt-con-p-adic-logarithm-iwasawa-logarithm. -/
theorem iwasawaLog_eq_zero_of_pow_eq_one {ζ : C} {N : ℕ} (hN : 0 < N) (hζ : ζ ^ N = 1) :
    iwasawaLog p ζ = 0 := by
  have hn : ‖ζ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hN.ne').mp (by rw [← norm_pow, hζ, norm_one])
  rw [iwasawaLog]
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop N] with m hm
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hN hm
  rw [hn, Real.logb_one, mul_zero, round_zero, zpow_zero, div_one, hk, pow_mul, hζ, one_pow,
    padicLogOneUnit_one, zero_div]

/-- `log(1 + p) ≠ 0` in `ℚ_p` for `p` odd: the sequence `((1 + p)^{p^n} - 1)/p^n` converges and
each term has norm `‖p‖` (`v_p((1 + p)^{p^n} - 1) = n + 1`, lifting the exponent).
Catalogue: nt-con-p-adic-logarithm-iwasawa-logarithm. -/
theorem padicLogOneUnit_one_add_self_ne_zero (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p) :
    padicLogOneUnit p (1 + p : ℚ_[p]) ≠ 0 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hj : ∀ n : ℕ, ∃ j : ℕ, ¬p ∣ j ∧ (1 + p) ^ p ^ n = 1 + p ^ (n + 1) * j := fun n => by
    have hlt : 1 < (1 + p) ^ p ^ n :=
      Nat.one_lt_pow (pow_ne_zero _ hp.out.ne_zero) (by have := hp.out.pos; omega)
    have hv := padicValNat.pow_sub_pow (x := 1 + p) (y := 1) hodd (by have := hp.out.pos; omega)
      (by rw [Nat.add_sub_cancel_left]) (fun h => hp.out.one_lt.ne'
        (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp (by rwa [add_comm] at h))))
      (pow_ne_zero n hp.out.ne_zero)
    rw [one_pow, Nat.add_sub_cancel_left, padicValNat_self, padicValNat.prime_pow,
      add_comm 1 n] at hv
    have hd := pow_padicValNat_dvd (p := p) (n := (1 + p) ^ p ^ n - 1)
    rw [hv] at hd
    obtain ⟨j, hj⟩ := hd
    refine ⟨j, fun hdvd => ?_, by rw [← hj]; exact (Nat.add_sub_cancel' hlt.le).symm⟩
    have h2 : p ^ (n + 1 + 1) ∣ (1 + p) ^ p ^ n - 1 := by
      rw [hj, pow_succ]; exact mul_dvd_mul_left _ hdvd
    have := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hlt)).mp h2
    rw [hv] at this
    omega
  choose j hjp hjeq using hj
  have ha : ∀ n, ((1 + p : ℚ_[p]) ^ p ^ n - 1) / (p : ℚ_[p]) ^ n = p * j n := fun n => by
    have := congrArg (Nat.cast (R := ℚ_[p])) (hjeq n)
    push_cast at this
    rw [this, add_sub_cancel_left, div_eq_iff (pow_ne_zero _ hp0)]
    ring
  have hstep : ∀ n, ∃ e : ℤ, (p : ℚ_[p]) * j (n + 1) - p * j n = p ^ (n + 1) * (j n ^ 2 * e) :=
    fun n => by
    obtain ⟨e, he⟩ := sq_dvd_add_pow_sub_sub ((p : ℤ) ^ (n + 1) * j n) (1 : ℤ) p
    refine ⟨e, ?_⟩
    have h1 := congrArg (Int.cast (R := ℚ_[p])) he
    push_cast at h1
    have h2 : ((1 + p : ℚ_[p]) ^ p ^ (n + 1) - 1) = p ^ (n + 1) * (p * j (n + 1)) := by
      rw [← ha (n + 1)]; field_simp
    have h3 : (1 + p : ℚ_[p]) ^ p ^ (n + 1) = (1 + p ^ (n + 1) * j n) ^ p := by
      rw [pow_succ, pow_mul]
      have := congrArg (Nat.cast (R := ℚ_[p])) (hjeq n)
      push_cast at this
      rw [this]
    rw [h3] at h2
    have h4 : (p : ℚ_[p]) ^ (n + 1) * (p * j (n + 1) - p * j n - p ^ (n + 1) * (j n ^ 2 * e)) =
        0 := by
      linear_combination h1 - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left (pow_ne_zero _ hp0))
  have hcauchy : CauchySeq fun n => (p : ℚ_[p]) * j n := by
    refine cauchySeq_of_le_geometric ‖(p : ℚ_[p])‖ ‖(p : ℚ_[p])‖ Padic.norm_p_lt_one
      fun n => ?_
    obtain ⟨e, he⟩ := hstep n
    show dist ((p : ℚ_[p]) * j n) (p * j (n + 1)) ≤ _
    rw [dist_eq_norm, ← norm_neg, neg_sub, he, norm_mul, norm_mul, norm_pow, norm_pow,
      ← pow_succ']
    refine mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) ?_
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _)
      (by exact_mod_cast Padic.norm_int_le_one (p := p) (j n : ℤ))) (norm_nonneg _)
      (Padic.norm_int_le_one e)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlog : padicLogOneUnit p (1 + p : ℚ_[p]) = L := by
    rw [padicLogOneUnit, funext ha]
    exact hL.limUnder_eq
  have hnorm : ‖L‖ = ‖(p : ℚ_[p])‖ := by
    refine tendsto_nhds_unique hL.norm (tendsto_const_nhds.congr fun n => ?_)
    rw [norm_mul, Padic.norm_natCast_eq_one_iff.mpr
      ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr (hjp n)), mul_one]
  rw [hlog]
  intro hL0
  rw [hL0, norm_zero] at hnorm
  exact hp0 (norm_eq_zero.mp hnorm.symm)

/-- `((1 + p)^{p^n} - 1)/p^n` converges in `ℚ_p` for every prime `p`. -/
private theorem exists_tendsto_one_add_self (p : ℕ) [hp : Fact p.Prime] :
    ∃ L : ℚ_[p], Tendsto (fun n : ℕ => ((1 + p : ℚ_[p]) ^ p ^ n - 1) / (p : ℚ_[p]) ^ n) atTop
      (nhds L) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hj : ∀ n : ℕ, ∃ j : ℤ, ((1 + p : ℤ) ^ p ^ n = 1 + p ^ (n + 1) * j) := fun n => by
    induction n with
    | zero => exact ⟨1, by ring⟩
    | succ n ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨e, he⟩ := sq_dvd_add_pow_sub_sub ((p : ℤ) ^ (n + 1) * j) (1 : ℤ) p
      refine ⟨j + p ^ n * j ^ 2 * e, ?_⟩
      rw [pow_succ, pow_mul, hj]
      linear_combination he
  choose j hjeq using hj
  have hjQ : ∀ n, (1 + p : ℚ_[p]) ^ p ^ n = 1 + p ^ (n + 1) * j n := fun n => by
    exact_mod_cast hjeq n
  have ha : ∀ n, ((1 + p : ℚ_[p]) ^ p ^ n - 1) / (p : ℚ_[p]) ^ n = p * j n := fun n => by
    rw [hjQ, add_sub_cancel_left, div_eq_iff (pow_ne_zero _ hp0)]
    ring
  have hstep : ∀ n, ∃ e : ℤ, (p : ℚ_[p]) * j (n + 1) - p * j n = p ^ (n + 1) * (j n ^ 2 * e) :=
    fun n => by
    obtain ⟨e, he⟩ := sq_dvd_add_pow_sub_sub ((p : ℤ) ^ (n + 1) * j n) (1 : ℤ) p
    refine ⟨e, ?_⟩
    have h1 : (p : ℤ) ^ (n + 2) * (j (n + 1) - j n - p ^ n * (j n ^ 2 * e)) = 0 := by
      have h2 := hjeq (n + 1)
      rw [pow_succ, pow_mul, hjeq n] at h2
      linear_combination he - h2
    have h3 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (by exact_mod_cast
      hp.out.ne_zero))
    have h4 : ((j (n + 1) - j n - p ^ n * (j n ^ 2 * e) : ℤ) : ℚ_[p]) = 0 := by
      rw [h3, Int.cast_zero]
    push_cast at h4
    linear_combination (p : ℚ_[p]) * h4
  have hcauchy : CauchySeq fun n => (p : ℚ_[p]) * j n := by
    refine cauchySeq_of_le_geometric ‖(p : ℚ_[p])‖ ‖(p : ℚ_[p])‖ Padic.norm_p_lt_one
      fun n => ?_
    obtain ⟨e, he⟩ := hstep n
    show dist ((p : ℚ_[p]) * j n) (p * j (n + 1)) ≤ _
    rw [dist_eq_norm, ← norm_neg, neg_sub, he, norm_mul, norm_mul, norm_pow, norm_pow,
      ← pow_succ']
    refine mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) ?_
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (Padic.norm_int_le_one (j n)))
      (norm_nonneg _) (Padic.norm_int_le_one e)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨L, by rw [funext ha]; exact hL⟩

/-- `log_p` agrees with the principal-unit logarithm at `1 + p ∈ 1 + p ℤ_p` (`‖1 + p‖ = 1`, so
the `p`-power is `p^0`, and `log((1 + p)^{m!}) = m! log(1 + p)`); with
`padicLogOneUnit_one_add_self_ne_zero` this is a non-zero value of `log_p` for `p` odd.
Catalogue: nt-con-p-adic-logarithm-iwasawa-logarithm. -/
theorem iwasawaLog_one_add_self (p : ℕ) [hp : Fact p.Prime] :
    iwasawaLog p (1 + p : ℚ_[p]) = padicLogOneUnit p (1 + p : ℚ_[p]) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨L, hL⟩ := exists_tendsto_one_add_self p
  have hw : Tendsto (fun n : ℕ => (1 + p : ℚ_[p]) ^ p ^ n) atTop (nhds 1) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).mul hL
    rw [zero_mul] at h0
    have h1 := h0.const_add 1
    rw [add_zero] at h1
    refine h1.congr fun n => ?_
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hp0), add_sub_cancel]
  have hk : ∀ k : ℕ, padicLogOneUnit p ((1 + p : ℚ_[p]) ^ k) = k * L := fun k => by
    refine Tendsto.limUnder_eq ?_
    have hs : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range k, ((1 + p : ℚ_[p]) ^ p ^ n) ^ i) atTop
        (nhds (k : ℚ_[p])) := by
      have := tendsto_finsetSum (Finset.range k) fun i _ => hw.pow i
      simpa only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        using this
    refine (hs.mul hL).congr fun n => ?_
    rw [← pow_mul, mul_comm k, pow_mul, ← mul_div_assoc, geom_sum_mul]
  have hn : ‖(1 + p : ℚ_[p])‖ = 1 := by
    have : (1 + p : ℚ_[p]) = ((1 + p : ℕ) : ℚ_[p]) := by push_cast; rfl
    rw [this, Padic.norm_natCast_eq_one_iff, Nat.coprime_add_self_right]
    exact Nat.coprime_one_right p
  have hlog : padicLogOneUnit p (1 + p : ℚ_[p]) = L := by
    simpa only [pow_one, Nat.cast_one, one_mul] using hk 1
  rw [hlog, iwasawaLog]
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr fun m => ?_)
  rw [hn, Real.logb_one, mul_zero, round_zero, zpow_zero, div_one, hk,
    mul_div_cancel_left₀ _ (by exact_mod_cast m.factorial_ne_zero)]

end IwasawaLog

section ACris

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

local notation "𝒟" => DividedPowerEnvelope (RingHom.ker (fontaineTheta O p))

private theorem dpow_one_eq (x : RingHom.ker (fontaineTheta O p)) :
    DividedPowerEnvelope.dpow 1 x = algebraMap (WittVector p (PreTilt O p)) 𝒟 x := by
  rw [DividedPowerEnvelope.dpow, ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨x, rfl⟩

/-- `I^[0] = A_cris`.
Catalogue: nt-con-the-truncated-rings-a-r-cris-and-w-r-r. -/
theorem ACrys.fil_zero : ACrys.fil O p 0 = ⊤ := by
  have h : DividedPowerEnvelope.pdFil (RingHom.ker (fontaineTheta O p)) 0 = ⊤ := by
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨0, Nat.zero_le _, ?_⟩) isUnit_one
    rw [Multiset.map_zero, Multiset.prod_zero]
  rw [eq_top_iff]
  intro a _
  show a ∈ ⨅ n, _
  rw [Ideal.mem_iInf]
  intro n
  rw [Ideal.mem_comap, h, Ideal.map_top]
  exact Submodule.mem_top

/-- The elements all of whose iterates under `φ` lie in `J`, the element itself included.
Catalogue: nt-con-the-truncated-rings-a-r-cris-and-w-r-r. -/
theorem ComplementaryLemmas.mem_frobeniusCore {A : Type*} [CommRing A] {φ : A →+* A} {J : Ideal A}
    {a : A} : a ∈ ComplementaryLemmas.frobeniusCore φ J ↔ ∀ n : ℕ, φ^[n] a ∈ J := by
  simp only [ComplementaryLemmas.frobeniusCore, Ideal.mem_iInf, Ideal.mem_comap, RingHom.coe_pow]

/-- `φ` maps `I^[r]` into itself, so it acts on the quotient by it (on `A^r_cris` and `W^r(R)`).
Catalogue: nt-con-the-truncated-rings-a-r-cris-and-w-r-r. -/
theorem ComplementaryLemmas.frobeniusCore_le_comap {A : Type*} [CommRing A] (φ : A →+* A) (J : Ideal A) :
    ComplementaryLemmas.frobeniusCore φ J ≤ (ComplementaryLemmas.frobeniusCore φ J).comap φ := fun a ha => by
  rw [Ideal.mem_comap, ComplementaryLemmas.mem_frobeniusCore]
  exact fun n => ComplementaryLemmas.mem_frobeniusCore.mp ha (n + 1)

/-- `I^[r]` is the largest ideal inside `Fil^r` that `φ` maps into itself.
Catalogue: nt-con-the-truncated-rings-a-r-cris-and-w-r-r. -/
theorem ComplementaryLemmas.le_frobeniusCore_iff {A : Type*} [CommRing A] {φ : A →+* A} {J K : Ideal A}
    (hK : K ≤ K.comap φ) : K ≤ ComplementaryLemmas.frobeniusCore φ J ↔ K ≤ J := by
  refine ⟨fun h a ha => ComplementaryLemmas.mem_frobeniusCore.mp (h ha) 0, fun h a ha => ?_⟩
  refine ComplementaryLemmas.mem_frobeniusCore.mpr fun n => h ?_
  induction n with
  | zero => exact ha
  | succ n ih => rw [Function.iterate_succ_apply']; exact hK ih

/-- `A^0_cris = A_cris/I^[0]` is the zero ring.
Catalogue: nt-con-the-truncated-rings-a-r-cris-and-w-r-r. -/
theorem ACrys.trunc_zero_subsingleton (φ : ACrys O p →+* ACrys O p) :
    Subsingleton (ACrys.Trunc O p φ 0) :=
  Ideal.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr
    ((ComplementaryLemmas.le_frobeniusCore_iff le_top).mpr (ACrys.fil_zero O p).ge))

/-- `W^0(R) = W(R)/I^[0]W(R)` is the zero ring.
Catalogue: nt-con-the-truncated-rings-a-r-cris-and-w-r-r. -/
theorem ACrys.wittTrunc_zero_subsingleton : Subsingleton (ACrys.WittTrunc O p 0) :=
  Ideal.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr
    ((ComplementaryLemmas.le_frobeniusCore_iff le_top).mpr (by rw [ACrys.fil_zero, Ideal.comap_top])))

/-- `ker θ ⊆ Fil¹ A_cris`.
Catalogue: nt-con-the-truncated-rings-a-r-cris-and-w-r-r. -/
theorem ACrys.algebraMap_mem_fil_one (x : WittVector p (PreTilt O p))
    (hx : x ∈ RingHom.ker (fontaineTheta O p)) :
    algebraMap (WittVector p (PreTilt O p)) (ACrys O p) x ∈ ACrys.fil O p 1 := by
  show _ ∈ ⨅ n, _
  rw [Ideal.mem_iInf]
  intro n
  rw [Ideal.mem_comap, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]
  refine Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨{(1, ⟨x, hx⟩)}, ?_, ?_⟩)
  · rw [Multiset.map_singleton, Multiset.sum_singleton]
  · rw [Multiset.map_singleton, Multiset.prod_singleton, dpow_one_eq]

private theorem sum_antidiagonal_dpow_zero (x : RingHom.ker (fontaineTheta O p)) (k n : ℕ) :
    ∑ ij ∈ Finset.antidiagonal (k + 1), DividedPowerEnvelope.dpow ij.1 x *
        ((PadicInt.toZModPow (n + 1) ((p : ℤ_[p]) ^ (ij.2 - padicValNat p ij.2.factorial) *
          Ring.inverse ((ij.2.factorial / p ^ padicValNat p ij.2.factorial : ℕ) : ℤ_[p]))).val :
            𝒟) * algebraMap (WittVector p (PreTilt O p)) 𝒟 0 ^ ij.2 =
      DividedPowerEnvelope.dpow (k + 1) x := by
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt⟩
  rw [Finset.sum_eq_single (k + 1, 0) (fun ij hij hne => ?_)
    (fun h => absurd (Finset.mem_antidiagonal.mpr (add_zero _)) h)]
  · simp only [Nat.factorial_zero, padicValNat_one_right, Nat.sub_zero, pow_zero, Nat.div_one,
      Nat.cast_one, Ring.inverse_one, mul_one, map_one, ZMod.val_one]
  · have h2 : ij.2 ≠ 0 := fun h2 => hne (Prod.ext (show ij.1 = k + 1 by
      have := Finset.mem_antidiagonal.mp hij; omega) h2)
    rw [map_zero, zero_pow h2, mul_zero]

private theorem evalₐ_logOneAdd (x : RingHom.ker (fontaineTheta O p)) (n : ℕ) :
    AdicCompletion.evalₐ (Ideal.span {(p : 𝒟)}) n (ACrys.logOneAdd O p x 0) =
      Ideal.Quotient.mk _ (∑ k ∈ Finset.range (p ^ n),
        (-1) ^ k * (k.factorial : 𝒟) * DividedPowerEnvelope.dpow (k + 1) x) := by
  rw [ACrys.logOneAdd, AdicCompletion.evalₐ_mk]
  show Ideal.Quotient.mk _ (∑ k ∈ Finset.range (p ^ n), (-1) ^ k * (k.factorial : 𝒟) * _) = _
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  exact congrArg ((-1) ^ k * (k.factorial : 𝒟) * ·) (sum_antidiagonal_dpow_zero O p x k n)

private theorem evalₐ_algebraMap (y : WittVector p (PreTilt O p)) (n : ℕ) :
    AdicCompletion.evalₐ (Ideal.span {(p : 𝒟)}) n
        (algebraMap (WittVector p (PreTilt O p)) (ACrys O p) y) =
      Ideal.Quotient.mk _ (algebraMap (WittVector p (PreTilt O p)) 𝒟 y) := by
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]

private theorem sum_sub_mem_pdFil (x : RingHom.ker (fontaineTheta O p)) (n : ℕ) :
    (∑ k ∈ Finset.range (p ^ n),
      (-1) ^ k * (k.factorial : 𝒟) * DividedPowerEnvelope.dpow (k + 1) x) -
        algebraMap (WittVector p (PreTilt O p)) 𝒟 x ∈
      DividedPowerEnvelope.pdFil (RingHom.ker (fontaineTheta O p)) 2 := by
  obtain ⟨k, hk⟩ : ∃ k, p ^ n = k + 1 :=
    ⟨p ^ n - 1, (Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)).symm⟩
  rw [hk, Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, one_mul,
    zero_add, dpow_one_eq, add_sub_cancel_right]
  refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span
    ⟨{(j + 1 + 1, x)}, ?_, ?_⟩)
  · rw [Multiset.map_singleton, Multiset.sum_singleton]; omega
  · rw [Multiset.map_singleton, Multiset.prod_singleton]

private theorem evalₐ_logOneAdd_sub (x : RingHom.ker (fontaineTheta O p)) (n : ℕ) :
    AdicCompletion.evalₐ (Ideal.span {(p : 𝒟)}) n
        (ACrys.logOneAdd O p x 0 - algebraMap (WittVector p (PreTilt O p)) (ACrys O p) x) =
      Ideal.Quotient.mk _ ((∑ k ∈ Finset.range (p ^ n),
        (-1) ^ k * (k.factorial : 𝒟) * DividedPowerEnvelope.dpow (k + 1) x) -
          algebraMap (WittVector p (PreTilt O p)) 𝒟 x) := by
  rw [map_sub (AdicCompletion.evalₐ (Ideal.span {(p : 𝒟)}) n), evalₐ_algebraMap,
    evalₐ_logOneAdd, map_sub (Ideal.Quotient.mk (Ideal.span {(p : 𝒟)} ^ n))]

/-- `log(1 + x) ≡ x mod Fil² A_cris` for `x ∈ ker θ` (first-order term of the series, `w = 0`).
Catalogue: nt-con-fontaine-s-logarithm-map-on-the-tilt. -/
theorem ACrys.logOneAdd_sub_mem_fil_two (x : RingHom.ker (fontaineTheta O p)) :
    ACrys.logOneAdd O p x 0 - algebraMap (WittVector p (PreTilt O p)) (ACrys O p) x ∈
      ACrys.fil O p 2 := by
  show _ ∈ ⨅ n, _
  rw [Ideal.mem_iInf]
  intro n
  rw [Ideal.mem_comap, evalₐ_logOneAdd_sub]
  exact Ideal.mem_map_of_mem _ (sum_sub_mem_pdFil O p x n)

/-- `c_j j! ≡ p^j mod p^N`, `c_j ∈ [0, p^N)` the residue of `p^j/j! ∈ ℤ_p`. -/
private theorem pow_dvd_pow_sub_coeff_mul_factorial (j N : ℕ) :
    (p : ℤ) ^ N ∣ (p : ℤ) ^ j - ((PadicInt.toZModPow N ((p : ℤ_[p]) ^
      (j - padicValNat p j.factorial) * Ring.inverse ((j.factorial / p ^ padicValNat p
        j.factorial : ℕ) : ℤ_[p]))).val : ℤ) * j.factorial := by
  have hp := (Fact.out : p.Prime)
  set v := padicValNat p j.factorial
  set m := j.factorial / p ^ v
  have hm : m * p ^ v = j.factorial := Nat.div_mul_cancel pow_padicValNat_dvd
  have hmu : IsUnit (m : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, hp.coprime_iff_not_dvd]
    intro h
    refine pow_succ_padicValNat_not_dvd (p := p) j.factorial_ne_zero ?_
    calc p ^ (v + 1) = p * p ^ v := pow_succ' _ _
      _ ∣ m * p ^ v := mul_dvd_mul_right h _
      _ = j.factorial := hm
  have key : (p : ℤ_[p]) ^ (j - v) * Ring.inverse (m : ℤ_[p]) * j.factorial = p ^ j := by
    have h1 := Ring.inverse_mul_cancel _ hmu
    have h2 : (p : ℤ_[p]) ^ (j - v) * p ^ v = p ^ j := by
      rw [← pow_add, Nat.sub_add_cancel (padicValNat_factorial_le p j)]
    rw [← hm, Nat.cast_mul, Nat.cast_pow]
    linear_combination ((p : ℤ_[p]) ^ (j - v) * p ^ v) * h1 + h2
  rw [show (p : ℤ) ^ N = ((p ^ N : ℕ) : ℤ) by push_cast; rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, ← map_natCast (PadicInt.toZModPow N) j.factorial, ← map_mul, key,
    map_pow, map_natCast, sub_self]

/-- `log(1 + y)` does not depend on the decomposition `y = y₀ + p w`: for `w ∈ ker θ`, the
decompositions `y₀ = p w, w = 0` and `y₀ = 0, w` give the same value (`γ_k(p w) = p^k γ_k(w)`,
`w^k = k! γ_k(w)`, and the residue `c_k` of `p^k/k!` satisfies `c_k k! ≡ p^k mod p^{n+1}`).
Catalogue: nt-con-fontaine-s-logarithm-map-on-the-tilt. -/
theorem ACrys.logOneAdd_natCast_mul (w : WittVector p (PreTilt O p))
    (hw : w ∈ RingHom.ker (fontaineTheta O p)) :
    ACrys.logOneAdd O p ⟨p * w, Ideal.mul_mem_left _ _ hw⟩ 0 = ACrys.logOneAdd O p 0 w := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [ACrys.logOneAdd, ACrys.logOneAdd, AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
  show Ideal.Quotient.mk _ (∑ k ∈ Finset.range (p ^ n), (-1) ^ k * (k.factorial : 𝒟) * _) =
    Ideal.Quotient.mk _ (∑ k ∈ Finset.range (p ^ n), (-1) ^ k * (k.factorial : 𝒟) * _)
  rw [Ideal.Quotient.eq, ← Finset.sum_sub_distrib, Ideal.span_singleton_pow]
  refine Ideal.sum_mem _ fun k _ => ?_
  rw [← mul_sub, Ideal.mem_span_singleton]
  refine dvd_mul_of_dvd_right ?_ _
  have : Fact (1 < p ^ (n + 1)) :=
    ⟨Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt⟩
  rw [Finset.sum_eq_single (k + 1, 0) (fun ij hij hne => ?_)
      (fun h => absurd (Finset.mem_antidiagonal.mpr (add_zero _)) h),
    Finset.sum_eq_single (0, k + 1) (fun ij hij hne => ?_)
      (fun h => absurd (Finset.mem_antidiagonal.mpr (zero_add _)) h)]
  · have hd := Int.cast_dvd_cast (α := 𝒟) _ _
      (pow_dvd_pow_sub_coeff_mul_factorial p (k + 1) (n + 1))
    push_cast at hd
    have e0 : DividedPowerEnvelope.dpow 0 (0 : RingHom.ker (fontaineTheta O p)) = 1 := by
      rw [DividedPowerEnvelope.dpow, DividedPowerAlgebra.dp_zero, map_one]
    have e1 : DividedPowerEnvelope.dpow (k + 1)
        (⟨p * w, Ideal.mul_mem_left _ _ hw⟩ : RingHom.ker (fontaineTheta O p)) =
          (p : 𝒟) ^ (k + 1) * DividedPowerEnvelope.dpow (k + 1) ⟨w, hw⟩ := by
      rw [show (⟨p * w, Ideal.mul_mem_left _ _ hw⟩ : RingHom.ker (fontaineTheta O p)) =
          (p : WittVector p (PreTilt O p)) • ⟨w, hw⟩ from rfl, DividedPowerEnvelope.dpow,
        DividedPowerAlgebra.dp_smul, Algebra.smul_def, map_mul, Ideal.Quotient.mk_algebraMap,
        map_pow, map_natCast]
      rfl
    have e2 : algebraMap (WittVector p (PreTilt O p)) 𝒟 w ^ (k + 1) =
        ((k + 1).factorial : 𝒟) * DividedPowerEnvelope.dpow (k + 1) ⟨w, hw⟩ := by
      rw [DividedPowerEnvelope.dpow, ← map_natCast (Ideal.Quotient.mk _), ← map_mul,
        DividedPowerAlgebra.natFactorial_mul_dp_eq, map_pow]
      exact congrArg (· ^ (k + 1)) (dpow_one_eq O p ⟨w, hw⟩).symm
    simp only [Nat.factorial_zero, padicValNat_one_right, Nat.sub_zero, pow_zero, Nat.div_one,
      Nat.cast_one, Ring.inverse_one, mul_one, map_one, ZMod.val_one, e0, one_mul, e1, e2]
    calc (p : 𝒟) ^ n ∣ (p : 𝒟) ^ (n + 1) := pow_dvd_pow _ n.le_succ
      _ ∣ _ := dvd_mul_of_dvd_left hd (DividedPowerEnvelope.dpow (k + 1) ⟨w, hw⟩)
      _ = _ := by ring
  · have h1 : ij.1 ≠ 0 := fun h1 => hne (Prod.ext h1 (show ij.2 = k + 1 by
      have := Finset.mem_antidiagonal.mp hij; omega))
    rw [DividedPowerEnvelope.dpow, DividedPowerAlgebra.dp_null_of_ne_zero h1, map_zero,
      zero_mul, zero_mul]
  · have h2 : ij.2 ≠ 0 := fun h2 => hne (Prod.ext (show ij.1 = k + 1 by
      have := Finset.mem_antidiagonal.mp hij; omega) h2)
    rw [map_zero, zero_pow h2, mul_zero]

/-- `θ` on `D_A(ker θ)`: `γ_n(x) ↦ 0^n` for `x ∈ ker θ` (the divided powers of the ideal `0`). -/
private def thetaEnvelope : 𝒟 →+* O :=
  letI : Algebra (WittVector p (PreTilt O p)) O := (fontaineTheta O p).toAlgebra
  Ideal.Quotient.lift _ (DividedPowerAlgebra.lift' (R := WittVector p (PreTilt O p))
      (M := RingHom.ker (fontaineTheta O p)) (A := O) (f := fun nm => (0 : O) ^ nm.1)
      (fun _ => pow_zero _)
      (fun n r m => by
        show (0 : O) ^ n = r ^ n • (0 : O) ^ n
        rw [← smul_pow, smul_zero])
      (fun n q m => by
        show (0 : O) ^ n * 0 ^ q = (n + q).choose n • (0 : O) ^ (n + q)
        rw [← pow_add]
        rcases Nat.eq_zero_or_pos (n + q) with h | h
        · rw [h, (Nat.add_eq_zero_iff.mp h).1, pow_zero, Nat.choose_zero_right, one_smul]
        · rw [zero_pow h.ne', smul_zero])
      (fun n u v => by
        show (0 : O) ^ n = ∑ kl ∈ Finset.antidiagonal n, (0 : O) ^ kl.1 * 0 ^ kl.2
        rw [Finset.sum_congr rfl fun kl hkl => by rw [← pow_add, Finset.mem_antidiagonal.mp hkl],
          Finset.sum_const, Finset.Nat.card_antidiagonal]
        rcases n with _ | n
        · rw [pow_zero, zero_add, one_smul]
        · rw [zero_pow n.succ_ne_zero, smul_zero])).toRingHom
    fun r hr => by
    refine (Ideal.span_le (I := RingHom.ker _).mpr ?_) hr
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      DividedPowerAlgebra.lift'_apply_dp, AlgHom.commutes, RingHom.algebraMap_toAlgebra,
      RingHom.mem_ker.mp x.2]
    exact sub_eq_zero.mpr (pow_one (0 : O))

private theorem thetaEnvelope_algebraMap (a : WittVector p (PreTilt O p)) :
    thetaEnvelope O p (algebraMap (WittVector p (PreTilt O p)) 𝒟 a) = fontaineTheta O p a := by
  let : Algebra (WittVector p (PreTilt O p)) O := (fontaineTheta O p).toAlgebra
  rw [← Ideal.Quotient.mk_algebraMap, thetaEnvelope]
  erw [Ideal.Quotient.lift_mk]
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes, RingHom.algebraMap_toAlgebra]

private theorem thetaEnvelope_dpow (n : ℕ) (x : RingHom.ker (fontaineTheta O p)) :
    thetaEnvelope O p (DividedPowerEnvelope.dpow n x) = 0 ^ n := by
  let : Algebra (WittVector p (PreTilt O p)) O := (fontaineTheta O p).toAlgebra
  rw [DividedPowerEnvelope.dpow, thetaEnvelope]
  erw [Ideal.Quotient.lift_mk]
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, DividedPowerAlgebra.lift'_apply_dp]

private theorem thetaEnvelope_pdFil_one {b : 𝒟}
    (hb : b ∈ DividedPowerEnvelope.pdFil (RingHom.ker (fontaineTheta O p)) 1) :
    thetaEnvelope O p b = 0 := by
  refine (Ideal.span_le (I := RingHom.ker (thetaEnvelope O p)).mpr ?_) hb
  rintro _ ⟨s, hs, rfl⟩
  have key : ∀ t : Multiset (ℕ × RingHom.ker (fontaineTheta O p)),
      thetaEnvelope O p (t.map fun nx => DividedPowerEnvelope.dpow nx.1 nx.2).prod =
        0 ^ (t.map Prod.fst).sum := fun t =>
    Multiset.induction_on t (by rw [Multiset.map_zero, Multiset.map_zero, Multiset.prod_zero,
      Multiset.sum_zero, pow_zero, map_one]) fun a t ih => by
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, ih, Multiset.map_cons,
        Multiset.sum_cons, pow_add, thetaEnvelope_dpow]
  rw [SetLike.mem_coe, RingHom.mem_ker, key, zero_pow (Nat.one_le_iff_ne_zero.mp hs)]

/-- `Fil¹ W(R) ⊆ ker θ`: `θ` kills every `a ∈ W(R)` whose image lies in `Fil¹ A_cris` (through
`θ : D_A(ker θ) → O` and the `p`-adic separatedness of `O`); so `Fil^r A_cris ≠ A_cris` for
`r ≥ 1`.
Catalogue: nt-con-the-truncated-rings-a-r-cris-and-w-r-r. -/
theorem ACrys.fontaineTheta_eq_zero_of_mem_fil_one (a : WittVector p (PreTilt O p))
    (ha : algebraMap (WittVector p (PreTilt O p)) (ACrys O p) a ∈ ACrys.fil O p 1) :
    fontaineTheta O p a = 0 := by
  refine IsHausdorff.haus (inferInstance : IsHausdorff (Ideal.span {(p : O)}) O) _ fun n => ?_
  unfold ACrys.fil at ha
  have h := Ideal.mem_iInf.mp ha n
  rw [Ideal.mem_comap, evalₐ_algebraMap] at h
  obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h
  rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hba
  obtain ⟨c, hc⟩ := hba
  have hθ := congrArg (thetaEnvelope O p) hc
  rw [map_sub, thetaEnvelope_pdFil_one O p hb, thetaEnvelope_algebraMap, map_mul, map_pow,
    map_natCast, zero_sub] at hθ
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact ⟨-thetaEnvelope O p c, by rw [mul_neg, ← hθ, neg_neg]⟩

/-- `I^[1]W(R)` consists of the `x ∈ W(R)` with `θ(φⁿ(x)) = 0` for every `n` (Fontaine–Ouyang,
proof of Lemma 6.19), not of all the `x` with `θ(x) = 0`.
Catalogue: nt-con-the-truncated-rings-a-r-cris-and-w-r-r. -/
theorem ACrys.mk_eq_zero_wittTrunc_one_iff (x : WittVector p (PreTilt O p)) :
    (Ideal.Quotient.mk _ x : ACrys.WittTrunc O p 1) = 0 ↔
      ∀ n : ℕ, fontaineTheta O p (WittVector.frobenius^[n] x) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, ComplementaryLemmas.mem_frobeniusCore]
  exact forall_congr' fun n => ⟨ACrys.fontaineTheta_eq_zero_of_mem_fil_one O p _,
    fun h => ACrys.algebraMap_mem_fil_one O p _ (RingHom.mem_ker.mpr h)⟩

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
private theorem frobenius_iterate_teichmuller (x : PreTilt O p) (n : ℕ) :
    WittVector.frobenius^[n] (teichmuller p x) = teichmuller p x ^ p ^ n := by
  induction n with
  | zero => rw [Function.iterate_zero_apply, pow_zero, pow_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_pow, frobenius_eq_map_frobenius, map_teichmuller,
      frobenius_def, map_pow, ← pow_mul, pow_succ']

/-- `π_ε = [ε] - 1` with `ε♯ = 1` vanishes in `W^1(R)` (it generates `I^[1]W(R)` for `O = 𝒪_C`,
Lemma 6.19).
Catalogue: nt-con-the-truncated-rings-a-r-cris-and-w-r-r. -/
theorem ACrys.mk_teichmuller_sub_one_wittTrunc_one (ε : PreTilt O p) (hε : ε.untilt = 1) :
    (Ideal.Quotient.mk _ (teichmuller p ε - 1) : ACrys.WittTrunc O p 1) = 0 := by
  refine (ACrys.mk_eq_zero_wittTrunc_one_iff O p _).mpr fun n => ?_
  rw [iterate_map_sub, iterate_map_one, frobenius_iterate_teichmuller, map_sub, map_pow,
    fontaineTheta_teichmuller, hε, one_pow, map_one, sub_self]

/-- For a `φ` that extends the Witt vector Frobenius, `I^[r]W(R) = W(R) ∩ I^[r]`: the natural map
`W^r(R) → A^r_cris` exists and is injective (Proposition 6.23).
Catalogue: nt-con-the-truncated-rings-a-r-cris-and-w-r-r. -/
theorem ACrys.mk_algebraMap_eq_zero_trunc_iff (φ : ACrys O p →+* ACrys O p)
    (hφ : ∀ w : WittVector p (PreTilt O p),
      φ (algebraMap (WittVector p (PreTilt O p)) (ACrys O p) w) =
        algebraMap (WittVector p (PreTilt O p)) (ACrys O p) (WittVector.frobenius w))
    (r : ℕ) (x : WittVector p (PreTilt O p)) :
    (Ideal.Quotient.mk _ (algebraMap (WittVector p (PreTilt O p)) (ACrys O p) x) :
        ACrys.Trunc O p φ r) = 0 ↔
      (Ideal.Quotient.mk _ x : ACrys.WittTrunc O p r) = 0 := by
  have h (n : ℕ) : φ^[n] (algebraMap (WittVector p (PreTilt O p)) (ACrys O p) x) =
      algebraMap (WittVector p (PreTilt O p)) (ACrys O p) (WittVector.frobenius^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hφ, Function.iterate_succ_apply']
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
    ComplementaryLemmas.mem_frobeniusCore, ComplementaryLemmas.mem_frobeniusCore]
  simp only [h, Ideal.mem_comap]

open ComplementaryLemmas.PadicComplexIntegers in
/-- For the ring `O` of integers of `ℂ_p`, the ideal `I^[1]W(R)` is smaller than `ker θ`: the
element `[p♭] - p` of `ker θ` does not vanish in `W^1(R)`, since `θ(φ([p♭] - p)) = p ^ p - p`.
Catalogue: nt-con-the-truncated-rings-a-r-cris-and-w-r-r. -/
theorem ACrys.exists_mk_ne_zero_wittTrunc_one (p : ℕ) [Fact p.Prime] :
    ∃ x ∈ RingHom.ker (fontaineTheta (Integers p) p),
      (Ideal.Quotient.mk _ x : ACrys.WittTrunc (Integers p) p 1) ≠ 0 :=
  ⟨_, teichmuller_flat_sub_mem_ker p, fun h => fontaineTheta_frobenius_ne_zero p
    ((ACrys.mk_eq_zero_wittTrunc_one_iff (Integers p) p _).mp h 1)⟩

/-- Where the Witt vector Frobenius moves an element out of `ker θ`, the ideal `I^[1]` of the
Frobenius `φ` of `A_cris` is smaller than `Fil¹ A_cris`: an element of `Fil¹ A_cris` does not vanish
in `A^1_cris`.
Catalogue: nt-con-the-truncated-rings-a-r-cris-and-w-r-r. -/
theorem ACrys.exists_mk_ne_zero_trunc_one (x : WittVector p (PreTilt O p))
    (hx : x ∈ RingHom.ker (fontaineTheta O p))
    (h : fontaineTheta O p (WittVector.frobenius x) ≠ 0) :
    ∃ φ : ACrys O p →+* ACrys O p,
      (∀ w : WittVector p (PreTilt O p),
        φ (algebraMap (WittVector p (PreTilt O p)) (ACrys O p) w) =
          algebraMap (WittVector p (PreTilt O p)) (ACrys O p) (WittVector.frobenius w)) ∧
      ∃ a ∈ ACrys.fil O p 1, (Ideal.Quotient.mk _ a : ACrys.Trunc O p φ 1) ≠ 0 := by
  obtain ⟨φ, hφ, -⟩ := ComplementaryLemmas.CrystallineFrobenius.exists_frobenius O p
  exact ⟨φ, hφ, _, ACrys.algebraMap_mem_fil_one O p x hx, fun h0 => h
    ((ACrys.mk_eq_zero_wittTrunc_one_iff O p x).mp
      ((ACrys.mk_algebraMap_eq_zero_trunc_iff O p φ hφ 1 x).mp h0) 1)⟩

open ComplementaryLemmas.PadicComplexIntegers in
/-- For the ring `O` of integers of `ℂ_p` and the Frobenius `φ` of `A_cris`, an element of
`Fil¹ A_cris` does not vanish in `A^1_cris`.
Catalogue: nt-con-the-truncated-rings-a-r-cris-and-w-r-r. -/
theorem ACrys.exists_mk_ne_zero_trunc_one_padicComplex (p : ℕ) [Fact p.Prime] :
    ∃ φ : ACrys (Integers p) p →+* ACrys (Integers p) p,
      (∀ w : WittVector p (PreTilt (Integers p) p),
        φ (algebraMap (WittVector p (PreTilt (Integers p) p)) (ACrys (Integers p) p) w) =
          algebraMap (WittVector p (PreTilt (Integers p) p)) (ACrys (Integers p) p)
            (WittVector.frobenius w)) ∧
      ∃ a ∈ ACrys.fil (Integers p) p 1,
        (Ideal.Quotient.mk _ a : ACrys.Trunc (Integers p) p φ 1) ≠ 0 :=
  ACrys.exists_mk_ne_zero_trunc_one (Integers p) p _ (teichmuller_flat_sub_mem_ker p)
    (fontaineTheta_frobenius_ne_zero p)

private theorem logOneAdd_mk_zero (h : (0 : WittVector p (PreTilt O p)) ∈
    RingHom.ker (fontaineTheta O p)) : ACrys.logOneAdd O p ⟨0, h⟩ 0 = 0 := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [show (⟨0, h⟩ : RingHom.ker (fontaineTheta O p)) = 0 from rfl, ACrys.logOneAdd,
    AdicCompletion.evalₐ_mk, map_zero (AdicCompletion.evalₐ (Ideal.span {(p : 𝒟)}) n)]
  show Ideal.Quotient.mk _ (∑ k ∈ Finset.range (p ^ n), (-1) ^ k * (k.factorial : 𝒟) * _) = 0
  rw [Finset.sum_eq_zero fun k _ => ?_, map_zero]
  rw [Finset.sum_eq_zero fun ij hij => ?_, mul_zero]
  by_cases h1 : ij.1 = 0
  · have h2 : ij.2 ≠ 0 := by have := Finset.mem_antidiagonal.mp hij; omega
    rw [map_zero, zero_pow h2, mul_zero]
  · rw [DividedPowerEnvelope.dpow, DividedPowerAlgebra.dp_null_of_ne_zero h1, map_zero, zero_mul,
      zero_mul]

open scoped Classical in
/-- `log[1] = 0`.
Catalogue: nt-con-fontaine-s-logarithm-map-on-the-tilt. -/
theorem PreTilt.fontaineLog_one : PreTilt.fontaineLog O p 1 = 0 := by
  have h : ∃ m, PreTilt.coeff 0 ((1 : PreTilt O p) ^ p ^ m) = 1 := ⟨0, by rw [one_pow, map_one]⟩
  have h₀ : teichmuller p ((1 : PreTilt O p) ^ p ^ Nat.find h) - 1 ∈
      RingHom.ker (fontaineTheta O p) := by
    rw [one_pow, map_one, sub_self]
    exact zero_mem _
  rw [PreTilt.fontaineLog, dif_pos h, dif_pos h₀]
  simp only [one_pow, map_one, sub_self, logOneAdd_mk_zero, ACrysRat.divNat,
    IsLocalization.mk'_zero]

open scoped Classical in
/-- Step (2) at `m = 1`: if `x ∉ U_R¹` but `(x^p)♯ = 1`, then `log[x] = p^{-1} log[x^p]`.
Catalogue: nt-con-fontaine-s-logarithm-map-on-the-tilt. -/
theorem PreTilt.fontaineLog_of_pow_eq_one (x : PreTilt O p) (hx : PreTilt.coeff 0 x ≠ 1)
    (hxp : (x ^ p ^ 1).untilt = 1) :
    PreTilt.fontaineLog O p x = ACrysRat.divNat O p (ACrys.logOneAdd O p
      ⟨teichmuller p (x ^ p ^ 1) - 1, by
        rw [RingHom.mem_ker, map_sub, fontaineTheta_teichmuller, hxp, map_one, sub_self]⟩ 0)
      (p ^ 1) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) := by
  have hc : PreTilt.coeff 0 (x ^ p ^ 1) = 1 := by
    rw [← PreTilt.mk_untilt_eq_coeff_zero, hxp, map_one]
  have h : ∃ m, PreTilt.coeff 0 (x ^ p ^ m) = 1 := ⟨1, hc⟩
  have h1 : Nat.find h = 1 := (Nat.find_eq_iff h).mpr ⟨hc, fun n hn => by
    rw [Nat.lt_one_iff.mp hn, pow_zero, pow_one]; exact hx⟩
  have h₀ : teichmuller p (x ^ p ^ Nat.find h) - 1 ∈ RingHom.ker (fontaineTheta O p) := by
    rw [h1, RingHom.mem_ker, map_sub, fontaineTheta_teichmuller, hxp, map_one, sub_self]
  rw [PreTilt.fontaineLog, dif_pos h, dif_pos h₀]
  simp only [h1]

/-- `0 = log[1] ∈ U`.
Catalogue: nt-con-u-log-u-r-and-its-exact-sequence-diagram. -/
theorem PreTilt.zero_mem_fontaineLogImage : (0 : ACrysRat O p) ∈ PreTilt.fontaineLogImage O p :=
  ⟨1, ⟨0, by rw [one_pow, map_one]⟩, PreTilt.fontaineLog_one O p⟩

/-- `U` contains `log[x]` for `x` with `x^p ∈ U_R¹`, not only for `x ∈ U_R¹`.
Catalogue: nt-con-u-log-u-r-and-its-exact-sequence-diagram. -/
theorem PreTilt.fontaineLog_mem_fontaineLogImage (x : PreTilt O p)
    (hxp : PreTilt.coeff 0 (x ^ p) = 1) :
    PreTilt.fontaineLog O p x ∈ PreTilt.fontaineLogImage O p :=
  ⟨x, ⟨1, by rwa [pow_one]⟩, rfl⟩

/-- `U` contains `log[x]` for every `x ∈ U_R¹` (`x^{(0)} ≡ 1 mod p`), in particular for `x` with
`x♯ ∉ μ_{p^∞}` (e.g. `x♯ = 1 + p`).
Catalogue: nt-con-u-log-u-r-and-its-exact-sequence-diagram. -/
theorem PreTilt.fontaineLog_mem_fontaineLogImage_of_coeff_zero (x : PreTilt O p)
    (hx : PreTilt.coeff 0 x = 1) : PreTilt.fontaineLog O p x ∈ PreTilt.fontaineLogImage O p :=
  ⟨x, ⟨0, by rwa [pow_zero, pow_one]⟩, rfl⟩

private theorem mul_divNat (a : ACrys O p) (n : ℕ) (hn : n ≠ 0) :
    (n : ACrysRat O p) * ACrysRat.divNat O p a n hn = algebraMap _ _ a := by
  rw [ACrysRat.divNat, ← map_natCast (algebraMap (ACrys O p) (ACrysRat O p))]
  exact IsLocalization.mk'_spec' (ACrysRat O p) a ⟨_, Submonoid.mem_map_of_mem
    (Nat.castRingHom (ACrys O p)) (mem_nonZeroDivisors_of_ne_zero hn)⟩

private theorem divNat_of_eq_one (a : ACrys O p) (n : ℕ) (hn : n ≠ 0) (h : n = 1) :
    ACrysRat.divNat O p a n hn = algebraMap _ _ a := by
  subst h
  have := mul_divNat O p a 1 hn
  rwa [Nat.cast_one, one_mul] at this

open scoped Classical in
/-- Step (1) on `U_R¹`, including `x` with `x♯ ∉ μ_{p^∞}`: for `θ` onto (as for `𝒪_C`) and
`x^{(0)} ≡ 1 mod p`, `log[x] = log(1 + ([x] - 1))` with `[x] - 1 = y₀ + p w`, `y₀ ∈ ker θ`.
Catalogue: nt-con-fontaine-s-logarithm-map-on-the-tilt. -/
theorem PreTilt.fontaineLog_of_coeff_zero_eq_one (hθ : Function.Surjective (fontaineTheta O p))
    (x : PreTilt O p) (hx : PreTilt.coeff 0 x = 1) :
    ∃ (y : RingHom.ker (fontaineTheta O p)) (w : WittVector p (PreTilt O p)),
      teichmuller p x - 1 = y + p * w ∧
        PreTilt.fontaineLog O p x =
          algebraMap (ACrys O p) (ACrysRat O p) (ACrys.logOneAdd O p y w) := by
  have h : ∃ m, PreTilt.coeff 0 (x ^ p ^ m) = 1 := ⟨0, by rwa [pow_zero, pow_one]⟩
  have h0 : Nat.find h = 0 := (Nat.find_eq_zero h).mpr (by rwa [pow_zero, pow_one])
  have hp1 : p ^ Nat.find h = 1 := by rw [h0, pow_zero]
  have hxm : x ^ p ^ Nat.find h = x := by rw [hp1, pow_one]
  rw [PreTilt.fontaineLog, dif_pos h]
  split_ifs with h₀ hy
  · refine ⟨⟨_, h₀⟩, 0, ?_, divNat_of_eq_one O p _ _ _ hp1⟩
    show teichmuller p x - 1 = teichmuller p (x ^ p ^ Nat.find h) - 1 + p * 0
    rw [hxm, mul_zero, add_zero]
  · exact ⟨hy.choose, hy.choose_spec.choose,
      (congrArg (fun z => teichmuller p z - 1) hxm).symm.trans hy.choose_spec.choose_spec,
      divNat_of_eq_one O p _ _ _ hp1⟩
  · refine absurd ?_ hy
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (show Ideal.Quotient.mk (Ideal.span {(p : O)}) (x.untilt - 1) = 0 by
        rw [map_sub, PreTilt.mk_untilt_eq_coeff_zero, hx, map_one, sub_self]))
    obtain ⟨w, hw⟩ := hθ c
    refine ⟨⟨teichmuller p (x ^ p ^ Nat.find h) - 1 - p * w, ?_⟩, w, (sub_add_cancel _ _).symm⟩
    rw [RingHom.mem_ker, map_sub, map_sub, map_mul, fontaineTheta_teichmuller, hxm, map_one,
      map_natCast, hw, ← hc, mul_comm, sub_self]

open scoped Classical in
/-- Test (defining form of `t = log[ε]`): for `ε♯ = 1`,
`log[ε] = log(1 + ([ε] - 1)) = Σ_{n≥1} (-1)^{n+1} (n-1)! γ_n([ε] - 1)`.
Catalogue: nt-con-fontaine-s-logarithm-map-on-the-tilt. -/
theorem PreTilt.fontaineLog_of_untilt_eq_one (ε : PreTilt O p) (hε : ε.untilt = 1) :
    PreTilt.fontaineLog O p ε = algebraMap (ACrys O p) (ACrysRat O p)
      (ACrys.logOneAdd O p ⟨teichmuller p ε - 1, by
        rw [RingHom.mem_ker, map_sub, fontaineTheta_teichmuller, hε, map_one, sub_self]⟩ 0) := by
  have hc : PreTilt.coeff 0 ε = 1 := by rw [← PreTilt.mk_untilt_eq_coeff_zero, hε, map_one]
  have h : ∃ m, PreTilt.coeff 0 (ε ^ p ^ m) = 1 := ⟨0, by rwa [pow_zero, pow_one]⟩
  have h0 : Nat.find h = 0 := (Nat.find_eq_zero h).mpr (by rwa [pow_zero, pow_one])
  have h₀ : teichmuller p (ε ^ p ^ Nat.find h) - 1 ∈ RingHom.ker (fontaineTheta O p) := by
    rw [h0, pow_zero, pow_one, RingHom.mem_ker, map_sub, fontaineTheta_teichmuller, hε, map_one,
      sub_self]
  rw [PreTilt.fontaineLog, dif_pos h, dif_pos h₀]
  simp only [h0, pow_zero, pow_one, ACrysRat.divNat]
  rw [IsLocalization.mk'_eq_iff_eq_mul]
  simp only [map_one, mul_one]

/-- `p · t⟨p-1⟩ = t^{p-1}`.
Catalogue: nt-con-the-elements-t-n-a-cris. -/
theorem ACrys.natCast_mul_tBracket_sub_one (t : ACrys O p) :
    (p : ACrysRat O p) * ACrys.tBracket O p t (p - 1) =
      algebraMap (ACrys O p) (ACrysRat O p) (t ^ (p - 1)) := by
  have hp : (p - 1) / (p - 1) = 1 :=
    Nat.div_self (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
  have e : ACrys.tBracket O p t (p - 1) =
      ACrysRat.divNat O p (t ^ (p - 1)) p (Fact.out : p.Prime).ne_zero := by
    simp only [ACrys.tBracket, hp, pow_one, Nat.factorial_one, mul_one]
  rw [e, mul_divNat]

/-- `t⟨n⟩ = t^n` for `n < p - 1`.
Catalogue: nt-con-the-elements-t-n-a-cris. -/
theorem ACrys.tBracket_of_lt (t : ACrys O p) {n : ℕ} (hn : n < p - 1) :
    ACrys.tBracket O p t n = algebraMap (ACrys O p) (ACrysRat O p) (t ^ n) := by
  have e : ACrys.tBracket O p t n = ACrysRat.divNat O p (t ^ n) 1 one_ne_zero := by
    simp only [ACrys.tBracket, Nat.div_eq_of_lt hn, pow_zero, Nat.factorial_zero, mul_one]
  have := mul_divNat O p (t ^ n) 1 one_ne_zero
  rwa [Nat.cast_one, one_mul, ← e] at this

/-- For `p = 2`, `t⟨n⟩ = t^n/(2^n n!)`.
Catalogue: nt-con-the-elements-t-n-a-cris. -/
theorem ACrys.tBracket_of_eq_two (hp : p = 2) (t : ACrys O p) (n : ℕ) :
    ACrys.tBracket O p t n = ACrysRat.divNat O p (t ^ n) (p ^ n * n.factorial)
      (mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (Nat.factorial_ne_zero n)) := by
  subst hp
  simp only [ACrys.tBracket, show 2 - 1 = 1 from rfl, Nat.div_one]

/-- `Fil^r_p A ⊆ Fil^r A`.
Catalogue: nt-con-fil-r-a-and-fil-r-a-for-a-subring-a-of-a-cris. -/
theorem ACrys.mem_filSubring_of_mem_filFrob (φ : ACrys O p →+* ACrys O p)
    (A : Subring (ACrys O p)) (r : ℕ) (a : A) (ha : a ∈ ACrys.filFrob O p φ A r) :
    a ∈ ACrys.filSubring O p A r := by
  change _ ∧ _ at ha
  exact ha.1

/-- For `φ(A) ⊆ A`: `p^r · Fil^r A ⊆ Fil^r_p A`.
Catalogue: nt-con-fil-r-a-and-fil-r-a-for-a-subring-a-of-a-cris. -/
theorem ACrys.pow_mul_mem_filFrob (φ : ACrys O p →+* ACrys O p) (A : Subring (ACrys O p))
    (hA : ∀ a ∈ A, φ a ∈ A) (r : ℕ) (a : A) (ha : a ∈ ACrys.filSubring O p A r) :
    (p : A) ^ r * a ∈ ACrys.filFrob O p φ A r := by
  change _ ∧ _
  exact ⟨Ideal.mul_mem_left _ _ ha, ⟨φ a, hA _ a.2⟩, by
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, SubringClass.coe_natCast, map_mul, map_pow,
      map_natCast]⟩

/-- For `φ(A) ⊆ A`: `Fil^0_p A = A`.
Catalogue: nt-con-fil-r-a-and-fil-r-a-for-a-subring-a-of-a-cris. -/
theorem ACrys.filFrob_zero (φ : ACrys O p →+* ACrys O p) (A : Subring (ACrys O p))
    (hA : ∀ a ∈ A, φ a ∈ A) : ACrys.filFrob O p φ A 0 = ⊤ := by
  refine eq_top_iff.mpr fun a _ => ?_
  change _ ∧ _
  refine ⟨?_, ⟨φ a, hA _ a.2⟩, by simp only [pow_zero, one_mul]⟩
  rw [ACrys.filSubring, Ideal.mem_comap, ACrys.fil_zero]
  exact Submodule.mem_top

private theorem fil_antitone : Antitone (ACrys.fil O p) := fun _ _ h => by
  unfold ACrys.fil DividedPowerEnvelope.pdFil
  exact iInf_mono fun _ => Ideal.comap_mono (Ideal.map_mono
    (Ideal.span_mono fun _ ⟨s, hs, hy⟩ => ⟨s, h.trans hs, hy⟩))

/-- `Fil^r A` is proper for `r ≥ 1`: `1 ∉ Fil^r A` (as `θ(1) = 1 ≠ 0`, `p` not a unit of `O`).
Catalogue: nt-con-fil-r-a-and-fil-r-a-for-a-subring-a-of-a-cris. -/
theorem ACrys.one_not_mem_filSubring (A : Subring (ACrys O p)) {r : ℕ} (hr : 1 ≤ r) :
    (1 : A) ∉ ACrys.filSubring O p A r := by
  intro h
  rw [ACrys.filSubring, Ideal.mem_comap] at h
  have h1 : algebraMap (WittVector p (PreTilt O p)) (ACrys O p) 1 ∈ ACrys.fil O p 1 := by
    rw [map_one]; exact fil_antitone O p hr h
  have h2 := ACrys.fontaineTheta_eq_zero_of_mem_fil_one O p 1 h1
  rw [map_one] at h2
  have : Subsingleton O := subsingleton_of_zero_eq_one h2.symm
  exact (Fact.out : ¬IsUnit (p : O)) (isUnit_of_subsingleton _)

private theorem coeff_pow_pow_eq_one (ε : PreTilt O p) (hε : ε.untilt = 1) (n : ℕ) :
    PreTilt.coeff n ε ^ p ^ n = 1 := by
  have key : ∀ k, PreTilt.coeff k ε ^ p ^ k = PreTilt.coeff 0 ε := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_one]
    | succ k ih => rw [pow_succ', pow_mul, PreTilt.coeff_pow_p, ih]
  rw [key, ← PreTilt.mk_untilt_eq_coeff_zero, hε, map_one]

/-- `ε^1 = ε`.
Catalogue: nt-con-the-elements-q-p-0-and-q-1-q. -/
theorem PreTilt.cyclotomicPow_one_right (ε : PreTilt O p) (hε : ε.untilt = 1) :
    PreTilt.cyclotomicPow O p ε hε 1 = ε := by
  refine Perfection.ext fun n => ?_
  show PreTilt.coeff n ε ^ (PadicInt.toZModPow n 1).val = PreTilt.coeff n ε
  rw [map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 (coeff_pow_pow_eq_one O p ε hε n),
    pow_one]

/-- `1^z = 1`.
Catalogue: nt-con-the-elements-q-p-0-and-q-1-q. -/
theorem PreTilt.cyclotomicPow_one_left (z : ℤ_[p]) :
    PreTilt.cyclotomicPow O p 1 (map_one _) z = 1 := by
  refine Perfection.ext fun n => ?_
  show PreTilt.coeff n 1 ^ (PadicInt.toZModPow n z).val = PreTilt.coeff n 1
  rw [map_one, one_pow]

/-- Degenerate `ε = 1`: `q = p` (as `π_0 = 0`).
Catalogue: nt-con-the-elements-q-p-0-and-q-1-q. -/
theorem PreTilt.periodQ_one : PreTilt.periodQ O p 1 (map_one _) = p := by
  simp only [PreTilt.periodQ, PreTilt.cyclotomicPow_one_left, map_one, sub_self,
    Finset.sum_const_zero, add_zero]

/-- For `p = 2`: `q = [ε] + [ε]^{-1}` (`Γ_tor = {±1}`).
Catalogue: nt-con-the-elements-q-p-0-and-q-1-q. -/
theorem PreTilt.periodQ_of_eq_two (hp : p = 2) (ε : PreTilt O p) (hε : ε.untilt = 1) :
    PreTilt.periodQ O p ε hε =
      teichmuller p ε + teichmuller p (PreTilt.cyclotomicPow O p ε hε (-1)) := by
  classical
  subst hp
  have hroots : Polynomial.nthRootsFinset (if 2 = 2 then 2 else 2 - 1) (1 : ℤ_[2]) =
      {1, -1} := by
    ext x
    rw [if_pos rfl, Polynomial.mem_nthRootsFinset two_pos, Finset.mem_insert,
      Finset.mem_singleton, sq_eq_one_iff]
  have hne : (1 : ℤ_[2]) ≠ -1 := by
    intro h
    have h2 : ((2 : ℕ) : ℤ_[2]) = 0 := by
      rw [Nat.cast_ofNat]; linear_combination h
    exact two_ne_zero (Nat.cast_eq_zero.mp h2)
  unfold PreTilt.periodQ
  rw [hroots, Finset.sum_pair hne, PreTilt.cyclotomicPow_one_right]
  push_cast
  ring

/-- `φ(q') = q`.
Catalogue: nt-con-the-elements-q-p-0-and-q-1-q. -/
theorem PreTilt.frobenius_periodQPrime (ε : PreTilt O p) (hε : ε.untilt = 1) :
    WittVector.frobenius (PreTilt.periodQPrime O p ε hε) = PreTilt.periodQ O p ε hε :=
  (WittVector.frobeniusEquiv p (PreTilt O p)).apply_symm_apply _

end ACris

/-- `X · u(X) = log(1 + X) = Σ_{n≥1} (-1)^{n+1} X^n/n` (`u` expanded in `X = π_ε`).
Catalogue: nt-con-the-unit-u-with-t-u. -/
theorem PowerSeries.X_mul_logOneAddDivX :
    PowerSeries.X * PowerSeries.logOneAddDivX =
      PowerSeries.mk fun n => if n = 0 then 0 else (-1 : ℚ) ^ (n + 1) / n := by
  ext n
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X,
      zero_mul, PowerSeries.coeff_mk, ↓reduceIte]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.logOneAddDivX, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, if_neg n.succ_ne_zero]
    push_cast
    ring

/-- `u(X)` is a unit of `ℚ⟦X⟧`.
Catalogue: nt-con-the-unit-u-with-t-u. -/
theorem PowerSeries.isUnit_logOneAddDivX : IsUnit PowerSeries.logOneAddDivX :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by
    simp only [PowerSeries.logOneAddDivX, PowerSeries.constantCoeff_mk, pow_zero,
      CharP.cast_eq_zero, zero_add, ne_eq, one_ne_zero, not_false_eq_true, div_self,
      isUnit_iff_ne_zero])

/-- `t = π_ε · u` in `ℚ⟦t⟧ ⊆ K_0⟦t⟧`, with `π_ε = e^t - 1` and `u = t/(e^t - 1)` (Mathlib's
`bernoulliPowerSeries`, i.e. `u(X) = logOneAddDivX` at `X = e^t - 1`).
Catalogue: nt-con-the-unit-u-with-t-u. -/
theorem PowerSeries.X_eq_exp_sub_one_mul_bernoulliPowerSeries :
    (PowerSeries.X : PowerSeries ℚ) = (PowerSeries.exp ℚ - 1) * bernoulliPowerSeries ℚ := by
  rw [mul_comm, bernoulliPowerSeries_mul_exp_sub_one]

/-- `u = t/(e^t - 1)` is a unit of `ℚ⟦t⟧` (constant term `B_0 = 1`).
Catalogue: nt-con-the-unit-u-with-t-u. -/
theorem PowerSeries.isUnit_bernoulliPowerSeries : IsUnit (bernoulliPowerSeries ℚ) := by
  refine PowerSeries.isUnit_iff_constantCoeff.mpr ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, bernoulliPowerSeries, PowerSeries.coeff_mk,
    bernoulli_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one]
  exact isUnit_one

end
