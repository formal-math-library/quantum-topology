/-
The generic parameters as a connected family.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Constancy.TraceContinuity
import Canon.Lemmas.StatementNotions.TubaWenzl.GenericParameters
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The family of all generic parameters

* `StatementNotions.genericFamily`: the generic parameters, as a family over their values.
* `StatementNotions.isPreconnected_genericValues`: the space of these values is connected. For each
  `c` that is no integer the curve `q = exp t`, `r = exp (c t)` is generic outside a countable set
  and reaches `q = r = 1`, `d = 1 + c` at `t = 0`.
-/

namespace StatementNotions

open TubaWenzl Complex

/-- The values `q`, `r`, `d` of the generic parameters. -/
def genericValues : Set (ℂ × ℂ × ℂ) :=
  {x | ∃ P : Param ℂ, IsGeneric P ∧ ((P.q : ℂ), (P.r : ℂ), P.d) = x}

/-- The generic parameters, as a family over their values. -/
noncomputable def genericFamily : ParamFamily ℂ genericValues where
  par x := x.2.choose
  continuous_q := continuous_subtype_val.fst.congr fun x =>
    (congrArg Prod.fst x.2.choose_spec.2).symm
  continuous_r := continuous_subtype_val.snd.fst.congr fun x =>
    (congrArg (fun y : ℂ × ℂ × ℂ => y.2.1) x.2.choose_spec.2).symm
  continuous_d := continuous_subtype_val.snd.snd.congr fun x =>
    (congrArg (fun y : ℂ × ℂ × ℂ => y.2.2) x.2.choose_spec.2).symm

/-- The parameters of the family are generic. -/
theorem isGeneric_par (x : genericValues) : IsGeneric (genericFamily.par x) :=
  x.2.choose_spec.1

/-- Every generic parameter is in the family. -/
theorem exists_par_eq {P : Param ℂ} (h : IsGeneric P) : ∃ x, genericFamily.par x = P := by
  let x : genericValues := ⟨_, P, h, rfl⟩
  have e := x.2.choose_spec.2
  exact ⟨x, Param.eq_of_values (Units.ext (congrArg Prod.fst e))
    (Units.ext (congrArg (fun y : ℂ × ℂ × ℂ => y.2.1) e)) (congrArg (fun y : ℂ × ℂ × ℂ => y.2.2) e)⟩

/-- Values with the skein relation are those of generic parameters if either `q` is not a root of
unity and `r` is not `± q ^ n`, or `q ^ 2 = 1` and `d` is no integer. -/
theorem mem_genericValues {q r d : ℂ} (hq : q ≠ 0) (hr : r ≠ 0)
    (hs : r - r⁻¹ = (q - q⁻¹) * (d - 1))
    (h : (¬IsOfFinOrder q ∧ ∀ n : ℤ, r ≠ q ^ n ∧ r ≠ -q ^ n) ∨ q ^ 2 = 1 ∧ ∀ n : ℤ, d ≠ n) :
    (q, r, d) ∈ genericValues := by
  have hd : d ≠ 0 := by
    rintro rfl
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · have e : (r + q) * (q * r - 1) = 0 := by
        field_simp at hs
        linear_combination hs
      rcases mul_eq_zero.1 e with e | e
      · exact (h 1).2 (by rw [zpow_one]; exact eq_neg_of_add_eq_zero_left e)
      · exact (h (-1)).1 (by rw [zpow_neg_one]; exact eq_inv_of_mul_eq_one_right (sub_eq_zero.1 e))
    · exact h 0 Int.cast_zero.symm
  let P : Param ℂ := ⟨Units.mk0 q hq, Units.mk0 r hr, d, hd, hs⟩
  refine ⟨P, ?_, rfl⟩
  have hη : P.eta = 0 ↔ q ^ 2 = 1 := by
    change q - q⁻¹ = 0 ↔ _
    rw [sub_eq_zero, ← mul_eq_one_iff_eq_inv₀ hq, sq]
  rcases h with h | ⟨h, h'⟩
  · refine (isGeneric_iff_of_eta_ne_zero fun e => h.1 ?_).2 h
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, hη.1 e⟩
  · exact (isGeneric_iff_of_eta_eq_zero (hη.2 h)).2 h'

/-- The quotients `sinh (c t) / t`, extended by `c` to `t = 0`. -/
theorem exists_sinh_quotient : ∃ S : ℂ → ℂ → ℂ,
    ∀ c, Continuous (S c) ∧ S c 0 = c ∧ ∀ t, t * S c t = sinh (c * t) := by
  have hd : ∀ c, HasDerivAt (fun z => sinh (c * z)) c 0 := fun c => by
    simpa using HasDerivAt.csinh ((hasDerivAt_id (0 : ℂ)).const_mul c)
  refine ⟨fun c => dslope (fun z => sinh (c * z)) 0, fun c => ⟨?_, ?_, fun t => ?_⟩⟩
  · rw [← continuousOn_univ, continuousOn_dslope Filter.univ_mem]
    exact ⟨(Complex.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn,
      (hd c).differentiableAt⟩
  · exact (dslope_same _ _).trans (hd c).deriv
  · simpa using sub_smul_dslope (fun z => sinh (c * z)) 0 t

/-- Outside a countable set the complex numbers are connected. -/
theorem isConnected_compl_of_countable {Z : Set ℂ} (hZ : Z.Countable) : IsConnected Zᶜ :=
  hZ.isConnected_compl_of_one_lt_rank (by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two)

/-- The solutions of `exp (a t) = 1` for the nonzero `a` of a countable set are countable. -/
theorem countable_exp_eq_one {T : Set ℂ} (hT : T.Countable) :
    {t : ℂ | ∃ a ∈ T, a ≠ 0 ∧ exp (a * t) = 1}.Countable := by
  refine (hT.biUnion fun a _ => Set.countable_range fun n : ℤ => n * (2 * Real.pi * I) / a).mono ?_
  rintro t ⟨a, ha, ha0, h⟩
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  exact Set.mem_biUnion ha ⟨n, (congrArg (· / a) hn).symm.trans (mul_div_cancel_left₀ _ ha0)⟩

/-- For signs `s`, `s'` and no integer `c` the generic parameters `q = s' exp t`, `r = s exp (c t)`
and the limit `q = s'`, `r = s`, `d = 1 + s s' c` lie in a preconnected set of them. -/
theorem exists_curve {s s' c : ℂ} (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1) (hc : ∀ n : ℤ, c ≠ n) :
    ∃ T ⊆ genericValues, IsPreconnected T ∧ (s', s, 1 + s * s' * c) ∈ T ∧
      (∀ t d, (s' * exp t) ^ 2 ≠ 1 → (s' * exp t, s * exp (c * t), d) ∈ genericValues →
        (s' * exp t, s * exp (c * t), d) ∈ T) ∧ ∃ x ∈ T, x.1 ^ 2 ≠ 1 := by
  obtain ⟨S, hS⟩ := exists_sinh_quotient
  have hi : ∀ {x : ℂ}, x ^ 2 = 1 → x⁻¹ = x := fun h => inv_eq_of_mul_eq_one_right (by rw [← sq, h])
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hs0' : s' ≠ 0 := fun h => by simp [h] at hs'
  let f : ℂ → ℂ × ℂ × ℂ := fun t => (s' * exp t, s * exp (c * t), 1 + s * s' * (S c t / S 1 t))
  let A : Set ℂ := Set.range (fun n : ℤ => 2 * (n : ℂ)) ∪ Set.range fun n : ℤ => 2 * (c - n)
  let Z : Set ℂ := {t : ℂ | ∃ a ∈ A, a ≠ 0 ∧ exp (a * t) = 1}
  have hZ : Z.Countable :=
    countable_exp_eq_one ((Set.countable_range _).union (Set.countable_range _))
  have h0 : f 0 = (s', s, 1 + s * s' * c) := by simp [f, (hS _).2.1]
  have hsq : ∀ t, S 1 t = 0 → (s' * exp t) ^ 2 = 1 := fun t ht => by
    have h := (hS 1).2.2 t
    rw [ht, mul_zero, one_mul, sinh, exp_neg, eq_comm, div_eq_zero_iff,
      or_iff_left two_ne_zero, sub_eq_zero] at h
    rw [mul_pow, hs', one_mul, sq]
    nth_rw 2 [h]
    exact mul_inv_cancel₀ (exp_ne_zero t)
  have hsk : ∀ t, S 1 t ≠ 0 → s * exp (c * t) - (s * exp (c * t))⁻¹ =
      (s' * exp t - (s' * exp t)⁻¹) * (1 + s * s' * (S c t / S 1 t) - 1) := fun t ht => by
    have h := (hS 1).2.2 t
    have h' := (hS c).2.2 t
    rw [one_mul, sinh] at h
    rw [sinh] at h'
    rw [mul_inv, mul_inv, hi hs, hi hs', ← exp_neg, ← exp_neg, add_sub_cancel_left]
    field_simp
    linear_combination (-2 * S 1 t) * h' + (2 * S c t) * h - S c t * (exp t - exp (-t)) * hs'
  have hf0 : f 0 ∈ genericValues := by
    rw [h0]
    refine mem_genericValues hs0' hs0 (by rw [hi hs, hi hs']; ring) (Or.inr ⟨hs', fun n h => ?_⟩)
    have e : (s * s') ^ 2 = 1 := by rw [mul_pow, hs, hs', one_mul]
    rcases mul_self_eq_one_iff.1 ((sq _).symm.trans e) with e | e <;> rw [e] at h
    · exact hc (n - 1) (by push_cast; linear_combination h)
    · exact hc (1 - n) (by push_cast; linear_combination -h)
  have hpow : ∀ (t : ℂ) (n : ℤ), ((s' * exp t) ^ n) ^ 2 = exp (2 * n * t) := fun t n => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul, zpow_natCast, mul_pow, hs', one_mul,
      ← exp_nat_mul, ← exp_int_mul]
    congr 1
    push_cast
    ring
  have hf : ∀ t, t ∉ Z → f t ∈ genericValues := fun t ht => by
    have hfin : ∀ n : ℤ, n ≠ 0 → (s' * exp t) ^ n ≠ 1 := fun n hn h => by
      refine ht ⟨2 * n, Or.inl ⟨n, rfl⟩, mul_ne_zero two_ne_zero (Int.cast_ne_zero.2 hn), ?_⟩
      rw [← hpow, h, one_pow]
    have hS1 : S 1 t ≠ 0 := fun h => hfin 2 two_ne_zero (by exact_mod_cast hsq t h)
    have hr : ∀ n : ℤ, (s * exp (c * t)) ^ 2 ≠ ((s' * exp t) ^ n) ^ 2 := fun n h => by
      refine ht ⟨2 * (c - n), Or.inr ⟨n, rfl⟩, mul_ne_zero two_ne_zero (sub_ne_zero.2 (hc n)), ?_⟩
      rw [hpow, mul_pow, hs, one_mul, ← exp_nat_mul] at h
      rw [show 2 * (c - n) * t = (2 : ℕ) * (c * t) - 2 * n * t by push_cast; ring, exp_sub, h,
        div_self (exp_ne_zero _)]
    refine mem_genericValues (mul_ne_zero hs0' (exp_ne_zero _)) (mul_ne_zero hs0 (exp_ne_zero _))
      (hsk t hS1) (Or.inl ⟨fun h => ?_, fun n => ⟨fun h => hr n (by rw [h]), fun h => hr n ?_⟩⟩)
    · obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
      exact hfin n (by exact_mod_cast hn.ne') (by exact_mod_cast h)
    · rw [h, neg_sq]
  have hcont : ContinuousOn f {t | f t ∈ genericValues} := by
    refine (continuous_const.mul continuous_exp).continuousOn.prodMk
      ((continuous_const.mul (continuous_exp.comp (continuous_const.mul
        continuous_id))).continuousOn.prodMk (continuousOn_const.add (continuousOn_const.mul
          ((hS c).1.continuousOn.div (hS 1).1.continuousOn fun t ht h => ?_))))
    obtain ⟨P, hP, e⟩ := ht
    refine (isGeneric_iff_of_eta_eq_zero ?_).1 hP 1 ?_
    · have hq : (P.q : ℂ) ^ 2 = 1 := by
        rw [show (P.q : ℂ) = s' * exp t from congrArg Prod.fst e, hsq t h]
      rw [Param.eta, hi hq, sub_self]
    · rw [show P.d = _ from congrArg (fun x : ℂ × ℂ × ℂ => x.2.2) e]
      simp [f, h]
  have hpre : IsPreconnected {t | f t ∈ genericValues} := by
    have h : {t | f t ∉ genericValues}.Countable :=
      hZ.mono fun t ht => not_not.1 fun h => ht (hf t h)
    simpa [Set.compl_def] using (isConnected_compl_of_countable h).isPreconnected
  refine ⟨f '' {t | f t ∈ genericValues}, Set.image_subset_iff.2 fun t ht => ht,
    hpre.image f hcont, ⟨0, hf0, h0⟩, fun t d hq ht => ?_, ?_⟩
  · have e : f t = (s' * exp t, s * exp (c * t), d) := by
      obtain ⟨P, -, e⟩ := id ht
      have h := P.skein
      rw [show (P.q : ℂ) = s' * exp t from congrArg Prod.fst e,
        show (P.r : ℂ) = s * exp (c * t) from congrArg (fun x : ℂ × ℂ × ℂ => x.2.1) e,
        show P.d = d from congrArg (fun x : ℂ × ℂ × ℂ => x.2.2) e,
        hsk t fun h0 => hq (hsq t h0)] at h
      have hη : s' * exp t - (s' * exp t)⁻¹ ≠ 0 := fun h0 => hq (by
        rw [sub_eq_zero, ← mul_eq_one_iff_eq_inv₀ (mul_ne_zero hs0' (exp_ne_zero t))] at h0
        rw [sq, h0])
      simp only [f, ← sub_left_injective (mul_left_cancel₀ hη h)]
    exact ⟨t, by rwa [Set.mem_ofPred_eq, e], e⟩
  · obtain ⟨t, ht⟩ := (isConnected_compl_of_countable hZ).nonempty
    refine ⟨f t, ⟨t, hf t ht, rfl⟩, fun h => ht ⟨2, Or.inl ⟨1, by norm_num⟩, two_ne_zero, ?_⟩⟩
    rw [two_mul, exp_add, ← sq]
    simpa [f, mul_pow, hs'] using h

/-- **The generic parameters are connected.** -/
theorem isPreconnected_genericValues : IsPreconnected genericValues := by
  -- the parameters with `q = r = 1`
  let L : Set (ℂ × ℂ × ℂ) := (fun d : ℂ => (1, 1, d)) '' (Set.range fun n : ℤ => (n : ℂ))ᶜ
  have hL : L ⊆ genericValues := by
    rintro _ ⟨d, hd, rfl⟩
    exact mem_genericValues one_ne_zero one_ne_zero (by simp)
      (Or.inr ⟨one_pow 2, fun n h => hd ⟨n, h.symm⟩⟩)
  have hLpre : IsPreconnected L :=
    (isConnected_compl_of_countable (Set.countable_range _)).isPreconnected.image _
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨x₀, hx₀⟩ : L.Nonempty :=
    (isConnected_compl_of_countable (Set.countable_range _)).nonempty.image _
  -- the parameters with `q ^ 2 ≠ 1`
  have h1 : ∀ x ∈ genericValues, x.1 ^ 2 ≠ 1 →
      ∃ T ⊆ genericValues, x₀ ∈ T ∧ x ∈ T ∧ IsPreconnected T := by
    rintro _ ⟨P, hP, rfl⟩ hq
    have hη : P.eta ≠ 0 := fun h => hq (by
      rw [Param.eta, sub_eq_zero, ← mul_eq_one_iff_eq_inv₀ P.q.ne_zero] at h
      rw [sq, h])
    have hlog : log P.q ≠ 0 := fun h => hq (by rw [← exp_log P.q.ne_zero, h, exp_zero, one_pow])
    have hr : exp (log P.r / log P.q * log P.q) = P.r := by
      rw [div_mul_cancel₀ _ hlog, exp_log P.r.ne_zero]
    have hc : ∀ n : ℤ, log P.r / log P.q ≠ n := fun n h => by
      refine (((isGeneric_iff_of_eta_ne_zero hη).1 hP).2 n).1 ?_
      rw [← hr, h, exp_int_mul, exp_log P.q.ne_zero]
    obtain ⟨T, hT, hpre, h0, hmem, -⟩ := exists_curve (one_pow 2) (one_pow 2) hc
    have h := hmem (log P.q) P.d
    rw [hr, exp_log P.q.ne_zero, one_mul, one_mul] at h
    refine ⟨L ∪ T, Set.union_subset hL hT, Or.inl hx₀, Or.inr (h hq ⟨P, hP, rfl⟩),
      hLpre.union _ ⟨_, ?_, rfl⟩ h0 hpre⟩
    rintro ⟨n, hn⟩
    exact hc (n - 1) (by push_cast; linear_combination -hn)
  refine isPreconnected_of_forall x₀ fun x hx => ?_
  by_cases hq : x.1 ^ 2 = 1
  · obtain ⟨P, hP, rfl⟩ := hx
    have hη : P.eta = 0 := by
      rw [Param.eta, sub_eq_zero, ← mul_eq_one_iff_eq_inv₀ P.q.ne_zero, ← sq, hq]
    have hr : (P.r : ℂ) ^ 2 = 1 := by
      have h := P.skein
      rwa [← Param.eta, hη, zero_mul, sub_eq_zero, ← mul_eq_one_iff_eq_inv₀ P.r.ne_zero, ← sq] at h
    have e : ((P.r : ℂ) * P.q) ^ 2 = 1 := by rw [mul_pow, hr, hq, one_mul]
    obtain ⟨T, hT, hpre, h0, -, y, hy, hy1⟩ := exists_curve (c := P.r * P.q * (P.d - 1)) hr hq
      fun n h => by
        have hd := (isGeneric_iff_of_eta_eq_zero hη).1 hP
        rcases mul_self_eq_one_iff.1 ((sq _).symm.trans e) with e | e <;> rw [e] at h
        · exact hd (n + 1) (by push_cast; linear_combination h)
        · exact hd (1 - n) (by push_cast; linear_combination -h)
    obtain ⟨T', hT', h0', hy', hpre'⟩ := h1 y (hT hy) hy1
    refine ⟨T' ∪ T, Set.union_subset hT' hT, Or.inl h0', Or.inr ?_, hpre'.union _ hy' hy hpre⟩
    convert h0 using 3
    linear_combination (1 - P.d) * e
  · exact h1 x hx hq

end StatementNotions
