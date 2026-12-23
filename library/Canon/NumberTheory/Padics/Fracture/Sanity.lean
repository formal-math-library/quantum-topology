import Canon.NumberTheory.Padics.Fracture
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Properties of the `p`-adic integers

`ℤ_[p]` is the limit of the rings `ℤ/pᵏ`, every element is exactly one digit series `∑ dᵢ pⁱ`,
the finite series are the natural numbers, `ℤ_[p]` is compact, and `ℚ_[p]` is `ℤ_[p][1/p]`.
-/

open Filter Topology

namespace PadicsFractureSanity

variable {p : ℕ} [hp : Fact p.Prime]

/-- `ℤ_[p]` is the limit of `ℤ/pᵏ`: the maps `PadicInt.toZModPow k` commute with the reductions,
and every compatible family of ring maps into the `ℤ/pᵏ` lifts uniquely through them. Mathlib's
index starts at `k = 0`, the zero ring. -/
theorem existsUnique_lift_toZModPow {R : Type*} [NonAssocSemiring R]
    (f : ∀ k : ℕ, R →+* ZMod (p ^ k))
    (hf : ∀ (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂),
      (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k₁))).comp (f k₂) = f k₁) :
    (∀ (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂),
      (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k₁))).comp (PadicInt.toZModPow (p := p) k₂) =
        PadicInt.toZModPow k₁) ∧
    ∃! g : R →+* PadicInt p, ∀ n, (PadicInt.toZModPow n).comp g = f n :=
  ⟨PadicInt.zmod_cast_comp_toZModPow,
    PadicInt.lift hf, PadicInt.lift_spec hf, fun g hg => (PadicInt.lift_unique hf g hg).symm⟩

/-- The natural number `∑_{i<n} dᵢ pⁱ` with base-`p` digits `d`. -/
def digitSum (d : ℕ → Fin p) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (d i : ℕ) * p ^ i

omit hp in
/-- The recursion for `digitSum`. -/
lemma digitSum_succ (d : ℕ → Fin p) (n : ℕ) :
    digitSum d (n + 1) = digitSum d n + (d n : ℕ) * p ^ n :=
  Finset.sum_range_succ _ _

omit hp in
/-- A base-`p` number with `n` digits is `< pⁿ`. -/
lemma digitSum_lt (d : ℕ → Fin p) (n : ℕ) : digitSum d n < p ^ n := by
  induction n with
  | zero => simp only [digitSum, Finset.range_zero, Finset.sum_empty, pow_zero, Order.lt_one_iff]
  | succ n ih =>
    rw [digitSum_succ, pow_succ]
    have h1 : (d n : ℕ) + 1 ≤ p := (d n).isLt
    calc digitSum d n + (d n : ℕ) * p ^ n < p ^ n + (d n : ℕ) * p ^ n := by omega
      _ = ((d n : ℕ) + 1) * p ^ n := by ring
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ h1
      _ = p ^ n * p := mul_comm _ _

/-- `digitSum` read in `ℤ_[p]`. -/
lemma cast_digitSum (d : ℕ → Fin p) (n : ℕ) :
    ((digitSum d n : ℕ) : ℤ_[p]) =
      ∑ i ∈ Finset.range n, ((d i : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ i := by
  simp only [digitSum, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]

/-- `p ^ (-n) → 0`. -/
lemma tendsto_pow_neg : Tendsto (fun n : ℕ => (p : ℝ) ^ (-n : ℤ)) atTop (𝓝 0) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  simp_rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ h1)

/-- A natural number `a < pⁿ` congruent to `x` mod `pⁿ` is the residue of `x` in `ℤ/pⁿ`. -/
lemma eq_val_toZModPow {x : ℤ_[p]} {n a : ℕ} (ha : a < p ^ n)
    (hx : ‖x - (a : ℤ_[p])‖ ≤ (p : ℝ) ^ (-n : ℤ)) : a = (PadicInt.toZModPow n x).val := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, map_natCast, sub_eq_zero] at hx
  rw [hx, ZMod.val_natCast_of_lt ha]

/-- Every digit series `∑ dᵢ pⁱ` converges in `ℤ_[p]`. -/
theorem summable_digits (d : ℕ → Fin p) :
    Summable (fun i => ((d i : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ i) := by
  have hterm : ∀ i, ‖((d i : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ i‖ ≤ (p : ℝ) ^ (-i : ℤ) := fun i => by
    rw [norm_mul, PadicInt.norm_p_pow]
    exact mul_le_of_le_one_left (zpow_nonneg (by positivity) _) (PadicInt.norm_le_one _)
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  exact squeeze_zero_norm hterm tendsto_pow_neg

/-- Truncated digit sums congruent to `x` mod `pⁿ` for every `n` sum to `x`. -/
lemma hasSum_of_norm_le {x : ℤ_[p]} {d : ℕ → Fin p}
    (h : ∀ n, ‖x - (digitSum d n : ℤ_[p])‖ ≤ (p : ℝ) ^ (-n : ℤ)) :
    HasSum (fun i => ((d i : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ i) x := by
  rw [(summable_digits d).hasSum_iff_tendsto_nat, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm (fun n => ?_) (tendsto_pow_neg (p := p))
  rw [norm_norm, norm_sub_rev, ← cast_digitSum]
  exact h n

/-- A digit series summing to `x` has `n`-th truncation congruent to `x` mod `pⁿ`. -/
lemma norm_le_of_hasSum {x : ℤ_[p]} {d : ℕ → Fin p}
    (h : HasSum (fun i => ((d i : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ i) x) (n : ℕ) :
    ‖x - (digitSum d n : ℤ_[p])‖ ≤ (p : ℝ) ^ (-n : ℤ) := by
  have ht := (h.tendsto_sum_nat.sub_const (digitSum d n : ℤ_[p])).norm
  refine le_of_tendsto ht (eventually_atTop.2 ⟨n, fun m hm => ?_⟩)
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, cast_digitSum,
    ← Finset.sum_range_add_sum_Ico _ hm, add_sub_cancel_left]
  refine Submodule.sum_mem _ (fun i hi => Ideal.mem_span_singleton.2 ?_)
  exact Dvd.dvd.mul_left (pow_dvd_pow _ (Finset.mem_Ico.1 hi).1) _

/-- Every `x : ℤ_[p]` is the sum of exactly one series `∑ dᵢ pⁱ` with digits in `{0, …, p - 1}`. -/
theorem existsUnique_hasSum_digits (x : ℤ_[p]) :
    ∃! d : ℕ → Fin p, HasSum (fun i => ((d i : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ i) x := by
  have key : ∀ d : ℕ → Fin p, HasSum (fun i => ((d i : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ i) x →
      ∀ n, digitSum d n = (PadicInt.toZModPow n x).val :=
    fun d hd n => eq_val_toZModPow (digitSum_lt d n) (norm_le_of_hasSum hd n)
  have hp0 : 0 < p := hp.out.pos
  have hdiv : ∀ i, p ^ i ∣ x.appr (i + 1) - x.appr i :=
    fun i => PadicInt.dvd_appr_sub_appr x i (i + 1) (by omega)
  obtain ⟨d, hd⟩ : ∃ d : ℕ → Fin p, ∀ i, (d i : ℕ) = (x.appr (i + 1) - x.appr i) / p ^ i :=
    ⟨fun i => ⟨(x.appr (i + 1) - x.appr i) / p ^ i, by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have := PadicInt.appr_lt x (i + 1)
      rw [pow_succ'] at this
      exact lt_of_le_of_lt (Nat.sub_le _ _) this⟩, fun _ => rfl⟩
  have hsum : ∀ n, digitSum d n = x.appr n := by
    intro n
    induction n with
    | zero => simp only [digitSum, Finset.range_zero, Finset.sum_empty, PadicInt.appr]
    | succ n ih =>
      rw [digitSum_succ, ih, hd, Nat.div_mul_cancel (hdiv n)]
      have := PadicInt.appr_mono x (Nat.le_add_right n 1)
      omega
  have hds : HasSum (fun i => ((d i : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ i) x := by
    refine hasSum_of_norm_le (fun n => ?_)
    rw [hsum, PadicInt.norm_le_pow_iff_mem_span_pow]
    exact PadicInt.appr_spec n x
  refine ⟨d, hds, fun e he => funext fun i => Fin.ext ?_⟩
  have h1 := (key e he (i + 1)).trans (key d hds (i + 1)).symm
  have h2 := (key e he i).trans (key d hds i).symm
  rw [digitSum_succ, digitSum_succ, h2, Nat.add_left_cancel_iff] at h1
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp0 i) h1

omit hp in
/-- The truncated base-`p` expansion of `n` is `n mod pᴺ`. -/
lemma sum_digits_eq_mod (n N : ℕ) :
    ∑ i ∈ Finset.range N, n / p ^ i % p * p ^ i = n % p ^ N := by
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Nat.mod_one]
  | succ N ih => rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, mul_comm]

/-- The digit series with finitely many non-zero digits, the zero series included, give exactly the
natural numbers in `ℤ_[p]`. -/
theorem exists_finite_hasSum_digits_iff (x : ℤ_[p]) :
    (∃ d : ℕ → Fin p, {i | (d i : ℕ) ≠ 0}.Finite ∧
      HasSum (fun i => ((d i : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ i) x) ↔ ∃ n : ℕ, x = n := by
  constructor
  · rintro ⟨d, hfin, hd⟩
    obtain ⟨N, hN⟩ := hfin.bddAbove
    refine ⟨digitSum d (N + 1), hd.unique ?_⟩
    rw [cast_digitSum]
    refine hasSum_sum_of_ne_finset_zero (fun i hi => ?_)
    have h0 : (d i : ℕ) = 0 := by
      by_contra h
      exact hi (Finset.mem_range.2 (Nat.lt_succ_of_le (hN h)))
    rw [h0, Nat.cast_zero, zero_mul]
  · rintro ⟨n, rfl⟩
    have hp1 : 1 < p := hp.out.one_lt
    have hzero : ∀ i, n ≤ i → n / p ^ i % p = 0 := fun i hi => by
      rw [Nat.div_eq_of_lt (lt_of_le_of_lt hi (Nat.lt_pow_self hp1)), Nat.zero_mod]
    refine ⟨fun i => ⟨n / p ^ i % p, Nat.mod_lt _ hp.out.pos⟩, ?_, ?_⟩
    · refine (Set.finite_lt_nat n).subset (fun i hi => ?_)
      by_contra h
      exact hi (hzero i (not_lt.1 h))
    · have hs := sum_digits_eq_mod (p := p) n n
      rw [Nat.mod_eq_of_lt (Nat.lt_pow_self hp1)] at hs
      have hf : ∀ i ∉ Finset.range n, ((n / p ^ i % p : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ i = 0 :=
        fun i hi => by
          rw [hzero i (not_lt.1 (Finset.mem_range.not.1 hi)), Nat.cast_zero, zero_mul]
      have h2 : HasSum _ _ := hasSum_sum_of_ne_finset_zero hf
      convert h2 using 1
      conv_lhs => rw [← hs]
      simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]

/-- `-1` is not a finite digit series, so the finite series do not give all integers. -/
theorem not_exists_finite_hasSum_digits_neg_one :
    ¬ ∃ d : ℕ → Fin p, {i | (d i : ℕ) ≠ 0}.Finite ∧
      HasSum (fun i => ((d i : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ i) (-1) := by
  intro h
  obtain ⟨n, hn⟩ := (exists_finite_hasSum_digits_iff (-1 : ℤ_[p])).1 h
  have h0 : ((n + 1 : ℕ) : ℤ_[p]) = 0 := by
    rw [Nat.cast_succ, ← hn, neg_add_cancel]
  exact Nat.succ_ne_zero n (Nat.cast_eq_zero.1 h0)

/-- `ℤ_[p]` is compact and `ℚ_[p] = ℤ_[p][1/p]`, the localization of `ℤ_[p]` away from `p`. -/
theorem compactSpace_and_isLocalization_away :
    CompactSpace ℤ_[p] ∧ IsLocalization.Away (p : ℤ_[p]) ℚ_[p] := by
  refine ⟨inferInstance, ?_⟩
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · rintro ⟨_, n, rfl⟩
    show IsUnit (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ n))
    rw [isUnit_iff_ne_zero, map_pow, map_natCast]
    exact pow_ne_zero _ hp0
  · intro z
    have ht := (tendsto_pow_neg (p := p)).const_mul ‖z‖
    rw [mul_zero] at ht
    obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds zero_lt_one)).exists
    have hz : ‖z * (p : ℚ_[p]) ^ n‖ ≤ 1 := by
      rw [norm_mul, Padic.norm_p_pow]
      exact hn
    refine ⟨(⟨z * (p : ℚ_[p]) ^ n, hz⟩, ⟨(p : ℤ_[p]) ^ n, n, rfl⟩), ?_⟩
    show z * algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ n) = z * (p : ℚ_[p]) ^ n
    rw [map_pow, map_natCast]
  · intro x y h
    exact ⟨1, by rw [IsFractionRing.injective ℤ_[p] ℚ_[p] h]⟩

/-- The digit series with every digit `p - 1` sums to `-1`, so it is the expansion of `-1`. -/
theorem hasSum_neg_one :
    HasSum (fun i : ℕ => ((p - 1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ i) (-1) := by
  have hp0 : 0 < p := hp.out.pos
  let d : ℕ → Fin p := fun _ => ⟨p - 1, Nat.sub_lt hp0 one_pos⟩
  have hd : ∀ n, digitSum d n + 1 = p ^ n := by
    intro n
    induction n with
    | zero => simp only [digitSum, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero]
    | succ n ih =>
      rw [digitSum_succ, add_right_comm, ih, pow_succ]
      show p ^ n + (p - 1) * p ^ n = p ^ n * p
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
  refine hasSum_of_norm_le (d := d) (fun n => ?_)
  have h : ((digitSum d n : ℕ) : ℤ_[p]) = (p : ℤ_[p]) ^ n - 1 := by
    rw [eq_sub_iff_add_eq, ← Nat.cast_one, ← Nat.cast_add, hd, Nat.cast_pow]
  rw [h, show (-1 : ℤ_[p]) - ((p : ℤ_[p]) ^ n - 1) = -(p : ℤ_[p]) ^ n by ring, norm_neg,
    PadicInt.norm_p_pow]

end PadicsFractureSanity
