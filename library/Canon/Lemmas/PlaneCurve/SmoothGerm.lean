/-
The nested punctual Hilbert schemes of a smooth plane curve germ.
-/
import Canon.Lemmas.PlaneCurve.LowColength
import Canon.Lemmas.PlaneCurve.Multiplicity
import Canon.PlaneCurve.WeightSeries
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Smooth germs

A germ of order `1` is smooth: the maximal ideal of its local ring is principal and its `k`-th
power has colength `k`, so it is the only ideal of that colength.  Hence `C^{[l ≤ l+m]}` is a
point for `m ≤ 1` and empty for `m ≥ 2`, the Milnor number is `0`, and the weight series is that
of the unknot.

## Main results

* `PlaneCurve.rank_quotient_maximalIdeal_pow_of_order_eq_one`: `𝔪^k` has colength `k`.
* `PlaneCurve.nestedPairs_of_order_eq_one`: the pairs of a smooth germ.
* `PlaneCurve.milnorNumber_eq_zero_of_order_eq_one`: its Milnor number is `0`.
* `PlaneCurve.one_sub_sq_mul_nestedWeightSum_of_order_eq_one`: for filtrations of weight `0` on
  `H^0` its weight sum is `(1 + a² t)/(1 - q²)`.
-/

open MvPowerSeries hiding C
open AlgebraicTopology
open SkeinStructure.PlaneGerm (coe_X_pow)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace PlaneCurve

/-- The ring structure of the local ring of a germ, named for a shorter instance search. -/
noncomputable local instance localRingCommRingSmooth (f : convergentSeries) :
    CommRing (LocalRing f) :=
  Ideal.Quotient.commRing _

variable {f : convergentSeries}

/-- A smooth germ passes through the origin. -/
theorem constantCoeff_eq_zero_of_order_eq_one (h : (f : MvPowerSeries (Fin 2) ℂ).order = 1) :
    constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0 :=
  one_le_order_iff_constCoeff_eq_zero.1 h.ge

/-- The maximal ideal of a smooth germ is principal. -/
theorem exists_maximalIdeal_eq_span_singleton (h : (f : MvPowerSeries (Fin 2) ℂ).order = 1) :
    ∃ t, maximalIdeal f = Ideal.span {t} := by
  obtain ⟨ℓ, hℓ, hspan⟩ := exists_mem_origin_span_sup_pow (n := 1) (by rw [h, Nat.cast_one])
  refine ⟨Ideal.Quotient.mk _ ℓ, le_antisymm ?_ ?_⟩
  · refine Ideal.map_le_iff_le_comap.2 fun g hg => ?_
    obtain ⟨v, hv, k, hk, rfl⟩ := Submodule.mem_sup.1 (hspan (Submodule.mem_top (x := g)))
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hk
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hv
    rw [Fin.sum_univ_one, Fin.val_zero, pow_zero] at hc
    have hk0 : a * f + b * ℓ ∈ origin := add_mem
      (Ideal.mul_mem_left _ _ (mem_origin_of_constantCoeff_eq_zero
        (constantCoeff_eq_zero_of_order_eq_one h))) (Ideal.mul_mem_left _ _ hℓ)
    have hv0 : v = 0 := by
      have h0 := constantCoeff_eq_zero_of_mem_origin ((Ideal.add_mem_iff_left _ hk0).1 hg)
      rw [← hc] at h0 ⊢
      have hc0 : c 0 = 0 := by simpa [MvPowerSeries.smul_eq_C_mul] using h0
      rw [hc0, zero_smul]
    rw [hv0, zero_add, Ideal.mem_comap, map_add, map_mul, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f), mul_zero, zero_add]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ hℓ

/-- Modulo `t^k` the local ring is spanned by `1, t, …, t^(k-1)` when `t` generates the maximal
ideal. -/
theorem mem_span_pow_sup {t : LocalRing f} (ht : maximalIdeal f = Ideal.span {t}) (k : ℕ)
    (x : LocalRing f) :
    x ∈ Submodule.span ℂ (Set.range fun j : Fin k => t ^ (j : ℕ)) ⊔
      (maximalIdeal f ^ k).restrictScalars ℂ := by
  induction k generalizing x with
  | zero => exact Submodule.mem_sup_right (by simp [Ideal.one_eq_top])
  | succ k ih =>
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, b, hg⟩ := exists_eq_algebraMap_add g
    have hm : Ideal.Quotient.mk (Ideal.span {f}) (X 0 * a + X 1 * b) ∈ maximalIdeal f :=
      Ideal.mem_map_of_mem _ (Ideal.mem_span_pair.2 ⟨a, b, by ring⟩)
    rw [ht, Ideal.mem_span_singleton'] at hm
    obtain ⟨y, hy⟩ := hm
    obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.1 (ih y)
    rw [hg, map_add, ← hy, ← hvw, Ideal.Quotient.mk_algebraMap, Algebra.algebraMap_eq_smul_one,
      add_mul, ← add_assoc]
    refine Submodule.add_mem_sup (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, pow_zero _⟩)
    · have h1 : Submodule.span ℂ (Set.range fun j : Fin k => t ^ (j : ℕ)) ≤
          (Submodule.span ℂ (Set.range fun j : Fin (k + 1) => t ^ (j : ℕ))).comap
            (LinearMap.mulRight ℂ t) :=
        Submodule.span_le.2 (by
          rintro _ ⟨j, rfl⟩
          exact Submodule.subset_span ⟨j.succ, by simp [pow_succ]⟩)
      exact h1 hv
    · rw [Submodule.restrictScalars_mem] at hw ⊢
      rw [pow_succ]
      exact Ideal.mul_mem_mul hw (ht ▸ Ideal.mem_span_singleton_self t)

/-- The powers of the maximal ideal of a smooth germ decrease strictly. -/
theorem maximalIdeal_pow_ne_pow_succ (h : (f : MvPowerSeries (Fin 2) ℂ).order = 1) (k : ℕ) :
    maximalIdeal f ^ k ≠ maximalIdeal f ^ (k + 1) := by
  classical
  intro he
  have hbot : maximalIdeal f ^ k = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal f) _ ?_ ?_
      (maximalIdeal_le_jacobson f)
    · exact (Ideal.FG.map (Submodule.fg_span (Set.toFinite _) : origin.FG)
        (Ideal.Quotient.mk (Ideal.span {f}))).pow
    · rw [smul_eq_mul, ← pow_succ', ← he]
  have hdvd : ∀ i, ∃ a : MvPowerSeries (Fin 2) ℂ, a * f.1 = monomial (Finsupp.single i k) 1 :=
    fun i => by
    have hm : Ideal.Quotient.mk (Ideal.span {f}) (X i ^ k) ∈ maximalIdeal f ^ k := by
      rw [map_pow]
      exact Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ (Ideal.subset_span
        (by fin_cases i <;> simp))) k
    rw [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hm
    obtain ⟨a, ha⟩ := hm
    exact ⟨a.1, by rw [← coe_X_pow, ← ha, Subalgebra.coe_mul]⟩
  obtain ⟨a, ha⟩ := hdvd 0
  obtain ⟨b, hb⟩ := hdvd 1
  have hf : f.1 ≠ 0 := fun h0 => by simp [h0] at h
  have hab : a * monomial (Finsupp.single 1 k) (1 : ℂ) =
      b * monomial (Finsupp.single 0 k) (1 : ℂ) := by
    refine mul_right_cancel₀ hf ?_
    rw [mul_right_comm, ha, mul_right_comm, hb, mul_comm]
  have hlow : (k : ℕ∞) ≤ a.order := by
    refine le_order fun d hd => ?_
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, Nat.cast_lt] at hd
    have := congrArg (coeff (d + Finsupp.single 1 k)) hab
    rw [coeff_add_mul_monomial, mul_one, coeff_mul_monomial, if_neg fun hle => ?_] at this
    · exact this
    · have := hle 0
      simp at this
      omega
  have hup : (monomial (Finsupp.single (0 : Fin 2) k) (1 : ℂ)).order ≤ k := by
    refine (order_le (d := Finsupp.single 0 k) (by simp)).trans (le_of_eq ?_)
    simp
  rw [← ha, order_mul, h] at hup
  have := (add_le_add hlow le_rfl).trans hup
  norm_cast at this
  omega

/-- **The `k`-th power of the maximal ideal of a smooth germ has colength `k`.** -/
theorem rank_quotient_maximalIdeal_pow_of_order_eq_one
    (h : (f : MvPowerSeries (Fin 2) ℂ).order = 1) (k : ℕ) :
    Module.rank ℂ (LocalRing f ⧸ maximalIdeal f ^ k) = k := by
  obtain ⟨t, ht⟩ := exists_maximalIdeal_eq_span_singleton h
  have hsurj : ∀ j, Function.Surjective (((Ideal.Quotient.mkₐ ℂ (maximalIdeal f ^ j)).toLinearMap).comp
      (Fintype.linearCombination ℂ fun i : Fin j => t ^ (i : ℕ))) := fun j z => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 (mem_span_pow_sup ht j x)
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hv
    refine ⟨c, ?_⟩
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hw, add_zero]
    rfl
  have hfin : ∀ j, Module.Finite ℂ (LocalRing f ⧸ maximalIdeal f ^ j) := fun j =>
    Module.Finite.of_surjective _ (hsurj j)
  have hle : ∀ j, Module.finrank ℂ (LocalRing f ⧸ maximalIdeal f ^ j) ≤ j := fun j =>
    (LinearMap.finrank_le_finrank_of_surjective (hsurj j)).trans_eq (Module.finrank_fin_fun ℂ)
  have hge : ∀ j, j ≤ Module.finrank ℂ (LocalRing f ⧸ maximalIdeal f ^ j) := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have := hfin j
      have := hfin (j + 1)
      have hmono : maximalIdeal f ^ (j + 1) ≤ maximalIdeal f ^ j := Ideal.pow_le_pow_right j.le_succ
      have hr := rank_quotient_le_of_le hmono
      rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, Nat.cast_le] at hr
      by_contra hlt
      exact maximalIdeal_pow_ne_pow_succ h j (eq_of_le_of_rank_quotient_eq hmono
        (n := Module.finrank ℂ (LocalRing f ⧸ maximalIdeal f ^ j))
        (by rw [← Module.finrank_eq_rank]; exact_mod_cast le_antisymm (by omega) hr)
        (Module.finrank_eq_rank ℂ _).symm).symm
  have := hfin k
  rw [← Module.finrank_eq_rank, le_antisymm (hle k) (hge k)]

/-- The pairs of a smooth germ: `(𝔪^l, 𝔪^(l+m))` for `m ≤ 1`, none for `m ≥ 2`. -/
theorem nestedPairs_of_order_eq_one (h : (f : MvPowerSeries (Fin 2) ℂ).order = 1) (l m : ℕ) :
    nestedPairs f l m =
      if m ≤ 1 then {(maximalIdeal f ^ l, maximalIdeal f ^ (l + m))} else ∅ := by
  split_ifs with hm
  · refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨Ideal.pow_le_pow_right (Nat.le_add_right l m), ?_,
      rank_quotient_maximalIdeal_pow_of_order_eq_one h l,
      rank_quotient_maximalIdeal_pow_of_order_eq_one h (l + m)⟩, fun p hp => ?_⟩
    · rw [← pow_succ']
      exact Ideal.pow_le_pow_right (by omega)
    · exact Prod.ext
        (eq_of_le_of_rank_quotient_eq (maximalIdeal_pow_le_of_rank_eq hp.2.2.1)
          (rank_quotient_maximalIdeal_pow_of_order_eq_one h l) hp.2.2.1).symm
        (eq_of_le_of_rank_quotient_eq (maximalIdeal_pow_le_of_rank_eq hp.2.2.2)
          (rank_quotient_maximalIdeal_pow_of_order_eq_one h (l + m)) hp.2.2.2).symm
  · refine nestedPairs_eq_empty_of_order_lt ?_
    rw [h]
    exact_mod_cast not_le.1 hm

/-- The Milnor number of a smooth germ is `0`. -/
theorem milnorNumber_eq_zero_of_order_eq_one (h : (f : MvPowerSeries (Fin 2) ℂ).order = 1) :
    milnorNumber f = 0 := by
  obtain ⟨⟨d, hd, hdeg⟩, -⟩ := (order_eq_nat (n := 1)).1 (by rw [h, Nat.cast_one])
  obtain ⟨i, rfl⟩ : ∃ i, d = Finsupp.single i 1 := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
    rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
    · exact ⟨1, Finsupp.ext fun j => by fin_cases j <;> simp <;> omega⟩
    · exact ⟨0, Finsupp.ext fun j => by fin_cases j <;> simp <;> omega⟩
  have hu : IsUnit (partialDeriv i f) := isUnit_of_constantCoeff_ne_zero (by
    rw [← coeff_zero_eq_constantCoeff_apply]
    show coeff 0 (MvPowerSeries.pderiv ℂ i f.1) ≠ 0
    simpa [coeff_pderiv] using hd)
  have : Subsingleton (convergentSeries ⧸ Ideal.span {partialDeriv 0 f, partialDeriv 1 f}) :=
    Ideal.Quotient.subsingleton_iff.2 (Ideal.eq_top_of_isUnit_mem _
      (Ideal.subset_span (by fin_cases i <;> simp)) hu)
  exact Module.finrank_eq_zero_of_subsingleton _ _

open LaurentPolynomial (T C) in
/-- With the weight `0` on `H^0` the weight sum of a smooth germ is `(1 + a² t)/(1 - q²)`. -/
theorem one_sub_sq_mul_nestedWeightSum_of_order_eq_one
    (h : (f : MvPowerSeries (Fin 2) ℂ).order = 1)
    (W : ∀ l m i : ℕ, IncreasingFiltration ℚ
      (singularCohomologyB ℚ (nestedHilbertSpace f l m) ℚ i))
    (hW : ∀ l m k, W l m 0 k = ⊤) :
    (1 - HahnSeries.single (2 : ℤ) 1) * nestedWeightSum f W =
      HahnSeries.C (1 + C (T 2) * T 1) := by
  set F := PowerSeries.mk fun n => if Even n then
    ∑ᶠ m : ℕ, C (T (2 * m : ℤ)) * T ((m : ℤ) ^ 2) *
      AddMonoidAlgebra.mapRingHom (M := ℤ) (Int.castRingHom (LaurentPolynomial ℤ))
        (IncreasingFiltration.weightPolynomial (W (n / 2) m)) else 0 with hF
  have hc : ∀ l, PowerSeries.coeff (2 * l) F = 1 + C (T 2) * T 1 := fun l => by
    rw [hF, PowerSeries.coeff_mk, if_pos (by simp), Nat.mul_div_cancel_left _ two_pos,
      finsum_eq_finsetSum_of_support_subset _ (s := Finset.range 2) fun m hm => ?_]
    · have h1 : ∀ m ≤ 1, IncreasingFiltration.weightPolynomial (W l m) = 1 := fun m hm => by
        have hp := nestedPairs_of_order_eq_one h l m
        rw [if_pos hm] at hp
        have : Subsingleton (nestedHilbertSpace f l m) :=
          subsingleton_nestedHilbertSpace (hp ▸ Set.subsingleton_singleton)
        have : Nonempty (nestedHilbertSpace f l m) := nonempty_nestedHilbertSpace
          (p := (maximalIdeal f ^ l, maximalIdeal f ^ (l + m))) (hp ▸ rfl)
        exact weightPolynomial_of_subsingleton _ _ (hW l m)
      rw [Finset.sum_range_succ, Finset.sum_range_one, h1 0 zero_le_one, h1 1 le_rfl]
      simp
    · by_contra hlt
      simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hlt
      have hp := nestedPairs_of_order_eq_one h l m
      rw [if_neg (by omega)] at hp
      have := isEmpty_nestedHilbertSpace hp
      exact hm (by simp [weightPolynomial_of_isEmpty])
  have hodd : ∀ l, PowerSeries.coeff (2 * l + 1) F = 0 := fun l => by
    rw [hF, PowerSeries.coeff_mk, if_neg (by simp [parity_simps])]
  have hmul : (1 - PowerSeries.X ^ 2) * F = PowerSeries.C (1 + C (T 2) * T 1) := by
    refine PowerSeries.ext fun n => ?_
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rcases k with _ | k
      · simpa using hc 0
      · rw [hc, if_pos (by omega), show 2 * (k + 1) - 2 = 2 * k by omega, hc, if_neg (by omega),
          sub_self]
    · rcases k with _ | k
      · simp [hodd 0]
      · rw [hodd, if_pos (by omega), show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega, hodd,
          if_neg (by omega), sub_self]
  have he := congrArg (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial (LaurentPolynomial ℤ))) hmul
  simpa [hF, nestedWeightSum, HahnSeries.ofPowerSeries_X_pow, HahnSeries.ofPowerSeries_C] using he

end PlaneCurve

end
