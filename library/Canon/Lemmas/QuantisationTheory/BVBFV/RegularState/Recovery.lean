/-
Functionals with logarithmic corners whose derivation has logarithmic corners.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.Indicator
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Derivation
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.LogKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.TopTerms

/-!
# Regular functionals among those with logarithmic corners

If a functional and its derivation are combinations of integrals of forms with logarithmic corners,
the differentials of the forms of the terms with the most points have logarithmic corners.  So
these terms are regular functionals, and so is the functional.

## Main results

* `QuantisationTheory.BVBFV.isConfigurationSum_of_isLogSum`
-/

open Function MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold fintypePartition

variable {n m d k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {aPart : Set N} {c : Fin k → WordKind ι}

open Classical in
/-- The differential of a form cut off outside a product of clopen sets. -/
theorem kernelDifferential_indicator {V : Fin m → Set N} (hV : ∀ r, IsClopen (V r))
    (γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) (y : Fin m → N) :
    kernelDifferential (fun y => if ∀ r, y r ∈ V r then γ y else 0) y =
      if ∀ r, y r ∈ V r then kernelDifferential γ y else 0 := by
  have hc : ∀ r, ∀ O ∈ 𝓝 (y r), ∀ᶠ u : PowerVector n m in
      𝓝 fun v => extChartAt (𝓡 n) (y v) (y v), (extChartAt (𝓡 n) (y r)).symm (u r) ∈ O :=
    fun r O hO => by
      have h1 : ContinuousAt (extChartAt (𝓡 n) (y r)).symm (extChartAt (𝓡 n) (y r) (y r)) :=
        continuousAt_extChartAt_symm (y r)
      have h2 : ContinuousAt (fun u : PowerVector n m => u r)
        fun v => extChartAt (𝓡 n) (y v) (y v) := continuousAt_apply r _
      exact (h1.comp_of_eq h2 rfl).eventually (by simpa using hO)
  by_cases h : ∀ r, y r ∈ V r
  · rw [if_pos h]
    refine Filter.EventuallyEq.extDeriv_eq ?_
    filter_upwards [eventually_all.2 fun r => hc r (V r) ((hV r).2.mem_nhds (h r))] with u hu
    rw [kernelReading, if_pos hu]
    rfl
  · rw [if_neg h]
    obtain ⟨r, hr⟩ := not_forall.1 h
    refine (Filter.EventuallyEq.extDeriv_eq (ω₂ := fun _ => 0) ?_).trans (by
      rw [extDeriv, fderiv_const_apply]
      exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (PowerVector n m) ℝ).map_zero)
    filter_upwards [hc r (V r)ᶜ ((hV r).1.isOpen_compl.mem_nhds hr)] with u hu
    rw [kernelReading, if_neg fun h => hu (h r)]
    rfl

/-- The derivation of a finite sum. -/
theorem functionDerivation_sum {α : Type} (s : Finset α) (Φ : α → FieldFunction n N aPart c)
    (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    functionDerivation (fun q β => ∑ i ∈ s, Φ i q β) q β =
      ∑ i ∈ s, functionDerivation (Φ i) q β := by
  simp only [functionDerivation, replaceField, Finset.mul_sum]
  exact Finset.sum_comm

/-- The derivation of a real function of fields is real. -/
theorem functionDerivation_re (Φ : FieldFunction n N aPart c) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    functionDerivation (fun q β => ((Φ q β).re : ℂ)) q β = ((functionDerivation Φ q β).re : ℂ) := by
  simp only [functionDerivation, replaceField, Complex.re_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Complex.ofReal_intCast, Complex.re_ofReal_mul, Complex.ofReal_mul]

variable [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}

/-- The functional of the forms of one partition, with logarithmic corners. -/
theorem isLogSum_classValue {s : Setoid (Fin k)} {K : ClassKernel n N s} (hK : ∀ d, IsLogForm (K d))
    (c : Fin k → WordKind ι) : IsLogSum (aPart := aPart) oN c (classValue oN K c) := by
  refine isLogSum_finsetSum (Φ := fun d => placedValue oN (classPlace s) (K d) c) _ fun d _ => ?_
  have h := isLogSum_placed (aPart := aPart) (oN := oN) (classPlace s) (hK d) c 1
  simp only [one_mul] at h
  exact h

/-- The functional of the forms of one partition is real. -/
theorem classValue_im {s : Setoid (Fin k)} (K : ClassKernel n N s) (c : Fin k → WordKind ι)
    (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    (classValue oN K c q β).im = 0 := by
  rw [classValue, Complex.im_sum]
  exact Finset.sum_eq_zero fun d _ => placedValue_im _ _ _ _ _

/-- **The derivation on separated fields**, for the forms of one partition. -/
theorem functionDerivation_classValue (hn : n ≠ 0) (hA : IsClopen aPart) {s : Setoid (Fin k)}
    {K : ClassKernel n N s} (hK : ∀ d, IsLogForm (K d)) {q : Fin k → ℕ}
    {β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))}
    (hβ : AreSeparated (classPlace s) fun a => (β a).1)
    (hd : d + 1 + ∑ a, q a = classNumber s * n) :
    functionDerivation (classValue oN K c) q β =
      -(-1) ^ (classNumber s * n) *
        placedValue oN (classPlace s) (kernelDifferential (K d)) c q β := by
  have h : ∀ e, functionDerivation (placedValue oN (classPlace s) (K e) c) q β = _ := fun e =>
    functionDerivation_placedValue oN hn hA (hK e) (surjective_classPlace s) hβ
  refine (functionDerivation_sum _ _ q β).trans ?_
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.2 (by omega)) fun e _ he => ?_, h]
  rw [h, placedValue_eq_zero_of_degree_ne _ _ _ _ _ fun h => he (by omega), mul_zero]

/-- **The terms with the most points** are regular functionals if the derivation has logarithmic
corners on the fields that see them. -/
theorem isConfigurationSum_classValue (hn : n ≠ 0) (hA : IsClopen aPart)
    {s : Setoid (Fin k)} {K L : ClassKernel n N s} (hK : ∀ d, IsLogForm (K d))
    (hL : ∀ d, IsLogForm (L d))
    (h : ∀ (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
      AreSeparated (classPlace s) (fun a => (β a).1) →
        functionDerivation (classValue oN K c) q β = classValue oN L c q β) :
    IsConfigurationSum (aPart := aPart) oN c (classValue oN K c) := by
  classical
  set u : ℝ := -(-1) ^ (classNumber s * n) with hu
  set V : Fin (classNumber s) → Set N := fun r =>
    ⋂ a, if classPlace s a = r then bif (c a).1 then aPart else aPartᶜ else univ with hV
  have hVc : ∀ r, IsClopen (V r) := fun r => isClopen_iInter_of_finite fun a => by
    split_ifs
    · cases (c a).1
      exacts [hA.compl, hA]
    · exact isClopen_univ
  have hVy : ∀ y : Fin (classNumber s) → N, (∀ r, y r ∈ V r) →
      ∀ a, y (classPlace s a) ∈ bif (c a).1 then aPart else aPartᶜ := fun y hy a => by
    simpa using mem_iInter.1 (hy (classPlace s a)) a
  have hyV : ∀ y : Fin (classNumber s) → N,
      (∀ a, y (classPlace s a) ∈ bif (c a).1 then aPart else aPartᶜ) → ∀ r, y r ∈ V r :=
    fun y hy r => mem_iInter.2 fun a => by
      split_ifs with hr
      · exact hr ▸ hy a
      · trivial
  -- the differential of the form where the fields live
  have hd : ∀ d y, Injective y → (∀ r, y r ∈ V r) →
      kernelDifferential (K d) y = (u • L (d + 1)) y := fun d y hy hyV => by
    refine eq_of_forall_placedValue_eq (c := c) (oN := oN) hA (isSmooth_kernelDifferential (hK d).1)
      ((hL (d + 1)).smul u) (surjective_classPlace s) (fun q β hβ hq =>
        isConfigurationIntegrable_separated oN hn (hK d) (surjective_classPlace s)
          (fun a => (β a).2.1) hβ hq) (fun q β hβ hq => ?_) hy (hVy y hyV)
    have h1 := functionDerivation_classValue (c := c) (oN := oN) hn hA hK hβ hq
    rw [h q β hβ, classValue_eq _ _ _ hq] at h1
    rw [placedValue_smul, h1, hu]
    push_cast
    rw [← mul_assoc, neg_mul_neg, ← mul_pow]
    simp
  -- cut off outside the parts of the fields
  refine isConfigurationSum_finsetSum (Φ := fun d => placedValue oN (classPlace s) (K d) c)
    (Finset.range (classNumber s * n + 1)) fun d _ => ?_
  have hlog := (hK d).indicator hVc
  have hlog' : IsLogForm (kernelDifferential fun y => if ∀ r, y r ∈ V r then K d y else 0) :=
    (((hL (d + 1)).smul u).indicator hVc).congr fun y hy => by
      rw [kernelDifferential_indicator hVc]
      split_ifs with hyV
      exacts [hd d y hy hyV, rfl]
  have hsum := isConfigurationSum_placed (aPart := aPart) (place := classPlace s)
    (isFreeForm_of_isLogForm (oN := oN) hn hlog hlog') c
  refine cast (congrArg _ (funext₂ fun q β => placedValue_congr_parts (fun y _ hys => ?_) q β)) hsum
  exact if_pos (hyV y hys)

/-- **A real functional with logarithmic corners whose derivation has logarithmic corners is
regular**, by induction on the number of partitions in it. -/
theorem isConfigurationSum_sum_classValue (hn : n ≠ 0) (hA : IsClopen aPart)
    {K : ∀ s : Setoid (Fin k), ClassKernel n N s} (hK : ∀ s d, IsLogForm (K s d))
    (S : Finset (Setoid (Fin k)))
    (h : IsLogSum (aPart := aPart) oN c
      (functionDerivation fun q β => ∑ s ∈ S, classValue oN (K s) c q β)) :
    IsConfigurationSum (aPart := aPart) oN c fun q β => ∑ s ∈ S, classValue oN (K s) c q β := by
  classical
  induction hS : S.card generalizing S with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hS
    simpa using isConfigurationSum_zero oN c
  | succ l ih =>
    -- a partition with the most classes
    obtain ⟨s, hs, hmax⟩ := S.exists_max_image classNumber (Finset.card_pos.1 (by omega))
    obtain ⟨L, hL, hv⟩ := exists_partition_kernels h
    have hreal : ∀ q β, ((functionDerivation (c := c) (aPart := aPart)
        (fun q β => ∑ s ∈ S, classValue oN (K s) c q β) q β).re : ℂ) =
        functionDerivation (fun q β => ∑ s ∈ S, classValue oN (K s) c q β) q β := fun q β => by
      rw [← functionDerivation_re]
      refine congrArg (fun Φ => functionDerivation Φ q β) (funext₂ fun q β => Complex.ext rfl ?_)
      rw [Complex.ofReal_im, Complex.im_sum]
      exact (Finset.sum_eq_zero fun s _ => classValue_im _ _ _ _).symm
    simp only [hreal] at hv
    -- the derivation has no terms with more points
    have hmore := classValue_eq_zero_of_sum (c := c) (oN := oN) hA hL (r := classNumber s)
      fun s' hs' q β hβ => by
        rw [← hv, functionDerivation_congr_separated (Ψ := fun _ _ => 0) (fun q β hβ => ?_) hβ]
        · simp [functionDerivation, replaceField]
        · exact Finset.sum_eq_zero fun t ht => classValue_eq_zero_of_separated
            (fun hle => (hmax t ht).not_gt (hs'.trans_le (by
              rcases eq_or_lt_of_le hle with rfl | hlt
              exacts [le_rfl, (classNumber_lt hlt).le]))) hβ _
    have htop := isConfigurationSum_classValue (c := c) hn hA (hK s) (hL s) fun q β hβ => by
      have h1 := hv q β
      rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s) fun s' _ hne => ?_] at h1
      · refine Eq.trans (functionDerivation_congr_separated (fun q β hβ => ?_) hβ) h1
        exact (Finset.sum_eq_single_of_mem s hs fun t ht hne => classValue_eq_zero_of_separated
          (fun hle => (hmax t ht).not_gt (classNumber_lt (lt_of_le_of_ne hle hne))) hβ _).symm
      · by_cases hle : s' ≤ s
        · exact hmore s' (classNumber_lt (lt_of_le_of_ne hle hne)) q β
        · exact classValue_eq_zero_of_separated hle hβ _
    -- the other terms
    have hadd : ∀ q β, ∑ t ∈ S, classValue (aPart := aPart) oN (K t) c q β =
        classValue oN (K s) c q β + ∑ t ∈ S.erase s, classValue oN (K t) c q β := fun q β =>
      (Finset.add_sum_erase S _ hs).symm
    have hrest := ih (S.erase s) ?_ (by rw [Finset.card_erase_of_mem hs, hS, Nat.add_sub_cancel])
    · rw [funext₂ hadd]
      exact htop.add hrest
    · have h1 := h.add ((isLogSum_of_isConfigurationSum
        (isConfigurationSum_functionDerivation hA htop)).const_mul (-1))
      refine cast (congrArg _ (funext₂ fun q β => ?_)) h1
      rw [funext₂ hadd, functionDerivation_add]
      ring

/-- The real part of a functional with logarithmic corners. -/
theorem isLogSum_re {Φ : FieldFunction n N aPart c} (h : IsLogSum oN c Φ) :
    IsLogSum oN c fun q β => ((Φ q β).re : ℂ) := by
  obtain ⟨K, hK, hv⟩ := exists_partition_kernels h
  rw [funext₂ hv]
  exact isLogSum_finsetSum _ fun s _ => isLogSum_classValue (hK s) c

/-- **A functional with logarithmic corners whose derivation has logarithmic corners** is
regular. -/
theorem isConfigurationSum_of_isLogSum (hn : n ≠ 0) (hA : IsClopen aPart)
    {Φ : FieldFunction n N aPart c} (h : IsLogSum oN c Φ)
    (h' : IsLogSum oN c (functionDerivation Φ)) : IsConfigurationSum oN c Φ := by
  have hre : ∀ {Φ : FieldFunction n N aPart c}, IsLogSum oN c Φ →
      IsLogSum oN c (functionDerivation Φ) →
        IsConfigurationSum oN c fun q β => ((Φ q β).re : ℂ) := fun {Φ} h h' => by
    obtain ⟨K, hK, hv⟩ := exists_partition_kernels h
    rw [funext₂ hv]
    refine isConfigurationSum_sum_classValue hn hA hK _ ?_
    rw [← funext₂ hv, funext₂ (functionDerivation_re Φ)]
    exact isLogSum_re h'
  have him := hre (h.const_mul (-Complex.I)) (by
    rw [functionDerivation_const_mul]
    exact h'.const_mul _)
  refine cast (congrArg _ (funext₂ fun q β => ?_)) ((hre h h').add (him.const_mul Complex.I))
  refine Eq.trans ?_ (Complex.re_add_im (Φ q β))
  simp [mul_comm]

end QuantisationTheory.BVBFV

end
