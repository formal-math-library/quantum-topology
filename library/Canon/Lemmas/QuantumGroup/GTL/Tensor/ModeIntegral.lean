/-
Contour integrals against the series of the modes of a loop current.
-/
import Canon.Lemmas.QuantumGroup.GTL.Contour
import Canon.Lemmas.QuantumGroup.GTL.Expansion
import Canon.Lemmas.QuantumGroup.GTL.Spectrum
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PolyJet
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Integrals against the modes of a loop current

`GTL.modeSeq P K g r` is the sum over `p ∈ P` of the Taylor coefficients at `p` of
`exp (2πiru) g_{p,l}(u)`, as in the modes of a loop current.  Its rational series has its poles in
`exp (2πiP)`, and its integrals against analytic functions around them are again such sums.  The
coefficients of the expansion of the monodromy of `ξ_i(u)` are of this kind, and their series is
the monodromy.

## Main results

* `QuantumGroup.GTL.isAdapted_modeSeq`
* `QuantumGroup.GTL.eventually_circleIntegral_modeSeq`
* `QuantumGroup.GTL.eventually_finsum_circleIntegral_modeSeq`
* `QuantumGroup.GTL.IsPoleBound.isAdapted_loopPsi`
* `QuantumGroup.GTL.IsPoleBound.sCartan_eq_value`
-/

noncomputable section

open Filter Topology Finset Polynomial
open scoped Real

namespace QuantumGroup.GTL

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The Taylor expansion with the remainder given by iterated difference quotients. -/
theorem eq_sum_jet_add (f : ℂ → E) (p z : ℂ) (K : ℕ) :
    f z = (∑ n ∈ range K, (z - p) ^ n • jet f p n) +
      (z - p) ^ K • (Function.swap dslope p)^[K] f z := by
  induction K generalizing f with
  | zero => simp
  | succ K ih =>
    have h := sub_smul_dslope f p z
    rw [ih (dslope f p), eq_sub_iff_add_eq] at h
    rw [← h, sum_range_succ', smul_add, smul_sum, Function.iterate_succ_apply, smul_smul,
      ← pow_succ']
    simp only [jet_succ, jet_zero, pow_zero, one_smul, smul_smul, ← pow_succ']
    exact add_right_comm _ _ _

/-- The remainder is analytic. -/
theorem analyticAt_iterate_dslope {f : ℂ → E} {p : ℂ} (hf : AnalyticAt ℂ f p) (K : ℕ) :
    AnalyticAt ℂ ((Function.swap dslope p)^[K] f) p := by
  induction K generalizing f with
  | zero => exact hf
  | succ K ih => exact ih (analyticAt_dslope hf)

/-- The low coefficients of `β (f (φ u)) (h u)` depend only on those of `f` at `φ p`. -/
theorem jet_clm₂_comp_congr (β : F →L[ℂ] E →L[ℂ] H) {f f' : ℂ → F} {φ : ℂ → ℂ} {h : ℂ → E}
    {p : ℂ} {K : ℕ} (hf : AnalyticAt ℂ f (φ p)) (hf' : AnalyticAt ℂ f' (φ p))
    (hφ : AnalyticAt ℂ φ p) (hh : AnalyticAt ℂ h p)
    (heq : ∀ n < K, jet f (φ p) n = jet f' (φ p) n) {l : ℕ} (hl : l < K) :
    jet (fun u => β (f (φ u)) (h u)) p l = jet (fun u => β (f' (φ u)) (h u)) p l := by
  have ha : ∀ {g : ℂ → F}, AnalyticAt ℂ g (φ p) →
      AnalyticAt ℂ (fun u => β (g (φ u)) (h u)) p := fun hg =>
    (β.analyticAt_bilinear _).comp₂ (hg.comp hφ) hh
  set d : ℂ → F := fun z => f z - f' z
  have hd : AnalyticAt ℂ d (φ p) := hf.sub hf'
  have hd0 : ∀ n < K, jet d (φ p) n = 0 := fun n hn => by
    rw [jet_sub hf hf', heq n hn, sub_self]
  rw [← sub_eq_zero, ← jet_sub (ha hf) (ha hf')]
  have hR := analyticAt_iterate_dslope hd K
  have e : (fun u => β (f (φ u)) (h u) - β (f' (φ u)) (h u)) = fun u => (u - p) ^ K •
      (dslope φ p u ^ K • β ((Function.swap dslope (φ p))^[K] d (φ u)) (h u)) := by
    funext u
    rw [← sub_apply, ← map_sub,
      show f (φ u) - f' (φ u) = d (φ u) from rfl, eq_sum_jet_add d (φ p) (φ u) K,
      Finset.sum_eq_zero fun n hn => by rw [hd0 n (mem_range.1 hn), smul_zero], zero_add,
      ← sub_smul_dslope φ p u, smul_eq_mul, mul_pow, map_smul, smul_apply,
      smul_smul]
  rw [e]
  exact jet_pow_smul_eq_zero
    (((analyticAt_dslope hφ).fun_pow K).fun_smul (ha hR)) hl

/-- The coefficients of a function of `ζ z`. -/
theorem jet_comp_const_mul {f : ℂ → E} {ζ p : ℂ} (hf : AnalyticAt ℂ f (ζ * p)) (l : ℕ) :
    jet (fun z => f (ζ * z)) p l = ζ ^ l • jet f (ζ * p) l := by
  induction l generalizing f with
  | zero => simp
  | succ l ih =>
    have e : dslope (fun z => f (ζ * z)) p = fun z => ζ • dslope f (ζ * p) (ζ * z) := by
      funext z
      rcases eq_or_ne z p with rfl | hne
      · rw [dslope_same, dslope_same]
        simpa [Function.comp_def] using (hf.differentiableAt.hasDerivAt.scomp z
          ((hasDerivAt_id z).const_mul ζ)).deriv
      · rw [dslope_of_ne _ hne, slope_def_module]
        rcases eq_or_ne ζ 0 with rfl | hζ
        · simp
        · rw [dslope_of_ne _ (fun h => hne (mul_left_cancel₀ hζ h)), slope_def_module, smul_smul,
            ← mul_sub, mul_inv, ← mul_assoc, mul_inv_cancel₀ hζ, one_mul]
    have hd : AnalyticAt ℂ (dslope f (ζ * p)) (ζ * p) := analyticAt_dslope hf
    rw [jet_succ, e, jet_smul (f := fun z => dslope f (ζ * p) (ζ * z))
      (hd.comp_of_eq (f := fun z => ζ * z) (by fun_prop) rfl), ih hd, jet_succ, smul_smul,
      pow_succ']

/-- Equal exponentials come from congruent numbers. -/
theorem cycExp_eq_cycExp_iff {u v : ℂ} : cycExp u = cycExp v ↔ ∃ n : ℤ, u = v + n := by
  rw [← mul_inv_eq_one₀ (cycExp_ne_zero v), ← cycExp_neg, ← cycExp_add, cycExp_eq_one_iff]
  exact exists_congr fun n => ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩

/-- A point congruent to no element of `P` has its exponential outside `exp (2πiP)`. -/
theorem cycExp_notMem_image {P : Finset ℂ} {u : ℂ} (hu : u ∈ perSet P) :
    cycExp u ∉ P.image cycExp := by
  simp only [mem_image, not_exists, not_and]
  intro p hp h
  obtain ⟨n, hn⟩ := cycExp_eq_cycExp_iff.1 h.symm
  exact hu p hp n hn

/-- The exponential is injective on sets without congruent elements. -/
theorem injOn_cycExp {P : Finset ℂ} (hP : Complex.IsNonCongruent (P : Set ℂ)) :
    Set.InjOn cycExp P := by
  intro p hp q hq h
  obtain ⟨n, hn⟩ := cycExp_eq_cycExp_iff.1 h
  rw [hP p hp q hq n (by linear_combination hn), Int.cast_zero, add_zero] at hn
  exact hn

/-- The points congruent to no element of a finite set form a connected set. -/
theorem isPreconnected_perSet (P : Finset ℂ) : IsPreconnected (perSet P) := by
  have e : perSet P = (⋃ p ∈ P, Set.range fun n : ℤ => p + (n : ℂ))ᶜ := by
    ext u
    simp only [perSet, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_range,
      not_exists]
    exact forall₃_congr fun p _ n => ne_comm
  rw [e]
  exact ((Set.Countable.biUnion P.countable_toSet fun p _ => Set.countable_range _)
    |>.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)).isPreconnected

section Adapted

variable [CompleteSpace H] {c : ℕ → E} {Q : Finset ℂ} {K : ℕ}

/-- **The integral of a rational series against an analytic function around a point.** -/
theorem IsAdapted.eventually_circleIntegral_value (hc : IsAdapted c Q K)
    (β : F →L[ℂ] E →L[ℂ] H) {ζ z₀ : ℂ} (hζ : ζ ≠ 0) (hz₀ : z₀ ∈ Q) {f : ℂ → F}
    (hf : AnalyticAt ℂ f (ζ * z₀)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (2 * π * Complex.I)⁻¹ •
      (∮ z in C(ζ * z₀, ε), β (f z) (RationalSeries.value c (z / ζ))) =
        ζ • ∑ n ∈ range K, β (jet (fun z => f (ζ * z)) z₀ n) (part c Q K z₀ n) := by
  classical
  set Q' := Q.image (ζ * ·)
  set g : ℂ → ℕ → ℂ → H := fun q n z => ζ ^ (n + 1) • β (f z) (part c Q K (q / ζ) n)
  have hga : ∀ q ∈ Q', ∀ n, AnalyticAt ℂ (g q n) (ζ * z₀) := fun q _ n =>
    (((β.flip _).analyticAt _).comp hf).fun_const_smul
  have hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ Q, ∀ z ∈ Metric.sphere (ζ * z₀) ε, z ≠ ζ * q := by
    refine (Q.eventually_all).2 fun q _ => ?_
    rcases eq_or_ne q z₀ with rfl | hq
    · filter_upwards [self_mem_nhdsWithin] with ε hε z hz
      exact Metric.ne_of_mem_sphere hz (ne_of_gt hε)
    · filter_upwards [Ioo_mem_nhdsGT (dist_pos.2 fun h => hq (mul_left_cancel₀ hζ h))]
        with ε hε z hz e
      rw [Metric.mem_sphere, e] at hz
      exact hε.2.ne hz.symm
  filter_upwards [eventually_circleIntegral_partialFractions Q'
    (mem_image_of_mem (ζ * ·) hz₀) K hga, hne, self_mem_nhdsWithin] with ε h hne hε
  rw [circleIntegral.integral_congr (le_of_lt hε) (g := fun z => ∑ q ∈ Q', ∑ n ∈ range K,
    ((z - q) ^ (n + 1))⁻¹ • g q n z) fun z hz => ?_, h, smul_sum]
  · refine sum_congr rfl fun n _ => ?_
    simp only [g, mul_div_cancel_left₀ _ hζ]
    rw [jet_smul (f := fun z => β (f z) (part c Q K z₀ n)) (((β.flip _).analyticAt _).comp hf),
      jet_comp_const_mul hf, map_smul, smul_apply, smul_smul, ← pow_succ']
    exact congrArg _ (jet_clm (β.flip (part c Q K z₀ n)) hf n)
  · have hz' : z / ζ ∉ Q := fun hm => hne _ hm z hz (by field_simp)
    rw [hc.value_eq hz', evalSeq_resolvent]
    simp only [map_sum, map_smul]
    rw [Finset.sum_image fun a _ b _ e => mul_left_cancel₀ hζ e]
    refine sum_congr rfl fun q _ => sum_congr rfl fun n _ => ?_
    simp only [g, mul_div_cancel_left₀ _ hζ, smul_smul]
    congr 1
    rw [show z - ζ * q = ζ * (z / ζ - q) by field_simp, mul_pow, mul_inv, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hζ), one_mul]

omit [CompleteSpace H] in
/-- At a point that is no pole the integral vanishes. -/
theorem IsAdapted.sum_clm₂_part_eq_zero (hc : IsAdapted c Q K) (β : F →L[ℂ] E →L[ℂ] H)
    {z₀ : ℂ} (hz₀ : z₀ ∉ RationalSeries.poles c) (v : ℕ → F) :
    ∑ n ∈ range K, β (v n) (part c Q K z₀ n) = 0 :=
  sum_eq_zero fun n _ => by rw [hc.part_eq_zero_of_notMem hz₀, map_zero]

end Adapted

/-- The sequence `r ↦ ∑_p ∑_l` of the `l`-th coefficients at `p` of `exp (2πiru) g_{p,l}(u)`. -/
def modeSeq (P : Finset ℂ) (K : ℕ) (g : ℂ → ℕ → ℂ → E) (r : ℕ) : E :=
  ∑ p ∈ P, ∑ l ∈ range K, jet (fun u => cycExp u ^ r • g p l u) p l

section Mode

variable {P : Finset ℂ} {K : ℕ} {g : ℂ → ℕ → ℂ → E}

/-- The value of a polynomial on the sequence. -/
theorem evalSeq_modeSeq (hg : ∀ p ∈ P, ∀ l, AnalyticAt ℂ (g p l) p) (f : ℂ[X]) :
    evalSeq (modeSeq P K g) f =
      ∑ p ∈ P, ∑ l ∈ range K, jet (fun u => f.eval (cycExp u) • g p l u) p l := by
  have ha : ∀ (q : ℂ[X]), ∀ p ∈ P, ∀ l,
      AnalyticAt ℂ (fun u => q.eval (cycExp u) • g p l u) p := fun q p hp l =>
    ((AnalyticOnNhd.eval_polynomial q _ (Set.mem_univ _)).comp (analyticAt_cycExp p)).fun_smul
      (hg p hp l)
  induction f using Polynomial.induction_on' with
  | add a b hfa hfb =>
    simp only [map_add, hfa, hfb, ← sum_add_distrib, eval_add, add_smul]
    exact sum_congr rfl fun p hp => sum_congr rfl fun l _ =>
      (jet_add (ha a p hp l) (ha b p hp l) l).symm
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, evalSeq_X_pow, modeSeq, smul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [smul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [eval_smul, eval_pow, eval_X, smul_eq_mul, mul_smul]
    exact (jet_smul (f := fun u => cycExp u ^ n • g p l u)
      (((analyticAt_cycExp p).fun_pow n).fun_smul (hg p hp l)) a l).symm

/-- **The sequence is adapted to the exponentials of the points.** -/
theorem isAdapted_modeSeq (hg : ∀ p ∈ P, ∀ l, AnalyticAt ℂ (g p l) p) :
    IsAdapted (modeSeq P K g) (P.image cycExp) K := by
  intro h
  rw [evalSeq_modeSeq hg]
  refine sum_eq_zero fun p hp => sum_eq_zero fun l hl => ?_
  set f := h * polesPoly (P.image cycExp) K
  have hdvd : (X - Polynomial.C (cycExp p)) ^ K ∣ f :=
    (Finset.dvd_prod_of_mem (fun x => (X - Polynomial.C x) ^ K)
      (mem_image_of_mem cycExp hp)).mul_left h
  have hfa : AnalyticAt ℂ (fun z => f.eval z) (cycExp p) :=
    AnalyticOnNhd.eval_polynomial f _ (Set.mem_univ _)
  rw [show (fun u => f.eval (cycExp u) • g p l u) = fun u =>
      ContinuousLinearMap.lsmul ℂ ℂ (f.eval (cycExp u)) (g p l u) from rfl,
    jet_clm₂_comp_congr (ContinuousLinearMap.lsmul ℂ ℂ) hfa (f' := fun _ => 0) analyticAt_const
      (analyticAt_cycExp p) (hg p hp l) (fun n hn => ?_) (mem_range.1 hl)]
  · simpa using jet_const (0 : E) p l
  · rw [jet_const, show (fun z => f.eval z) = fun z => f.eval z • (1 : ℂ) by simp,
      jet_eval_smul, (X_sub_C_pow_dvd_iff f _ K).1 hdvd n hn]
    simp

variable [CompleteSpace H]

/-- **The integral of an analytic function against the series around `exp (2πip)`**, rotated by
`ζ`. -/
theorem eventually_circleIntegral_modeSeq (hP : Complex.IsNonCongruent (P : Set ℂ))
    (hg : ∀ p ∈ P, ∀ l, AnalyticAt ℂ (g p l) p) (β : F →L[ℂ] E →L[ℂ] H) {ζ : ℂ} (hζ : ζ ≠ 0)
    {p : ℂ} (hp : p ∈ P) {f : ℂ → F} (hf : AnalyticAt ℂ f (ζ * cycExp p)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (2 * π * Complex.I)⁻¹ •
      (∮ z in C(ζ * cycExp p, ε), β (f z) (RationalSeries.value (modeSeq P K g) (z / ζ))) =
        ζ • ∑ l ∈ range K, jet (fun u => β (f (ζ * cycExp u)) (g p l u)) p l := by
  classical
  filter_upwards [(isAdapted_modeSeq hg).eventually_circleIntegral_value β hζ
    (mem_image_of_mem cycExp hp) hf] with ε hε
  rw [hε]
  congr 1
  set z₀ := cycExp p
  set f' : ℂ → F := fun z => f (ζ * z)
  set T : ℕ → ℂ[X] := fun n => interp (P.image cycExp) K z₀ n
  set F₀ : ℂ → F := fun z => ∑ n ∈ range K, (T n).eval z • jet f' z₀ n
  have hf' : AnalyticAt ℂ f' z₀ := hf.comp_of_eq (f := fun z => ζ * z) (by fun_prop) rfl
  have hev : ∀ (q : ℂ[X]) z, AnalyticAt ℂ (fun z => q.eval z) z := fun q z =>
    AnalyticOnNhd.eval_polynomial q z (Set.mem_univ z)
  have hF₀ : ∀ z, AnalyticAt ℂ F₀ z := fun z =>
    Finset.analyticAt_fun_sum _ fun n _ => (hev (T n) z).fun_smul analyticAt_const
  have hjet : ∀ q ∈ P, ∀ m < K, jet F₀ (cycExp q) m = if q = p then jet f' z₀ m else 0 := by
    intro q hq m hm
    rw [jet_sum _ fun n _ => (hev (T n) _).fun_smul analyticAt_const]
    simp only [jet_eval_smul, T, taylor_interp (mem_image_of_mem cycExp hq) hm, ite_smul,
      one_smul, zero_smul, ite_and]
    rcases eq_or_ne q p with rfl | hqp
    · simp [z₀, mem_range.2 hm]
    · rw [if_neg hqp]
      exact sum_eq_zero fun n _ => if_neg fun e => hqp (injOn_cycExp hP hq hp e)
  calc ∑ n ∈ range K, β (jet f' z₀ n) (part (modeSeq P K g) (P.image cycExp) K z₀ n)
      = ∑ q ∈ P, ∑ l ∈ range K, jet (fun u => β (F₀ (cycExp u)) (g q l u)) q l := by
        simp only [part, evalSeq_modeSeq hg, map_sum]
        rw [sum_comm]
        refine sum_congr rfl fun q hq => ?_
        rw [sum_comm]
        refine sum_congr rfl fun l _ => ?_
        have ha : ∀ n, AnalyticAt ℂ (fun u => (T n).eval (cycExp u) • g q l u) q := fun n =>
          ((hev (T n) _).comp (analyticAt_cycExp q)).fun_smul (hg q hq l)
        simp only [T, F₀, map_sum, map_smul, _root_.sum_apply,
          smul_apply]
        rw [jet_sum _ fun n _ => ?_]
        · refine sum_congr rfl fun n _ => ?_
          rw [← jet_clm _ (ha n)]
          simp only [map_smul, T]
        · exact ((hev _ _).comp (analyticAt_cycExp q)).fun_smul
            (((β _).analyticAt _).comp (hg q hq l))
    _ = ∑ l ∈ range K, jet (fun u => β (f' (cycExp u)) (g p l u)) p l := by
        rw [sum_eq_single_of_mem p hp fun q hq hqp => sum_eq_zero fun l hl => ?_]
        · refine sum_congr rfl fun l hl => jet_clm₂_comp_congr β (φ := cycExp) (hF₀ _) hf'
            (analyticAt_cycExp p) (hg p hp l) (fun n hn => ?_) (mem_range.1 hl)
          rw [hjet p hp n hn, if_pos rfl]
        · rw [jet_clm₂_comp_congr β (φ := cycExp) (hF₀ _) (f' := fun _ => 0) analyticAt_const
            (analyticAt_cycExp q) (hg q hq l) (fun n hn => ?_) (mem_range.1 hl)]
          · simpa using jet_const (0 : H) q l
          · rw [hjet q hq n hn, if_neg hqp, jet_const]
            simp

/-- **The sum of the integrals around the poles.** -/
theorem eventually_finsum_circleIntegral_modeSeq (hP : Complex.IsNonCongruent (P : Set ℂ))
    (hg : ∀ p ∈ P, ∀ l, AnalyticAt ℂ (g p l) p) (β : F →L[ℂ] E →L[ℂ] H) {ζ : ℂ} (hζ : ζ ≠ 0)
    {f : ℂ → F} (hf : ∀ p ∈ P, AnalyticAt ℂ f (ζ * cycExp p)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∑ᶠ z₀ ∈ RationalSeries.poles (modeSeq P K g),
      (2 * π * Complex.I)⁻¹ •
        ∮ z in C(ζ * z₀, ε), β (f z) (RationalSeries.value (modeSeq P K g) (z / ζ))) =
      ζ • ∑ p ∈ P, ∑ l ∈ range K, jet (fun u => β (f (ζ * cycExp u)) (g p l u)) p l := by
  classical
  have had := isAdapted_modeSeq (K := K) hg
  filter_upwards [(P.eventually_all).2 fun p hp =>
      eventually_circleIntegral_modeSeq (K := K) hP hg β hζ hp (hf p hp),
    (P.eventually_all).2 fun p hp => had.eventually_circleIntegral_value β hζ
      (mem_image_of_mem cycExp hp) (hf p hp)] with ε h1 h2
  rw [finsum_mem_eq_sum_of_inter_support_eq _
    (t := (P.image cycExp).filter (· ∈ RationalSeries.poles (modeSeq P K g))) ?_]
  · rw [sum_filter_of_ne fun x hx hne => ?_, sum_image fun a ha b hb => injOn_cycExp hP ha hb,
      smul_sum]
    · exact sum_congr rfl h1
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      by_contra hmem
      exact hne (by rw [h2 p hp, had.sum_clm₂_part_eq_zero β hmem, smul_zero])
  · ext x
    simp only [coe_filter, Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_left_iff]
    exact fun _ => ⟨fun hx => ⟨had.poles_subset hx, hx⟩, And.right⟩

end Mode

section Monodromy

open Yangian

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [FiniteDimensional ℂ A] {ρ : Yangian C ħ →ₐ[ℂ] A} {P : I → Finset ℂ} {K : ℕ}

variable (ρ P K) in
/-- The functions whose coefficients give those of the expansion of the monodromy. -/
def psiGen (i : I) (p : ℂ) (l : ℕ) (u : ℂ) : cartan ρ :=
  (2 * π * Complex.I * ħ) • cycExp u •
    (gCartan ρ P K 1 i u * gCartan ρ P K (-1) i u * part (xiElt ρ i) (P i) K p l)

/-- These functions are analytic at the poles. -/
theorem IsPoleBound.analyticAt_psiGen (h : IsPoleBound ρ P K) {i : I}
    (hP : Complex.IsNonCongruent (P i : Set ℂ)) :
    ∀ p ∈ P i, ∀ l, AnalyticAt ℂ (psiGen ρ P K i p l) p := fun p hp l => by
  have hg : ∀ {η : ℂ}, η = 1 ∨ η = -1 → AnalyticAt ℂ (gCartan ρ P K η i) p := fun hη =>
    (h.isRegular_xiCartan i).analyticAt_regProd hη (mem_regSet_of_mem hP hη hp)
  exact ((analyticAt_cycExp p).fun_smul
    (((hg (.inl rfl)).fun_mul (hg (.inr rfl))).fun_mul analyticAt_const)).fun_const_smul

/-- The coefficients of positive degree of the expansion form such a sequence. -/
theorem IsPoleBound.loopPsi_succ_eq_modeSeq (h : IsPoleBound ρ P K) {i : I}
    (hP : Complex.IsNonCongruent (P i : Set ℂ)) :
    (fun n => loopPsi ρ P K true i (n + 1)) = modeSeq (P i) K (psiGen ρ P K i) := by
  funext n
  simp only [loopPsi, Nat.succ_ne_zero, if_false, if_true, sgn, one_mul, residueSum, smul_sum,
    modeSeq]
  refine sum_congr rfl fun p hp => sum_congr rfl fun l _ => ?_
  have hg : ∀ {η : ℂ}, η = 1 ∨ η = -1 → AnalyticAt ℂ (gCartan ρ P K η i) p := fun hη =>
    (h.isRegular_xiCartan i).analyticAt_regProd hη (mem_regSet_of_mem hP hη hp)
  set c := part (xiElt ρ i) (P i) K p l
  set R := (ContinuousLinearMap.mul ℂ (cartan ρ)).flip c
  have ha : AnalyticAt ℂ (fun u => cycExp (((n + 1 : ℕ) : ℤ) * u) •
      (gCartan ρ P K 1 i u * gCartan ρ P K (-1) i u)) p :=
    ((analyticAt_cycExp _).comp_of_eq (f := fun u => (((n + 1 : ℕ) : ℤ) : ℂ) * u) (by fun_prop)
      rfl).fun_smul ((hg (.inl rfl)).fun_mul (hg (.inr rfl)))
  have e : (fun u => cycExp u ^ n • psiGen ρ P K i p l u) = fun u =>
      (2 * π * Complex.I * ħ) • R (cycExp (((n + 1 : ℕ) : ℤ) * u) •
        (gCartan ρ P K 1 i u * gCartan ρ P K (-1) i u)) := by
    funext u
    simp only [psiGen, R, c, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
      smul_mul_assoc]
    rw [smul_comm (cycExp u ^ n), smul_smul (cycExp u ^ n), ← pow_succ]
    congr 2
    simp only [cycExp, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e, jet_smul (f := fun u => R (cycExp (((n + 1 : ℕ) : ℤ) * u) •
    (gCartan ρ P K 1 i u * gCartan ρ P K (-1) i u))) ((R.analyticAt _).comp ha), jet_clm R ha]
  rfl

/-- **The expansion of the monodromy at infinity is rational.** -/
theorem IsPoleBound.isAdapted_loopPsi (h : IsPoleBound ρ P K) {i : I}
    (hP : Complex.IsNonCongruent (P i : Set ℂ)) :
    IsAdapted (fun n => loopPsi ρ P K true i (n + 1)) ((P i).image cycExp) K := by
  rw [h.loopPsi_succ_eq_modeSeq hP]
  exact isAdapted_modeSeq (h.analyticAt_psiGen hP)

/-- **The rational function with this expansion is the monodromy.** -/
theorem IsPoleBound.sCartan_eq_value (h : IsPoleBound ρ P K) {i : I}
    (hP : Complex.IsNonCongruent (P i : Set ℂ)) {u : ℂ} (hu : u ∈ perSet (P i)) :
    sCartan ρ P K i u = loopPsi ρ P K true i 0 +
      RationalSeries.value (fun n => loopPsi ρ P K true i (n + 1)) (cycExp u) := by
  have had := h.isAdapted_loopPsi hP
  rw [had.value_eq (cycExp_notMem_image hu)]
  set c := fun n => loopPsi ρ P K true i (n + 1)
  set Q := (P i).image cycExp
  have hψ : AnalyticOnNhd ℂ
      (fun v => loopPsi ρ P K true i 0 + evalSeq c (resolvent Q K (cycExp v))) (perSet (P i)) := by
    intro v hv
    simp only [evalSeq_resolvent]
    exact analyticAt_const.add (Finset.analyticAt_fun_sum _ fun q hq =>
      Finset.analyticAt_fun_sum _ fun l _ => ((((analyticAt_cycExp v).sub analyticAt_const).pow
        _).inv (pow_ne_zero _ (sub_ne_zero.2 fun (e : cycExp v = q) =>
          cycExp_notMem_image hv (e ▸ hq)))).smul analyticAt_const)
  obtain ⟨R, hR⟩ := h.hasSum_loopPsi hP
  obtain ⟨T, hT₁, hT₂⟩ : ∃ T : ℝ, R ≤ T ∧ ∀ p ∈ P i, |p.im| ≤ T :=
    ⟨max R (∑ p ∈ P i, |p.im|), le_max_left _ _, fun p hp => le_max_of_le_right
      (single_le_sum (f := fun p : ℂ => |p.im|) (fun p _ => abs_nonneg _) hp)⟩
  have hfar : ∀ v : ℂ, v.im < -T →
      v ∈ perSet (P i) ∧ sCartan ρ P K i v =
        loopPsi ρ P K true i 0 + evalSeq c (resolvent Q K (cycExp v)) := by
    intro v hv
    have hbig : ∀ q ∈ Q, ‖q‖ < ‖cycExp v‖ := fun q hq => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      simp only [cycExp, Complex.norm_exp, Real.exp_lt_exp]
      simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      have := (abs_le.1 (hT₂ p hp)).1
      nlinarith [Real.pi_pos]
    refine ⟨fun p hp n e => ?_, ?_⟩
    · have := (abs_le.1 (hT₂ p hp)).1
      rw [e, Complex.add_im, Complex.intCast_im, add_zero] at hv
      linarith
    · refine ((hR v).1 (by linarith)).unique ((hasSum_nat_add_iff' 1).1 ?_)
      simpa using had.hasSum_expansion (cycExp_ne_zero v) hbig
  obtain ⟨z, hzT⟩ : ∃ z : ℂ, z.im < -T := ⟨((-T - 1 : ℝ) : ℂ) * Complex.I, by simp⟩
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (f := sCartan ρ P K i) (fun v hv => (h.isRegular_xiCartan i).analyticAt_monodromy hv) hψ
    (isPreconnected_perSet _) (hfar z hzT).1 ?_ hu
  filter_upwards [Complex.continuous_im.continuousAt.eventually_lt continuousAt_const hzT] with v hv
  exact (hfar v hv).2

end Monodromy

end QuantumGroup.GTL

end
