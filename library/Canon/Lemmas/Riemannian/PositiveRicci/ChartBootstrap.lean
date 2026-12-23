/-
Convergence of the Christoffel symbols of a pinched flow near the blow-up time.
-/
import Canon.Lemmas.Riemannian.Coordinate.CompNorm
import Canon.Lemmas.Riemannian.Coordinate.FlowBootstrap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The bootstrap in a chart for a flow with small derivatives of the curvature

With `ψ` the size of the curvature, bounds on `|∇^m Rm|` give components `∇^m Ric = O(ψ^(-d/2))`
and `g⁻¹ = O(ψ)`, so the bootstrap of the flow applies:

* `Riemannian.Coord.covIter_ricComp_eq`: `∇^m Ric` is the trace of `∇^m Rm`.
* `Riemannian.Coord.uniformCauchySeqOn_gamma`: if `ψ g` is bounded above and below on a compact
  set, `|∇^k Rm|² ≤ B k ψ^(k+2-d)` there and `ψ^(1-d/2)` is integrable in time, then all
  derivatives of the Christoffel symbols are uniformly Cauchy at the final time.
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The Ricci tensor is a trace of the lowered curvature tensor. -/
theorem ric_eq_sum_ginv_rmComp (hg : IsMetricOn g U) (hy : y ∈ U) (b c : Fin n) :
    ric g b c y = ∑ p, ∑ q, ginv g p q y * rmComp g ![p, b, c, q] y := by
  refine Finset.sum_congr rfl fun p _ => ?_
  calc riem g p b c p y = ∑ l, riem g p b c l y * (if l = p then 1 else 0) := by simp
    _ = ∑ l, riem g p b c l y * ∑ q, gram g y l q * ginv g q p y := by
        simp only [sum_gram_mul_ginv hg hy]
    _ = ∑ q, ginv g p q y * ∑ l, riem g p b c l y * gram g y l q := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun l _ => by
          rw [ginv_symm hg y p q]; ring
    _ = _ := rfl

/-- The index `(i_m, …, i_1, b, c)` of `∇^m Ric` with two further slots, `(i_m, …, p, b, c, q)`. -/
def traceIdx : (m : ℕ) → (Fin (2 + m) → Fin n) → Fin n → Fin n → Fin (4 + m) → Fin n
  | 0, e, p, q => ![p, e 0, e 1, q]
  | m + 1, e, p, q => Fin.cons (e 0) (traceIdx m (Fin.tail (α := fun _ => Fin n) e) p q)

/-- A sum over all slots of a traced index: the two traced slots and the others. -/
theorem sum_traceIdx : ∀ (m : ℕ) (F : Fin n → Fin n → (Fin (4 + m) → Fin n) → ℝ)
    (e : Fin (2 + m) → Fin n) (p q : Fin n),
    ∑ s, ∑ l, F (traceIdx m e p q s) l (Function.update (traceIdx m e p q) s l) =
      (∑ l, F p l (traceIdx m e l q)) + (∑ l, F q l (traceIdx m e p l)) +
        ∑ s, ∑ l, F (e s) l (traceIdx m (Function.update e s l) p q)
  | 0, F, e, p, q => by
    have hu : ∀ l, Function.update ![p, e 0, e 1, q] 0 l = ![l, e 0, e 1, q] ∧
        Function.update ![p, e 0, e 1, q] 1 l = ![p, l, e 1, q] ∧
        Function.update ![p, e 0, e 1, q] 2 l = ![p, e 0, l, q] ∧
        Function.update ![p, e 0, e 1, q] 3 l = ![p, e 0, e 1, l] := fun l => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> funext s <;> fin_cases s <;> simp [Function.update]
    show ∑ s : Fin 4, _ = _ + _ + ∑ s : Fin 2, _
    simp only [traceIdx, Fin.sum_univ_four, Fin.sum_univ_two, (hu _).1, (hu _).2.1, (hu _).2.2.1,
      (hu _).2.2.2]
    simp
    ring
  | m + 1, F, e, p, q => by
    obtain ⟨x, e, rfl⟩ : ∃ x e', e = Fin.cons x e' := ⟨e 0, Fin.tail e, (Fin.cons_self_tail e).symm⟩
    have h := sum_traceIdx m (fun o l J => F o l (Fin.cons x J)) e p q
    show ∑ s : Fin (4 + m + 1), _ = _ + _ + ∑ s : Fin (2 + m + 1), _
    simp only [Fin.sum_univ_succ, traceIdx, Fin.cons_zero, Fin.tail_cons, Fin.cons_succ,
      ← Fin.cons_update, Fin.update_cons_zero] at h ⊢
    rw [h]
    ring

/-- **The covariant derivatives of the Ricci tensor are traces of those of the curvature.** -/
theorem covIter_ricComp_eq (hg : IsMetricOn g U) :
    ∀ (m : ℕ) {y : Space n}, y ∈ U → ∀ e : Fin (2 + m) → Fin n, covIter g m (ricComp g) e y =
      ∑ p, ∑ q, ginv g p q y * covIter g m (rmComp g) (traceIdx m e p q) y
  | 0, y, hy, e => ric_eq_sum_ginv_rmComp hg hy (e 0) (e 1)
  | m + 1, y, hy, e => by
    obtain ⟨i, e, rfl⟩ : ∃ x e', e = Fin.cons x e' := ⟨e 0, Fin.tail e, (Fin.cons_self_tail e).symm⟩
    set R := covIter g m (rmComp g) with hR
    let S : Fin n → Fin n → Space n → ℝ := fun p q => R (traceIdx m e p q)
    have hd : pd i (covIter g m (ricComp g) e) y = ∑ p, ∑ q, ginv g p q y * cov2 g S i p q y := by
      rw [pd_congr (eventually_of_mem (hg.isOpen.mem_nhds hy)
        fun z hz => covIter_ricComp_eq hg m hz e) i]
      exact pd_sum_ginv_mul hg hy (S := S) (fun _ _ => differentiableAt_of_contDiffOn hg.isOpen
        (contDiffOn_covIter hg (contDiffOn_rmComp hg) m _) hy) i
    have hr : ∀ p q, covIter g (m + 1) (rmComp g) (traceIdx (m + 1) (Fin.cons i e) p q) y =
        cov2 g S i p q y - ∑ s, ∑ l, gamma g l i (e s) y *
          R (traceIdx m (Function.update e s l) p q) y := fun p q => by
      show cov g R (Fin.cons (Fin.cons (α := fun _ => Fin n) i e 0)
        (traceIdx m (Fin.tail (Fin.cons (α := fun _ => Fin n) i e)) p q)) y = _
      simp only [cov, Fin.cons_zero, Fin.tail_cons, cov2, S]
      rw [sum_traceIdx m (fun o l J => gamma g l i o y * R J y) e p q]
      simp only [← sub_sub]
      rfl
    show cov g (covIter g m (ricComp g)) (Fin.cons i e) y = _
    simp only [cov, Fin.cons_zero, Fin.tail_cons, hd, covIter_ricComp_eq hg m hy, ← hR, hr,
      mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun l _ => by ring

/-- The inverse metric where the metric is bounded below. -/
theorem abs_ginv_le (hg : IsMetricOn g U) (hy : y ∈ U) {c : ℝ} (hc : 0 < c)
    (hlo : ∀ v, c * ‖v‖ ^ 2 ≤ g y v v) (i j : Fin n) : |ginv g i j y| ≤ n / c := by
  obtain ⟨B, hB⟩ := isGram_ginv hg hy
  have hd : ∀ i, ∑ k, B k i ^ 2 ≤ n / c := fun i => by
    have e : ∀ i, ∑ k, B k i ^ 2 = ginv g i i y := fun i => by simp [hB, sq]
    rw [e]
    exact (Finset.single_le_sum (f := fun i => ginv g i i y)
      (fun k _ => le_of_le_of_eq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (e k))
      (Finset.mem_univ i)).trans (sum_ginv_self_le hg hy hc hlo)
  rw [show ginv g i j y = _ from hB i j]
  exact abs_le_of_sq_le_sq ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    ((mul_le_mul (hd i) (hd j) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
      (sq _).ge)) (by positivity)

/-- A component is small where the norm is small and the metric is bounded above. -/
theorem abs_apply_le {m : ℕ} (hg : IsMetricOn g U) (hy : y ∈ U) {c B : ℝ}
    (hhi : ∀ v, g y v v ≤ c * ‖v‖ ^ 2) {S : Comp n m} (hS : compSq g S y ≤ B)
    (a : Fin m → Fin n) : |S a y| ≤ √(B * c ^ m) := by
  refine Real.abs_le_sqrt ((sq_apply_le hg hy S a).trans ?_)
  refine mul_le_mul hS ?_ (Finset.prod_nonneg fun s _ => (posDef_gram hg hy).diag_pos.le)
    ((compSq_nonneg hg hy S).trans hS)
  calc ∏ s, gram g y (a s) (a s) ≤ ∏ _s : Fin m, c :=
        Finset.prod_le_prod (fun s _ => (posDef_gram hg hy).diag_pos.le) fun s _ => by
          simpa [gram] using hhi (vec (a s))
    _ = _ := by simp

variable {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {T : ℝ}

/-- A continuous integrable nonnegative rate on `[0, T)` has a bounded primitive with small
tails. -/
theorem exists_primitive {T t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo 0 T)) (hi : IntegrableOn f (Ico 0 T))
    (h0 : ∀ t ∈ Ico 0 T, 0 ≤ f t) :
    ∃ (Φ : ℝ → ℝ) (M : ℝ), (∀ t ∈ Ioo 0 T, HasDerivAt Φ (f t) t) ∧
      (∀ t ∈ Ico t₀ T, Φ t - Φ t₀ ≤ M) ∧
      ∀ ε > 0, ∃ s ∈ Ico t₀ T, ∀ t ∈ Ico s T, Φ t - Φ s ≤ ε := by
  have hint : ∀ u ∈ Ico 0 T, IntervalIntegrable f volume t₀ u := fun u hu => by
    rw [intervalIntegrable_iff]
    exact hi.mono_set fun x hx =>
      ⟨(le_min ht₀.1.le hu.1).trans hx.1.le, hx.2.trans_lt (max_lt ht₀.2 hu.2)⟩
  set Φ := fun t => ∫ s in t₀..t, f s
  have hM : ∀ t ∈ Ico t₀ T, Φ t ≤ ∫ s in Ico 0 T, f s := fun t ht => by
    show ∫ s in t₀..t, f s ≤ _
    rw [intervalIntegral.integral_of_le ht.1]
    exact setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ico).mono h0)
      (LE.le.eventuallyLE fun x hx =>
        ⟨ht₀.1.le.trans hx.1.le, hx.2.trans_lt ht.2⟩)
  have hmono : ∀ s ∈ Ico t₀ T, ∀ t ∈ Ico s T, Φ s ≤ Φ t := fun s hs t ht => by
    show ∫ x in t₀..s, f x ≤ ∫ x in t₀..t, f x
    refine intervalIntegral.integral_mono_interval le_rfl hs.1 ht.1 ?_
      (hint t ⟨ht₀.1.le.trans (hs.1.trans ht.1), ht.2⟩)
    exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
      h0 x ⟨ht₀.1.le.trans hx.1.le, hx.2.trans_lt ht.2⟩
  refine ⟨Φ, ∫ s in Ico 0 T, f s, fun t ht => ?_, fun t ht => ?_, fun ε hε => ?_⟩
  · exact intervalIntegral.integral_hasDerivAt_right (hint t (Ioo_subset_Ico_self ht))
      (hf.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hf.continuousAt (isOpen_Ioo.mem_nhds ht))
  · simpa [Φ] using hM t ht
  · have hne : (Φ '' Ico t₀ T).Nonempty := (nonempty_Ico.2 ht₀.2).image _
    have hb : BddAbove (Φ '' Ico t₀ T) := ⟨_, forall_mem_image.2 hM⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ hε)
    refine ⟨s, hs, fun t ht => ?_⟩
    have : Φ t ≤ sSup (Φ '' Ico t₀ T) := le_csSup hb ⟨t, ⟨hs.1.trans ht.1, ht.2⟩, rfl⟩
    linarith

/-- **Convergence of the Christoffel symbols at the blow-up time.**  If on a compact set `ψ g` is
bounded above and below, `|∇^k Rm|² ≤ B k ψ^(k+2-d)` for `k ≥ 1` and `ψ^(1-d/2)` is integrable in
time, then all the space derivatives of the Christoffel symbols are uniformly Cauchy there. -/
theorem uniformCauchySeqOn_gamma {K : Set (Space n)} {d C₀ : ℝ} {ψ : ℝ → ℝ} {B : ℕ → ℝ}
    (hT : 0 < T) (hC₀ : 0 < C₀) (hd : d ≤ 2) (hG : IsFlowOn G (Ico 0 T) U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hψ : ∀ t ∈ Ico 0 T, C₀⁻¹ ≤ ψ t)
    (hψi : IntegrableOn (fun t => ψ t ^ (1 - d / 2)) (Ico 0 T))
    (hlo : ∀ t ∈ Ico 0 T, ∀ y ∈ K, ∀ v, C₀⁻¹ * ‖v‖ ^ 2 ≤ ψ t * G t y v v)
    (hhi : ∀ t ∈ Ico 0 T, ∀ y ∈ K, ∀ v, ψ t * G t y v v ≤ C₀ * ‖v‖ ^ 2)
    (hB : ∀ k : ℕ, 1 ≤ k → ∀ t ∈ Ico 0 T, ∀ y ∈ K,
      derivSq (G t) k y ≤ B k * ψ t ^ ((k : ℝ) + 2 - d)) (k : ℕ) (a b c : Fin n) :
    UniformCauchySeqOn (fun t => iteratedFDeriv ℝ k (gamma (G t) a b c)) (𝓝[<] T) K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact fun u _ => Eventually.of_forall fun p x hx => hx.elim
  have hpos : ∀ t ∈ Ico 0 T, 0 < ψ t := fun t ht => (inv_pos.2 hC₀).trans_le (hψ t ht)
  have hsub : ∀ t ∈ Ico (T / 2) T, t ∈ Ico 0 T := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hsub' : ∀ t ∈ Ico (T / 2) T, t ∈ Ioo 0 T := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  -- a continuous rate comparable to `ψ^(1-d/2)`
  set e := 1 - d / 2 with he
  have he0 : 0 ≤ e := by linarith
  set ρ : ℝ → ℝ := fun t => C₀ / G t y₀ (vec a) (vec a)
  have hρ : ∀ t ∈ Ico 0 T, ψ t ≤ ρ t ∧ ρ t ≤ C₀ ^ 2 * ψ t := fun t ht => by
    have hg : 0 < G t y₀ (vec a) (vec a) :=
      (hG.isMetricOn t).pos y₀ (hKU hy₀) _ (by simp [vec])
    have h1 : ψ t * G t y₀ (vec a) (vec a) ≤ C₀ := by simpa using hhi t ht y₀ hy₀ (vec a)
    have h2 : C₀⁻¹ ≤ ψ t * G t y₀ (vec a) (vec a) := by simpa using hlo t ht y₀ hy₀ (vec a)
    refine ⟨(le_div_iff₀ hg).2 h1, (div_le_iff₀ hg).2 ?_⟩
    calc C₀ = C₀ ^ 2 * C₀⁻¹ := by field_simp
      _ ≤ C₀ ^ 2 * (ψ t * G t y₀ (vec a) (vec a)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  have hρc : ContinuousOn ρ (Ico 0 T) :=
    ContinuousOn.div continuousOn_const
      (((hG.contDiffOn.continuousOn.comp (f := fun t : ℝ => (t, y₀))
        (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, hKU hy₀⟩).clm_apply
          continuousOn_const).clm_apply continuousOn_const)
      fun t _ => ((hG.isMetricOn t).pos y₀ (hKU hy₀) _ (by simp [vec])).ne'
  have hfc : ContinuousOn (fun t => ρ t ^ e) (Ico 0 T) :=
    hρc.rpow_const fun _ _ => Or.inr he0
  have hfi : IntegrableOn (fun t => ρ t ^ e) (Ico 0 T) := by
    refine Integrable.mono' (hψi.const_mul ((C₀ ^ 2) ^ e))
      (hfc.aestronglyMeasurable measurableSet_Ico)
      ((ae_restrict_mem measurableSet_Ico).mono fun t ht => ?_)
    have h0 : 0 ≤ ρ t := (hpos t ht).le.trans (hρ t ht).1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _), ← Real.mul_rpow (sq_nonneg _) (hpos t ht).le]
    exact Real.rpow_le_rpow h0 (hρ t ht).2 he0
  obtain ⟨Φ, M, hΦ, hΦM, hΦtail⟩ := exists_primitive (t₀ := T / 2) ⟨by linarith, by linarith⟩
    (hfc.mono Ioo_subset_Ico_self) hfi
    fun t ht => Real.rpow_nonneg ((hpos t ht).le.trans (hρ t ht).1) _
  have hrate : ∀ t ∈ Ico (T / 2) T, ψ t ^ e ≤ ρ t ^ e := fun t ht =>
    Real.rpow_le_rpow (hpos t (hsub t ht)).le (hρ t (hsub t ht)).1 he0
  -- the data and their sizes
  have hnt : (Ico (0 : ℝ) T).Nontrivial := nontrivial_of_mem_mem_ne (left_mem_Ico.2 hT)
    (show T / 2 ∈ Ico 0 T from ⟨by linarith, by linarith⟩) (by linarith [hT])
  set D := hG.bootstrapData ordConnected_Ico hnt (Ioo_subset_Ico_self (a := (0 : ℝ)) (b := T))
  have hg : ∀ t ∈ Ico (T / 2) T, ∀ y ∈ K, ∀ i j, |ginv (G t) i j y| ≤ n * C₀ * ψ t :=
      fun t ht y hy i j => by
    have hp := hpos t (hsub t ht)
    have hl : ∀ v, (C₀⁻¹ / ψ t) * ‖v‖ ^ 2 ≤ G t y v v := fun v => by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp, mul_comm (G t y v v)]
      exact hlo t (hsub t ht) y hy v
    exact (abs_ginv_le (hG.isMetricOn t) (hKU hy) (by positivity) hl i j).trans_eq (by field_simp)
  have hW : ∀ t ∈ Ico (T / 2) T, ∀ y ∈ K, ‖ginvVal (G t) y‖ ≤ n * C₀ * ψ t := fun t ht y hy =>
    have h0 : 0 ≤ (n : ℝ) * C₀ * ψ t := mul_nonneg (by positivity) (hpos t (hsub t ht)).le
    (pi_norm_le_iff_of_nonneg h0).2 fun i => (pi_norm_le_iff_of_nonneg h0).2 (hg t ht y hy i)
  have hA : ∀ m : ℕ, 1 ≤ m → ∃ C, ∀ t ∈ Ico (T / 2) T, ∀ y ∈ K,
      ‖ricJetVal (G t) m y‖ ≤ C * ψ t ^ (-(d / 2)) := by
    intro m hm
    refine ⟨(n : ℝ) ^ 3 * C₀ * √(|B m| * C₀ ^ (4 + m)), fun t ht y hy => ?_⟩
    have hp := hpos t (hsub t ht)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hh : ∀ v, G t y v v ≤ C₀ / ψ t * ‖v‖ ^ 2 := fun v => by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm (G t y v v)]
      exact hhi t (hsub t ht) y hy v
    have h : ∀ e, |covIter (G t) m (rmComp (G t)) e y| ≤
        √(|B m| * C₀ ^ (4 + m)) * (ψ t ^ (-(d / 2)) / ψ t) := fun e => by
      refine (abs_apply_le (hG.isMetricOn t) (hKU hy) hh
        ((hB m hm t (hsub t ht) y hy).trans
          (mul_le_mul_of_nonneg_right (le_abs_self (B m)) (by positivity))) e).trans_eq ?_
      rw [← Real.sqrt_sq (show 0 ≤ ψ t ^ (-(d / 2)) / ψ t by positivity),
        ← Real.sqrt_mul (by positivity)]
      congr 1
      have e1 : ψ t ^ ((m : ℝ) + 2 - d) * ψ t ^ 2 =
          (ψ t ^ (-(d / 2))) ^ 2 * ψ t ^ (4 + m) := by
        simp only [← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
        congr 1
        push_cast
        ring
      rw [div_pow, div_pow]
      field_simp
      linear_combination |B m| * e1
    show |covIter (G t) m (ricComp (G t)) i y| ≤ _
    rw [covIter_ricComp_eq (hG.isMetricOn t) m (hKU hy) i]
    calc |∑ p, ∑ q, ginv (G t) p q y * covIter (G t) m (rmComp (G t)) (traceIdx m i p q) y|
        ≤ ∑ _p : Fin n, ∑ _q : Fin n,
            n * C₀ * ψ t * (√(|B m| * C₀ ^ (4 + m)) * (ψ t ^ (-(d / 2)) / ψ t)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => by
              rw [abs_mul]
              exact mul_le_mul (hg t ht y hy p q) (h _) (abs_nonneg _) (by positivity)))
      _ = _ := by
        simp
        field_simp
  have hbound := D.exists_bound (r := fun t _ => ψ t) (a := d / 2) (t₀ := T / 2)
    ⟨by linarith, by linarith⟩ hK hKU (fun t ht _ _ => hpos t (hsub t ht)) ⟨_, hW⟩ hA
    (Φ := fun t _ => Φ t) (Φ' := fun t _ => ρ t ^ e)
    (fun t ht _ _ => hΦ t (hsub' t ht)) (fun t ht _ _ => hrate t ht)
    ⟨M, fun t ht _ _ => hΦM t ht⟩ k
  choose! cG hcG using fun i (hi : i ≤ k) => (hbound i hi).2.1
  choose! cA hcA using fun i (hi : i ≤ k) => (hbound i hi).2.2 1 le_rfl
  set C := ∑ i ∈ Finset.range (k + 1), (|cG i| + |cA i|)
  have hC : ∀ i ≤ k, cG i ≤ C ∧ cA i ≤ C := fun i hi => by
    have : |cG i| + |cA i| ≤ C := Finset.single_le_sum
      (f := fun i => |cG i| + |cA i|) (fun _ _ => by positivity) (Finset.mem_range_succ_iff.2 hi)
    constructor <;>
      linarith [le_abs_self (cG i), le_abs_self (cA i), abs_nonneg (cG i), abs_nonneg (cA i)]
  set C' := ‖D.B‖ * 2 ^ k * C ^ 2
  have hC' : 0 ≤ C' := by positivity
  have hΓ := SmoothLimit.uniformCauchySeqOn_of_dominated (T := T) (a := T / 2) (S := K)
    (f := fun s y => iteratedFDeriv ℝ k (gammaVal (G s)) y)
    (Φ := fun s _ => C' * Φ s) (Φ' := fun s _ => C' * ρ s ^ e)
    (fun s hs y hy => D.hasDerivAt_iteratedFDeriv (hsub' s hs) (hKU hy) k)
    (fun s hs _ _ => (hΦ s (hsub' s hs)).const_mul C')
    (fun s hs y hy => (D.norm_time_le (r := fun t _ => ψ t) (a := d / 2) (C := C) (hsub' s hs)
      (hKU hy) (hpos s (hsub s hs))
      (fun i hi => (hcG i hi s hs y hy).trans
        (mul_le_mul_of_nonneg_right (hC i hi).1 (hpos s (hsub s hs)).le))
      (fun i hi => (hcA i hi s hs y hy).trans
        (mul_le_mul_of_nonneg_right (hC i hi).2 (Real.rpow_nonneg (hpos s (hsub s hs)).le _)))).trans
      (mul_le_mul_of_nonneg_left (hrate s hs) hC'))
    (fun ε hε => by
      obtain ⟨s, hs, hsε⟩ := hΦtail (ε / (C' + 1)) (by positivity)
      refine ⟨s, hs, fun t ht x _ => ?_⟩
      rw [← mul_sub]
      calc C' * (Φ t - Φ s) ≤ C' * (ε / (C' + 1)) :=
            mul_le_mul_of_nonneg_left (hsε t ht) hC'
        _ ≤ (C' + 1) * (ε / (C' + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε := by field_simp)
  -- one component
  have hI : Ioo 0 T ∈ 𝓝[<] T := Ioo_mem_nhdsLT hT
  let P : (Fin n → Fin n → Fin n → ℝ) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj c : (Fin n → ℝ) →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.proj b : (Fin n → Fin n → ℝ) →L[ℝ] Fin n → ℝ).comp
        (ContinuousLinearMap.proj a)))
  let L := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => Space n)
    (Fin n → Fin n → Fin n → ℝ) ℝ P
  intro u hu
  filter_upwards [(L.uniformContinuous.comp_uniformCauchySeqOn hΓ) u hu, prod_mem_prod hI hI]
    with p hp hpI y hy
  have e : ∀ t ∈ Ioo 0 T, iteratedFDeriv ℝ k (gamma (G t) a b c) y =
      L (iteratedFDeriv ℝ k (gammaVal (G t)) y) := fun t ht =>
    P.iteratedFDeriv_comp_left ((D.smoothΓ_at ht).contDiffAt (D.isOpen.mem_nhds (hKU hy)))
      (WithTop.coe_le_coe.2 le_top)
  rw [e _ hpI.1, e _ hpI.2]
  exact hp y hy

end Coord

end Riemannian
