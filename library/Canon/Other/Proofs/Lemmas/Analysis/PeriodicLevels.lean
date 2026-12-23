import Canon.Other.Proofs.Lemmas.Analysis.PeriodicPeaks
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Finset.Sort

/-!
# The levels of a function of period one

Between neighbouring critical points a function of period one is strictly monotone, so it takes
each value there at most once. When the critical points are simple the number of points of one
period on a level is the number of critical points on it plus twice the excess of the minima below
it over the maxima not above it.

## Main definitions

* `Canon.levelExcess`.

## Main results

* `Canon.HasSimpleCriticalPoints.ncard_level`;
* `Canon.HasSimpleCriticalPoints.finite_level`;
* `Canon.levelExcess_congr`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon

/-- The minima of one period below a value less the maxima not above it. -/
def levelExcess (f : ℝ → ℝ) (c : ℝ) : ℤ :=
  ({s ∈ Ico (0 : ℝ) 1 | deriv f s = 0 ∧ 0 < deriv (deriv f) s ∧ f s < c}.ncard : ℤ) -
    {s ∈ Ico (0 : ℝ) 1 | deriv f s = 0 ∧ deriv (deriv f) s < 0 ∧ f s ≤ c}.ncard

variable {f : ℝ → ℝ}

open Classical in
/-- The excess at a level is a sum over the critical points of one period. -/
theorem levelExcess_eq_sum (hfin : {s ∈ Ico (0 : ℝ) 1 | deriv f s = 0}.Finite) (c : ℝ) :
    levelExcess f c = ∑ s ∈ hfin.toFinset, ((if 0 < deriv (deriv f) s ∧ f s < c then 1 else 0) -
      if deriv (deriv f) s < 0 ∧ f s ≤ c then 1 else 0) := by
  have hcount : ∀ P : ℝ → Prop, ({s ∈ Ico (0 : ℝ) 1 | deriv f s = 0 ∧ P s}.ncard : ℤ) =
      ∑ s ∈ hfin.toFinset, if P s then 1 else 0 := fun P => by
    rw [Finset.sum_boole, ← ncard_coe_finset]
    congr 1
    refine congrArg ncard (Set.ext fun s => ?_)
    simp [and_assoc]
  rw [Finset.sum_sub_distrib, levelExcess, hcount, hcount]
  congr!

/-- Levels with the same critical values below them and on them have the same excess. -/
theorem levelExcess_congr {c d : ℝ} (h : ∀ s ∈ Ico (0 : ℝ) 1, deriv f s = 0 →
    (f s < c ↔ f s < d) ∧ (f s ≤ c ↔ f s ≤ d)) : levelExcess f c = levelExcess f d := by
  unfold levelExcess
  congr 3 <;> ext s <;> simp only [mem_ofPred_eq]
  · exact and_congr_right fun hs => and_congr_right fun h₁ => and_congr_right' (h s hs h₁).1
  · exact and_congr_right fun hs => and_congr_right fun h₁ => and_congr_right' (h s hs h₁).2

open Classical in
/-- Levels between which one critical point alone changes side differ in excess by its share. -/
theorem levelExcess_sub (hfin : {s ∈ Ico (0 : ℝ) 1 | deriv f s = 0}.Finite) {c d s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1 ∧ deriv f s = 0) (h : ∀ t ∈ Ico (0 : ℝ) 1, deriv f t = 0 → t ≠ s →
      (f t < c ↔ f t < d) ∧ (f t ≤ c ↔ f t ≤ d)) :
    levelExcess f d - levelExcess f c =
      ((if 0 < deriv (deriv f) s ∧ f s < d then 1 else 0) -
        if deriv (deriv f) s < 0 ∧ f s ≤ d then 1 else 0) -
      ((if 0 < deriv (deriv f) s ∧ f s < c then 1 else 0) -
        if deriv (deriv f) s < 0 ∧ f s ≤ c then 1 else 0) := by
  rw [levelExcess_eq_sum hfin, levelExcess_eq_sum hfin, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_single s (fun t ht hts => ?_) (fun hn => absurd (hfin.mem_toFinset.2 hs) hn)
  obtain ⟨ht₁, ht₂⟩ := hfin.mem_toFinset.1 ht
  simp only [(h t ht₁ ht₂ hts).1, (h t ht₁ ht₂ hts).2, sub_self]

open Classical in
/-- What a critical point adds to the level count of each monotone piece beside it. -/
private def weight (f : ℝ → ℝ) (c s : ℝ) : ℤ :=
  if 0 < deriv (deriv f) s then (if f s < c then 1 else 0) else (if f s ≤ c then -1 else 0)

/-- Next to a critical point of positive second derivative the derivative has the sign of the
side. -/
private theorem eventually_deriv_sign_pos {t : ℝ} (h₂ : 0 < deriv (deriv f) t)
    (h₁ : deriv f t = 0) : ∀ᶠ s in 𝓝 t, (t < s → 0 < deriv f s) ∧ (s < t → deriv f s < 0) := by
  have e : deriv (fun r => -f r) = fun r => -deriv f r := funext fun _ => deriv.fun_neg
  have := eventually_deriv_sign (f := fun r => -f r) (t := t)
    (by rw [e, deriv.fun_neg]; linarith) (by rw [e]; simp [h₁])
  filter_upwards [this] with s hs
  rw [e] at hs
  exact ⟨fun hlt => by linarith [hs.1 hlt], fun hlt => by linarith [hs.2 hlt]⟩

/-- A monotone piece between neighbouring critical points has one point on a level strictly
between its ends and none on others. -/
private theorem ncard_piece (hM : HasSimpleCriticalPoints f) (hf : ContDiff ℝ ∞ f) {p q : ℝ}
    (hpq : p < q) (hp : deriv f p = 0) (hq : deriv f q = 0)
    (hne : ∀ t ∈ Ioo p q, deriv f t ≠ 0) (c : ℝ) :
    {t ∈ Ioo p q | f t = c}.Finite ∧
      ({t ∈ Ioo p q | f t = c}.ncard : ℤ) = weight f c p + weight f c q := by
  have hcont : ContinuousOn f (Icc p q) := hf.continuous.continuousOn
  have near : ∀ {x : ℝ} {P : ℝ → Prop}, (∀ᶠ s in 𝓝 x, P s) → ∀ {l : Filter ℝ}, l ≤ 𝓝 x →
      ∀ {S : Set ℝ}, S ∈ l → l.NeBot → ∃ s ∈ S, P s := fun hP l hl S hS _ =>
    ((eventually_mem_set.2 hS).and (hP.filter_mono hl)).exists
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo p q)
    (fun t _ => (hf.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt) hne with hs | hs
  · have hanti : StrictAntiOn f (Icc p q) := strictAntiOn_of_deriv_neg (convex_Icc p q) hcont
      fun t ht => hs t (by rwa [interior_Icc] at ht)
    have hp2 : ¬0 < deriv (deriv f) p := fun h2 => by
      obtain ⟨s, hs', hs''⟩ := near (eventually_deriv_sign_pos h2 hp) nhdsWithin_le_nhds
        (Ioo_mem_nhdsGT hpq) inferInstance
      exact (hs s hs').not_gt (hs''.1 hs'.1)
    have hq2 : 0 < deriv (deriv f) q := by
      refine (hM q hq).lt_or_gt.resolve_left fun h2 => ?_
      obtain ⟨s, hs', hs''⟩ := near (eventually_deriv_sign h2 hq) nhdsWithin_le_nhds
        (Ioo_mem_nhdsLT hpq) inferInstance
      exact (hs s hs').not_gt (hs''.2 hs'.2)
    have hlt : f q < f p := hanti (left_mem_Icc.2 hpq.le) (right_mem_Icc.2 hpq.le) hpq
    have hsub : {t ∈ Ioo p q | f t = c}.Subsingleton := fun t ht u hu =>
      hanti.injOn (Ioo_subset_Icc_self ht.1) (Ioo_subset_Icc_self hu.1) (ht.2.trans hu.2.symm)
    refine ⟨hsub.finite, ?_⟩
    simp only [weight, if_neg hp2, if_pos hq2]
    by_cases hc : f q < c ∧ c < f p
    · obtain ⟨t, ht, htc⟩ := intermediate_value_Ioo' hpq.le hcont hc
      rw [if_pos hc.1, if_neg hc.2.not_ge, hsub.eq_singleton_of_mem ⟨ht, htc⟩, ncard_singleton]
      norm_num
    · rw [show {t ∈ Ioo p q | f t = c} = ∅ from eq_empty_of_forall_notMem fun t ht => hc ⟨
        ht.2 ▸ hanti (Ioo_subset_Icc_self ht.1) (right_mem_Icc.2 hpq.le) ht.1.2,
        ht.2 ▸ hanti (left_mem_Icc.2 hpq.le) (Ioo_subset_Icc_self ht.1) ht.1.1⟩, ncard_empty]
      split_ifs with h₁ h₂ <;> norm_num
      · linarith
      · exact hc ⟨‹_›, lt_of_not_ge h₁⟩
  · have hmono : StrictMonoOn f (Icc p q) := strictMonoOn_of_deriv_pos (convex_Icc p q) hcont
      fun t ht => hs t (by rwa [interior_Icc] at ht)
    have hp2 : 0 < deriv (deriv f) p := by
      refine (hM p hp).lt_or_gt.resolve_left fun h2 => ?_
      obtain ⟨s, hs', hs''⟩ := near (eventually_deriv_sign h2 hp) nhdsWithin_le_nhds
        (Ioo_mem_nhdsGT hpq) inferInstance
      exact (hs''.1 hs'.1).not_gt (hs s hs')
    have hq2 : ¬0 < deriv (deriv f) q := fun h2 => by
      obtain ⟨s, hs', hs''⟩ := near (eventually_deriv_sign_pos h2 hq) nhdsWithin_le_nhds
        (Ioo_mem_nhdsLT hpq) inferInstance
      exact (hs''.2 hs'.2).not_gt (hs s hs')
    have hlt : f p < f q := hmono (left_mem_Icc.2 hpq.le) (right_mem_Icc.2 hpq.le) hpq
    have hsub : {t ∈ Ioo p q | f t = c}.Subsingleton := fun t ht u hu =>
      hmono.injOn (Ioo_subset_Icc_self ht.1) (Ioo_subset_Icc_self hu.1) (ht.2.trans hu.2.symm)
    refine ⟨hsub.finite, ?_⟩
    simp only [weight, if_pos hp2, if_neg hq2]
    by_cases hc : f p < c ∧ c < f q
    · obtain ⟨t, ht, htc⟩ := intermediate_value_Ioo hpq.le hcont hc
      rw [if_pos hc.1, if_neg hc.2.not_ge, hsub.eq_singleton_of_mem ⟨ht, htc⟩, ncard_singleton]
      norm_num
    · rw [show {t ∈ Ioo p q | f t = c} = ∅ from eq_empty_of_forall_notMem fun t ht => hc ⟨
        ht.2 ▸ hmono (left_mem_Icc.2 hpq.le) (Ioo_subset_Icc_self ht.1) ht.1.1,
        ht.2 ▸ hmono (Ioo_subset_Icc_self ht.1) (right_mem_Icc.2 hpq.le) ht.1.2⟩, ncard_empty]
      split_ifs with h₁ h₂ <;> norm_num
      · exact hc ⟨h₁, lt_of_not_ge h₂⟩
      · linarith

/-- Every window of one period has as many points of a periodic property. -/
private theorem ncard_window {P : ℝ → Prop} (hP : ∀ t (k : ℤ), P (t + k) ↔ P t) (a : ℝ) :
    {t ∈ Ico (0 : ℝ) 1 | P t}.ncard = {t ∈ Ico a (a + 1) | P t}.ncard := by
  have himg : Int.fract '' {t ∈ Ico a (a + 1) | P t} = {t ∈ Ico (0 : ℝ) 1 | P t} := by
    refine subset_antisymm ?_ fun t ht => ⟨a + Int.fract (t - a), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_⟩
      rw [← hP _ ⌊t⌋, Int.fract_add_floor]
      exact ht.2
    · linarith [Int.fract_nonneg (t - a)]
    · linarith [Int.fract_lt_one (t - a)]
    · rw [Int.fract, show a + (t - a - ⌊t - a⌋) = t + ((-⌊t - a⌋ : ℤ) : ℝ) by push_cast; ring, hP]
      exact ht.2
    · rw [show a + Int.fract (t - a) = t - ⌊t - a⌋ by rw [Int.fract]; ring, Int.fract_sub_intCast,
        Int.fract_eq_self.2 ht.1]
  rw [← himg, InjOn.ncard_image]
  intro s hs t ht h
  obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 h
  have h₁ : (-1 : ℝ) < k := by linarith [hs.1.1, ht.1.2]
  have h₂ : (k : ℝ) < 1 := by linarith [hs.1.2, ht.1.1]
  norm_cast at h₁ h₂
  obtain rfl : k = 0 := by omega
  exact sub_eq_zero.1 (hk.trans Int.cast_zero)

/-- The derivatives of a periodic function are periodic. -/
private theorem periodic_deriv {g : ℝ → ℝ} (hg : Periodic g 1) : Periodic (deriv g) 1 := fun t => by
  rw [← deriv_comp_add_const]
  exact congrArg (fun G => deriv G t) (funext hg)

namespace HasSimpleCriticalPoints

variable (hM : HasSimpleCriticalPoints f) (hf : ContDiff ℝ ∞ f) (hper : Periodic f 1)

include hM hf hper

omit hper in
/-- The critical points of one period are finitely many. -/
private theorem finite_critical_period : {s ∈ Ico (0 : ℝ) 1 | deriv f s = 0}.Finite :=
  (hM.finite_critical hf 0 1).subset fun _ hs => ⟨Ico_subset_Icc_self hs.1, hs.2⟩

/-- The critical points of one period cut it into pieces without critical points. -/
private theorem exists_critical_partition : ∃ (k : ℕ) (T : ℕ → ℝ), T k = T 0 + 1 ∧
    (∀ i < k, T i < T (i + 1)) ∧ (∀ i ≤ k, deriv f (T i) = 0) ∧
    (∀ i < k, ∀ t ∈ Ioo (T i) (T (i + 1)), deriv f t ≠ 0) ∧
    ∀ g : ℝ → ℤ, ∑ i ∈ Finset.range k, g (T i) =
      ∑ s ∈ (hM.finite_critical_period hf).toFinset, g s := by
  set hfin := hM.finite_critical_period hf
  set C := hfin.toFinset with hC
  have hmem : ∀ {s}, s ∈ C ↔ s ∈ Ico (0 : ℝ) 1 ∧ deriv f s = 0 := fun {s} => hfin.mem_toFinset
  have hd1 := periodic_deriv hper
  have hshift : ∀ {g : ℝ → ℝ}, Periodic g 1 → ∀ t (k : ℤ), g (t + k) = g t :=
    fun hg t k => by simpa using hg.int_mul k t
  have hne : C.Nonempty := by
    obtain ⟨t, ht, h0⟩ := exists_deriv_eq_zero (f := f) one_pos hf.continuous.continuousOn
      (by simpa using (hper 0).symm)
    exact ⟨t, hmem.2 ⟨⟨ht.1.le, ht.2⟩, h0⟩⟩
  set k := C.card with hk
  have hk0 : 0 < k := hne.card_pos
  set e := C.orderEmbOfFin rfl
  set T : ℕ → ℝ := fun i => if hi : i < k then e ⟨i, hi⟩ else e ⟨0, hk0⟩ + 1 with hT
  have hTC : ∀ i < k, T i ∈ C := fun i hi => by
    simp only [T, dif_pos hi]
    exact C.orderEmbOfFin_mem rfl _
  have hTk : T k = T 0 + 1 := by simp [T, hk0]
  have hcrit : ∀ i ≤ k, deriv f (T i) = 0 := fun i hi => by
    rcases hi.lt_or_eq with hi | rfl
    · exact (hmem.1 (hTC i hi)).2
    · rw [hTk, hd1]
      exact (hmem.1 (hTC 0 hk0)).2
  have hlt : ∀ i < k, T i < T (i + 1) := fun i hi => by
    by_cases hi' : i + 1 < k
    · simp only [T, dif_pos hi, dif_pos hi']
      exact e.strictMono (show (⟨i, hi⟩ : Fin k) < ⟨i + 1, hi'⟩ from Nat.lt_succ_self i)
    · rw [show i + 1 = k by omega, hTk]
      linarith [(hmem.1 (hTC i hi)).1.2, (hmem.1 (hTC 0 hk0)).1.1]
  have hgap : ∀ i < k, ∀ t ∈ Ioo (T i) (T (i + 1)), deriv f t ≠ 0 := by
    intro i hi t ht h0
    have hin : Int.fract t ∈ C := hmem.2 ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, by
      rw [← hshift hd1 _ ⌊t⌋, Int.fract_add_floor, h0]⟩
    obtain ⟨j, hj⟩ : ∃ j, e j = Int.fract t := by
      rw [← Finset.mem_coe, ← C.range_orderEmbOfFin rfl] at hin
      exact hin
    have hTi := (hmem.1 (hTC i hi)).1
    have hT0 := (hmem.1 (hTC 0 hk0)).1
    by_cases hi' : i + 1 < k
    · have hT1 := (hmem.1 (hTC (i + 1) hi')).1
      rw [← Int.fract_eq_self.2 ⟨hTi.1.trans ht.1.le, ht.2.trans hT1.2⟩] at ht
      rw [← hj] at ht
      simp only [T, dif_pos hi, dif_pos hi', mem_Ioo, OrderEmbedding.lt_iff_lt, Fin.lt_def] at ht
      omega
    · rw [show i + 1 = k by omega, hTk] at ht
      by_cases ht1 : t < 1
      · rw [← Int.fract_eq_self.2 ⟨hTi.1.trans ht.1.le, ht1⟩, ← hj] at ht
        have hlt' := ht.1
        simp only [T, dif_pos hi, OrderEmbedding.lt_iff_lt, Fin.lt_def] at hlt'
        have := j.isLt
        omega
      · have hfr : Int.fract t = t - 1 := by
          rw [← Int.fract_sub_intCast t 1, Int.cast_one, Int.fract_eq_self.2
            ⟨by linarith [not_lt.1 ht1], by linarith [ht.2, hT0.2]⟩]
        have hlt' : e j < T 0 := by rw [hj, hfr]; linarith [ht.2]
        simp only [T, dif_pos hk0, OrderEmbedding.lt_iff_lt, Fin.lt_def] at hlt'
        omega
  refine ⟨k, T, hTk, hlt, hcrit, hgap, fun g => ?_⟩
  conv_rhs => rw [← C.map_orderEmbOfFin_univ rfl, Finset.sum_map]
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => congrArg g (dif_pos i.isLt)

/-- **The level count.** A level has as many points in one period as critical points on it, plus
twice the excess of the minima below over the maxima not above. Each level is finite there. -/
private theorem finite_and_ncard_level (c : ℝ) :
    {t ∈ Ico (0 : ℝ) 1 | f t = c}.Finite ∧ ({t ∈ Ico (0 : ℝ) 1 | f t = c}.ncard : ℤ) =
      {s ∈ Ico (0 : ℝ) 1 | deriv f s = 0 ∧ f s = c}.ncard + 2 * levelExcess f c := by
  classical
  obtain ⟨k, T, hTk, hlt, hcrit, hgap, hsum⟩ := hM.exists_critical_partition hf hper
  set hfin := hM.finite_critical_period hf
  set C := hfin.toFinset with hC
  have hmem : ∀ {s}, s ∈ C ↔ s ∈ Ico (0 : ℝ) 1 ∧ deriv f s = 0 := fun {s} => hfin.mem_toFinset
  have hd2 := periodic_deriv (periodic_deriv hper)
  have hshift : ∀ t (m : ℤ), f (t + m) = f t := fun t m => by simpa using hper.int_mul m t
  -- the points of the level in the periods cut at the critical points
  have hstep : ∀ n ≤ k, {t ∈ Ico (T 0) (T n) | f t = c}.Finite ∧ T 0 ≤ T n ∧
      ({t ∈ Ico (T 0) (T n) | f t = c}.ncard : ℤ) = ∑ i ∈ Finset.range n,
        ((if f (T i) = c then 1 else 0) + (weight f c (T i) + weight f c (T (i + 1)))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      obtain ⟨hF, hle, hcard⟩ := ih (by omega)
      obtain ⟨hF', hpc⟩ := ncard_piece hM hf (hlt n (by omega)) (hcrit n (by omega))
        (hcrit (n + 1) hn) (hgap n (by omega)) c
      have hsplit : {t ∈ Ico (T 0) (T (n + 1)) | f t = c} = {t ∈ Ico (T 0) (T n) | f t = c} ∪
          ({t | t = T n ∧ f t = c} ∪ {t ∈ Ioo (T n) (T (n + 1)) | f t = c}) := by
        ext t
        have hl := hlt n (by omega)
        simp only [mem_union, mem_ofPred_eq, mem_Ico, mem_Ioo]
        constructor
        · rintro ⟨⟨h₀, h₁⟩, hc⟩
          rcases lt_trichotomy t (T n) with h | h | h
          exacts [.inl ⟨⟨h₀, h⟩, hc⟩, .inr (.inl ⟨h, hc⟩), .inr (.inr ⟨⟨h, h₁⟩, hc⟩)]
        · rintro (⟨⟨h₀, h₁⟩, hc⟩ | ⟨rfl, hc⟩ | ⟨⟨h₀, h₁⟩, hc⟩)
          exacts [⟨⟨h₀, h₁.trans hl⟩, hc⟩, ⟨⟨hle, hl⟩, hc⟩,
            ⟨⟨hle.trans h₀.le, h₁⟩, hc⟩]
      have hone : {t | t = T n ∧ f t = c}.Finite :=
        (finite_singleton (T n)).subset fun t ht => ht.1
      refine ⟨by rw [hsplit]; exact hF.union (hone.union hF'),
        hle.trans (hlt n (by omega)).le, ?_⟩
      rw [hsplit, Finset.sum_range_succ, ncard_union_eq ?_ hF (hone.union hF'),
        ncard_union_eq ?_ hone hF']
      · push_cast
        rw [hcard, hpc]
        split_ifs with h
        · rw [show {t | t = T n ∧ f t = c} = {T n} by ext t; simp +contextual [h], ncard_singleton]
          norm_num
        · rw [show {t | t = T n ∧ f t = c} = (∅ : Set ℝ) by ext t; simp +contextual [h],
            ncard_empty]
          norm_num
      · exact disjoint_left.2 fun t ht ht' => ht'.1.1.ne' ht.1
      · refine disjoint_left.2 fun t ht ht' => ?_
        rcases ht' with ht' | ht'
        exacts [ht.1.2.ne ht'.1, ht.1.2.not_gt ht'.1.1]
  obtain ⟨hF, -, hcard⟩ := hstep k le_rfl
  rw [hTk] at hF hcard
  have hN := ncard_window (P := fun t => f t = c) (fun t m => by rw [hshift]) (T 0)
  refine ⟨?_, ?_⟩
  · rcases eq_empty_or_nonempty {t ∈ Ico (0 : ℝ) 1 | f t = c} with h | h
    · rw [h]
      exact finite_empty
    refine finite_of_ncard_ne_zero (hN ▸ (ncard_pos hF).2 ?_).ne'
    obtain ⟨t, ht⟩ := h
    refine ⟨T 0 + Int.fract (t - T 0), ⟨⟨le_add_of_nonneg_right (Int.fract_nonneg _),
      by linarith [Int.fract_lt_one (t - T 0)]⟩, ?_⟩⟩
    rw [Int.fract, show T 0 + (t - T 0 - ⌊t - T 0⌋) = t + ((-⌊t - T 0⌋ : ℤ) : ℝ) by
      push_cast; ring, hshift]
    exact ht.2
  rw [hN, hcard]
  have hwk : weight f c (T k) = weight f c (T 0) := by
    rw [hTk, weight, weight, hd2, hper]
  have hcyc : ∑ i ∈ Finset.range k, weight f c (T (i + 1)) =
      ∑ i ∈ Finset.range k, weight f c (T i) := by
    have h₁ := Finset.sum_range_succ (fun i => weight f c (T i)) k
    rw [Finset.sum_range_succ'] at h₁
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcyc,
    hsum fun s => if f s = c then 1 else 0, hsum fun s => weight f c s]
  have hcount : ({s ∈ Ico (0 : ℝ) 1 | deriv f s = 0 ∧ f s = c}.ncard : ℤ) =
      ∑ s ∈ C, if f s = c then 1 else 0 := by
    rw [Finset.sum_boole, ← ncard_coe_finset]
    congr 1
    refine congrArg ncard (Set.ext fun s => ?_)
    simp [hmem, and_assoc]
  rw [levelExcess_eq_sum hfin, hcount, ← two_mul]
  congr 2
  refine Finset.sum_congr rfl fun s hs => ?_
  rcases (hM s (hmem.1 hs).2).lt_or_gt with h | h
  · by_cases hs' : f s ≤ c <;> simp [weight, h, h.not_gt, hs']
  · by_cases hs' : f s < c <;> simp [weight, h, h.not_gt, hs']

/-- A level has as many points in one period as critical points on it, plus twice the excess of
the minima below it over the maxima not above it. -/
theorem ncard_level (c : ℝ) : ({t ∈ Ico (0 : ℝ) 1 | f t = c}.ncard : ℤ) =
    {s ∈ Ico (0 : ℝ) 1 | deriv f s = 0 ∧ f s = c}.ncard + 2 * levelExcess f c :=
  (hM.finite_and_ncard_level hf hper c).2

/-- A level meets one period finitely often. -/
theorem finite_level (c : ℝ) : {t ∈ Ico (0 : ℝ) 1 | f t = c}.Finite :=
  (hM.finite_and_ncard_level hf hper c).1

end HasSimpleCriticalPoints

end Canon
