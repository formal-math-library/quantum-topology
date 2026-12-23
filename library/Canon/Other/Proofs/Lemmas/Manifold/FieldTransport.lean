import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartCoord
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Basic

/-!
# Fields of vectors transported along a homotopy of paths

A field of nonzero vectors along a path is carried to a field of nonzero vectors along every smooth
homotopy of the path, after a smooth change of the time of the homotopy. The homotopy is cut into
moves inside single charts, and in each move the coordinates of the vectors are kept.

## Main results

* `Canon.exists_field_transport`
-/

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace Canon

open Skein (tangentCoord tangentPoint tangentPoint_tangentCoord tangentCoord_tangentPoint
  contMDiffOn_tangentCoord contMDiffOn_tangentPoint proj_tangentPoint)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g : ℝ × ℝ → M}

/-- A nonzero field along one time of a homotopy is carried to another time that differs from the
first only over a closed set of parameters whose images lie in one chart. -/
lemma exists_field_move (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ g (univ ×ˢ Icc 0 1))
    {σ₀ σ₁ : ℝ × ℝ → ℝ} (h₁ : ContDiff ℝ ∞ σ₁) (h₀ : ContDiff ℝ ∞ σ₀)
    {X₀ : ℝ × ℝ → TangentBundle I M}
    (hX : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ X₀ (univ ×ˢ Icc 0 1))
    (hXp : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, (X₀ p).proj = g (σ₀ p, p.2) ∧ (X₀ p).2 ≠ 0)
    (x : M) {C : Set (ℝ × ℝ)}
    (hout : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, p ∉ C →
      ∀ᶠ q in 𝓝[univ ×ˢ Icc 0 1] p, σ₁ q = σ₀ q)
    (hin : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, p ∈ C →
      g (σ₀ p, p.2) ∈ (extChartAt I x).source ∧ g (σ₁ p, p.2) ∈ (extChartAt I x).source) :
    ∃ X₁ : ℝ × ℝ → TangentBundle I M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ X₁ (univ ×ˢ Icc 0 1) ∧
      (∀ p ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, (X₁ p).proj = g (σ₁ p, p.2) ∧ (X₁ p).2 ≠ 0) ∧
      ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1,
        g (σ₁ p, p.2) = g (σ₀ p, p.2) → X₁ p = X₀ p := by
  classical
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 1
  let U : ℝ × ℝ → Prop := fun p =>
    g (σ₀ p, p.2) ∈ (extChartAt I x).source ∧ g (σ₁ p, p.2) ∈ (extChartAt I x).source
  let move : ℝ × ℝ → TangentBundle I M := fun p =>
    tangentPoint I x (extChartAt I x (g (σ₁ p, p.2)), (tangentCoord I x (X₀ p)).2)
  let X₁ : ℝ × ℝ → TangentBundle I M := fun p => if U p then move p else X₀ p
  have hsame : ∀ p ∈ S, g (σ₁ p, p.2) = g (σ₀ p, p.2) → X₁ p = X₀ p := fun p hp e => by
    by_cases hU : U p
    · have hm : (X₀ p).proj ∈ (extChartAt I x).source := (hXp p hp).1.symm ▸ hU.1
      show (if U p then move p else X₀ p) = X₀ p
      rw [if_pos hU]
      show tangentPoint I x (extChartAt I x (g (σ₁ p, p.2)), (tangentCoord I x (X₀ p)).2) = X₀ p
      rw [e, ← (hXp p hp).1]
      exact tangentPoint_tangentCoord hm
    · exact if_neg hU
  have hcurve : ∀ (σ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ σ →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p => g (σ p, p.2)) S := fun σ hσ =>
    hg.comp ((hσ.prodMk contDiff_snd).contMDiff.contMDiffOn) fun p hp => ⟨trivial, hp.2⟩
  refine ⟨X₁, fun p hp => ?_, fun p hp => ?_, hsame⟩
  · by_cases hU : U p
    · have ev : ∀ᶠ q in 𝓝[S] p, U q := Eventually.and
        (((hcurve σ₀ h₀).continuousOn p hp).preimage_mem_nhdsWithin
          ((isOpen_extChartAt_source x).mem_nhds hU.1))
        (((hcurve σ₁ h₁).continuousOn p hp).preimage_mem_nhdsWithin
          ((isOpen_extChartAt_source x).mem_nhds hU.2))
      have hm : (X₀ p).proj ∈ (extChartAt I x).source := (hXp p hp).1.symm ▸ hU.1
      have hc := ((contMDiffOn_tangentCoord x).contMDiffAt
        (((isOpen_extChartAt_source x).preimage (FiberBundle.continuous_proj E _)).mem_nhds hm)
        ).comp_contMDiffWithinAt p (hX p hp)
      have he := (contMDiffAt_extChartAt' (I := I) (n := ∞) (x := x)
        (by rw [← extChartAt_source I]; exact hU.2)).comp_contMDiffWithinAt p (hcurve σ₁ h₁ p hp)
      have hmove : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ move S p := by
        have hq : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E × E) ∞
            (fun q => (extChartAt I x (g (σ₁ q, q.2)), (tangentCoord I x (X₀ q)).2)) (S ∩ {q | U q})
            p := (he.prodMk_space
              (contDiff_snd.contMDiff.contMDiffAt.comp_contMDiffWithinAt p hc)).mono
          inter_subset_left
        have := ((contMDiffOn_tangentPoint (I := I) x) _
          ⟨(extChartAt I x).map_source hU.2, trivial⟩).comp p hq
          fun q hq => ⟨(extChartAt I x).map_source hq.2.2, trivial⟩
        exact this.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin ev)
      exact hmove.congr_of_eventuallyEq (ev.mono fun q hq => if_pos hq) (if_pos hU)
    · have hC : p ∉ C := fun hC => hU (hin p hp hC)
      have ev := hout p hp hC
      exact (hX p hp).congr_of_eventuallyEq
        ((ev.and self_mem_nhdsWithin).mono fun q hq => hsame q hq.2 (by rw [hq.1]))
        (if_neg hU)
  · by_cases hU : U p
    · have e : X₁ p = move p := if_pos hU
      refine ⟨by rw [e]; exact (extChartAt I x).left_inv hU.2, fun h0 => (hXp p hp).2 ?_⟩
      have hm : (X₀ p).proj ∈ (extChartAt I x).source := (hXp p hp).1.symm ▸ hU.1
      have hz : (tangentCoord I x (X₀ p)).2 = 0 := by
        have := tangentCoord_tangentPoint (I := I) (x := x)
          (q := (extChartAt I x (g (σ₁ p, p.2)), (tangentCoord I x (X₀ p)).2))
          ((extChartAt I x).map_source hU.2)
        rw [show tangentPoint I x _ = X₁ p from e.symm] at this
        rw [← (congrArg Prod.snd this :)]
        show mfderiv I 𝓘(ℝ, E) (extChartAt I x) (X₁ p).proj (X₁ p).2 = 0
        rw [h0]
        exact map_zero _
      exact Skein.injective_mfderiv_extChartAt hm (hz.trans (map_zero _).symm)
    · have e : X₁ p = X₀ p := if_neg hU
      have hC : p ∉ C := fun hC => hU (hin p hp hC)
      have := (hout p hp hC).self_of_nhdsWithin hp
      exact ⟨by rw [e, this]; exact (hXp p hp).1, e ▸ (hXp p hp).2⟩

/-- The time after the first `j` of `n` steps. -/
private def stepTime (n j : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range j, Real.smoothTransition (n * x - i)

/-- The time in the middle of a step after the first `k` windows. -/
private def windowTime (n j k : ℕ) (p : ℝ × ℝ) : ℝ :=
  stepTime n j p.1 +
    Real.smoothTransition (k - n * p.2) * (stepTime n (j + 1) p.1 - stepTime n j p.1)

private lemma stepTime_succ (n j : ℕ) (x : ℝ) :
    stepTime n (j + 1) x = stepTime n j x + (n : ℝ)⁻¹ * Real.smoothTransition (n * x - j) := by
  rw [stepTime, stepTime, Finset.sum_range_succ, mul_add]

private lemma stepTime_eq {n j : ℕ} {x : ℝ} (h : (j : ℝ) ≤ n * x) : stepTime n j x = j / n := by
  rw [stepTime, Finset.sum_congr rfl fun i hi => Real.smoothTransition.one_of_one_le ?_]
  · simp [div_eq_inv_mul]
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.1 hi
    linarith

private lemma stepTime_mem {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) (x : ℝ) :
    stepTime n j x ∈ Icc (0 : ℝ) 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => Real.smoothTransition.nonneg _), ?_⟩
  calc stepTime n j x ≤ (n : ℝ)⁻¹ * ∑ _i ∈ Finset.range j, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Real.smoothTransition.le_one _)
          (by positivity)
    _ ≤ 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_one, inv_mul_le_one₀ hn']
        exact_mod_cast hj

private lemma contDiff_stepTime (n j : ℕ) : ContDiff ℝ ∞ (stepTime n j) :=
  contDiff_const.mul (ContDiff.sum fun _ _ =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- A field of nonzero vectors along the first path of a smooth homotopy gives one along all the
paths at a smooth time running from `0` to `1`. Where the homotopy rests, the field rests. -/
theorem exists_field_transport (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ g (univ ×ˢ Icc 0 1))
    {e : ℝ → TangentBundle I M} (he : ContMDiffOn 𝓘(ℝ) I.tangent ∞ e (Icc 0 1))
    (hep : ∀ t ∈ Icc (0 : ℝ) 1, (e t).proj = g (0, t) ∧ (e t).2 ≠ 0) :
    ∃ (τ : ℝ → ℝ) (X : ℝ × ℝ → TangentBundle I M), ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
      (∀ x, τ x ∈ Icc (0 : ℝ) 1) ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ X (univ ×ˢ Icc 0 1) ∧
      (∀ p ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, (X p).proj = g (τ p.1, p.2) ∧ (X p).2 ≠ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, X (0, t) = e t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc (0 : ℝ) 1, g (s, t) = g (0, t)) → ∀ x, X (x, t) = e t := by
  classical
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 1
  -- a mesh fine enough for the charts
  have hcov : ∀ p : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), ∃ U, IsOpen U ∧ (p : ℝ × ℝ) ∈ U ∧
      U ∩ S ⊆ g ⁻¹' (extChartAt I (g p)).source := fun p =>
    mem_nhdsWithin.1 ((hg.continuousOn p ⟨trivial, p.2.2⟩).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source (g p)).mem_nhds (mem_extChartAt_source _)))
  choose U hUo hUp hUS using hcov
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) hUo
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hUp _⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
  have hn' : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hn0 : 0 < n := by exact_mod_cast hn'
  have hδn : (n : ℝ)⁻¹ < δ := by
    rw [inv_lt_iff_one_lt_mul₀ hn']
    have := (div_lt_iff₀ hδ).1 hn
    nlinarith
  have hwin : ∀ j k, ContDiff ℝ ∞ (windowTime n j k) := fun j k =>
    ((contDiff_stepTime n j).comp contDiff_fst).add
      ((Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_snd))).mul
        (((contDiff_stepTime n (j + 1)).comp contDiff_fst).sub
          ((contDiff_stepTime n j).comp contDiff_fst)))
  let Good : (ℝ × ℝ → ℝ) → Prop := fun σ => ∃ X : ℝ × ℝ → TangentBundle I M,
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ X S ∧
    (∀ p ∈ S, (X p).proj = g (σ p, p.2) ∧ (X p).2 ≠ 0) ∧
    (∀ p ∈ S, p.1 = 0 → X p = e p.2) ∧
    ∀ p ∈ S, (∀ s ∈ Icc (0 : ℝ) 1, g (s, p.2) = g (0, p.2)) → X p = e p.2
  have congrGood : ∀ {σ σ' : ℝ × ℝ → ℝ}, (∀ p ∈ S, σ' p = σ p) → Good σ → Good σ' := by
    rintro σ σ' h ⟨X, h1, h2, h3, h4⟩
    exact ⟨X, h1, fun p hp => by rw [h p hp]; exact h2 p hp, h3, h4⟩
  have hzero : ∀ j, stepTime n j 0 = 0 := fun j => by
    rw [stepTime, Finset.sum_eq_zero fun i _ => Real.smoothTransition.zero_of_nonpos (by simp),
      mul_zero]
  have step : ∀ j < n, ∀ k ≤ n, Good (windowTime n j k) → Good (windowTime n j (k + 1)) := by
    rintro j hj k hk ⟨X, h1, h2, h3, h4⟩
    set c : ℝ × ℝ := ((j : ℝ) / n, (k : ℝ) / n)
    have hc : c ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨⟨by positivity, (div_le_one hn').2 (by exact_mod_cast hj.le)⟩,
        by positivity, (div_le_one hn').2 (by exact_mod_cast hk)⟩
    obtain ⟨p₀, hp₀⟩ := hball c hc
    let C : Set (ℝ × ℝ) := {p | (j : ℝ) ≤ n * p.1 ∧ |n * p.2 - k| ≤ 1}
    have hmem : ∀ (m : ℕ), ∀ p ∈ S, windowTime n j m p ∈ Icc (0 : ℝ) 1 := fun m p _ => by
      have ha := stepTime_mem hn0 hj.le p.1
      have hb := stepTime_mem hn0 (Nat.succ_le_of_lt hj) p.1
      have h0 := Real.smoothTransition.nonneg ((m : ℝ) - n * p.2)
      have h1 := Real.smoothTransition.le_one ((m : ℝ) - n * p.2)
      rw [windowTime]
      exact ⟨by nlinarith [ha.1, hb.1], by nlinarith [ha.2, hb.2]⟩
    refine (exists_field_move hg (hwin j (k + 1)) (hwin j k) h1 h2 (g p₀)
      (C := C) (fun p _ hp => ?_) fun p hp hC => ?_).elim fun X' hX' => ?_
    rotate_left 2
    · obtain ⟨h1', h2', h3'⟩ := hX'
      refine ⟨X', h1', h2', fun p hp hp0 => ?_, fun p hp hrest => ?_⟩
      · rw [h3' p hp (by simp [windowTime, hp0, hzero]), h3 p hp hp0]
      · rw [h3' p hp (by rw [hrest _ (hmem _ p hp), hrest _ (hmem _ p hp)]), h4 p hp hrest]
    · refine Eventually.filter_mono nhdsWithin_le_nhds ?_
      rcases not_and_or.1 hp with h | h
      · filter_upwards [((continuous_const.mul continuous_fst).continuousAt (x := p)).eventually_lt
          continuousAt_const (not_le.1 h)] with q hq
        rw [windowTime, windowTime, stepTime_succ,
          Real.smoothTransition.zero_of_nonpos (x := n * q.1 - j) (sub_nonpos.2 hq.le)]
        ring
      · rw [not_le, lt_abs] at h
        rcases h with h | h
        · filter_upwards [continuousAt_const.eventually_lt
            (((continuous_const.mul continuous_snd).sub continuous_const).continuousAt (x := p)) h]
            with q hq
          rw [windowTime, windowTime, Real.smoothTransition.zero_of_nonpos (x := (k : ℝ) - n * q.2)
            (by simp at hq; linarith), Real.smoothTransition.zero_of_nonpos
            (x := ((k + 1 : ℕ) : ℝ) - n * q.2) (by push_cast; simp at hq; linarith)]
        · filter_upwards [continuousAt_const.eventually_lt
            (((continuous_const.mul continuous_snd).sub continuous_const).neg.continuousAt (x := p))
            h] with q hq
          rw [windowTime, windowTime, Real.smoothTransition.one_of_one_le (x := (k : ℝ) - n * q.2)
            (by simp at hq; linarith), Real.smoothTransition.one_of_one_le
            (x := ((k + 1 : ℕ) : ℝ) - n * q.2) (by push_cast; simp at hq; linarith)]
    · have key : ∀ m : ℕ, (windowTime n j m p, p.2) ∈ U p₀ := fun m => by
        refine hp₀ ?_
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        have h0 := Real.smoothTransition.nonneg ((m : ℝ) - n * p.2)
        have h1 := Real.smoothTransition.le_one ((m : ℝ) - n * p.2)
        have h0' := Real.smoothTransition.nonneg ((n : ℝ) * p.1 - j)
        have h1' := Real.smoothTransition.le_one ((n : ℝ) * p.1 - j)
        refine ⟨lt_of_le_of_lt ?_ hδn, lt_of_le_of_lt ?_ hδn⟩
        · rw [windowTime, stepTime_succ, stepTime_eq hC.1]
          simp only [c, add_sub_cancel_left]
          rw [abs_of_nonneg (mul_nonneg h0 (mul_nonneg (by positivity) h0'))]
          exact (mul_le_of_le_one_left (mul_nonneg (by positivity) h0') h1).trans
            (mul_le_of_le_one_right (by positivity) h1')
        · rw [show p.2 - c.2 = (n : ℝ)⁻¹ * (n * p.2 - k) by simp [c]; field_simp, abs_mul,
            abs_of_pos (inv_pos.2 hn')]
          exact mul_le_of_le_one_right (by positivity) hC.2
      exact ⟨hUS p₀ ⟨key _, trivial, hp.2⟩, hUS p₀ ⟨key _, trivial, hp.2⟩⟩
  have main : ∀ j ≤ n, Good fun p => stepTime n j p.1 := by
    intro j
    induction j with
    | zero =>
      exact fun _ => ⟨fun p => e p.2, he.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2,
        fun p hp => by simpa [stepTime] using hep p.2 hp.2, fun p _ _ => rfl, fun p _ _ => rfl⟩
    | succ j ih =>
      intro hj
      have hk : ∀ k ≤ n + 1, Good (windowTime n j k) := by
        intro k
        induction k with
        | zero =>
          refine fun _ => congrGood (fun p hp => ?_) (ih (by omega))
          rw [windowTime, Real.smoothTransition.zero_of_nonpos
            (by simp; exact mul_nonneg hn'.le hp.2.1), zero_mul, add_zero]
        | succ k ihk => exact fun hk => step j (by omega) k (by omega) (ihk (by omega))
      refine congrGood (fun p hp => ?_) (hk (n + 1) le_rfl)
      rw [windowTime, Real.smoothTransition.one_of_one_le, one_mul, add_sub_cancel]
      push_cast
      nlinarith [hp.2.2, hn']
  obtain ⟨X, h1, h2, h3, h4⟩ := main n le_rfl
  refine ⟨stepTime n n, X, contDiff_stepTime n n, hzero n, ?_, stepTime_mem hn0 le_rfl, h1, h2,
    fun t ht => h3 (0, t) ⟨trivial, ht⟩ rfl, fun t ht hrest x => h4 (x, t) ⟨trivial, ht⟩ hrest⟩
  rw [stepTime_eq (by simp), div_self hn'.ne']

end Canon

end
