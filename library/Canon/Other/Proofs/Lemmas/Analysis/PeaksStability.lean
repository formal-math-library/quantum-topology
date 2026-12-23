import Canon.Other.Proofs.Lemmas.Analysis.PeriodicPeaks
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Peaks under a small change of a periodic function

A function of period one with simple critical points keeps them simple, and gains no peak, when
its first two derivatives change little.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon

/-- In a continuous family of functions of period one, simple critical points stay simple nearby
and the number of peaks does not rise. -/
theorem HasSimpleCriticalPoints.eventually_simple_and_ncard_peaks_le {B : Type*}
    [TopologicalSpace B] {F : B → ℝ → ℝ} {b₀ : B} (hF : ∀ b, ContDiff ℝ ∞ (F b))
    (hper : ∀ b, Periodic (F b) 1) (h₁ : Continuous fun p : B × ℝ => deriv (F p.1) p.2)
    (h₂ : Continuous fun p : B × ℝ => deriv (deriv (F p.1)) p.2)
    (hM : HasSimpleCriticalPoints (F b₀)) :
    ∀ᶠ b in 𝓝 b₀, HasSimpleCriticalPoints (F b) ∧
      (peaks (F b)).ncard ≤ (peaks (F b₀)).ncard := by
  have hd : ∀ {g : ℝ → ℝ}, Periodic g 1 → Periodic (deriv g) 1 := fun {g} hg t => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun G => deriv G t) (funext hg)
  have hloc : ∀ t, ∃ δ > (0 : ℝ), IsLocalMax (F b₀) t →
      ∀ᶠ b in 𝓝 b₀, ∀ s ∈ Icc (t - δ) (t + δ), deriv (deriv (F b)) s < 0 := fun t => by
    by_cases ht : IsLocalMax (F b₀) t
    · have hneg := ((hM.isLocalMax_iff (hF b₀).continuous).1 ht).2
      obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1
        ((h₂.comp (Continuous.prodMk_right b₀)).continuousAt.eventually_lt_const hneg)
      refine ⟨δ / 2, half_pos hδ, fun _ => isCompact_Icc.eventually_forall_of_forall_eventually
        fun s hs => h₂.continuousAt.eventually_lt_const (hb s ?_)⟩
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · exact ⟨1, one_pos, fun h => absurd h ht⟩
  choose δ hδ hwin using hloc
  have hfin : {t ∈ Icc (0 : ℝ) 1 | IsLocalMax (F b₀) t}.Finite :=
    (hM.finite_critical (hF b₀) 0 1).subset fun t ht => ⟨ht.1, ht.2.deriv_eq_zero⟩
  have hsimp : ∀ᶠ b in 𝓝 b₀, ∀ s ∈ Icc (0 : ℝ) 1,
      deriv (F b) s ≠ 0 ∨ deriv (deriv (F b)) s ≠ 0 :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => by
      by_cases h : deriv (F b₀) s = 0
      · exact (h₂.continuousAt.eventually_ne (hM s h)).mono fun _ h => Or.inr h
      · exact (h₁.continuousAt.eventually_ne h).mono fun _ h => Or.inl h
  have hnear : ∀ᶠ b in 𝓝 b₀, ∀ s ∈ Icc (0 : ℝ) 1,
      deriv (F b) s = 0 → deriv (deriv (F b)) s < 0 →
        ∃ t ∈ Icc (0 : ℝ) 1, IsLocalMax (F b₀) t ∧ |s - t| < δ t :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => by
      by_cases hmax : IsLocalMax (F b₀) s
      · have : ∀ᶠ z : B × ℝ in 𝓝 (b₀, s), |z.2 - s| < δ s :=
          (continuous_snd.sub continuous_const).abs.continuousAt.eventually_lt_const
            (by simpa using hδ s)
        exact this.mono fun z hz _ _ => ⟨s, hs, hmax, hz⟩
      · by_cases h : deriv (F b₀) s = 0
        · have hpos : 0 < deriv (deriv (F b₀)) s :=
            (hM s h).lt_or_gt.resolve_left fun hn =>
              hmax ((hM.isLocalMax_iff (hF b₀).continuous).2 ⟨h, hn⟩)
          have hev : ∀ᶠ z : B × ℝ in 𝓝 (b₀, s), 0 < deriv (deriv (F z.1)) z.2 :=
            h₂.continuousAt.eventually_const_lt hpos
          exact hev.mono fun z hz _ h' => absurd h' hz.not_gt
        · exact (h₁.continuousAt.eventually_ne h).mono fun z hz h' => absurd h' hz
  filter_upwards [hsimp, hnear, (eventually_all_finite hfin).2 fun t ht => hwin t ht.2]
    with b hb hbn hbw
  have hMb : HasSimpleCriticalPoints (F b) := fun t ht => by
    obtain ⟨s, hs, k, rfl⟩ : ∃ s ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, t = s + k :=
      ⟨t - ⌊t⌋, ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩,
        ⌊t⌋, by ring⟩
    have e1 : deriv (F b) (s + k) = deriv (F b) s := by simpa using (hd (hper b)).int_mul k s
    have e2 : deriv (deriv (F b)) (s + k) = deriv (deriv (F b)) s := by
      simpa using (hd (hd (hper b))).int_mul k s
    rw [e1] at ht
    rw [e2]
    exact (hb s hs).resolve_left fun h => h ht
  refine ⟨hMb, ?_⟩
  have hchar := fun t => hMb.isLocalMax_iff (hF b).continuous (t := t)
  have hsel : ∀ s, ∃ t, s ∈ {s ∈ Ico (0 : ℝ) (0 + 1) | IsLocalMax (F b) s} →
      t ∈ Icc (0 : ℝ) 1 ∧ IsLocalMax (F b₀) t ∧ |s - t| < δ t := fun s => by
    by_cases hs : s ∈ {s ∈ Ico (0 : ℝ) (0 + 1) | IsLocalMax (F b) s}
    · obtain ⟨h1, h2⟩ := (hchar s).1 hs.2
      obtain ⟨t, ht⟩ := hbn s ⟨hs.1.1, by linarith [hs.1.2]⟩ h1 h2
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose T hT using hsel
  rw [ncard_peaks (hper b) 0]
  refine ncard_le_ncard_of_injOn (fun s => (T s : UnitAddCircle))
    (fun s hs => ⟨T s, (hT s hs).2.1, rfl⟩) ?_ (hM.finite_peaks (hF b₀) (hper b₀))
  have key : ∀ s s', s ∈ {s ∈ Ico (0 : ℝ) (0 + 1) | IsLocalMax (F b) s} →
      s' ∈ {s ∈ Ico (0 : ℝ) (0 + 1) | IsLocalMax (F b) s} →
      (T s : UnitAddCircle) = T s' → δ (T s') ≤ δ (T s) → s = s' := by
    intro s s' hs hs' he hle
    obtain ⟨k, hk⟩ := unitAddCircle_coe_eq_iff.1 he
    obtain ⟨ht, hmax, hst⟩ := hT s hs
    obtain ⟨-, -, hst'⟩ := hT s' hs'
    have hanti : StrictAntiOn (deriv (F b)) (Icc (T s - δ (T s)) (T s + δ (T s))) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (contDiff_infty_iff_deriv.1 (hF b)).2.continuous.continuousOn
        fun u hu => hbw (T s) ⟨ht, hmax⟩ u (interior_subset hu)
    rw [abs_lt] at hst hst'
    have hz : deriv (F b) (s' - k) = 0 := by
      have e : deriv (F b) (s' - k) = deriv (F b) s' := by
        simpa [sub_eq_add_neg] using (hd (hper b)).int_mul (-k) s'
      rw [e]
      exact hs'.2.deriv_eq_zero
    have e := hanti.injOn ⟨by linarith [hst.1], by linarith [hst.2]⟩
      ⟨by linarith [hst'.1], by linarith [hst'.2]⟩ (hs.2.deriv_eq_zero.trans hz.symm)
    have hk1 : ((k : ℤ) : ℝ) < 1 := by linarith [hs.1.1, hs'.1.2]
    have hk2 : (-1 : ℝ) < k := by linarith [hs'.1.1, hs.1.2]
    have h1 : k < 1 := by exact_mod_cast hk1
    have h2 : -1 < k := by exact_mod_cast hk2
    obtain rfl : k = 0 := by omega
    simpa using e
  intro s hs s' hs' he
  rcases le_total (δ (T s')) (δ (T s)) with h | h
  exacts [key s s' hs hs' he h, (key s' s hs' hs he.symm h).symm]

end Canon

end
