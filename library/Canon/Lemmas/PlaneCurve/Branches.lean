/-
The branches of a plane curve germ.
-/
import Canon.Lemmas.PlaneCurve.Branches.DistinctRoots
import Canon.Lemmas.PlaneCurve.Branches.Monodromy
import Canon.Lemmas.PlaneCurve.Branches.Series

/-!
# The branches of a germ

The zero set near the origin of a non-zero convergent series without constant term is the union
of finitely many, but at least one, injective holomorphic curves through the origin that meet only
there.  Each is `t ↦ (t ^ k, φ t)` for some `k ≥ 1`, except possibly the `y`-axis.

## Main results

* `PlaneCurve.exists_branches`.
-/

open Metric Filter Topology Set

namespace PlaneCurve

/-- The value of a series at the origin is its constant term. -/
theorem eval_zero_zero (f : convergentSeries) :
    eval f 0 0 = MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) := by
  rw [eval, tsum_eq_single 0 fun d hd => ?_]
  · simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  · have : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (Finsupp.ext fun i => by fin_cases i <;> simp [h])
    rcases this with h | h <;> simp [h]

/-- **The branches of a germ.**  Near the origin the zero set of a non-zero series without
constant term is the union of finitely many injective holomorphic curves through the origin which
meet only there, and there is at least one. -/
theorem exists_branches {f : convergentSeries} (hf : f ≠ 0)
    (hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0) :
    ∃ (n : ℕ) (r : ℝ) (z : Fin (n + 1) → ℂ → ℂ × ℂ), 0 < r ∧
      (∀ i, DifferentiableOn ℂ (z i) (ball 0 r)) ∧ (∀ i, z i 0 = 0) ∧
      (∀ i j, ∀ s ∈ ball (0 : ℂ) r, ∀ t ∈ ball (0 : ℂ) r, s ≠ 0 → z i s = z j t →
        i = j ∧ s = t) ∧
      (∀ i, ∀ t ∈ ball (0 : ℂ) r, eval f (z i t).1 (z i t).2 = 0) ∧
      ∀ ρ > 0, ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), eval f p.1 p.2 = 0 → ∃ i t, ‖t‖ < ρ ∧ z i t = p := by
  obtain ⟨a, g, g', R, hR, hgc, hg'c, hgx, hg'x, hg, hne, hfg, hg00⟩ := exists_eval_eq_pow_mul hf
  obtain ⟨ρ, δ, e, hρ, hδ, hδR, hρR, he, hsheet, hto0⟩ :=
    exists_sheets hgc hg'c hgx hg'x hg hR hne
  obtain ⟨m, k, φ, r, hr, hrδ, hm, hk, hφd, hφ0, hroot, hinj, hcover⟩ :=
    exists_parametrisations hδ hsheet hto0
  have hrR : r ≤ R := hrδ.trans hδR
  -- the `y`-axis is a branch exactly when `x` divides `f`
  set c : ℕ := if a = 0 then 0 else 1 with hc
  set z : Fin (m + c) → ℂ → ℂ × ℂ :=
    Fin.append (fun i t => (t ^ k i, φ i t)) fun _ t => (0, t) with hz
  have hzd : ∀ i, DifferentiableOn ℂ (z i) (ball 0 r) := Fin.addCases
    (fun i => by
      simp only [z, Fin.append_left]
      exact (differentiableOn_id.pow _).prodMk (hφd i))
    (fun i => by
      simp only [z, Fin.append_right]
      exact (differentiableOn_const _).prodMk differentiableOn_id)
  have hz0 : ∀ i, z i 0 = 0 := Fin.addCases
    (fun i => by simp [z, hφ0, zero_pow (Nat.one_le_iff_ne_zero.1 (hk i))])
    (fun i => by simp [z])
  have hzero : ∀ i, ∀ t ∈ ball (0 : ℂ) r, eval f (z i t).1 (z i t).2 = 0 := by
    refine Fin.addCases (fun i t ht => ?_) (fun i t ht => ?_)
    · rcases eq_or_ne t 0 with rfl | ht0
      · rw [hz0]
        exact (eval_zero_zero f).trans hf0
      · obtain ⟨hx, hy, hzero⟩ := hroot i t ht ht0
        simp only [z, Fin.append_left]
        rw [hfg _ (mem_ball_zero_iff.2 (hx.trans_le hrR)) _ (ball_subset_ball hρR hy), hzero,
          mul_zero]
    · have ha : a ≠ 0 := fun h => (finCongr (show c = 0 by simp [c, h]) i).elim0
      simp only [z, Fin.append_right]
      rw [hfg 0 (mem_ball_self hR) t (ball_subset_ball hrR ht), zero_pow ha, zero_mul]
  have hzinj : ∀ i j, ∀ s ∈ ball (0 : ℂ) r, ∀ t ∈ ball (0 : ℂ) r, s ≠ 0 → z i s = z j t →
      i = j ∧ s = t := by
    refine Fin.addCases (fun i => Fin.addCases (fun j s hs t ht hs0 h => ?_)
      (fun j s hs t ht hs0 h => ?_)) (fun i => Fin.addCases (fun j s hs t ht hs0 h => ?_)
      (fun j s hs t ht hs0 h => ?_))
    · simp only [z, Fin.append_left, Prod.mk.injEq] at h
      obtain ⟨rfl, h'⟩ := hinj i j s hs t ht hs0 h.1 h.2
      exact ⟨rfl, h'⟩
    · simp [z, Fin.append_left, Fin.append_right, hs0] at h
    · simp only [z, Fin.append_left, Fin.append_right, Prod.mk.injEq] at h
      rcases eq_or_ne t 0 with rfl | ht0
      · exact absurd (h.2.trans (hφ0 j)) hs0
      · exact absurd h.1.symm (pow_ne_zero _ ht0)
    · simp only [z, Fin.append_right, Prod.mk.injEq, true_and] at h
      have : i = j := by
        have : c ≤ 1 := by simp only [c]; split_ifs <;> omega
        exact Fin.ext (by omega)
      exact ⟨by rw [this], h⟩
  have hpos : 0 < m + c := by
    by_cases ha : a = 0
    · have := hm (he (by rw [hg00 ha, hf0]))
      omega
    · simp [c, ha]
  have hzcover : ∀ ρ' > 0, ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), eval f p.1 p.2 = 0 →
      ∃ i t, ‖t‖ < ρ' ∧ z i t = p := by
    intro ρ' hρ'
    obtain ⟨δ', hδ', hcov⟩ := hcover ρ' hρ'
    have h1 : ball (0 : ℂ) (min R δ') ×ˢ ball (0 : ℂ) (min ρ ρ') ∈ 𝓝 (0 : ℂ × ℂ) :=
      prod_mem_nhds (ball_mem_nhds 0 (lt_min hR hδ'))
        (ball_mem_nhds 0 (lt_min hρ hρ'))
    filter_upwards [h1] with p ⟨hp1, hp2⟩ hp
    simp only [mem_ball_zero_iff, lt_min_iff] at hp1 hp2
    rcases eq_or_ne p.1 0 with hx | hx
    · by_cases ha : a = 0
      · have hy : p.2 = 0 := by
          by_contra hy
          obtain ⟨δ₀, hδ₀, hsm⟩ := hto0 ‖p.2‖ (norm_pos_iff.2 hy)
          have hg0 : g 0 p.2 = 0 := by
            have h := hfg 0 (mem_ball_self hR) p.2 (mem_ball_zero_iff.2 (hp2.1.trans_le hρR))
            rw [ha, pow_zero, one_mul] at h
            rw [← h]
            simpa [hx] using hp
          exact lt_irrefl _ (hsm 0 (by simpa using hδ₀) p.2 (mem_ball_zero_iff.2 hp2.1) hg0)
        exact ⟨⟨0, hpos⟩, 0, by simpa using hρ', (hz0 _).trans (Prod.ext hx.symm hy.symm)⟩
      · exact ⟨Fin.natAdd m ⟨0, by simp [c, ha]⟩, p.2, hp2.2, by
          simp only [z, Fin.append_right]
          exact Prod.ext hx.symm rfl⟩
    · have hg0 : g p.1 p.2 = 0 := by
        have h := hfg p.1 (mem_ball_zero_iff.2 hp1.1) p.2
          (mem_ball_zero_iff.2 (hp2.1.trans_le hρR))
        rw [hp] at h
        exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ hx)
      obtain ⟨i, t, ht, h1, h2⟩ := hcov p.1 hx hp1.2 p.2 (mem_ball_zero_iff.2 hp2.1) hg0
      exact ⟨Fin.castAdd c i, t, ht, by simp [z, h1, h2]⟩
  obtain ⟨n, hn⟩ : ∃ n, m + c = n + 1 := ⟨m + c - 1, by omega⟩
  refine ⟨n, r, fun i => z (Fin.cast hn.symm i), hr, fun i => hzd _, fun i => hz0 _,
    fun i j s hs t ht hs0 h => ?_, fun i => hzero _, fun ρ' hρ' => ?_⟩
  · obtain ⟨h1, h2⟩ := hzinj _ _ s hs t ht hs0 h
    exact ⟨Fin.cast_injective _ h1, h2⟩
  · filter_upwards [hzcover ρ' hρ'] with p hp h
    obtain ⟨i, t, ht, h'⟩ := hp h
    exact ⟨Fin.cast hn i, t, ht, h'⟩

end PlaneCurve
