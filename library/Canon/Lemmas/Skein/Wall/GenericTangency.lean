/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.LocalPush
import Canon.Lemmas.Skein.Wall.TangencyFinite
import Canon.Lemmas.Skein.Wall.TangencyPushed
import Canon.Lemmas.Skein.Wall.TangencySard
import Canon.Lemmas.Skein.Wall.TangencyStationary
import Canon.Lemmas.Skein.Wall.TangencyTimes

/-!
# Generic tangencies of a local family of germs of tangles with a wall

A family of germs of tangles which moves only over the unit disc of a wall chart, with ends
transverse to the wall, is replaced by a family with the same ends, moving only over the disc of
radius `2`, whose cores are tangent to the wall only at finitely many events
(`Skein.KRel.IsTangencyEvent`), at distinct times.

## Main results

* `Skein.KRel.IsWallChart.exists_family_tangencyEvents_chart`: the perturbed family, with its
  tangencies read in the given wall chart.
* `Skein.KRel.exists_family_tangencyEvents`: the events happen at distinct times and list the
  tangencies read in any wall chart.

## Implementation notes

The family is pushed in the wall chart, by `Skein.KRel.tangencyDisp` with coefficients
`β u • ((w₀, w₁, w₂), (b, c))`, `β` positive strictly between the times `0` and `1`
(`Skein.KRel.IsWallChart.exists_pos_forall_exists_pushed_family`).  For almost all small
`(w₀, w₁, w₂)` the tangencies over the inner disc are nondegenerate
(`Skein.KRel.ae_forall_nondegenerate_tangency`), and there is none elsewhere
(`Skein.KRel.IsWallChart.eventually_forall_not_isTangentAt_of_le_norm`), so that they are
finitely many (`Skein.KRel.exists_finset_isTangentAt`); they do not depend on `(b, c)`, and all
but finitely many `b` and `c` make the cores neither vertical nor horizontal at them.  The times
are separated by `Skein.KRel.exists_family_distinct_tangencyEvents`.  A tangency read in another
wall chart is a tangency read in the given one, or lies off the disc of radius `2`, where the
family does not move and the beginning is transverse to the wall.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory

noncomputable section

namespace Skein.KRel

open Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {W X : Set S} {n m : ℕ}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- A profile in time for a perturbation with fixed ends: a smooth function with values in
`[0, 1]` which vanishes at the times `0` and `1` and is positive strictly between them. -/
theorem exists_timeProfile :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ u, β u ∈ Icc (0 : ℝ) 1) ∧ β 0 = 0 ∧ β 1 = 0 ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, 0 < β u := by
  refine ⟨fun u => Real.smoothTransition u * Real.smoothTransition (1 - u),
    Real.smoothTransition.contDiff.mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)),
    fun u => ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩,
    by simp [Real.smoothTransition.zero], by simp [Real.smoothTransition.zero], fun u hu =>
      mul_pos (Real.smoothTransition.pos_of_pos hu.1)
        (Real.smoothTransition.pos_of_pos (by linarith [hu.2]))⟩

/-- **Generic tangencies, read in the chart.**  A family of germs of tangles which moves only
over the unit disc of a wall chart and whose two ends have cores transverse to the wall is
replaced by a family with the same ends, moving only over the disc of radius `2` of the chart,
whose cores are tangent to the wall, in this chart, only at the finitely many events `T`. -/
theorem IsWallChart.exists_family_tangencyEvents_chart [T2Space S] (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X C A) (hloc : IsLocalTangleFamily e C A)
    (h0 : IsCoreTransverse o W (C 0) (A 0)) (h1 : IsCoreTransverse o W (C 1) (A 1)) :
    ∃ (K : ℝ → Fin n → ℝ × ℝ → S × ℝ) (L : ℝ → Fin m → ℝ × ℝ → S × ℝ)
      (T : Finset (ℝ × (Fin n ⊕ Fin m) × ℝ)),
      IsTangleGermFamily I X K L ∧ K 0 = C 0 ∧ L 0 = A 0 ∧ K 1 = C 1 ∧ L 1 = A 1 ∧
      IsLocalTangleFamilyOn (e.symm '' Metric.closedBall 0 2) K L ∧
      (∀ p ∈ T, IsTangencyEvent e K L p.1 p.2.1 p.2.2 ∧ p.2.2 ∈ Ico (0 : ℝ) 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
        IsTangentAt e K L u k s → ∃ p ∈ T, p.1 = u ∧ SameParam p.2.1 k p.2.2 s := by
  -- the bumps in the height, in the shadow and in time
  obtain ⟨μ, hμ, hμc, hμ1⟩ := hG.exists_heightBump
  obtain ⟨β, hβ, hβ01, hβ0, hβ1, hβpos⟩ := exists_timeProfile
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨5 / 4, 11 / 8, by norm_num, by norm_num⟩
  have hχ1 : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ < 5 / 4 → χ v = 1 := fun v hv =>
    χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hv.le)
  have hχsupp : ∀ v : EuclideanSpace ℝ (Fin 2), 11 / 8 < ‖v‖ → χ v = 0 := fun v hv =>
    χ.zero_of_le_dist (by rw [dist_zero_right]; exact hv.le)
  have hQdisc : ∀ q ∈ Fibred.slideCyl χ μ,
      ‖(!₂[q 0, q 1] : EuclideanSpace ℝ (Fin 2))‖ < 3 / 2 := fun q hq => by
    have h : shadowL q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (11 / 8) := by
      rw [← χ.tsupport_eq]
      exact hq.1
    have h' : ‖shadowL q‖ ≤ 11 / 8 := mem_closedBall_zero_iff.1 h
    exact lt_of_le_of_lt h' (by norm_num)
  -- the pushed families, for all small coefficients
  obtain ⟨ε, hε, hpush⟩ := hψ.exists_pos_forall_exists_pushed_family hG hloc
    (contDiff_tangencyDisp χ.contDiff hμ) (Fibred.isCompact_slideCyl χ.hasCompactSupport hμc)
    (fun a q hq => tangencyDisp_of_notMem a hq) (tangencyDisp_zero _ _) hQdisc hβ hβ01 hβ0 hβ1
  have hstat := hψ.eventually_forall_not_isTangentAt_of_le_norm hG hloc h0 χ.contDiff hμ hβ
    hχsupp
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hstat.and (Metric.ball_mem_nhds (0 : (ℝ × ℝ × ℝ) × ℝ × ℝ) hε))
  -- generic coefficients of the push across the wall
  have hsard : ∀ᵐ w ∂(volume : Measure (ℝ × ℝ × ℝ)), ∀ k : Fin n ⊕ Fin m,
      ∀ p ∈ coreRegion e C A k (5 / 4),
      coreCoord ψ C A k p 0 + β p.1 * (w.1 + w.2.1 * coreCoord ψ C A k p 1 +
        w.2.2 * coreCoord ψ C A k p 2) = 0 →
      deriv (fun s => coreCoord ψ C A k (p.1, s) 0 + β p.1 * (w.1 +
        w.2.1 * coreCoord ψ C A k (p.1, s) 1 + w.2.2 * coreCoord ψ C A k (p.1, s) 2)) p.2 = 0 →
      (deriv (fun s => coreCoord ψ C A k (p.1, s) 1) p.2 ≠ 0 ∨
        deriv (fun s => coreCoord ψ C A k (p.1, s) 2) p.2 ≠ 0) →
      deriv (fun u => coreCoord ψ C A k (u, p.2) 0 + β u * (w.1 +
          w.2.1 * coreCoord ψ C A k (u, p.2) 1 + w.2.2 * coreCoord ψ C A k (u, p.2) 2)) p.1 ≠ 0 ∧
        deriv (deriv fun s => coreCoord ψ C A k (p.1, s) 0 + β p.1 * (w.1 +
          w.2.1 * coreCoord ψ C A k (p.1, s) 1 + w.2.2 * coreCoord ψ C A k (p.1, s) 2))
            p.2 ≠ 0 := by
    rw [ae_all_iff]
    intro k
    exact ae_forall_nondegenerate_tangency (hψ.isOpen_coreRegion hG k (5 / 4))
      (hψ.contDiffOn_coreCoord hG k (5 / 4) 0) (hψ.contDiffOn_coreCoord hG k (5 / 4) 1)
      (hψ.contDiffOn_coreCoord hG k (5 / 4) 2) hβ fun p hp => hβpos p.1 hp.1
  obtain ⟨w, hwδ, hgen⟩ := Smooth.exists_and_of_eventually_of_ae volume (0 : ℝ × ℝ × ℝ)
    (Metric.ball_mem_nhds 0 hδ) hsard
  rw [dist_zero_right] at hwδ
  -- the family pushed with the coefficients `(w, (b, c))`, `b` and `c` small
  have hfam : ∀ b c : ℝ, |b| < δ → |c| < δ →
      ∃ (K : ℝ → Fin n → ℝ × ℝ → S × ℝ) (L : ℝ → Fin m → ℝ × ℝ → S × ℝ),
        IsTangleGermFamily I X K L ∧ K 0 = C 0 ∧ L 0 = A 0 ∧ K 1 = C 1 ∧ L 1 = A 1 ∧
        IsLocalTangleFamilyOn (e.symm '' Metric.closedBall 0 2) K L ∧
        IsTangencyPush ψ χ μ β (w, (b, c)) C A K L ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
          IsTangentAt e K L u k s → (core (K u) (L u) k s).1 ∈ e.symm '' Metric.closedBall 0 2 ∧
            (u, s) ∈ coreRegion e C A k (5 / 4) ∧
            deriv (deriv fun s' => e (core (K u) (L u) k s').1 0) s ≠ 0 ∧
            deriv (fun u' => e (core (K u') (L u') k s).1 0) u ≠ 0 ∧
            (deriv (fun s' => coreCoord ψ C A k (u, s') 1) s ≠ 0 ∨
              deriv (fun s' => coreCoord ψ C A k (u, s') 2) s ≠ 0)) := by
    intro b c hb hc
    have hdist : dist ((w, (b, c)) : (ℝ × ℝ × ℝ) × ℝ × ℝ) 0 < δ := by
      rw [dist_zero_right, Prod.norm_def, Prod.norm_def (x := ((b, c) : ℝ × ℝ))]
      exact max_lt hwδ (max_lt hb hc)
    obtain ⟨hst, hlt⟩ := hball hdist
    rw [dist_zero_right] at hlt
    obtain ⟨K, L, hGK, hK0, hL0, hK1, hL1, hlocK, hP1, hP2, hdisc⟩ := hpush (w, (b, c)) hlt
    have hK : IsTangencyPush ψ χ μ β (w, (b, c)) C A K L := ⟨hP1, hP2⟩
    refine ⟨K, L, hGK, hK0, hL0, hK1, hL1, hlocK, hK, fun u hu k s hs ht => ?_⟩
    have hnd := hK.nondegenerate_of_isTangentAt hψ hG h0 h1 hK0 hL0 hK1 hL1 hχ1 hμ1
      (hst K L hGK hP1) hgen hu hs ht
    have hnorm : ‖e (core (C u) (A u) k s).1‖ < 5 / 4 := hnd.1.2.2.2
    exact ⟨image_mono (Metric.closedBall_subset_closedBall (by norm_num))
      (hdisc u hu k s hs (hψ.isFibreChart.mem_symm_image_iff.2
        ⟨hnd.1.2.2.1, mem_closedBall_zero_iff.2 (by linarith)⟩)), hnd⟩
  -- the tangencies, which do not depend on `(b, c)`
  obtain ⟨K₀, L₀, hG₀, -, -, -, -, -, hpush₀, hnd₀⟩ :=
    hfam 0 0 (by simpa using hδ) (by simpa using hδ)
  obtain ⟨T, hT, hcomplete⟩ := exists_finset_isTangentAt hψ hG₀
    (fun u hu k s hs ht => (hnd₀ u hu k s hs ht).1)
    (fun u hu k s hs ht => ⟨(hnd₀ u hu k s hs ht).2.1.1, (hnd₀ u hu k s hs ht).2.2.1,
      (hnd₀ u hu k s hs ht).2.2.2.1⟩)
  have hTnd : ∀ p ∈ T, 0 < β p.1 ∧
      (deriv (fun s' => coreCoord ψ C A p.2.1 (p.1, s') 1) p.2.2 ≠ 0 ∨
        deriv (fun s' => coreCoord ψ C A p.2.1 (p.1, s') 2) p.2.2 ≠ 0) := fun p hp => by
    obtain ⟨hu, -, hs, ht⟩ := hT p hp
    obtain ⟨-, hreg, -, -, hyh⟩ := hnd₀ p.1 hu p.2.1 p.2.2 hs ht
    exact ⟨hβpos p.1 hreg.1, hyh⟩
  -- `b` and `c` making the cores neither vertical nor horizontal at the tangencies
  obtain ⟨b, hb, hbT⟩ := exists_abs_lt_forall_add_mul_ne_zero T
    (α := fun p => deriv (fun s' => coreCoord ψ C A p.2.1 (p.1, s') 1) p.2.2)
    (γ := fun p => β p.1 * deriv (fun s' => coreCoord ψ C A p.2.1 (p.1, s') 2) p.2.2)
    (fun p hp => (hTnd p hp).2.imp id (mul_ne_zero (hTnd p hp).1.ne')) hδ
  obtain ⟨c, hc, hcT⟩ := exists_abs_lt_forall_add_mul_ne_zero T
    (α := fun p => deriv (fun s' => coreCoord ψ C A p.2.1 (p.1, s') 2) p.2.2)
    (γ := fun p => β p.1 * deriv (fun s' => coreCoord ψ C A p.2.1 (p.1, s') 1) p.2.2)
    (fun p hp => (hTnd p hp).2.symm.imp id (mul_ne_zero (hTnd p hp).1.ne')) hδ
  obtain ⟨K, L, hGK, hK0, hL0, hK1, hL1, hlocK, hK, hnd⟩ := hfam b c hb hc
  refine ⟨K, L, T, hGK, hK0, hL0, hK1, hL1, hlocK, fun p hp => ?_, fun u hu k s hs ht =>
    hcomplete u hu k s hs (hK.isTangentAt_of_fst_eq hpush₀ rfl hψ hG hu hs ht)⟩
  obtain ⟨hu, hIco, hs, ht₀⟩ := hT p hp
  have ht := hpush₀.isTangentAt_of_fst_eq hK rfl hψ hG hu hs ht₀
  obtain ⟨-, hreg, hd2, hsp, -⟩ := hnd p.1 hu p.2.1 p.2.2 hs ht
  obtain ⟨hsh, hsl⟩ := hK.deriv_of_mem_coreRegion hψ hG hχ1 hμ1 hreg
  dsimp only at hsh hsl
  refine ⟨⟨hreg.1, hreg.2.1, ht, hd2, ?_, ?_, hsp⟩, hIco⟩
  · rw [hsl]
    intro h
    exact hcT p hp (by linear_combination h)
  · rw [hsh]
    intro h
    exact hbT p hp (by linear_combination h)

/-- **Generic tangencies.**  A family of germs of tangles which moves only over the unit disc of
a wall chart and whose two ends have cores transverse to the wall is replaced by a family with
the same ends, moving only over the disc of radius `2` of the chart, whose cores are tangent to
the wall, in any wall chart, only at finitely many events `T`, at distinct times: nondegenerate
tangencies where the core is neither horizontal nor vertical. -/
theorem exists_family_tangencyEvents [T2Space S] (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X C A) (hloc : IsLocalTangleFamily e C A)
    (h0 : IsCoreTransverse o W (C 0) (A 0)) (h1 : IsCoreTransverse o W (C 1) (A 1)) :
    ∃ (K : ℝ → Fin n → ℝ × ℝ → S × ℝ) (L : ℝ → Fin m → ℝ × ℝ → S × ℝ)
      (T : Finset (ℝ × (Fin n ⊕ Fin m) × ℝ)),
      IsTangleGermFamily I X K L ∧ K 0 = C 0 ∧ L 0 = A 0 ∧ K 1 = C 1 ∧ L 1 = A 1 ∧
      IsLocalTangleFamilyOn (e.symm '' Metric.closedBall 0 2) K L ∧
      (∀ p ∈ T, IsTangencyEvent e K L p.1 p.2.1 p.2.2) ∧
      (∀ p ∈ T, ∀ p' ∈ T, p.1 = p'.1 → p = p') ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ e' ψ', IsWallChart o W e' ψ' →
        ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core (K u) (L u) k s).1 ∈ e'.source →
        e' (core (K u) (L u) k s).1 0 = 0 →
        deriv (fun s' => e' (core (K u) (L u) k s').1 0) s = 0 →
        ∃ p ∈ T, p.1 = u ∧ SameParam p.2.1 k p.2.2 s := by
  obtain ⟨K, L, T, hGK, hK0, hL0, hK1, hL1, hlocK, hT, hcomplete⟩ :=
    hψ.exists_family_tangencyEvents_chart hG hloc h0 h1
  obtain ⟨K', L', T', hG', hK'0, hL'0, hK'1, hL'1, hloc', hT', hcomplete', hdist⟩ :=
    exists_family_distinct_tangencyEvents hψ hGK hT hcomplete
  have hD : IsClosed (e.symm '' Metric.closedBall 0 2) :=
    (hψ.isFibreChart.isCompact_symm_image (isCompact_closedBall 0 2)).isClosed
  have hlocK' := hloc' _ hlocK
  have h0' : IsCoreTransverse o W (K' 0) (L' 0) := by
    rw [hK'0, hL'0, hK0, hL0]
    exact h0
  refine ⟨K', L', T', hG', hK'0.trans hK0, hL'0.trans hL0, hK'1.trans hK1, hL'1.trans hL1,
    hlocK', fun p hp => (hT' p hp).1, hdist, ?_⟩
  intro u hu e' ψ' hψ' k s hs hsrc' hw' hd'
  by_cases hsrc : (core (K' u) (L' u) k s).1 ∈ e.source
  · have hw : e (core (K' u) (L' u) k s).1 0 = 0 :=
      (hψ.mem_wall_iff _ hsrc).1 ((hψ'.mem_wall_iff _ hsrc').2 hw')
    refine hcomplete' u hu k s hs ⟨hsrc, hw, ?_⟩
    by_contra hne
    exact hψ.deriv_ne_zero_of_deriv_ne_zero hψ' (hG'.isTangleGerm hu) hs hsrc hsrc' hw hne hd'
  · have hout : (core (K' u) (L' u) k s).1 ∉ e.symm '' Metric.closedBall 0 2 := fun h =>
      hsrc (hψ.isFibreChart.mem_symm_image_iff.1 h).1
    exact absurd hd' (hlocK'.deriv_chart_core_ne_zero hD hG' h0' hψ' hs hu hout hsrc' hw')

end Skein.KRel
