/-
Half lines near a hill.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.NearZero
import Canon.Lemmas.MonopoleFloer.BlownUp.RateLimits
import Canon.Lemmas.MonopoleFloer.Limits.BlownUpFlow
import Canon.Lemmas.MonopoleFloer.Limits.HillFamily
import Canon.Lemmas.MonopoleFloer.Limits.WeightedTrajectories
import Canon.Lemmas.MonopoleFloer.Opposite.Tame
import Canon.Lemmas.MonopoleFloer.Push.Gradient
import Canon.Lemmas.MonopoleFloer.Push.HillPoints
import Canon.Lemmas.MonopoleFloer.Push.Perturbation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.HalfLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.HalfLine

/-!
# The ends of half lines near a hill

A half line off the boundary whose spinor grows at a bounded rate does not end at a reducible
solution, nor in front of a hill that is deep enough: there the spinor would grow.

## Main results

* `MonopoleFloer.exists_rate_le_of_isFlowOn`
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_le_radius_of_rate_le`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace MonopoleFloer

open FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : Field Y → Field Y} (hq : IsTame he u q) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] (A : ℝ)
include hu hu0 hq

/-- **The rates for different perturbations** differ by a bounded amount along trajectories of
bounded energy. -/
theorem exists_rate_le_of_isFlowOn : ∃ M, ∀ (Q : TameFamily he u E) (k : ℝ → ℝ) (ε : ℕ → E)
    (δ : ℕ → ℝ) (q' : ℕ → Field Y → Field Y), TendsToPerturbation Q k q ε δ q' → ∀ᶠ n in atTop,
      ∀ (z : ℝ → Field Y) (t : ℝ), IsFlowOn he u (fun _ => q' n) (Icc (t - 4) (t + 4)) z →
        (∀ τ ∈ Icc (t - 4) (t + 4), (z τ).2 ≠ 0) →
        ∫ τ in (t - 4)..(t + 4), fieldNorm e 0 (gradient he u (q' n) (z τ)) ^ 2 ≤ A →
        ∀ p ∈ ({0, q, q + Q.map (ε n)} : Set (Field Y → Field Y)),
          ∀ p' ∈ ({0, q, q + Q.map (ε n)} : Set (Field Y → Field Y)),
            rate he u p (blowUp e (z t)) ≤ rate he u p' (blowUp e (z t)) + M := by
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have h0 : IsTame he u fun _ => ((0 : Y → Fin 3 → ℝ), (0 : Y → ℍ[ℝ])) :=
    isTame_zero_of_frame hu hu0
  obtain ⟨M, hM⟩ := exists_rate_le_add_smul_of_form hu hu0 hq h0
    (isCompact_singleton (x := (0 : ℝ))) (β := fun _ => 1) contDiff_const
    (fun _ => ⟨zero_le_one, le_rfl⟩) 0 A E
  refine ⟨M, fun Q k ε δ q' h => ?_⟩
  filter_upwards [hM Q k ε δ q' h] with n hM z t hz hz0 hA p hp p' hp'
  have hI (τ : ℝ) (hτ : τ ∈ Icc (0 - 4 : ℝ) (0 + 4)) : τ + t ∈ Icc (t - 4) (t + 4) :=
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  obtain ⟨γ, hγ, hγz⟩ := ((hz.shift t).mono hI).exists_isTrajectoryOn_blowUp hn
    (fun _ => (h.isTameFamily hu hu0 hq).2 n) (by norm_num) fun τ hτ => hz0 _ (hI τ hτ)
  have hq' : (fun _ => ((0 : Y → Fin 3 → ℝ), (0 : Y → ℍ[ℝ]))) + (1 : ℝ) • q' n = q' n := by
    rw [one_smul]
    exact zero_add _
  have h1 := hM 0 rfl γ 0 0 (by simpa only [hq'] using hγ) ?_ (by simp) le_rfl le_rfl p hp p' hp'
  · rwa [hγz 0 (by norm_num), zero_add] at h1
  · simp only [hq']
    refine le_of_eq_of_le ?_ hA
    have h2 : ∫ τ in (0 - 4 : ℝ)..(0 + 4), fieldNorm e 0 (gradient he u (q' n) (γ τ).blowDown) ^ 2 =
        ∫ τ in (0 - 4 : ℝ)..(0 + 4), fieldNorm e 0 (gradient he u (q' n) (z (τ + t))) ^ 2 := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le (by norm_num)] at hτ
      rw [hγz τ hτ, blowDown_blowUp he (isSmoothField_slice hz.1 _) (hz0 _ (hI τ hτ))]
    rw [h2, intervalIntegral.integral_comp_add_right fun τ =>
      fieldNorm e 0 (gradient he u (q' n) (z τ)) ^ 2]
    congr 1 <;> ring

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **The ends of half lines.** If the spinor of a half line of bounded energy grows at a bounded
rate, then the line ends beyond the inner slope of a hill that is deep enough. -/
theorem Push.exists_le_radius_of_rate_le {D : SliceDatum} (A L : ℝ) : ∃ R, ∀ {p : D.Slice}
    {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} {C K : ℝ}, IsHillProfile k C K → R ≤ C →
      ∀ P : D.Push p σ k, ∀ᶠ n in atTop, ∀ (z : ℝ → MonopoleFloer.Field D.Slice) (a : ℝ)
        (x : MonopoleFloer.Field D.Slice),
        IsFlowOn D.isLocalFrameOn D.field (fun _ => (P.datum n).perturbation) (Ici a) z →
        (∀ b ≥ a, ∫ t in a..b, fieldNorm D.frame 0
          (gradient D.isLocalFrameOn D.field (P.datum n).perturbation (z t)) ^ 2 ≤ A) →
        (∀ t ≥ a, (z t).2 ≠ 0 ∧ rate D.isLocalFrameOn D.field 0 (blowUp D.frame (z t)) ≤ L) →
        TendsToField D.frame atTop z x → x.2 ≠ 0 ∧ P.radius n / 2 ≤ (blowUp D.frame x).radius ∧
          rate D.isLocalFrameOn D.field D.perturbation (blowUp D.frame x) ≤ R := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  have he := D.isLocalFrameOn
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field hu hu0
  obtain ⟨M, hM⟩ := exists_rate_le_of_isFlowOn hu hu0 hq (lp (fun _ : ℕ => ℝ) 1) A
  refine ⟨L + M + 1, fun {p σ k C K} hk hC P => ?_⟩
  filter_upwards [hM _ _ _ _ _ (P.tendsToPerturbation hk)] with n hM z a x hz hA hL hx
  have hδ := P.isPush.pos n
  have hqn := P.isTame n
  have hs (t : ℝ) := isSmoothField_slice hz.1 t
  set q' := (P.datum n).perturbation
  set Q := P.family.map (P.small n)
  have hqQ : IsTame D.isLocalFrameOn D.field (D.perturbation + Q) :=
    isTame_add hu hu0 hq (P.family.isTame _)
  -- the rates of the hill
  have hrate {c : BlownUp D.Slice} (hc : IsConfiguration D.frame c) :
      rate D.isLocalFrameOn D.field q' c = rate D.isLocalFrameOn D.field (D.perturbation + Q) c +
        k (c.radius ^ 2 / P.radius n ^ 2) := by
    exact (congrArg (rate D.isLocalFrameOn D.field · c) ((P.tendsToPerturbation hk).eq_add n)).trans
      (blownGradient_add_radialTerm hu hu0 hqQ (κ := fun x => k (x / P.radius n ^ 2))
        (hk.contDiff.comp (contDiff_id.div_const _)) hc).1
  have hfront {r : ℝ} (h0 : 0 ≤ r) (hr : r < P.radius n / 2) : k (r ^ 2 / P.radius n ^ 2) < -C := by
    have h1 : r ^ 2 / P.radius n ^ 2 < 1 / 4 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have h2 := hk.strictMonoOn (h1.le.trans (by norm_num)) (by norm_num) h1
    rwa [hk.apply_quarter] at h2
  -- the rates along the line
  have hE : Continuous fun t => fieldNorm D.frame 0
      (gradient D.isLocalFrameOn D.field q' (z t)) ^ 2 :=
    continuous_fieldNorm_sq he (IsSmoothMap.isSmoothFamily (isSmoothMap_gradient hn hqn.smooth)
      hz.1) 0
  have h1 (t : ℝ) (ht : a + 4 ≤ t) := hM z t (hz.mono fun τ hτ => by
      rw [mem_Ici]
      linarith [hτ.1])
    (fun τ hτ => (hL τ (by linarith [hτ.1])).1) ((intervalIntegral.integral_mono_interval
      (by linarith) (by linarith) le_rfl (.of_forall fun _ => sq_nonneg _)
        (hE.intervalIntegrable _ _)).trans (hA (t + 4) (by linarith)))
  have h2 (t : ℝ) (ht : a + 4 ≤ t) : rate D.isLocalFrameOn D.field (D.perturbation + Q)
      (blowUp D.frame (z t)) ≤ L + M :=
    (h1 t ht _ (.inr (.inr rfl)) 0 (.inl rfl)).trans
      (add_le_add_left (hL t (by linarith)).2 M)
  have h3 (t : ℝ) (ht : a + 4 ≤ t) : rate D.isLocalFrameOn D.field D.perturbation
      (blowUp D.frame (z t)) ≤ L + M :=
    (h1 t ht _ (.inr (.inl rfl)) 0 (.inl rfl)).trans
      (add_le_add_left (hL t (by linarith)).2 M)
  -- the limit is a solution
  obtain ⟨δ', hδ', h4⟩ := (isMorse_of_isNondegenerate hu hu0 hqn
    (P.isAdmissiblePerturbation n).1).exists_tendsToField_atTop hu hu0 hqn
  obtain ⟨x', hx', hzx, -⟩ := h4 z a A fun b hb =>
    ⟨⟨hz.mono fun t ht => ht.1, fun _ _ => mem_univ _⟩,
      (intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hb] at ht
        rw [hz.2 t ht.1, fieldNorm_neg]).trans_le (hA b hb)⟩
  obtain rfl := hx.eq hzx
  -- it has a spinor
  have hx2 : x.2 ≠ 0 := by
    intro h0
    have h5 := tendsto_integral_inner he (fun t => (hs t).2.continuous)
      (fun t => (hs t).2.continuous) hx'.smooth.2.continuous hx'.smooth.2.continuous hx.2 hx.2
    simp only [real_inner_self_eq_norm_sq, h0] at h5
    have h6 : Tendsto (fun t => (blowUp D.frame (z t)).radius) atTop (𝓝 0) := by
      simpa [blowUp, Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp h5
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((h6.eventually_lt_const (half_pos hδ)).and (eventually_ge_atTop (a + 4)))
    have h7 (t : ℝ) (ht : T ≤ t) :
        (blowUp D.frame (z T)).radius ≤ (blowUp D.frame (z t)).radius := by
      have hTa := (hT T le_rfl).2
      obtain ⟨γ, hγ, hγz⟩ := (hz.mono (I' := Icc a t) fun τ hτ => hτ.1).exists_isTrajectoryOn_blowUp
        hn (fun _ => hqn) (by linarith) fun τ hτ => (hL τ hτ.1).1
      have hd : Differentiable ℝ fun t => (γ t).radius :=
        hγ.isSmoothTangentPath.2.differentiable (by simp)
      have h8 : MonotoneOn (fun t => (γ t).radius) (Icc T t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc T t) hd.continuous.continuousOn
          hd.differentiableOn fun τ hτ => ?_
        rw [interior_Icc] at hτ
        have hτ' : τ ∈ Icc a t := ⟨by linarith [hτ.1], hτ.2.le⟩
        have h9 : deriv (fun t => (γ t).radius) τ =
            -(rate D.isLocalFrameOn D.field q' (γ τ) * (γ τ).radius) :=
          congrArg (fun v : Tangent D.Slice => v.2.1) (hγ.tangentTimeDeriv_eq τ hτ')
        have h10 := (hγ.isConfiguration τ).2.1
        rw [h9, ← neg_mul, hrate (hγ.isConfiguration τ)]
        rw [hγz τ hτ'] at h10 ⊢
        have h11 := hfront h10 (hT τ hτ.1.le).1
        have h12 := h2 τ (hT τ hτ.1.le).2
        exact mul_nonneg (by linarith) h10
      have h9 := h8 (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
      beta_reduce at h9
      rwa [hγz T ⟨by linarith, ht⟩, hγz t ⟨by linarith, le_rfl⟩] at h9
    exact (isConfiguration_blowUp he (hs T) (hL T (by linarith [(hT T le_rfl).2])).1).2.not_ge
      (ge_of_tendsto h6 ((eventually_ge_atTop T).mono h7))
  -- it is beyond the inner slope
  have hc := isConfiguration_blowUp he hx'.smooth hx2
  have h5 := (P.isCriticalPoint_iff n _).1
    (show IsMonopole D.isLocalFrameOn D.field q' x from ⟨hx', hx2⟩).isCriticalPoint
  have h6 : rate D.isLocalFrameOn D.field (P.hill n) (blowUp D.frame x) *
      (blowUp D.frame x).radius = 0 := congrArg (fun v : Tangent D.Slice => v.2.1) h5.2
  have h7 := (mul_eq_zero.1 h6).resolve_right hc.2.ne'
  rw [P.isPush.eq_add, (blownGradient_add_radialTerm hu hu0 hq
    (κ := fun x => k (x / P.radius n ^ 2)) (hk.contDiff.comp (contDiff_id.div_const _)) hc.1).1]
    at h7
  have h8 : rate D.isLocalFrameOn D.field D.perturbation (blowUp D.frame x) ≤ L + M := by
    refine le_of_tendsto (tendsto_rate_of_isConfiguration hu hu0 hq
      (γ := fun t => blowUp D.frame (z (max t a)))
      (fun t => (isConfiguration_blowUp he (hs _) (hL _ (le_max_right _ _)).1).1) hc.1
      (tendsToPoint_blowUp he (fun t => hs _) hx'.smooth hx2
        (hx.comp (tendsto_atTop_mono (fun t => le_max_left t a) tendsto_id))))
      ((eventually_ge_atTop (a + 4)).mono fun t ht => ?_)
    rw [max_eq_left (by linarith)]
    exact h3 t ht
  refine ⟨hx2, ?_, by linarith⟩
  by_contra! h9
  linarith [hfront hc.2.le h9]

end FurtherProofs.MonopoleKnot.SliceDatum
