/-
Limits of lines on the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.FlowExists
import Canon.Lemmas.MonopoleFloer.Limits.HigherOrders
import Canon.Lemmas.MonopoleFloer.Limits.Limits
import Canon.Lemmas.MonopoleFloer.Limits.RateContinuity
import Canon.Lemmas.MonopoleFloer.Limits.SpinorLimits

/-!
# Limits of lines on the blow-up

Let the perturbations tend to a tame one, with hills whose radii tend to zero.  A sequence of lines
on the blow-up with one bound for the energies, the rates and the norms has a subsequence which
converges in every order of the scale to a line for the limit of the perturbations.  The limit has
the same bounds.

## Main result

* `MonopoleFloer.exists_subseq_isRatedLine`: **lines on the blow-up subconverge**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {q : Field Y → Field Y}
  (hq : IsTame e.isFrame u q) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Q : TameFamily e.isFrame u E} {k : ℝ → ℝ} {ε : ℕ → E} {δ : ℕ → ℝ} {q' : ℕ → Field Y → Field Y}
  (h : TendsToPerturbation Q k q ε δ q')
include hu hu0 hq h

/-- **Lines on the blow-up subconverge** in every order, if their rates are bounded. -/
theorem exists_subseq_isRatedLine {A L M : ℝ} {v w : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    (hv : ∀ n, IsRatedLine u q A L (q' n) (v n) (w n)) (hM : ∀ n, ‖v n 0‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v' w', IsRatedLine u q A L q v' w' ∧ ∀ m,
      TendstoLocallyUniformly (fun n t => hT.embed m (v (φ n) t)) (fun t => hT.embed m (v' t))
        atTop := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨φ₁, hφ₁, w', hw', hww⟩ := exists_subseq_isFiniteLine hu hu0 hq h (hT := hT) (A := A)
    (M := M + 1) (.inl rfl) (T := fun n => n)
    (fun t _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop (|t| + 1))
    (fun n => (hv n).isFiniteLine.of_subset (subset_univ _)) fun n => by
      have h1 := norm_le_norm_add_norm_sub (v n 0) (w n 0)
      rw [(hv n).norm_sub_eq_one] at h1
      linarith [hM n]
  have h1 := h.comp hφ₁.tendsto_atTop
  have hwc := hj.continuous_embed hw'.isSmoothFamily 2
  have hwl : TendstoLocallyUniformly (fun n t => hT.embed 2 (w (φ₁ n) t))
      (fun t => hT.embed 2 (w' t)) atTop := fun U hU t =>
    ⟨Icc (-(|t| + 1)) (|t| + 1), Icc_mem_nhds (by linarith [neg_abs_le t])
      (by linarith [le_abs_self t]), hww _ (subset_univ _) U hU⟩
  obtain ⟨φ₂, hφ₂, ψ, hψ, hψl⟩ := h1.exists_subseq_spinor hu hu0 hq (hT := hT)
    (fun n => hv (φ₁ n)) hwc hwl
  have hφ := hφ₁.comp hφ₂
  have h2 := h.comp hφ.tendsto_atTop
  have hwl2 : TendstoLocallyUniformly (fun n t => hT.embed 2 (w (φ₁ (φ₂ n)) t))
      (fun t => hT.embed 2 (w' t)) atTop := fun U hU t =>
    (hwl U hU t).imp fun K hK => ⟨hK.1, hφ₂.tendsto_atTop.eventually hK.2⟩
  -- the limit in the second order
  let y (t : ℝ) : Completion (FrameFields e.isFrame SpinorPair) := hT.embed 2 (w' t) + ψ t
  have hy : Continuous y := hwc.add hψ
  have hyl : TendstoLocallyUniformly (fun n t => hT.embed 2 (v (φ₁ (φ₂ n)) t)) y atTop := by
    refine (hwl2.add hψl).congr fun n t => ?_
    simp
  have hyt (t : ℝ) : Tendsto (fun n => hT.embed 2 (v (φ₁ (φ₂ n)) t)) atTop (𝓝 (y t)) :=
    (tendstoLocallyUniformlyOn_univ.2 hyl).tendsto_at (mem_univ t)
  obtain ⟨ι, b, lam, J, N, hF⟩ := exists_isCoulombFlow hu hu0 hq Q 1 (hT := hT)
  have hρ : Continuous (orderRadius hT J 2) := by
    unfold orderRadius
    fun_prop
  have hρy (t : ℝ) : 0 ≤ orderRadius hT J 2 (y t) :=
    ge_of_tendsto' ((hρ.tendsto _).comp (hyt t)) fun n => by
      rw [Function.comp_apply, orderRadius_embed hu0 hF.exists_phase]
      exact (hv _).radius_nonneg t
  have hJ (t : ℝ) : J (y t) ≠ 0 := fun h0 => by
    have h3 := hρy t
    rw [orderRadius, phase_inclusion_pow hF.exists_phase, h0, map_zero, norm_zero] at h3
    linarith
  have hr (n : ℕ) := (hv (φ₁ (φ₂ n))).radius_nonneg
  have hs := h2.isSolution_of_tendsto hu hu0 hq hF (fun n => (hv _).toIsSmoothLine) hr hy hJ hyl
  -- the limit is a line
  obtain ⟨v', hv', hvy⟩ := hF.exists_isSmoothLine hu hu0 hy hs hJ
  rw [map_zero, add_zero] at hv'
  replace hvy (t : ℝ) : hT.embed 2 (v' t) = y t := hvy t
  have hr' (t : ℝ) : 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(v' t)).2).radius := by
    rw [← orderRadius_embed hu0 hF.exists_phase 2, hvy]
    exact hρy t
  have hlim := h2.tendstoLocallyUniformly_embed hu hu0 hq hF (fun n => (hv _).toIsSmoothLine) hr hv'
    (fun t => ne_zero_of_radius_pairPoint_nonneg (hr' t)) (by simp only [hvy]; exact hyl)
  refine ⟨φ₁ ∘ φ₂, hφ, v', w', ⟨⟨hv', hr', fun t => ?_⟩, hw', fun t => ?_⟩, hlim⟩
  · obtain ⟨w'', hw'', -⟩ := hv'.exists_isLineOver hr' hu hu0 fun _ => hq
    have h3 : ContinuousAt (orderSpinor hT J 2) (y t) :=
      (contDiffOn_orderSpinor hF.exists_phase 2).snd.continuousOn.continuousAt
        ((isOpen_ne_fun J.continuous continuous_const).mem_nhds (hJ t))
    have h4 := tendsto_nhds_unique ((tendstoLocallyUniformlyOn_univ.2 hψl).tendsto_at (mem_univ t))
      ((h3.tendsto.comp (hyt t)).congr fun n =>
        orderSpinor_embed hu0 hF.exists_phase 2 ((hv _).coe_sub t))
    rw [← hvy, orderSpinor_embed hu0 hF.exists_phase 2 (hw''.coe_sub t), map_sub, hvy] at h4
    have h5 : hT.embed 2 (w' t) = hT.embed 2 (w'' t) := by
      refine (sub_right_injective (b := y t) ?_)
      beta_reduce
      rw [← h4]
      exact add_sub_cancel_left _ _
    rw [hT.embed_injective 2 h5, hw''.coe_eq]
  · exact le_of_tendsto' (tendsto_rate_pairPoint hu hu0 hq (hr · t) (hr' t) fun m =>
      (tendstoLocallyUniformlyOn_univ.2 (hlim m)).tendsto_at (mem_univ t)).abs fun n =>
        (hv _).abs_rate_le t

end MonopoleFloer
