/-
The rate for small perturbations near the boundary of the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.Limits.SpinorEquation
import Canon.Lemmas.MonopoleFloer.Push.PairsBelow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.FlowPath

/-!
# The rate for small perturbations

A small perturbation changes the rate `Λ` by little near a point on the boundary of the blow-up.

## Main result

* `MonopoleFloer.TendsToPair.tendsto_rate_sub`: the change of the rate tends to zero.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FarTopology.InstantonClosed (FrameFields)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Small perturbations change the rate by little** near the boundary. -/
theorem TendsToPair.tendsto_rate_sub
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (Q : TameFamily he u E) {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0)) {c : ℕ → BlownUp Y}
    {c₀ : BlownUp Y} (h : TendsToPair e c c₀) (hc : ∀ i, IsConfiguration e (c i))
    (hc₀ : IsConfiguration e c₀) (hr : c₀.radius = 0) :
    Tendsto (fun i => rate he u (q + Q.map (ε i)) (c i) - rate he u q (c i)) atTop (𝓝 0) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := SeibergWitten.contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  have hb (i : ℕ) : IsSmoothField (c i).blowDown :=
    ⟨(hc i).1.1, (((c i).radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff (n := ∞)).comp
      (hc i).1.2⟩
  have hb₀ : IsSmoothField ((c₀.form, 0) : Field Y) := ⟨hc₀.1.1, contMDiff_const⟩
  let x := FurtherProofs.MonopoleKnot.pairSection e.isFrame hb₀
  let w (i : ℕ) := FurtherProofs.MonopoleKnot.pairSection e.isFrame (hb i)
  have hw : Tendsto (fun i => ‖hT.embed 2 (w i) - hT.embed 2 x‖) atTop (𝓝 0) := by
    obtain ⟨C, -, hC⟩ := exists_norm_embed_pairSection_le (isJetScale_freeOperator hu hu0 hn hT) 2
    have h3 := (h.tendsto_fieldNorm_blowDown e.isFrame (fun i => (hc i).1) hc₀.1 2).const_mul C
    rw [mul_zero, BlownUp.blowDown, hr, zero_smul] at h3
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) h3
    refine le_trans (le_of_eq ?_) (hC ((c i).blowDown - (c₀.form, 0))
      ⟨(hb i).1.sub hb₀.1, (hb i).2.sub hb₀.2⟩)
    rw [← map_sub]
    exact congrArg (fun v => ‖hT.embed 2 v‖) (FrameFields.ext'
      ((map_sub extendedSection (0, (c i).blowDown) (0, (c₀.form, 0))).symm.trans
        (congrArg extendedSection (Prod.ext (sub_zero _) rfl))))
  obtain ⟨C, hC, key⟩ := exists_norm_spinorGradient_sub_le hu hu0 hq E (hT := hT)
    (isCompact_singleton (x := hT.embed 2 x)) hc₀.1.1 (x := x) rfl
  refine Metric.tendsto_nhds.2 fun r hr0 => ?_
  obtain ⟨ρ, hρ, key⟩ := key Q (r / 8) (by positivity)
  have hw' := hw.const_mul C
  rw [mul_zero] at hw'
  have h0 := hε.norm
  rw [norm_zero] at h0
  filter_upwards [hw.eventually_lt_const hρ, hw'.eventually_lt_const (show 0 < r / 8 by positivity),
    h0.eventually_lt_const hρ] with i h1 h2 h3
  let φ : FrameFields e.isFrame ℍ[ℝ] := .mk e.isFrame _ (hc i).1.2
  have hφ : ‖φ‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [← real_inner_self_eq_norm_sq, FrameFields.inner_def, ← (hc i).2.2]
    exact integral_congr_ae (.of_forall fun y => real_inner_self_eq_norm_sq _)
  -- the errors of both perturbations
  have h4 (ε : E) (hε : ‖ε‖ < ρ) : ∃ η : FrameFields e.isFrame ℍ[ℝ], ‖η‖ ≤ r / 4 ∧
      ⟪φ, reducibleOperator hu hu0 hq hc₀.1.1 φ + η⟫ =
        rate e.isFrame u (q + Q.map ε) (c i) := by
    have h5 := (contMDiff_spinorGradient_of_isTame hu hu0 (isTame_add hu hu0 hq (Q.isTame ε))
      (hc i).1).sub (contMDiff_spinorGradient_of_isTame hu hu0 hq (c := ⟨c₀.form, 0, (c i).spinor⟩)
        ⟨hc₀.1.1, (hc i).1.2⟩)
    rw [spinorGradient_reducible] at h5
    have h6 (y : Y) : (FrameFields.mk e.isFrame _ h5) y =
        spinorGradient e.isFrame u (q + Q.map ε) (c i) y + (extendedSection.symm ⇑(w i)).1 y •
          SeibergWitten.spinorSMul (SeibergWitten.direction e.isFrame u y) Complex.I
            ((c i).spinor y) - reducibleDirac e.isFrame u q c₀.form (c i).spinor y := by
      have h7 : (extendedSection.symm ⇑(w i)).1 = 0 :=
        congrArg Prod.fst (extendedSection.symm_apply_apply (0, (c i).blowDown))
      rw [h7, Pi.zero_apply, zero_smul, add_zero]
      rfl
    refine ⟨_, (key ε (w i) hε ⟨_, mem_singleton _, h1⟩ (c i) _ (hc i)
      (congrArg Prod.snd (extendedSection.symm_apply_apply (0, (c i).blowDown))) h6).trans
        (by linarith), inner_add_eq_rate hu hu0 hq hc₀.1.1 _ rfl h6⟩
  obtain ⟨η, hη, h5⟩ := h4 (ε i) h3
  obtain ⟨η₀, hη₀, h6⟩ := h4 0 (by simpa using hρ)
  rw [map_zero, add_zero] at h6
  have h7 := abs_real_inner_le_norm φ (η - η₀)
  rw [hφ, one_mul] at h7
  rw [← h5, ← h6, Real.dist_eq, sub_zero, ← inner_sub_right, add_sub_add_left_eq_sub]
  linarith [norm_sub_le η η₀]

end MonopoleFloer
