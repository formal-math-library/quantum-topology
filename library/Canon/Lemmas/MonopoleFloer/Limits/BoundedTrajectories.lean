/-
Bounded lines on the blow-up are trajectories.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.RadialFlow
import Canon.Lemmas.MonopoleFloer.Limits.BoundedLines
import Canon.Lemmas.MonopoleFloer.Limits.GradientLimits
import Canon.Lemmas.MonopoleFloer.Limits.LimitTrajectories

/-!
# Bounded lines on the blow-up

Let a line on the blow-up in Coulomb gauge stay bounded in the third order of the scale of Hilbert
spaces.  Then its values lie in a compact set, where the rate and the gradient are bounded.  So the
line has finite energy, and it runs between two critical points.

## Main result

* `MonopoleFloer.IsSmoothLine.exists_isTrajectory`: bounded lines are trajectories.
-/

open scoped Manifold ContDiff
open Metric Set Manifold UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (inclusion_pow_embed_self)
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
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

/-- **Bounded lines on the blow-up** are trajectories in Coulomb gauge. -/
theorem IsSmoothLine.exists_isTrajectory
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {q : Field Y → Field Y} (hq : IsTame e.isFrame u q)
    (hc : ∀ c, IsCriticalPoint e.isFrame u q c → IsNondegenerate e.isFrame u q c)
    {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : IsSmoothLine (fun _ => coulombField e.isFrame u 1 q) univ v)
    (hr : ∀ t, 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).radius) {C : ℝ}
    (hC : ∀ t, ‖hT.embed 3 (v t)‖ ≤ C) :
    ∃ (a b : CriticalClass e.isFrame u q) (γ : ℝ → BlownUp Y) (θ : ℝ → Y → ℝ),
      IsTrajectory e.isFrame u q a b γ ∧ IsCoulombGauge e.isFrame u γ θ ∧
        IsCoulombPath u γ θ v := by
  obtain ⟨Q, -⟩ := exists_tendsToPerturbation (e := e) hu hu0 ℝ q
  obtain ⟨ι, b, lam, J, N, hF⟩ := exists_isCoulombFlow hu hu0 (hT := hT) hq Q 1
  obtain ⟨Λ, hΛ, -, hΛv⟩ := hF.exists_isRadialFlow hu hu0 hq Q
  obtain ⟨N', hN'⟩ := exists_isPairFlow hu hu0 (hT := hT) hq Q
  obtain ⟨F, hFc, hFv⟩ := hN'.exists_continuous_fieldNorm_gradient hu hu0
  have hr0 (t : ℝ) : (extendedSection.symm ⇑(v t)).2.2 ≠ 0 :=
    ne_zero_of_radius_pairPoint_nonneg (hr t)
  obtain ⟨w, hw, hwl⟩ := hv.exists_isLineOver hr hu hu0 fun _ => hq
  -- the values lie in a compact set
  set K := closure (hT.inclusion '' closedBall 0 C) ∩ {x | 0 ≤ orderRadius hT J 2 x}
  have hrc : Continuous (orderRadius hT J 2) :=
    (J.continuous.comp (hT.inclusion ^ 2).continuous).norm.sub continuous_const
  have hK : IsCompact K := (hT.isCompactOperator_inclusion.isCompact_closure_image_closedBall
    C).inter_right (isClosed_le continuous_const hrc)
  have hvK (t : ℝ) : hT.embed 2 (v t) ∈ K := ⟨subset_closure ⟨hT.embed 3 (v t),
    mem_closedBall_zero_iff.2 (hC t), hT.inclusion_embed 2 (v t)⟩,
      (hr t).trans_eq (orderRadius_embed hu0 hF.exists_phase 2 (v t)).symm⟩
  have hK0 {x : Completion (FrameFields e.isFrame SpinorPair)} (hx : x ∈ K) : J x ≠ 0 := by
    intro h1
    have h2 : 0 ≤ ‖J ((hT.inclusion ^ 2) x)‖ - 1 := hx.2
    rw [phase_inclusion_pow hF.exists_phase, h1, map_zero, norm_zero] at h2
    linarith
  have hb {f : Completion (FrameFields e.isFrame SpinorPair) → ℝ}
      (hf : ContinuousOn f {x | J x ≠ 0}) : ∃ B, ∀ t, f (hT.embed 2 (v t)) ≤ B := by
    obtain ⟨B, hB⟩ := (hK.image_of_continuousOn (hf.mono fun x hx => hK0 hx)).bddAbove
    exact ⟨B, fun t => hB (mem_image_of_mem _ (hvK t))⟩
  have hwv (t : ℝ) : hT.embed 2 (w t) =
      hT.embed 2 (v t) - orderSpinor hT J 2 (hT.embed 2 (v t)) := by
    have hx := isSmoothExtended_symm (v t).contMDiff
    rw [orderSpinor_embed hu0 hF.exists_phase 2 (φ := v t - w t), ← map_sub, sub_sub_cancel]
    rw [FrameFields.coe_sub, hw.coe_eq]
    nth_rw 1 [← extendedSection.apply_symm_apply ⇑(v t)]
    rw [← map_sub]
    refine congrArg extendedSection (Prod.ext (sub_self _) (Prod.ext (sub_self _) ?_))
    have h1 := congrArg Prod.snd (toPair_pairPoint e.isFrame hx.2 (hr0 t))
    change (1 + _) • _ = _ at h1
    change (extendedSection.symm ⇑(v t)).2.2 - _ • _ = _
    rw [← h1]
    module
  obtain ⟨L, hL⟩ := hb (f := fun x => |Λ 0 0 x|) (((hΛ 0).contDiffOn.continuousOn.snd.fst.comp
    (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨mem_univ 0, hx⟩).abs)
  have hsc : ContinuousOn (fun x => x - orderSpinor hT J 2 x) {x | J x ≠ 0} :=
    continuousOn_id.sub (contDiffOn_orderSpinor hF.exists_phase 2).continuousOn.snd
  obtain ⟨R, hR⟩ := hb ((hT.inclusion ^ 2).continuous.comp_continuousOn hsc).norm
  obtain ⟨G, hG⟩ := hb (hFc.comp_continuousOn (continuousOn_const (c := (0 : ℝ)).prodMk hsc))
  obtain ⟨R', hR'⟩ := hb (f := fun x => ‖(hT.inclusion ^ 2) x‖)
    (hT.inclusion ^ 2).continuous.norm.continuousOn
  simp only [← hwv, inclusion_pow_embed_self, Completion.norm_coe, Function.comp_apply, hFv,
    map_zero, add_zero] at hR hG hR'
  obtain ⟨A, hA⟩ := hwl.exists_integral_gradient_le hu hu0 hq hR hG
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  have hwr : IsRatedLine u q (max A R) L q v w := by
    refine ⟨hw, ⟨hwl, fun t _ => ?_, fun s t _ _ => (hA s t).trans (le_max_left _ _),
      fun s t _ _ => ?_⟩, fun t => ?_⟩
    · have h1 : (extendedSection.symm ⇑(w t)).1 = (extendedSection.symm ⇑(v t)).1 := by
        rw [hw.coe_eq, LinearEquiv.symm_apply_apply]
        rfl
      rw [h1]
      exact hv.integral_eq_zero hn hR' t
    · have h1 : max A R * 1 ≤ max A R * (1 + |t - s|) :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (t - s)]) (hR0.trans (le_max_right _ _))
      linarith [hR t, norm_nonneg (w s), le_max_right A R]
    · have h1 := hL t
      rwa [hΛv 0 0 (v t) (hr0 t), map_zero, add_zero] at h1
  obtain ⟨γ, θ, a, b, -, -, -, -, h1, -, h2, h3, -⟩ := hwr.exists_isTrajectory hu hu0 hq hF hc
  exact ⟨a, b, γ, θ, h3, h2, h1⟩

end MonopoleFloer
