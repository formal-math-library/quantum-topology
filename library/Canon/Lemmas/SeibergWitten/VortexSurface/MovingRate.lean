/-
Solutions for moving perturbations converge exponentially.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Rest
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.FlowPath
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine

/-!
# The rate of convergence for moving perturbations

A path of pairs whose norms decay exponentially is a path of sections that decays exponentially in
every order. A solution of the Seiberg-Witten equations for a perturbation that moves for a while is
a trajectory far out, so it converges exponentially if the functional is Morse at its ends.

## Main results

* `SeibergWitten.VortexSurface.mem_weightedPaths_of_pathNormNat_le`: decaying paths.
* `SeibergWitten.VortexSurface.IsMovingLine.isExponentialPath`: the rate of convergence.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open FarTopology.InstantonClosed.Cylinder
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.InstantonKnot (hasDerivAt_weightExponent weightedPaths weightedPaths_mono)
open SpectralFlow (SolvableOperator)
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {v : ℝ → MonopoleFloer.Field Y} {x : MonopoleFloer.Field Y} {δ : ℝ}

/-- The norms of the velocity of a path. -/
private theorem pathNormNat_timeDeriv_le (hv : IsSmoothFamily v) (hx : IsSmoothField x) (k : ℕ)
    (t : ℝ) : pathNormNat e.toFun k (fun s => timeDeriv 1 v (t + s)) ≤
      pathNormNat e.toFun (k + 1) fun s => v (t + s) - x := by
  have h1 := isSmoothFamily_comp hv (contDiff_const.add contDiff_id : ContDiff ℝ ∞ fun s => t + s)
  have h2 : IsSmoothFamily fun s => v (t + s) - x :=
    ⟨h1.1.sub (hx.1.comp contMDiff_snd), h1.2.sub (hx.2.comp contMDiff_snd)⟩
  refine (congrArg (pathNormNat e.toFun k) (funext fun s => ?_)).trans_le
    (pathNormNat_succ_le e.isFrame h2 k).2.1
  rw [timeDeriv_one, timeDeriv_one]
  exact Prod.ext (funext fun y => (deriv_comp_const_add (fun s => (v s).1 y) t s).symm.trans
    (deriv_sub_const _).symm) (funext fun y => (deriv_comp_const_add (fun s => (v s).2 y) t
      s).symm.trans (deriv_sub_const _).symm)

variable {T : Module.End ℝ (FarTopology.InstantonClosed.FrameFields e.isFrame SpinorPair)}
  {hT : SolvableOperator T}

/-- **A path whose norms decay exponentially** is a weighted path of sections. -/
theorem mem_weightedPaths_of_pathNormNat_le (h : IsJetScale hT) (hδ : 0 < δ)
    (hv : IsSmoothFamily v) (hd : ∀ k, ∃ C, ∀ t,
      pathNormNat e.toFun k (fun s => v (t + s)) ≤ C * Real.exp (-δ * |t|)) :
    (fun t => pairSection e.isFrame (isSmoothField_slice hv t)) ∈ weightedPaths hT (-δ) δ := by
  have hφ (t : ℝ) : weightExponent (-δ) δ t ≤ δ * |t| + δ := by
    rcases le_total 0 t with ht | ht
    · have h1 := (abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := -δ) (b := δ) ht)).2
      rw [abs_of_pos hδ] at h1
      rw [abs_of_nonneg ht]
      linarith
    · have h1 := (abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := -δ) (b := δ) ht)).2
      rw [abs_neg, abs_of_pos hδ] at h1
      rw [abs_of_nonpos ht]
      linarith
  intro n j
  have hb {v : ℝ → MonopoleFloer.Field Y} (hv : IsSmoothFamily v) (hd : ∀ k, ∃ C, ∀ t,
      pathNormNat e.toFun k (fun s => v (t + s)) ≤ C * Real.exp (-δ * |t|)) : ∃ C, ∀ t,
      ‖hT.embed n (Real.exp (weightExponent (-δ) δ t) •
        pairSection e.isFrame (isSmoothField_slice hv t))‖ ≤ C := by
    obtain ⟨A, hA0, hA⟩ := exists_norm_embed_pairSection_le h n
    obtain ⟨B, hB0, hB⟩ := exists_fieldNorm_le_pathNormNat e.isFrame n
    obtain ⟨C, hC⟩ := hd (n + 1)
    refine ⟨A * (B * C) * Real.exp δ, fun t => ?_⟩
    have h1 := hB _ (isSmoothFamily_comp hv
      (contDiff_const.add contDiff_id : ContDiff ℝ ∞ fun s => t + s)) 0 (by simp)
    rw [add_zero] at h1
    have h2 := (hA _ (isSmoothField_slice hv t)).trans (mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left (hC t) hB0)) hA0)
    rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h3 : Real.exp (δ * |t| + δ) * Real.exp (-δ * |t|) = Real.exp δ := by
      rw [← Real.exp_add]
      ring_nf
    refine (mul_le_mul (Real.exp_le_exp.2 (hφ t)) h2 (norm_nonneg _) (Real.exp_pos _).le).trans_eq
      ?_
    rw [← h3]
    ring
  have hdv {v : ℝ → MonopoleFloer.Field Y} (hv : IsSmoothFamily v) (t : ℝ) :
      HasDerivAt (fun s => hT.embed n (Real.exp (weightExponent (-δ) δ s) •
        pairSection e.isFrame (isSmoothField_slice hv s)))
        (deriv (weightExponent (-δ) δ) t • hT.embed n (Real.exp (weightExponent (-δ) δ t) •
          pairSection e.isFrame (isSmoothField_slice hv t)) +
        hT.embed n (Real.exp (weightExponent (-δ) δ t) • pairSection e.isFrame
          (isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hv 1) t))) t := by
    have h1 := (hasDerivAt_weightExponent (-δ) δ t).exp.smul (h.hasDerivAt_embed
      (isSmoothFamily_pathSection ⟨v, hv⟩) (hasDerivAt_pairSection hv t) n)
    simp only [map_smul]
    refine h1.congr_deriv ?_
    rw [add_comm, smul_smul, mul_comm]
    rfl
  induction j generalizing v with
  | zero => exact ⟨continuous_iff_continuousAt.2 fun t => (hdv hv t).continuousAt, hb hv hd⟩
  | succ j ih =>
    refine ⟨hb hv hd, _, hdv hv, ((isBddSmooth_deriv_weightExponent (-δ) δ j).bilinear (ih hv hd)
      (ContinuousLinearMap.lsmul ℝ ℝ)).add (ih (MonopoleFloer.isSmoothFamily_timeDeriv hv 1)
        fun k => ?_)⟩
    obtain ⟨C, hC⟩ := hd (k + 1)
    refine ⟨C, fun t => (pathNormNat_timeDeriv_le hv (x := 0) ⟨contMDiff_const, contMDiff_const⟩ k
      t).trans ?_⟩
    simpa using hC t

variable [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) {w : ℝ → Y → Fin 3 → ℝ} {S : ℝ}
  {y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}

include hu hu0

/-- **Solutions for moving perturbations converge exponentially**, if the perturbations move for a
while only and the functional is Morse at the ends. -/
theorem IsMovingLine.isExponentialPath (hwt : ∀ t, IsTame e.isFrame u fun _ => (w t, 0))
    (hwS : ∀ t, S ≤ t → w (-t) = w (-S) ∧ w t = w S) (hz : IsMovingLine e.isFrame u w x y z)
    (hzy : TendsToField e.toFun atTop z y) (hx : IsMorseAt e.isFrame u (fun _ => (w (-S), 0)) x)
    (hy : IsMorseAt e.isFrame u (fun _ => (w S, 0)) y) :
    IsExponentialPath hT (pairSection e.isFrame hx.smooth) (pairSection e.isFrame hy.smooth)
      fun t => pairSection e.isFrame (isSmoothField_slice hz.smooth t) := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hs := isSmoothField_slice hz.smooth
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz.smooth 1
  obtain ⟨δ, hδ, h1⟩ := hy.exists_pathNormNat_sub_le_of_tendsToField hu hu0 (hwt S) (σ := 1)
    (T := S) (one_mul 1) hz.smooth (by
      simp only [one_mul]
      exact ⟨hz.smooth, fun t ht => by rw [hz.flow, (hwS t ht).2]⟩) hzy
  have hr : IsSmoothFamily fun t => z (-t) := isSmoothFamily_comp hz.smooth contDiff_neg
  obtain ⟨δ', hδ', h2⟩ := hx.exists_pathNormNat_sub_le_of_tendsToField hu hu0 (hwt (-S)) (σ := -1)
    (T := S) (by norm_num) hr (by
      simp only [neg_one_mul, neg_neg]
      exact ⟨hz.smooth, fun t ht => by rw [hz.flow, ← (hwS (-t) ht).1, neg_neg]⟩)
    ⟨fun l ε hε => tendsto_neg_atTop_atBot.eventually (hz.tendsto_atBot.1 l ε hε),
      fun l ε hε => tendsto_neg_atTop_atBot.eventually (hz.tendsto_atBot.2 l ε hε)⟩
  have hd (n : ℕ) (t : ℝ) := h.hasDerivAt_embed (isSmoothFamily_pathSection ⟨z, hz.smooth⟩)
    (hasDerivAt_pairSection hz.smooth t) n
  have hx' := tendsto_embed_pairSection h hs hx.smooth hz.tendsto_atBot
  have hy' := tendsto_embed_pairSection h hs hy.smooth hzy
  have hmem := mem_weightedPaths_of_pathNormNat_le h (lt_min hδ hδ') hv fun k => by
    obtain ⟨C, hC⟩ := h1 (k + 1) 0
    obtain ⟨C', hC'⟩ := h2 (k + 1) (-1)
    refine ⟨|C| + |C'| * Real.exp δ', fun t => ?_⟩
    rcases le_total 0 t with ht | ht
    · refine (pathNormNat_timeDeriv_le hz.smooth hy.smooth k t).trans ((hC t ht).trans ?_)
      have h3 : -δ * t ≤ -min δ δ' * |t| := by
        rw [abs_of_nonneg ht]
        nlinarith [min_le_left δ δ']
      gcongr
      exact (le_abs_self C).trans (le_add_of_nonneg_right (by positivity))
    · have h3 : IsSmoothFamily fun s => z (-(-t - 1 + s)) - x := by
        have h3 := isSmoothFamily_comp hr
          (contDiff_const.add contDiff_id : ContDiff ℝ ∞ fun s => -t - 1 + s)
        exact ⟨h3.1.sub (hx.smooth.1.comp contMDiff_snd), h3.2.sub (hx.smooth.2.comp contMDiff_snd)⟩
      have h4 := pathNormNat_reverse e.isFrame (k + 1) h3
      have h5 (s : ℝ) : -(-t - 1 + (1 - s)) = t + s := by ring
      simp only [h5] at h4
      refine (pathNormNat_timeDeriv_le hz.smooth hx.smooth k t).trans (h4.trans_le
        ((hC' (-t - 1) (by linarith)).trans ?_))
      have h6 : Real.exp (-δ' * (-t - 1)) ≤ Real.exp δ' * Real.exp (-min δ δ' * |t|) := by
        rw [← Real.exp_add, abs_of_nonpos ht]
        refine Real.exp_le_exp.2 ?_
        nlinarith [min_le_right δ δ']
      refine (mul_le_mul (le_abs_self C') h6 (Real.exp_pos _).le (abs_nonneg _)).trans ?_
      rw [← mul_assoc]
      gcongr
      exact le_add_of_nonneg_left (abs_nonneg C)
  refine ⟨⟨fun n j => ?_, hx', hy'⟩, _, lt_min hδ hδ', _, hmem, hd⟩
  have hc := continuous_iff_continuousAt.2 fun t => (hd n t).continuousAt
  obtain ⟨L, hL, hLz⟩ := exists_isCompact_of_tendsto hc (hx' n) (hy' n)
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn continuousOn_id
  have hb : ∃ C, ∀ t, ‖hT.embed n (pairSection e.isFrame (hs t))‖ ≤ C := ⟨M, fun t => hM _ (hLz t)⟩
  cases j with
  | zero => exact ⟨hc, hb⟩
  | succ j =>
    have h3 := weightedPaths_mono (a := 0) (b := 0) (neg_nonpos.2 (lt_min hδ hδ').le)
      (lt_min hδ hδ').le hmem n j
    exact ⟨hb, _, hd n, by simpa [weightExponent] using h3⟩

end SeibergWitten.VortexSurface
