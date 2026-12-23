/-
Limits of the unit spinors of lines on the blow-up.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.LineLimits
import Canon.Lemmas.Analysis.SemilinearFlow.SmoothLines
import Canon.Lemmas.Analysis.SemilinearFlow.WeakBounds
import Canon.Lemmas.MonopoleFloer.Limits.UnitSpinor

/-!
# Limits of unit spinors

Let the lines below a sequence of lines on the blow-up converge, and let the rates be bounded.  Then
the unit spinors are bounded in the second order of the scale, as they solve a linear equation, and
a subsequence converges.

## Main result

* `MonopoleFloer.TendsToPerturbation.exists_subseq_spinor`: **the limits of the unit spinors**.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_timeDeriv contMDiff_slice)
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- A sequence of paths with bounds for all but finitely many members has bounds for all. -/
theorem exists_forall_norm_le_of_eventually {H : Type*} [SeminormedAddCommGroup H] {g : ℕ → ℝ → H}
    (hg : ∀ n, Continuous (g n)) {T M : ℝ} (h : ∀ᶠ n in atTop, ∀ t, |t| ≤ T → ‖g n t‖ ≤ M) :
    ∃ M, ∀ n t, |t| ≤ T → ‖g n t‖ ≤ M := by
  have h1 (n : ℕ) := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    (hg n).continuousOn
  choose B hB using h1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h
  obtain ⟨M', hM'⟩ := ((Finset.range n₀).image B).exists_le
  refine ⟨max M M', fun n t ht => ?_⟩
  obtain hn | hn := le_or_gt n₀ n
  · exact (hn₀ n hn t ht).trans (le_max_left _ _)
  · exact (hB n t (abs_le.1 ht)).trans ((hM' _ (Finset.mem_image_of_mem B
      (Finset.mem_range.2 hn))).trans (le_max_right _ _))

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

/-- Smooth paths of sections are solutions in every order. -/
theorem exists_isSolution_embed (hj : IsJetScale hT) {ι : Type*}
    {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
    (hb : ∀ k, ∃ v : FrameFields e.isFrame SpinorPair, b k = v ∧ freeOperator hn v = -lam k • v)
    {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t)) :
    ∃ v' : ℝ → FrameFields e.isFrame SpinorPair,
      (∀ t y, HasDerivAt (fun s => v s y) (v' t y) t) ∧ ∀ m,
        (Continuous fun t => hT.embed m (v' t - freeOperator hn (v t))) ∧
        IsSolution b lam (fun t => hT.embed m (v' t - freeOperator hn (v t)))
          fun t => hT.embed m (v t) := by
  have hs := contMDiff_timeDeriv hv
  let v' (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_slice hs t)
  have hd (t : ℝ) (y : Y) : HasDerivAt (fun s => v s y) (v' t y) t :=
    FarTopology.InstantonClosed.hasDerivAt_timePartial hv t y
  refine ⟨v', hd, fun m => ⟨?_, SemilinearFlow.isSolution_embed hb
    fun t => hj.hasDerivAt_embed hv (hd t) m⟩⟩
  simp only [map_sub (hT.embed m), ← hT.baseMap_embed m]
  exact (hj.continuous_embed hs m).sub
    (hT.baseMap.continuous.comp (hj.continuous_embed hv (m + 1)))

variable [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {Q : TameFamily e.isFrame u E}
include hu hu0 hq

/-- **The unit spinors subconverge** in the second order, if the lines below converge. -/
theorem TendsToPerturbation.exists_subseq_spinor {k : ℝ → ℝ} {ε : ℕ → E} {δ : ℕ → ℝ}
    {q' : ℕ → Field Y → Field Y} (h : TendsToPerturbation Q k q ε δ q') {A L : ℝ}
    {v w : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    (hv : ∀ n, IsRatedLine u q A L (q' n) (v n) (w n))
    {w' : ℝ → Completion (FrameFields e.isFrame SpinorPair)} (hw' : Continuous w')
    (hw : TendstoLocallyUniformly (fun n t => hT.embed 2 (w n t)) w' atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ψ, Continuous ψ ∧
      TendstoLocallyUniformly (fun n t => hT.embed 2 (v (φ n) t - w (φ n) t)) ψ atTop := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨ι, β, x, lam, hβ, hlam, hfin⟩ :=
    FarTopology.InstantonClosed.Cylinder.exists_eigenBasis hT.toRegularOperator
  have hb : ∀ k, ∃ v : FrameFields e.isFrame SpinorPair, β k = v ∧
      freeOperator hn v = -(-lam k) • v := fun i => ⟨x i, (hβ i).symm, by simpa using hlam i⟩
  have hs (n : ℕ) : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v n t - w n t) :=
    (hv n).isSmoothFamily.sub (hv n).isFiniteLine.isSmoothFamily
  choose φ' hφ' hφs using fun n => exists_isSolution_embed hj (lam := fun i => -lam i) hb (hs n)
  obtain ⟨σ, c, hc, hR, hσ⟩ := SemilinearFlow.exists_inner_inclusion_basis (hT := hT)
    (lam := fun i => -lam i) hb
  -- the spinors are bounded over intervals
  have hbd (T : ℝ) : ∃ C M, ∀ᶠ n in atTop, ∀ t, |t| ≤ T → ‖hT.embed 2 (v n t - w n t)‖ ≤ M ∧
      ‖hT.embed 2 (φ' n t - freeOperator hn (v n t - w n t))‖ ≤ C * M := by
    have hK : IsCompact (w' '' Icc (-(T + 1)) (T + 1)) := isCompact_Icc.image hw'
    obtain ⟨C, ρ, hρ, hC⟩ := exists_norm_spinorVelocity_le hu hu0 hq Q (hT := hT) hK L
    obtain ⟨C', hC'⟩ := SemilinearFlow.exists_norm_le_of_diagonal (b := β) (lam := fun i => -lam i)
      (R := hT.inclusion ^ 2) (ρ := fun i => σ i ^ 2) (m := 2) (c := c ^ 2)
      (fun i x => by
        rw [pow_two, mul_apply_eq_comp, hR, hR, pow_two, mul_assoc]) (by positivity) (fun i => by
        rw [abs_pow, ← mul_pow]
        exact pow_le_pow_left₀ hc.le (hσ i) 2) C one_pos
    refine ⟨|C|, C' * (1 + 0), ?_⟩
    have h1 := Metric.tendstoUniformlyOn_iff.1 (tendstoLocallyUniformly_iff_forall_isCompact.1 hw _
      (isCompact_Icc (a := -(T + 1)) (b := T + 1))) ρ hρ
    have h2 := h.tendsto_parameter.norm.eventually_lt_const (by rwa [norm_zero])
    filter_upwards [h1, h2] with n h1 h2
    have h3 (t : ℝ) (ht : |t| ≤ T + 1) :
        ‖hT.embed 2 (φ' n t - freeOperator hn (v n t - w n t))‖ ≤
          C * ‖hT.embed 2 (v n t - w n t)‖ := by
      have h3 := hv n
      rw [h.eq_add] at h3
      refine hC (ε n) _ univ (v n) (w n) h2 ?_ h3.toIsLineOver t (mem_univ t) _ (hφ' n t)
        ⟨w' t, mem_image_of_mem w' (abs_le.1 ht), ?_⟩ (h3.abs_rate_le t)
      · exact h.contDiff.comp (contDiff_id.div_const _)
      · rw [← dist_eq_norm, dist_comm]
        exact h1 t (abs_le.1 ht)
    have h4 (t : ℝ) (ht : |t| ≤ T) : ‖hT.embed 2 (v n t - w n t)‖ ≤ C' * (1 + 0) := by
      have h5 (s : ℝ) (hs : |s - t| ≤ 1) : |s| ≤ T + 1 := by
        linarith [abs_sub_abs_le_abs_sub s t]
      refine hC' _ _ (hφs n 2).1 (hj.continuous_embed (hs n) 2) (hφs n 2).2 t 1 0 le_rfl
        (fun s hs => by rw [add_zero]; exact h3 s (h5 s hs)) fun s _ => ?_
      rw [FarTopology.InstantonClosed.Cylinder.inclusion_pow_embed_self, Completion.norm_coe,
        (hv n).norm_sub_eq_one]
    exact fun t ht => ⟨h4 t ht, (h3 t (by linarith)).trans (mul_le_mul (le_abs_self C) (h4 t ht)
      (norm_nonneg _) (abs_nonneg C))⟩
  have hbT (T : ℝ) : ∃ M, ∀ n t, |t| ≤ T → ‖hT.embed 2 (v n t - w n t)‖ ≤ M := by
    obtain ⟨C, M, hM⟩ := hbd T
    exact exists_forall_norm_le_of_eventually (fun n => hj.continuous_embed (hs n) 2)
      (hM.mono fun n hn t ht => (hn t ht).1)
  refine SemilinearFlow.exists_subseq_tendstoLocallyUniformly (b := β) (lam := fun i => -lam i)
    (by simpa using hfin) (fun n => (hφs n 2).1) (fun n => hj.continuous_embed (hs n) 2)
    (fun n => (hφs n 2).2) hbT fun T => ?_
  obtain ⟨C, M, hM⟩ := hbd |T|
  obtain ⟨M', hM'⟩ := exists_forall_norm_le_of_eventually (fun n => (hφs n 2).1)
    (hM.mono fun n hn t ht => (hn t ht).2)
  refine ⟨M' ^ 2 * |T - -T|, fun n => (Real.le_norm_self _).trans
    (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_)⟩
  rw [norm_pow, norm_norm]
  refine pow_le_pow_left₀ (norm_nonneg _) (hM' n t (abs_le.2 ?_)) 2
  obtain ht | ht := mem_uIcc.1 (uIoc_subset_uIcc ht) <;>
    constructor <;> linarith [le_abs_self T, neg_le_abs T]

end MonopoleFloer
