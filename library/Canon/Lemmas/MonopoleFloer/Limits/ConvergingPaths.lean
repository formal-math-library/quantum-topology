/-
Paths on the blow-up over flow lines of pairs run between critical points.
-/
import Canon.Lemmas.MonopoleFloer.Levels.FlowLimits
import Canon.Lemmas.MonopoleFloer.Limits.Energy
import Canon.Lemmas.MonopoleFloer.Limits.LiftedFlow
import Canon.Lemmas.MonopoleFloer.Limits.LimitTrajectories
import Canon.Lemmas.MonopoleFloer.Limits.RateSpread

/-!
# Paths over flow lines

Let a path on the blow-up move against the gradient, and let the pairs below it converge at both
ends.  If the rates along the path are bounded, then the path converges, too, so it is a trajectory
between critical points.

## Main results

* `MonopoleFloer.IsCoulombPath.eq_gauge`, `MonopoleFloer.IsCoulombPath.exists_eq_gauge`: paths with
  the same triples are gauge equivalent.
* `MonopoleFloer.IsTrajectoryOn.exists_isTrajectory`: **the limits** of the path.
-/

open scoped Manifold ContDiff Topology
open Set MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open FarTopology.InstantonClosed.Cylinder (exists_norm_le_of_tendsto)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

section Triples

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
  {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) (hu0 : ∀ x, u x ≠ 0)
  {γ γ' : ℝ → BlownUp Y} {θ θ' : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair}
  (hv : IsCoulombPath u γ θ v) (hv' : IsCoulombPath u γ' θ' v)
  (hγ : ∀ t, IsConfiguration e.toFun (γ t)) (hγ' : ∀ t, IsConfiguration e.toFun (γ' t))
include hn hu0 hv hv' hγ hγ'

/-- **Paths with the same triples** differ by their gauges at time zero. -/
theorem IsCoulombPath.eq_gauge (t : ℝ) : γ t = (γ' t).gauge e.isFrame u
    fun y => Complex.exp ((θ' 0 y - θ 0 y : ℝ) * Complex.I) := by
  have hd {θ : ℝ → Y → ℝ}
      (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2) (t : ℝ) (y : Y) :
      DifferentiableAt ℝ (fun s => θ s y) t :=
    (hθ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) t
  have h1 (t : ℝ) (y : Y) : θ' t y - θ t y = θ' 0 y - θ 0 y := by
    refine is_const_of_deriv_eq_zero (f := fun s => θ' s y - θ s y)
      (fun t => (hd hv'.contMDiff t y).sub (hd hv.contMDiff t y)) (fun t => ?_) t 0
    have h1 := congrFun (congrArg Prod.fst (extendedSection.injective
      ((hv'.coe_eq t).symm.trans (hv.coe_eq t)))) y
    rw [deriv_fun_sub (hd hv'.contMDiff t y) (hd hv.contMDiff t y), neg_injective h1, sub_self]
  have h3 := gauge_inv_gauge (he := e.isFrame) hu0 (hv.mem_gaugeGroup t) (γ t)
  rw [← hv.pairPoint_eq hn hu0 hγ, hv'.pairPoint_eq hn hu0 hγ',
    gauge_gauge_point hu0 (inv_mem_gaugeGroup (hv.mem_gaugeGroup t)) (hv'.mem_gaugeGroup t)] at h3
  rw [← h3]
  congr 1
  funext y
  rw [← h1 t y, ← Complex.exp_neg, ← Complex.exp_add]
  push_cast
  ring_nf

/-- **Paths with the same triples** are gauge equivalent. -/
theorem IsCoulombPath.exists_eq_gauge :
    ∃ g ∈ gaugeGroup Y, γ = fun t => (γ' t).gauge e.isFrame u g := by
  have h : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => θ' 0 y - θ 0 y :=
    (contMDiff_slice hv'.contMDiff 0).sub (contMDiff_slice hv.contMDiff 0)
  exact ⟨_, by simpa only [one_mul] using exp_mem_gaugeGroup h 1,
    funext fun t => hv.eq_gauge hn hu0 hv' hγ hγ' t⟩

end Triples

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {q : Field Y → Field Y}
  (hq : IsTame e.isFrame u q)
include hu hu0 hq

/-- The energy of a flow line is finite. -/
theorem exists_integral_gradient_le_of_isFlowLine {x y : Field Y} {z : ℝ → Field Y}
    (hz : IsFlowLine e.isFrame u q x y z) : ∃ A, ∀ s t, ∫ τ in s..t,
      fieldNorm e.toFun 0 (gradient e.isFrame u q (z τ)) ^ 2 ≤ A := by
  borelize Y
  let D : SliceDatum :=
    ⟨Y, e.toFun, e.isFrame, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩
  have hs := isSmoothField_slice hz.smooth
  have hx := hz.tendsto_atBot.isSmoothField e.isFrame hs
  have hy := hz.tendsto_atTop.isSmoothField e.isFrame hs
  refine ⟨max (4 * (D.functional x - D.functional y)) 0, fun s t => ?_⟩
  rcases le_total s t with hst | hst
  · exact (integral_gradient_le (D := D) hx hy hz hst).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    rw [intervalIntegral.integral_symm, neg_nonpos]
    exact intervalIntegral.integral_nonneg hst fun τ _ => sq_nonneg _

/-- **Paths over flow lines** run between critical points, if these are nondegenerate and the rates
are bounded. -/
theorem IsTrajectoryOn.exists_isTrajectory
    (hc : ∀ c, IsCriticalPoint e.isFrame u q c → IsNondegenerate e.isFrame u q c)
    {γ : ℝ → BlownUp Y} (hγ : IsTrajectoryOn e.isFrame u (fun _ => q) univ γ) {x y : Field Y}
    (h₀ : TendsToField e.toFun atBot (fun t => (γ t).blowDown) x)
    (h₁ : TendsToField e.toFun atTop (fun t => (γ t).blowDown) y) {L : ℝ}
    (hL : ∀ t, |rate e.isFrame u q (γ t)| ≤ L) : ∃ a b : CriticalClass e.isFrame u q,
      IsTrajectory e.isFrame u q a b γ := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hz : IsFlowLine e.isFrame u q x y fun t => (γ t).blowDown :=
    ⟨⟨hγ.isSmoothTangentPath.1.1,
      (hγ.isSmoothTangentPath.2.contMDiff.comp contMDiff_fst).smul hγ.isSmoothTangentPath.1.2⟩,
      fun t => hγ.timeDeriv_blowDown hu hu0 (fun _ => hq) (mem_univ t), h₀, h₁⟩
  have hs := isSmoothField_slice hz.smooth
  have hx := hz.tendsto_atBot.isSmoothField e.isFrame hs
  have hy := hz.tendsto_atTop.isSmoothField e.isFrame hs
  obtain ⟨θ, θ₀, θ₁, hθ, hθ₀, hθ₁, hl₀, hl₁, hd₀, hd₁, hm, h2⟩ := exists_coulombGauge hu hu0
    (a := fun t => (γ t).form) hz.smooth.1 hx.1 hy.1 h₀.1 h₁.1
  have hE := isSmoothFamily_coulomb (e := e) hu hu0 hγ.isSmoothTangentPath hθ
  have hv : IsCoulombPath u γ θ fun t => .mk e.isFrame _ (contMDiff_slice hE t) :=
    ⟨hθ, fun _ => rfl⟩
  obtain ⟨w, hw, hw', hwc⟩ := hγ.exists_isLineOver hu hu0 (fun _ => hq) hv hm fun t _ => h2 t
  have hg {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  -- the line below is bounded
  have key {l : Filter ℝ} {x : Field Y} (hx : IsSmoothField x)
      (h : TendsToField e.toFun l (fun t => (γ t).blowDown) x)
      {Θ : Y → ℝ} (hΘ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Θ) (hl : TendsSmoothly e.toFun l θ Θ)
      (hd : TendsSmoothly e.toFun l (fun t y => deriv (fun s => θ s y) t) 0) :
      ∃ X : FrameFields e.isFrame SpinorPair,
        Tendsto (fun t => hT.embed 0 (w t)) l (𝓝 (hT.embed 0 X)) := by
    refine ⟨pairSection e (isSmoothField_gaugeField hn (hg hΘ) hx), hj.tendsto_embed ?_ 0⟩
    have h3 (t : ℝ) := isSmoothExtended_symm (w t).contMDiff
    simp only [hwc, LinearEquiv.symm_apply_apply] at h3 ⊢
    refine tendsSmoothly_extendedSection e.isFrame h3
      ⟨contMDiff_const, isSmoothField_gaugeField hn (hg hΘ) hx⟩ ?_ ?_
    · have h5 := tendsSmoothly_smul e.isFrame (g := 0) (fun t => by simpa using (h3 t).1.neg)
        contMDiff_const (tendsto_const_nhds (x := (-1 : ℝ))) hd
      simp only [neg_one_smul, neg_zero] at h5
      exact h5
    · exact tendsToField_gaugeField e.isFrame hn (fun t => hg (contMDiff_slice hθ t)) (hg hΘ)
        (isSupClose_exp e.isFrame (contMDiff_slice hθ) hΘ ((tendsSmoothly_iff_isSupClose e.isFrame
          (contMDiff_slice hθ) hΘ).1 hl)) hs hx h
  obtain ⟨X, hX⟩ := key hx h₀ hθ₀ hl₀ hd₀
  obtain ⟨X', hX'⟩ := key hy h₁ hθ₁ hl₁ hd₁
  obtain ⟨C, hC⟩ := exists_norm_le_of_tendsto (hj.continuous_embed hw'.isSmoothFamily 0) hX' hX
  obtain ⟨A, hA⟩ := exists_integral_gradient_le_of_isFlowLine hu hu0 hq hz
  have hC' (t : ℝ) : ‖w t‖ ≤ C := (Completion.norm_coe (w t)).symm.trans_le (hC t)
  have hwf : IsFiniteLine u (fun _ => q) (max A C) univ w := by
    refine ⟨hw', fun t _ => ?_, fun s t _ _ => ?_, fun s t _ _ => ?_⟩
    · have h3 := hasDerivAt_integral e.isFrame hv.contMDiff t
      simp only [hm] at h3
      rw [hwc, LinearEquiv.symm_apply_apply]
      simp [integral_neg, h3.unique (hasDerivAt_const t (0 : ℝ))]
    · refine Eq.trans_le ?_ ((hA s t).trans (le_max_left _ _))
      refine intervalIntegral.integral_congr fun τ _ => ?_
      have h3 := hg (contMDiff_slice hθ τ)
      rw [hwc, LinearEquiv.symm_apply_apply, gradient_gaugeField hq hu0 hn h3 (hs τ),
        fieldNorm_zero_turnField hu0 h3]
    · have h3 := le_max_right A C
      nlinarith [hC' t, norm_nonneg (w t), norm_nonneg (w s), abs_nonneg (t - s)]
  have hwr : IsRatedLine u q (max A C) L q _ w := ⟨hw, hwf, fun t => by
    rw [hv.pairPoint_eq hn hu0 hγ.isConfiguration,
      rate_gauge hu hu0 hq (hv.mem_gaugeGroup t) (hγ.isConfiguration t).1]
    exact hL t⟩
  obtain ⟨Q, -⟩ := exists_tendsToPerturbation (e := e) hu hu0 ℝ q
  obtain ⟨ι, b, lam, J, N, hJ⟩ := exists_isCoulombFlow hu hu0 (hT := hT) hq Q 1
  obtain ⟨γ', θ', a, b, -, -, -, -, hγv, -, -, hγt, -⟩ := hwr.exists_isTrajectory hu hu0 hq hJ hc
  obtain ⟨g, hg, h⟩ := hv.exists_eq_gauge hn hu0 hγv hγ.isConfiguration hγt.2.1
  exact ⟨a, b, h ▸ hγt.gauge hu hu0 hq hg⟩

end MonopoleFloer
