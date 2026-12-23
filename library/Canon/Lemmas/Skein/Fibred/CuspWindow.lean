/-
A window of the fibre chart at a cusp event of the shadows of a family of band germs.
-/
import Canon.Lemmas.Skein.Fibred.CuspHeight
import Canon.Lemmas.Skein.Fibred.LocalFamily
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A window of the fibre chart at a cusp event

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface and `G u` a smooth
family of band germs whose shadows have a cusp event at an inner time `c`, at the parameter `s₀`
of the `i`-th core.  Near `(c, s₀)` the core lies in the fibre chart, so that its shadow, read in
the base chart, and its height are smooth functions of the time and the parameter.  Cutting the
shadow off by a bump function gives a jointly smooth family of plane curves, defined for all
times and parameters, which is the shadow on a window about `(c, s₀)`, on which the vertical
velocity of the core keeps the sign that it has at the cusp.

## Main results

* `Skein.Fibred.IsCuspEvent.exists_window`: the window, the family of plane curves, and its
  derivatives at the cusp.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- **A window of the fibre chart at a cusp event.**  At a cusp event of the shadows of
a smooth family of band germs, at an inner time `c`, there are a jointly smooth family `γ` of
plane curves and a window of parameters and times about `(s₀, c)` on which: the `i`-th core lies
over the domain of the base chart, `γ` is its shadow read in the chart, and the vertical
velocity of the core has the sign it has at the cusp, where it does not vanish.  The velocity of
`γ c` vanishes at `s₀` and the derivatives of `γ` which enter the definition of a cusp event are
those of the shadow. -/
theorem IsCuspEvent.exists_window {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    {i : Fin n} {s₀ : ℝ} (hev : IsCuspEvent o p e (fun u i s => G u i (s, 0)) c i s₀) :
    ∃ (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (ρ₀ δ₀ : ℝ), ContDiff ℝ ∞ (Function.uncurry γ) ∧
      0 < ρ₀ ∧ ρ₀ < 1 / 2 ∧ 0 < δ₀ ∧
      (∀ u s, |u - c| < δ₀ → |s - s₀| < ρ₀ → p (G u i (s, 0)) ∈ e.source ∧
        γ u s = e (p (G u i (s, 0))) ∧
        0 < deriv (fun s => chartHeight ψ (G u i (s, 0))) s *
          deriv (fun s => chartHeight ψ (G c i (s, 0))) s₀) ∧
      deriv (γ c) s₀ = 0 ∧
      deriv (fun u => deriv (γ u) s₀) c =
        deriv (fun u => deriv (fun s => e (p (G u i (s, 0)))) s₀) c ∧
      iteratedDeriv 2 (γ c) s₀ = iteratedDeriv 2 (fun s => e (p (G c i (s, 0)))) s₀ ∧
      iteratedDeriv 3 (γ c) s₀ = iteratedDeriv 3 (fun s => e (p (G c i (s, 0)))) s₀ := by
  have hC : IsCoreFamily I fun u i s => G u i (s, 0) := hG.isCoreFamily
  set b : ℝ × ℝ → M := fun q => G q.1 i (q.2, 0) with hb
  have hbs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b := hC.1 i
  obtain ⟨hsm, -, hinj, -, hint⟩ := hC.2 c (Ioo_subset_Icc_self hc)
  have hx₀ : b (c, s₀) ∈ range ψ := hψ.mem_range _ (hint i s₀) hev.mem_source
  have hd0 : deriv (fun s => chartHeight ψ (G c i (s, 0))) s₀ ≠ 0 :=
    hψ.deriv_chartHeight_ne_zero (hsm i).contMDiffAt hx₀ (hinj i s₀) hev.deriv_eq_zero
  -- the family read in the fibre chart, and the vertical velocity
  set Γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun y => fibreInv ψ (b y) with hΓ
  set D : ℝ × ℝ → ℝ := fun y => heightL (fderiv ℝ Γ y ((0, 1) : ℝ × ℝ)) with hD
  have hΓs : ∀ y, b y ∈ range ψ → ContDiffAt ℝ ∞ Γ y := fun y hy =>
    hψ.contDiffAt_fibreInv_comp hbs hy
  have hDc : ContinuousAt D (c, s₀) := by
    have h1 : ContinuousAt (fderiv ℝ Γ) (c, s₀) := (hΓs _ hx₀).continuousAt_fderiv (by simp)
    exact heightL.continuous.continuousAt.comp (h1.clm_apply continuousAt_const)
  have hcurve : ∀ u s : ℝ, HasDerivAt (fun t : ℝ => ((u, t) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) s :=
    fun u s => (hasDerivAt_const s u).prodMk (hasDerivAt_id s)
  have hDval : ∀ u s, b (u, s) ∈ range ψ →
      deriv (fun t => chartHeight ψ (G u i (t, 0))) s = D (u, s) := by
    intro u s hus
    change _ = heightL (fderiv ℝ Γ (u, s) ((0, 1) : ℝ × ℝ))
    rw [heightL_apply]
    exact (hψ.deriv_comp_curve hbs (hcurve u s) hus).2
  have hD0 : D (c, s₀) = deriv (fun s => chartHeight ψ (G c i (s, 0))) s₀ := (hDval c s₀ hx₀).symm
  have hev1 : ∀ᶠ y in 𝓝 ((c, s₀) : ℝ × ℝ), b y ∈ range ψ ∧ 0 < D y * D (c, s₀) := by
    have h0 : ∀ᶠ y in 𝓝 ((c, s₀) : ℝ × ℝ), b y ∈ range ψ :=
      hbs.continuous.continuousAt.preimage_mem_nhds (hψ.isOpen_range.mem_nhds hx₀)
    have h1 : ContinuousAt (fun y => D y * D (c, s₀)) (c, s₀) := hDc.mul continuousAt_const
    have h2 : ∀ᶠ y in 𝓝 ((c, s₀) : ℝ × ℝ), 0 < D y * D (c, s₀) := by
      refine continuousAt_const.eventually_lt h1 ?_
      rw [hD0]
      exact mul_self_pos.2 hd0
    exact h0.and h2
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev1
  have hbox : ∀ u s, |u - c| < r → |s - s₀| < r →
      b (u, s) ∈ range ψ ∧ 0 < D (u, s) * D (c, s₀) := by
    intro u s hu hs
    refine hball ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hu hs
  -- the shadow cut off by a bump function
  let φ : ContDiffBump ((c, s₀) : ℝ × ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  set g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun y => φ y • shadowL (Γ y) with hg
  have hgs : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport φ
    · have hy' : dist y ((c, s₀) : ℝ × ℝ) < r := by
        rw [φ.tsupport_eq, Metric.mem_closedBall] at hy
        have : φ.rOut = r / 2 := rfl
        linarith
      exact φ.contDiff.contDiffAt.smul
        (shadowL.contDiff.contDiffAt.comp y (hΓs y (hball hy').1))
    · have h0 : g =ᶠ[𝓝 y] fun _ => (0 : EuclideanSpace ℝ (Fin 2)) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with q hq
        simp only [hg]
        rw [hq]
        simp
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hgeq : ∀ u s, |u - c| < r / 4 → |s - s₀| < r / 4 → g (u, s) = e (p (G u i (s, 0))) := by
    intro u s hu hs
    have hmem : ((u, s) : ℝ × ℝ) ∈ Metric.closedBall ((c, s₀) : ℝ × ℝ) φ.rIn := by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_le hu.le hs.le
    have hus : b (u, s) ∈ range ψ := (hbox u s (by linarith) (by linarith)).1
    simp only [hg]
    rw [φ.one_of_mem_closedBall hmem, one_smul]
    exact (hψ.chart_proj_fibreInv hus).symm
  -- near `s₀` the curves of the cut-off family are the shadows, at the times near `c`
  have hcurveeq : ∀ u, |u - c| < r / 4 →
      (fun s => g (u, s)) =ᶠ[𝓝 s₀] fun s => e (p (G u i (s, 0))) := by
    intro u hu
    have h1 : ∀ᶠ s in 𝓝 s₀, |s - s₀| < r / 4 := by
      have h2 : Metric.ball s₀ (r / 4) ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ (by positivity)
      filter_upwards [h2] with s hs
      rwa [Metric.mem_ball, Real.dist_eq] at hs
    filter_upwards [h1] with s hs
    exact hgeq u s hu hs
  have hcc : |c - c| < r / 4 := by
    rw [sub_self, abs_zero]
    positivity
  refine ⟨fun u s => g (u, s), min (r / 4) (1 / 4), r / 4, hgs, by positivity, ?_, by positivity,
    fun u s hu hs => ?_, ?_, ?_, ?_, ?_⟩
  · exact (min_le_right _ _).trans_lt (by norm_num)
  · have hs' : |s - s₀| < r / 4 := hs.trans_le (min_le_left _ _)
    obtain ⟨hus, hpos⟩ := hbox u s (by linarith) (by linarith)
    obtain ⟨q, hq⟩ := hus
    refine ⟨?_, hgeq u s hu hs', ?_⟩
    · have h1 := hψ.proj_mem_source q
      rwa [hq] at h1
    · rw [hDval u s ⟨q, hq⟩, ← hD0]
      exact hpos
  · rw [(hcurveeq c hcc).deriv_eq]
    exact hev.deriv_eq_zero
  · refine Filter.EventuallyEq.deriv_eq ?_
    have h1 : ∀ᶠ u in 𝓝 c, |u - c| < r / 4 := by
      have h2 : Metric.ball c (r / 4) ∈ 𝓝 c := Metric.ball_mem_nhds c (by positivity)
      filter_upwards [h2] with u hu
      rwa [Metric.mem_ball, Real.dist_eq] at hu
    filter_upwards [h1] with u hu
    exact (hcurveeq u hu).deriv_eq
  · exact (hcurveeq c hcc).iteratedDeriv_eq 2
  · exact (hcurveeq c hcc).iteratedDeriv_eq 3

end Skein.Fibred
