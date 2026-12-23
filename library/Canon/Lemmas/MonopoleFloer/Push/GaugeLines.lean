/-
Trajectories in a given Coulomb gauge.
-/
import Canon.Lemmas.MonopoleFloer.Limits.SolutionLines
import Canon.Lemmas.MonopoleFloer.Push.TripleLimits
import Canon.Lemmas.MonopoleFloer.Push.UniqueLimits
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Trajectories as lines of triples

A trajectory on the blow-up is a line of triples in each of its Coulomb gauges.  Trajectories that
converge give lines near the limit, and the triples determine a trajectory up to gauge.

## Main results

* `MonopoleFloer.IsCoulombGauge.isSmoothLine`: the triples in a given Coulomb gauge.
* `MonopoleFloer.IsCoulombFlow.exists_isFlowLine_embed`: flow lines in every order.
* `MonopoleFloer.TendsToPath.exists_isSmoothLine`: lines near the limit.
* `MonopoleFloer.mem_gaugeOrbit_of_embed`: trajectories with the same triples.
-/

open scoped Manifold ContDiff BoundedContinuousFunction
open Filter Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsFlowLine rotate)
open FurtherProofs.MonopoleKnot hiding IsFlowLine

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

section Given

variable {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) {γ : ℝ → BlownUp Y} {θ : ℝ → Y → ℝ}
  {v : ℝ → FrameFields e.isFrame SpinorPair} {s : ℝ}

include hq

/-- **Trajectories in a given Coulomb gauge** are smooth lines. -/
theorem IsCoulombGauge.isSmoothLine {a a' : CriticalClass e.isFrame u q}
    (hγ : IsTrajectory e.isFrame u q a a' γ) (hs : s = 1 ∨ ∀ t, (γ t).radius = 0)
    (hθ : IsCoulombGauge e.isFrame u γ θ) (hv : IsCoulombPath u γ θ v) :
    IsSmoothLine (fun _ => coulombField e.isFrame u s q) univ v := by
  refine ⟨hv.isSmoothFamily hu hu0 hγ.1, fun t y _ => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  -- the mean is constant, and it may be made zero
  set c := (∫ y, θ 0 y ∂frameVolume e.toFun) / (frameVolume e.toFun).real univ
  have hm (t : ℝ) : ∫ y, (θ t y - c) ∂frameVolume e.toFun = 0 := by
    have h1 (t : ℝ) := hasDerivAt_integral e.isFrame hθ.contMDiff t
    simp only [hθ.integral_deriv] at h1
    have h2 : ∫ y, θ t y ∂frameVolume e.toFun = ∫ y, θ 0 y ∂frameVolume e.toFun :=
      is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0
    rw [integral_sub (integrable_frameVolume e.isFrame
      (FarTopology.InstantonClosed.contMDiff_slice hθ.contMDiff t).continuous)
      (integrable_const c), h2, integral_const, smul_eq_mul]
    rcases eq_or_ne ((frameVolume e.toFun).real univ) 0 with h3 | h3
    · rw [h3, zero_mul, sub_zero]
      rw [measureReal_eq_zero_iff, Measure.measure_univ_eq_zero] at h3
      rw [h3, integral_zero_measure]
    · rw [mul_div_cancel₀ _ h3, sub_self]
  have hg : (fun _ : Y => Complex.exp (c * Complex.I)) ∈ gaugeGroup Y :=
    const_mem_gaugeGroup (Complex.norm_exp_ofReal_mul_I c)
  have h1 := hγ.gauge hu hu0 hq hg
  have h2 : IsCoulombPath u (fun t => (γ t).gauge e.isFrame u fun _ => Complex.exp (c * Complex.I))
      (fun t y => θ t y - c) v := by
    refine ⟨hθ.contMDiff.sub contMDiff_const, fun t => (hv.coe_eq t).trans
      (congrArg extendedSection (Prod.ext (funext fun y => ?_) ?_))⟩
    · simp only [deriv_sub_const]
    · have h2 : (fun y => Complex.exp ((θ t y - c : ℝ) * Complex.I)) ∈ gaugeGroup Y := by
        simpa only [one_mul] using exp_mem_gaugeGroup
          ((FarTopology.InstantonClosed.contMDiff_slice hθ.contMDiff t).sub
            (contMDiff_const (c := c))) 1
      rw [gauge_gauge_point hu0 h2 hg]
      refine congrArg (fun g => ((γ t).gauge e.isFrame u g).toPair) (funext fun y => ?_)
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_sub_cancel]
  refine h2.hasDerivAt hu hu0 hq h1.1 h1.2.1 (h1.2.2.1 t) ?_ hm (fun y => ?_) y
  · exact hs.imp id fun h t => h t
  · have h3 : iteratedDeriv 2 (fun s => θ s y - c) t = iteratedDeriv 2 (fun s => θ s y) t := by
      have h4 : deriv (fun s => θ s y - c) = deriv fun s => θ s y :=
        funext fun s => deriv_sub_const c
      rw [iteratedDeriv_succ', h4, ← iteratedDeriv_succ']
    rw [h3, hθ.iteratedDeriv_two]
    refine congrArg (fun f : Y → Fin 3 → ℝ => orbitAdjoint e.isFrame u 0 (f, 0) y)
      (funext fun y => funext fun k => congrArg₂ (· - 2 * ·) ?_ ?_)
    · exact (congrFun (congrFun (congrArg Prod.fst (gaugeField_const (he := e.isFrame) (u := u)
        (Complex.exp (c * Complex.I)) ((γ t).form, (γ t).spinor))) y) k).symm
    · simp only [sub_eq_add_neg]
      refine Eq.symm ((frameDeriv_fun_add e.toFun k (g := fun _ => -c)
        ((FarTopology.InstantonClosed.contMDiff_slice hθ.contMDiff t).mdifferentiableAt (by simp))
          mdifferentiableAt_const).trans ?_)
      rw [frameDeriv_fun_const, add_zero]

end Given

variable [ConnectedSpace Y]
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}

/-- **Trajectories with the same triples** up to a rotation and a translation belong to one
orbit. -/
theorem mem_gaugeOrbit_of_embed (h : IsCoulombFlow hT b lam J s q N)
    {p : Field Y → Field Y} (hp : IsTame e.isFrame u p)
    {a₁ b₁ a₂ b₂ : CriticalClass e.isFrame u p} {γ₁ γ₂ : ℝ → BlownUp Y}
    (h₁ : IsTrajectory e.isFrame u p a₁ b₁ γ₁) (h₂ : IsTrajectory e.isFrame u p a₂ b₂ γ₂)
    {g₁ g₂ : Y → ℂ} (hg₁ : g₁ ∈ gaugeGroup Y) (hg₂ : g₂ ∈ gaugeGroup Y)
    {θ₁ θ₂ : ℝ → Y → ℝ} {v₁ v₂ : ℝ → FrameFields e.isFrame SpinorPair}
    (hv₁ : IsCoulombPath u (fun t => (γ₁ t).gauge e.isFrame u g₁) θ₁ v₁)
    (hv₂ : IsCoulombPath u (fun t => (γ₂ t).gauge e.isFrame u g₂) θ₂ v₂) {n : ℕ} {τ α : ℝ}
    (hvv : ∀ t, hT.embed n (v₂ t) = rotate J α (hT.embed n (v₁ (t + τ)))) :
    γ₂ ∈ gaugeOrbit (e := e.toFun) e.isFrame u fun t => γ₁ (t + τ) := by
  have he := equivalence_areGaugeEquivalent (he := e.isFrame) hu0 (u := u)
  obtain ⟨w, hw, hwv⟩ := hv₁.exists_rotate hu0 h α
  obtain rfl : v₂ = fun t => w (t + τ) := funext fun t =>
    hT.embed_injective n ((hvv t).trans (hwv n (t + τ)).symm)
  have h3 (t : ℝ) : AreGaugeEquivalent (e := e.toFun) e.isFrame u (γ₁ (t + τ)) (γ₂ t) := by
    have h4 := hv₂.pairPoint_eq hn hu0 (fun t => (h₂.2.1 t).gauge hn hg₂ hu0) t
    have h5 := hw.pairPoint_eq hn hu0 (fun t => (h₁.2.1 t).gauge hn hg₁ hu0) (t + τ)
    refine he.trans ⟨g₁, hg₁, rfl⟩ (he.trans ⟨_, hw.mem_gaugeGroup (t + τ), h5⟩ (he.symm
      (he.trans ⟨g₂, hg₂, rfl⟩ ⟨_, hv₂.mem_gaugeGroup t, h4⟩)))
  borelize Y
  exact SliceDatum.mem_gaugeOrbit_of_forall
    (D := ⟨Y, e.toFun, e.isFrame, u, hu, hu0, p, hp, univ, fun _ _ _ _ => trivial⟩)
    (h₁.comp_add_const τ) h₂ h3

omit [ConnectedSpace Y] in
/-- **Trajectories in a given Coulomb gauge** are flow lines in every order. -/
theorem IsCoulombFlow.exists_isFlowLine_embed (h : IsCoulombFlow hT b lam J s q N) {ε : P}
    (hq : IsTame e.isFrame u (q ε))
    {a a' : CriticalClass e.isFrame u (q ε)} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) (hs : s = 1 ∨ ∀ t, (γ t).radius = 0)
    {θ : ℝ → Y → ℝ} (hθ : IsCoulombGauge e.isFrame u γ θ)
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v) :
    ∃ (c c' : BlownUp Y) (x x' : FrameFields e.isFrame SpinorPair)
      (y : ℕ → ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)),
      a.IsRepresentedBy e.isFrame u (q ε) c ∧ a'.IsRepresentedBy e.isFrame u (q ε) c' ∧
      ⇑x = extendedSection (0, c.toPair) ∧ ⇑x' = extendedSection (0, c'.toPair) ∧
      ∀ n, (∀ t, y n t = hT.embed (n + 2) (v t)) ∧
        IsFlowLine b lam (N n ε) (hT.embed (n + 2) x) (hT.embed (n + 2) x') (y n) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  by_contra hG
  obtain ⟨v₁, c, c', x, x', hv₁, hc, hc', hx, hx', hl⟩ :=
    hθ.exists_isCoulombPath hu hu0 hq hγ (hT := hT)
  refine hG ?_
  obtain rfl : v₁ = v := funext fun t => FrameFields.ext' ((hv₁.coe_eq t).trans (hv.coe_eq t).symm)
  have h1 := hθ.isSmoothLine hu hu0 hq hγ hs hv
  have hc (n : ℕ) := hj.continuous_embed h1.isSmoothFamily n
  choose B hB using fun n =>
    FarTopology.InstantonClosed.Cylinder.exists_norm_le_of_tendsto (hc n) (hl n).2 (hl n).1
  exact ⟨c, c', x, x', fun n => .ofNormedAddCommGroup _ (hc (n + 2)) (B (n + 2)) (hB (n + 2)), by
    assumption, hc', hx, hx', fun n => ⟨fun t => rfl, hc (n + 2),
      h.isSolution_of_isSmoothLine hu hu0 h1 (hv.spinor_ne_zero hn hu0 hγ.2.1) n, (hl (n + 2)).1,
        (hl (n + 2)).2⟩⟩

variable {p : Field Y → Field Y} (hp : IsTame e.isFrame u p) {a a' : CriticalClass e.isFrame u p}
  {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u p a a' γ)
  {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair}

include hp hγ

omit [ConnectedSpace Y] in
/-- **Trajectories which converge** are lines near the limit. -/
theorem TendsToPath.exists_isSmoothLine (h : IsCoulombFlow hT b lam J s q N)
    {γ' : ℕ → ℝ → BlownUp Y} (hlim : TendsToPath e.isFrame u γ' γ)
    {q' : ℕ → Field Y → Field Y} (hq' : ∀ i, IsTame e.isFrame u (q' i)) {s' : ℝ}
    (hγ' : ∀ᶠ i in atTop, (∃ a b : CriticalClass e.isFrame u (q' i),
      IsTrajectory e.isFrame u (q' i) a b (γ' i)) ∧ (s' = 1 ∨ ∀ t, (γ' i t).radius = 0))
    (hθ : IsCoulombGauge e.isFrame u γ θ) (hv : IsCoulombPath u γ θ v) :
    ∃ (g' : ℕ → Y → ℂ) (θ' : ℕ → ℝ → Y → ℝ) (v' : ℕ → ℝ → FrameFields e.isFrame SpinorPair),
      (∀ᶠ i in atTop, g' i ∈ gaugeGroup Y ∧
        IsCoulombPath u (fun t => (γ' i t).gauge e.isFrame u (g' i)) (θ' i) (v' i) ∧
        IsSmoothLine (fun _ => coulombField e.isFrame u s' (q' i)) univ (v' i)) ∧
      ∀ m r, 0 < r → ∀ᶠ i in atTop, ∀ t, ∃ α,
        ‖hT.embed m (v' i t) - rotate J α (hT.embed m (v t))‖ < r := by
  obtain ⟨g', θ', v', h1, h2⟩ := hlim.exists_isCoulombPath hu hu0 h hp hγ
    (hγ'.mono fun i ⟨⟨_, _, h⟩, _⟩ => ⟨h.1, h.2.1⟩) hθ hv
  refine ⟨g', θ', v', ?_, h2⟩
  filter_upwards [h1, hγ'] with i h3 h4
  obtain ⟨⟨a, b, h5⟩, h6⟩ := h4
  exact ⟨h3.1, h3.2.2, h3.2.1.isSmoothLine hu hu0 (hq' i) (h5.gauge hu hu0 (hq' i) h3.1) h6 h3.2.2⟩

end MonopoleFloer
