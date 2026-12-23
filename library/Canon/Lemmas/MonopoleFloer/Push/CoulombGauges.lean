/-
Coulomb gauges on the cylinder and the triples of paths in them.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombLines
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPath
import Canon.Lemmas.MonopoleFloer.Push.Nearby

/-!
# Coulomb gauges on the cylinder

A path on the blow-up has one Coulomb gauge on the cylinder, up to gauge transformations that do not
depend on the time.  The triples of a trajectory converge in every order at both ends, and constant
gauge transformations act on them as rotations.

## Main results

* `MonopoleFloer.IsCoulombGauge.exists_mem_gaugeGroup`: Coulomb gauges are unique.
* `MonopoleFloer.IsCoulombGauge.exists_isCoulombPath`: the triples of a trajectory.
* `MonopoleFloer.IsCoulombPath.exists_rotate`: constant gauge transformations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_slice contMDiff_timeDeriv)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (rotate)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

section Unique

/-- Functions which tend to zero do so in square mean. -/
private theorem tendsto_integral_sq {l : Filter ℝ} {f : ℝ → Y → ℝ} (hf : ∀ t, Continuous (f t))
    (h : ∀ ε > 0, ∀ᶠ t in l, ∀ y, |f t y| < ε) :
    Tendsto (fun t => ∫ y, f t y ^ 2 ∂frameVolume e.toFun) l (𝓝 0) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  set V := (frameVolume e.toFun).real univ
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  have hV : 0 ≤ V := measureReal_nonneg
  filter_upwards [h (√(δ / (V + 1))) (by positivity)] with t ht
  have h1 : ∫ y, f t y ^ 2 ∂frameVolume e.toFun ≤ ∫ _, δ / (V + 1) ∂frameVolume e.toFun := by
    refine integral_mono (integrable_frameVolume e.isFrame ((hf t).pow 2)) (integrable_const _)
      fun y => ?_
    rw [← sq_abs]
    exact (Real.le_sqrt (abs_nonneg _) (by positivity)).1 (ht y).le
  rw [integral_const, smul_eq_mul] at h1
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun y => sq_nonneg _)]
  refine h1.trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  show V * δ < δ * (V + 1)
  linarith

variable [T2Space Y] {γ : ℝ → BlownUp Y} {g : Y → ℂ} {θ θ₁ : ℝ → Y → ℝ}

/-- The difference of two Coulomb gauges does not depend on the time. -/
private theorem IsCoulombGauge.sub_eq
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
    (hγ : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor)) (hg : g ∈ gaugeGroup Y)
    (hθ : IsCoulombGauge e.isFrame u γ θ)
    (hθ₁ : IsCoulombGauge e.isFrame u (fun t => (γ t).gauge e.isFrame u g) θ₁) :
    (∀ t y, θ₁ t y - θ t y = θ₁ 0 y - θ 0 y) ∧
      ∀ y, orbitAdjoint e.isFrame u 0 ((gaugeField e.isFrame u g 0).1 +
        (orbitDirection e.isFrame u 0 fun y => θ₁ 0 y - θ 0 y).1, 0) y = 0 := by
  set ψ : ℝ → Y → ℝ := fun t y => θ₁ t y - θ t y
  have hψ : FarTopology.InstantonClosed.IsSmoothFamily ψ := hθ₁.contMDiff.sub hθ.contMDiff
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hg0 : IsSmoothField (((gaugeField e.isFrame u g 0).1, 0) : Field Y) :=
    ⟨(isSmoothField_gaugeField hn hg h0).1, contMDiff_const⟩
  have hc {θ : ℝ → Y → ℝ} (h : FarTopology.InstantonClosed.IsSmoothFamily θ) (y : Y) :
      ContDiff ℝ ∞ fun s => θ s y := (h.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have hS (t : ℝ) := isSmoothField_orbitDirection (he := e.isFrame) (contMDiff_slice hψ t) hn h0
  -- the second derivative of the difference
  have h1 (t : ℝ) (y : Y) : iteratedDeriv 2 (fun s => ψ s y) t =
      orbitAdjoint e.isFrame u 0 ((gaugeField e.isFrame u g 0).1, 0) y +
        orbitAdjoint e.isFrame u 0 (orbitDirection e.isFrame u 0 (ψ t)) y := by
    have h2 : IsSmoothField ((fun y k => (γ t).form y k - 2 * frameDeriv e.toFun k (θ t) y, 0) :
        Field Y) :=
      ⟨contMDiff_pi_space.2 fun k => (contMDiff_pi_space.1 (hγ t).1 k).sub (contMDiff_const.mul
        (FarTopology.InstantonClosed.contMDiff_frameDeriv' e.isFrame k
          (contMDiff_slice hθ.contMDiff t))), contMDiff_const⟩
    have h3 := iteratedDeriv_fun_sub (n := 2) (x := t)
      (contDiff_infty.1 (hc hθ₁.contMDiff y) 2).contDiffAt
      (contDiff_infty.1 (hc hθ.contMDiff y) 2).contDiffAt
    rw [h3, hθ₁.iteratedDeriv_two, hθ.iteratedDeriv_two, ← orbitAdjoint_add hn h0 hg0 (hS t),
      sub_eq_iff_eq_add', ← orbitAdjoint_add hn h0 h2 ?_]
    · refine congrArg (orbitAdjoint e.isFrame u 0 · y)
        (Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_))
      · have h4 : frameDeriv e.toFun k (ψ t) y =
            frameDeriv e.toFun k (θ₁ t) y - frameDeriv e.toFun k (θ t) y := by
          exact congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℝ => L (e.toFun k y))
            (((contMDiff_slice hθ₁.contMDiff t).mdifferentiableAt (by simp)).hasMFDerivAt.sub
              ((contMDiff_slice hθ.contMDiff t).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
        simp only [orbitDirection, Prod.fst_add, Pi.add_apply, h4]
        simp [BlownUp.gauge, gaugeField]
        ring
      · simp [orbitDirection, SeibergWitten.spinorSMul]
    · have h4 := isSmoothField_add_smul hg0 (hS t) 1
      rwa [one_smul] at h4
  -- its first derivative tends to zero at both ends
  have h2 (t : ℝ) (y : Y) : HasDerivAt (fun s => ψ s y) (deriv (fun s => ψ s y) t) t :=
    ((hc hψ y).differentiable (by simp) t).hasDerivAt
  have hlim {l : Filter ℝ} (hl : l = atBot ∨ l = atTop) :
      Tendsto (fun t => ∫ y, deriv (fun s => ψ s y) t ^ 2 ∂frameVolume e.toFun) l (𝓝 0) := by
    obtain ⟨-, -, -, h3⟩ := hθ.exists_tendsSmoothly hl
    obtain ⟨-, -, -, h4⟩ := hθ₁.exists_tendsSmoothly hl
    refine tendsto_integral_sq (fun t => (contMDiff_slice (contMDiff_timeDeriv hψ) t).continuous)
      fun ε hε => ?_
    filter_upwards [h3 [] (ε / 2) (half_pos hε), h4 [] (ε / 2) (half_pos hε)] with t h3 h4 y
    have h5 : ‖deriv (fun s => θ s y) t - 0‖ < ε / 2 := h3 y
    have h6 : ‖deriv (fun s => θ₁ s y) t - 0‖ < ε / 2 := h4 y
    rw [sub_zero, Real.norm_eq_abs] at h5 h6
    rw [deriv_fun_sub ((hc hθ₁.contMDiff y).differentiable (by simp) t)
      ((hc hθ.contMDiff y).differentiable (by simp) t)]
    exact (abs_sub _ _).trans_lt (by linarith)
  have h3 : (fun t y => deriv (fun s => ψ s y) t) = 0 := by
    refine eq_zero_of_deriv2_eq_orbitAdjoint hn (z := fun _ => 0) (fun _ => h0)
      (F' := fun t y => iteratedDeriv 2 (fun s => ψ s y) t) (contMDiff_timeDeriv hψ)
      (fun t y => ?_) (fun t y => ?_) (hlim (.inl rfl)) (hlim (.inr rfl))
    · rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hc (contMDiff_timeDeriv hψ) y).differentiable (by simp) t).hasDerivAt
    · have hz : IsSmoothFamily fun _ : ℝ => (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
      refine ((hasDerivAt_orbitAdjoint (u := u) hz (isSmoothFamily_orbitDirection hn hz hψ) t
        y).const_add (orbitAdjoint e.isFrame u 0 ((gaugeField e.isFrame u g 0).1, 0)
          y)).congr_of_eventuallyEq (.of_forall fun s => h1 s y) |>.congr_deriv ?_
      have h3 : timeDeriv 1 (fun _ : ℝ => (0 : Field Y)) t = 0 := by
        rw [timeDeriv_one]
        exact Prod.ext (funext fun y => deriv_const _ _) (funext fun y => deriv_const _ _)
      have h4 : ((0, fun y => ψ t y • SeibergWitten.spinorSMul (direction e.isFrame u y) Complex.I
          ((0 : Field Y).2 y)) : Field Y) = 0 :=
        Prod.ext rfl (funext fun y => by simp [SeibergWitten.spinorSMul])
      rw [timeDeriv_orbitDirection hz hψ, h3, h4, add_zero]
      simp [SeibergWitten.spinorSMul]
  have h4 (t : ℝ) (y : Y) : ψ t y = ψ 0 y :=
    is_const_of_deriv_eq_zero (fun s => (h2 s y).differentiableAt)
      (fun s => congrFun (congrFun h3 s) y) t 0
  refine ⟨h4, fun y => ?_⟩
  have h5 := h1 0 y
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun s => ψ s y) = 0 from
    funext fun t => congrFun (congrFun h3 t) y, ← orbitAdjoint_add hn h0 hg0 (hS 0)] at h5
  have h6 : (((gaugeField e.isFrame u g 0).1 +
      (orbitDirection e.isFrame u 0 fun y => θ₁ 0 y - θ 0 y).1, 0) : Field Y) =
      ((gaugeField e.isFrame u g 0).1, 0) + orbitDirection e.isFrame u 0 (ψ 0) :=
    Prod.ext rfl (funext fun y => by simp [orbitDirection, SeibergWitten.spinorSMul])
  rw [h6, ← h5]
  exact deriv_const 0 _

/-- **Two Coulomb gauges of a path** differ by a gauge transformation that does not depend on the
time and keeps all Coulomb gauges. -/
theorem IsCoulombGauge.exists_mem_gaugeGroup (hu0 : ∀ x, u x ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
    (hγ : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor)) (hg : g ∈ gaugeGroup Y)
    (hθ : IsCoulombGauge e.isFrame u γ θ)
    (hθ₁ : IsCoulombGauge e.isFrame u (fun t => (γ t).gauge e.isFrame u g) θ₁) :
    ∃ h ∈ gaugeGroup Y, (∀ t y, deriv (fun s => θ s y) t = deriv (fun s => θ₁ s y) t) ∧
      (∀ t y, g y * Complex.exp (θ₁ t y * Complex.I) * h y = Complex.exp (θ t y * Complex.I)) ∧
      ∀ (γ' : ℝ → BlownUp Y) (θ' : ℝ → Y → ℝ), (∀ t, IsSmoothField ((γ' t).form, (γ' t).spinor)) →
        IsCoulombGauge e.isFrame u γ' θ' →
          IsCoulombGauge e.isFrame u (fun t => (γ' t).gauge e.isFrame u h) θ' := by
  have hgi := inv_mem_gaugeGroup hg
  have hγg (t : ℝ) : IsSmoothField (((γ t).gauge e.isFrame u g).form,
      ((γ t).gauge e.isFrame u g).spinor) := isSmoothField_gaugeField (he := e.isFrame) hn hg (hγ t)
  obtain ⟨h1, h2⟩ := IsCoulombGauge.sub_eq hn hγg hgi hθ₁ (θ₁ := θ) (by
    simpa only [gauge_inv_gauge hu0 hg] using hθ)
  have hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => θ 0 y - θ₁ 0 y :=
    (contMDiff_slice hθ.contMDiff 0).sub (contMDiff_slice hθ₁.contMDiff 0)
  have hexp : (fun y => Complex.exp ((θ 0 y - θ₁ 0 y : ℝ) * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hη 1
  have hh := mul_mem_gaugeGroup hgi hexp
  have h3 := gaugeField_gaugeField (he := e.isFrame) hu0 hexp hgi (0 : Field Y)
  refine ⟨_, hh, fun t y => ?_, fun t y => ?_, fun γ' θ' hγ' hθ' => ⟨hθ'.contMDiff,
    hθ'.integral_deriv, fun t y => ?_, hθ'.exists_tendsSmoothly⟩⟩
  · have h4 : (fun s => θ s y) = fun s => θ₁ s y + (θ 0 y - θ₁ 0 y) :=
      funext fun s => by linarith [h1 s y]
    rw [h4]
    exact deriv_add_const _
  · have h4 : θ t y = θ₁ t y + (θ 0 y - θ₁ 0 y) := by linarith [h1 t y]
    rw [h4, Complex.ofReal_add, add_mul, Complex.exp_add]
    have h5 : g y ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2 y])
    field_simp
  · set h : Y → ℂ := fun y => (g y)⁻¹ * Complex.exp ((θ 0 y - θ₁ 0 y : ℝ) * Complex.I)
    have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
    have h4 : (gaugeField e.isFrame u h 0).1 = (gaugeField e.isFrame u (fun y => (g y)⁻¹) 0).1 +
        (orbitDirection e.isFrame u 0 fun y => θ 0 y - θ₁ 0 y).1 := by
      rw [← h3, gaugeField_exp_fst hη]
      funext y k
      simp [orbitDirection]
      ring
    have h5 : IsSmoothField ((fun y k => (γ' t).form y k - 2 * frameDeriv e.toFun k (θ' t) y, 0) :
        Field Y) := ⟨contMDiff_pi_space.2 fun k => (contMDiff_pi_space.1 (hγ' t).1 k).sub
          (contMDiff_const.mul (FarTopology.InstantonClosed.contMDiff_frameDeriv' e.isFrame k
            (contMDiff_slice hθ'.contMDiff t))), contMDiff_const⟩
    have h6 : IsSmoothField (((gaugeField e.isFrame u h 0).1, 0) : Field Y) :=
      ⟨(isSmoothField_gaugeField hn hh h0).1, contMDiff_const⟩
    have h7 := orbitAdjoint_add (u := u) hn h0 h5 h6 y
    rw [h4, h2, add_zero, ← hθ'.iteratedDeriv_two] at h7
    rw [← h7, ← h4]
    refine congrArg (orbitAdjoint e.isFrame u 0 · y) (Prod.ext (funext fun y => funext fun k => ?_)
      (add_zero _))
    simp [BlownUp.gauge, gaugeField]
    ring

end Unique

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {γ : ℝ → BlownUp Y}
  {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair}

include hu hu0

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- The triples of a smooth path are smooth. -/
theorem IsCoulombPath.isSmoothFamily (hv : IsCoulombPath u γ θ v)
    (hγ : IsSmoothTangentPath (coordinates γ)) :
    FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t) := by
  rw [funext hv.coe_eq]
  exact isSmoothFamily_coulomb hu hu0 hγ hv.contMDiff

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

/-- **The triples in a given Coulomb gauge** converge in every order at both ends. -/
theorem IsCoulombGauge.exists_isCoulombPath [T2Space Y] {p : Field Y → Field Y}
    (hp : IsTame e.isFrame u p) {a a' : CriticalClass e.isFrame u p}
    (hγ : IsTrajectory e.isFrame u p a a' γ) (hθ : IsCoulombGauge e.isFrame u γ θ) :
    ∃ (v : ℝ → FrameFields e.isFrame SpinorPair) (c c' : BlownUp Y)
      (x x' : FrameFields e.isFrame SpinorPair), IsCoulombPath u γ θ v ∧
      a.IsRepresentedBy e.isFrame u p c ∧ a'.IsRepresentedBy e.isFrame u p c' ∧
      ⇑x = extendedSection (0, c.toPair) ∧ ⇑x' = extendedSection (0, c'.toPair) ∧
      ∀ n, Tendsto (fun t => hT.embed n (v t)) atBot (𝓝 (hT.embed n x)) ∧
        Tendsto (fun t => hT.embed n (v t)) atTop (𝓝 (hT.embed n x')) := by
  obtain ⟨hγs, hγc, -, ⟨c₀, hc₀, h₀⟩, ⟨c₁, hc₁, h₁⟩⟩ := hγ
  obtain ⟨θ₀, hθ₀, hl₀, hd₀⟩ := hθ.exists_tendsSmoothly (.inl rfl)
  obtain ⟨θ₁, hθ₁, hl₁, hd₁⟩ := hθ.exists_tendsSmoothly (.inr rfl)
  have hg {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hE := isSmoothFamily_coulomb (e := e) hu hu0 hγs hθ.contMDiff
  set v : ℝ → FrameFields e.isFrame SpinorPair := fun t =>
    .mk e.isFrame _ (FarTopology.InstantonClosed.contMDiff_slice hE t)
  have hv : IsCoulombPath u γ θ v := ⟨hθ.contMDiff, fun _ => rfl⟩
  have hs {c : BlownUp Y} (hc : IsConfiguration e.toFun c) {f : Y → ℝ}
      (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) := (hc.gauge hn (hg hf) hu0).isSmoothField_toPair
  exact ⟨v, _, _, FurtherProofs.MonopoleKnot.pairSection e.isFrame (hs hc₀.1.1 hθ₀),
    FurtherProofs.MonopoleKnot.pairSection e.isFrame (hs hc₁.1.1 hθ₁),
    hv, hc₀.gauge hu hu0 hp (hg hθ₀), hc₁.gauge hu hu0 hp (hg hθ₁), rfl, rfl, fun n =>
      ⟨hv.tendsto_embed hj hγc hc₀.1.1 hθ₀ h₀ hl₀ hd₀ rfl n,
        hv.tendsto_embed hj hγc hc₁.1.1 hθ₁ h₁ hl₁ hd₁ rfl n⟩⟩

omit hu in
/-- **Constant gauge transformations** act on the triples of a path as rotations. -/
theorem IsCoulombPath.exists_rotate {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair)} {ι P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))}
    {lam : ι → ℝ} {s : ℝ} {q : P → Field Y → Field Y}
    {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
      Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)
    (hv : IsCoulombPath u γ θ v) (α : ℝ) : ∃ w : ℝ → FrameFields e.isFrame SpinorPair,
      IsCoulombPath u γ (fun t y => θ t y + α) w ∧
        ∀ m t, hT.embed m (w t) = rotate J α (hT.embed m (v t)) := by
  choose R hR hJR using h.exists_phase
  refine ⟨fun t => v t + Real.sin α • R (v t) + (1 - Real.cos α) • R (R (v t)),
    ⟨hv.contMDiff.add contMDiff_const, fun t => ?_⟩, fun m t => ?_⟩
  · refine (coe_add_phase hu0 hR (v t) α).trans (congrArg extendedSection ?_)
    rw [hv.coe_eq, LinearEquiv.symm_apply_apply, ← gaugeField_const, ← toPair_gauge,
      gauge_gauge_point hu0 (const_mem_gaugeGroup (Complex.norm_exp_ofReal_mul_I α))
        (hv.mem_gaugeGroup t)]
    refine Prod.ext (funext fun y => congrArg Neg.neg (deriv_add_const α).symm)
      (congrArg (fun g => ((γ t).gauge e.isFrame u g).toPair) (funext fun y => ?_))
    rw [← Complex.exp_add, ← add_mul, Complex.ofReal_add]
  · simp only [SemilinearFlow.rotate_apply, hJR, map_add, map_smul]

end MonopoleFloer
