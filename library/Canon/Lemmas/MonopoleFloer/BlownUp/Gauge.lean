/-
Gauge transformations of trajectories on the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Dirac
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Transverse

/-!
# Gauge transformations on the blow-up

The gradient of monopole Floer theory on the blow-up, its derivative and the linearised flow
equation commute with gauge transformations, also on the boundary.  So gauge transformations carry
trajectories to trajectories, and decaying variations to decaying variations.

## Main definition

* `MonopoleFloer.turnTangent he u g v`: the action on variations.

## Main results

* `MonopoleFloer.blownGradient_gauge`, `MonopoleFloer.hessian_gauge`,
  `MonopoleFloer.linearisedFlow_gauge`: the gradient, its derivative and the linearised equation.
* `MonopoleFloer.IsTrajectory.gauge`, `MonopoleFloer.IsDecaying.gauge`: trajectories and variations.
* `MonopoleFloer.IsTrajectory.radius_pos`: the boundary is met always or never.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction direction_sq_add_sq_add_sq
  spinorSMul_add spinorSMul_smul)

noncomputable section

namespace MonopoleFloer

/-- Multiplication by a complex number commutes with derivatives. -/
private theorem deriv_spinorSMul {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {z : ℂ}
    (hz : z ≠ 0) (f : ℝ → ℍ[ℝ]) (t : ℝ) :
    deriv (fun s => spinorSMul n z (f s)) t = spinorSMul n z (deriv f t) := by
  have h {w : ℂ} {g : ℝ → ℍ[ℝ]} (hg : DifferentiableAt ℝ g t) :
      HasDerivAt (fun s => spinorSMul n w (g s)) (spinorSMul n w (deriv g t)) t := by
    simp only [spinorSMul]
    exact hg.hasDerivAt.mul_const _
  by_cases hf : DifferentiableAt ℝ f t
  · exact (h hf).deriv
  · have h1 : ¬ DifferentiableAt ℝ (fun s => spinorSMul n z (f s)) t := fun h1 => hf <| by
      have h2 := (h (w := z⁻¹) h1).differentiableAt
      simp only [SeibergWitten.spinorSMul_spinorSMul hn, mul_inv_cancel₀ hz] at h2
      simpa [spinorSMul] using h2
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt h1]
    simp [spinorSMul]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The action of a gauge transformation on a variation `(b, t, η)`: the spinor is multiplied. -/
def turnTangent (g : Y → ℂ) (v : Tangent Y) : Tangent Y :=
  (v.1, v.2.1, fun y => spinorSMul (direction he u y) (g y) (v.2.2 y))

variable {he u} {g : Y → ℂ}

/-- The gauge transform of a moved point is the transform moved by the turned variation. -/
theorem gauge_move (c : BlownUp Y) (s : ℝ) (v : Tangent Y) :
    (c.move s v).gauge (e := e) he u g =
      (c.gauge (e := e) he u g).move s (turnTangent he u g v) := by
  have h := gaugeField_add_smul (he := he) (u := u) (g := g) (c.form, c.spinor) (v.1, v.2.2) s
  exact BlownUp.ext (congrArg Prod.fst h) rfl (congrArg Prod.snd h)

/-- A gauge transformation and its inverse cancel. -/
theorem gauge_inv_gauge (hu0 : ∀ y, u y ≠ 0) (hg : g ∈ gaugeGroup Y) (c : BlownUp Y) :
    (c.gauge (e := e) he u g).gauge (e := e) he u (fun y => (g y)⁻¹) = c := by
  have h (y) : g y * (g y)⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [hg.2 y]))
  have h1 := gaugeField_gaugeField (he := he) hu0 (inv_mem_gaugeGroup hg) hg (c.form, c.spinor)
  simp only [h, gaugeField_one] at h1
  exact BlownUp.ext (congrArg Prod.fst h1) rfl (congrArg Prod.snd h1)

/-- A gauge transformation and its inverse cancel on variations. -/
theorem turnTangent_inv (hu0 : ∀ y, u y ≠ 0) (hg : g ∈ gaugeGroup Y) (v : Tangent Y) :
    turnTangent he u g (turnTangent he u (fun y => (g y)⁻¹) v) = v :=
  Prod.ext rfl (Prod.ext rfl (congrArg (fun x : Field Y => x.2)
    (turnField_inv (he := he) hu0 hg (v.1, v.2.2))))

/-- Gauge transformations act linearly on variations. -/
theorem turnTangent_add (v w : Tangent Y) :
    turnTangent he u g (v + w) = turnTangent he u g v + turnTangent he u g w :=
  Prod.ext rfl (Prod.ext rfl (funext fun _ => spinorSMul_add _ _ _ _))

/-- Gauge transformations carry gauge directions to gauge directions. -/
theorem turnTangent_gaugeDirection (hu0 : ∀ y, u y ≠ 0) (c : BlownUp Y) (f : Y → ℝ) :
    turnTangent he u g (gaugeDirection (e := e) he u c f) =
      gaugeDirection (e := e) he u (c.gauge (e := e) he u g) f := by
  have h := orbitDirection_gaugeField (he := he) (g := g) (x := (c.form, c.spinor)) hu0 f
  exact Prod.ext rfl (Prod.ext rfl (congrArg Prod.snd h).symm)

/-- The velocity of a gauge transform of a path. -/
theorem tangentTimeDeriv_gauge (hu0 : ∀ y, u y ≠ 0) (hg : g ∈ gaugeGroup Y) (γ : ℝ → BlownUp Y)
    (t : ℝ) : tangentTimeDeriv (coordinates fun t => (γ t).gauge (e := e) he u g) t =
      turnTangent he u g (tangentTimeDeriv (coordinates γ) t) := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl (funext fun y => ?_))
  · exact deriv_sub_const _
  · exact deriv_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y))
      (norm_ne_zero_iff.1 (by simp [hg.2 y])) _ _

section Gradient

variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y] {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hg : g ∈ gaugeGroup Y)

include hu hu0 hq hg

/-- The spinor part of the gradient on the blow-up is gauge equivariant. -/
theorem spinorGradient_gauge {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) (y : Y) :
    spinorGradient he u q (c.gauge (e := e) he u g) y =
      spinorSMul (direction he u y) (g y) (spinorGradient he u q c y) := by
  by_cases hr : c.radius = 0
  · have h1 (c : BlownUp Y) (hr : c.radius = 0) : c = ⟨c.form, 0, c.spinor⟩ :=
      BlownUp.ext rfl hr rfl
    rw [h1 (c.gauge (e := e) he u g) hr, h1 c hr, spinorGradient_reducible,
      spinorGradient_reducible]
    exact congrFun (reducibleDirac_gaugeField hu hu0 hq hc.1 hc.2 hg) y
  · have hn := contMDiff_direction he u hu hu0
    have h1 := gradient_gaugeField hq hu0 hn hg (x := c.blowDown)
      ⟨hc.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩
    rw [← blowDown_gauge] at h1
    have h2 : (gradient he u q (c.gauge (e := e) he u g).blowDown).2 y =
        spinorSMul (direction he u y) (g y) ((gradient he u q c.blowDown).2 y) :=
      congrFun (congrArg Prod.snd h1) y
    rw [gradient_blowDown_snd (c := c.gauge (e := e) he u g) hr
      (isSmoothField_gaugeField hn hg hc).2, gradient_blowDown_snd hr hc.2, spinorSMul_smul] at h2
    exact smul_right_injective _ hr h2

/-- The number `Λ` is gauge invariant. -/
theorem rate_gauge {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) :
    rate he u q (c.gauge (e := e) he u g) = rate he u q c := by
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  beta_reduce
  rw [spinorGradient_gauge hu hu0 hq hg hc]
  exact inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (hg.2 y) _ _

/-- **The gradient on the blow-up is gauge equivariant.** -/
theorem blownGradient_gauge {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) :
    blownGradient he u q (c.gauge (e := e) he u g) =
      turnTangent he u g (blownGradient he u q c) := by
  have h1 := gradient_gaugeField hq hu0 (contMDiff_direction he u hu hu0) hg (x := c.blowDown)
    ⟨hc.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩
  rw [← blowDown_gauge] at h1
  refine Prod.ext ((congrArg Prod.fst h1).trans rfl) (Prod.ext ?_ (funext fun y => ?_))
  · exact congrArg (· * c.radius) (rate_gauge hu hu0 hq hg hc)
  · have h2 (r : ℝ) (n : Fin 3 → ℝ) (z : ℂ) (a b : ℍ[ℝ]) :
        spinorSMul n z (a - r • b) = spinorSMul n z a - r • spinorSMul n z b := by
      rw [← spinorSMul_smul, spinorSMul, spinorSMul, spinorSMul, sub_mul]
    simp only [blownGradient, turnTangent, h2, spinorGradient_gauge hu hu0 hq hg hc,
      rate_gauge hu hu0 hq hg hc]
    rfl

/-- **The derivative of the gradient on the blow-up is gauge equivariant.** -/
theorem hessian_gauge {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) {v : Tangent Y}
    (hv : IsSmoothField (v.1, v.2.2)) :
    hessian he u q (c.gauge (e := e) he u g) (turnTangent he u g v) =
      turnTangent he u g (hessian he u q c v) := by
  have h1 (s : ℝ) : blownGradient he u q ((c.gauge (e := e) he u g).move s (turnTangent he u g v)) =
      turnTangent he u g (blownGradient he u q (c.move s v)) := by
    rw [← gauge_move]
    exact blownGradient_gauge hu hu0 hq hg (isSmoothField_add_smul hc hv s)
  simp only [hessian, h1]
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  exact deriv_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y))
    (norm_ne_zero_iff.1 (by simp [hg.2 y])) _ _

/-- **The linearised flow equation is gauge equivariant.** -/
theorem linearisedFlow_gauge {γ : ℝ → BlownUp Y} {v : ℝ → Tangent Y} {t : ℝ}
    (hγ : IsSmoothField ((γ t).form, (γ t).spinor)) (hv : IsSmoothField ((v t).1, (v t).2.2)) :
    linearisedFlow he u q (fun t => (γ t).gauge (e := e) he u g)
      (fun t => turnTangent he u g (v t)) t = turnTangent he u g (linearisedFlow he u q γ v t) := by
  rw [linearisedFlow, hessian_gauge hu hu0 hq hg hγ hv, linearisedFlow, turnTangent_add]
  refine congrArg (· + _) (Prod.ext rfl (Prod.ext rfl (funext fun y => ?_)))
  exact deriv_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y))
    (norm_ne_zero_iff.1 (by simp [hg.2 y])) _ _

end Gradient

/-- Points of the blow-up have one limit. -/
theorem TendsToPoint.unique {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {l : Filter ℝ} [l.NeBot] {γ : ℝ → BlownUp Y} {c c' : BlownUp Y} (h : TendsToPoint e l γ c)
    (h' : TendsToPoint e l γ c') : c = c' :=
  BlownUp.ext
    (funext fun y => tendsto_nhds_unique (tendsto_of_tendsSmoothly h.1 y)
      (tendsto_of_tendsSmoothly h'.1 y)) (tendsto_nhds_unique h.2.1 h'.2.1)
    (funext fun y => tendsto_nhds_unique (tendsto_of_tendsSmoothly h.2.2 y)
      (tendsto_of_tendsSmoothly h'.2.2 y))

section Paths

variable [CompactSpace Y] (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hg : g ∈ gaugeGroup Y) {l : Filter ℝ} {γ : ℝ → BlownUp Y} {c : BlownUp Y}

include hn hg

/-- Gauge transformations preserve convergence on the blow-up. -/
theorem TendsToPoint.gauge (hγ : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor))
    (hc : IsSmoothField (c.form, c.spinor)) (h : TendsToPoint e l γ c) :
    TendsToPoint e l (fun t => (γ t).gauge (e := e) he u g) (c.gauge (e := e) he u g) :=
  have h1 := TendsToField.gaugeField hn hg hγ hc ⟨h.1, h.2.2⟩
  ⟨h1.1, h.2.1, h1.2⟩

/-- Gauge transformations preserve convergence of variations. -/
theorem TendsToTangent.turn {v : ℝ → Tangent Y} {w : Tangent Y}
    (hv : ∀ t, IsSmoothField ((v t).1, (v t).2.2)) (hw : IsSmoothField (w.1, w.2.2))
    (h : TendsToTangent e l v w) :
    TendsToTangent e l (fun t => turnTangent he u g (v t)) (turnTangent he u g w) :=
  ⟨h.1, h.2.1, (TendsToField.gaugeField hn hg hv hw ⟨h.1, h.2.2⟩).2⟩

variable [MeasurableSpace Y] [BorelSpace Y] (hu0 : ∀ x, u x ≠ 0)

include hu0

omit [CompactSpace Y] in
/-- Gauge transforms of configurations. -/
theorem IsConfiguration.gauge (hc : IsConfiguration e c) :
    IsConfiguration e (c.gauge (e := e) he u g) := by
  refine ⟨isSmoothField_gaugeField hn hg hc.1, hc.2.1, Eq.trans ?_ hc.2.2⟩
  refine integral_congr_ae (ae_of_all _ fun y => congrArg (· ^ 2) ?_)
  exact SeibergWitten.norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (hg.2 y) _

omit [CompactSpace Y] in
/-- Gauge transforms of paths of tangent vectors. -/
theorem IsTangentAlong.gauge {v : ℝ → Tangent Y} (hv : IsTangentAlong e γ v) :
    IsTangentAlong e (fun t => (γ t).gauge (e := e) he u g) fun t => turnTangent he u g (v t) := by
  refine ⟨⟨isSmoothFamily_turnField hn hg hv.1.1, hv.1.2⟩, fun t =>
    ⟨isSmoothField_turnField hn hg (hv.2 t).1, Eq.trans ?_ (hv.2 t).2⟩⟩
  exact integral_congr_ae (ae_of_all _ fun y =>
    inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (hg.2 y) _ _)

end Paths

section Trajectories

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}

include hu hu0 hq

/-- Gauge transforms of critical points represent the same class. -/
theorem CriticalClass.IsRepresentedBy.gauge (hg : g ∈ gaugeGroup Y) {c : BlownUp Y}
    (h : a.IsRepresentedBy he u q c) : a.IsRepresentedBy he u q (c.gauge (e := e) he u g) := by
  obtain ⟨hc, rfl⟩ := h
  have h1 : IsCriticalPoint he u q (c.gauge (e := e) he u g) := by
    refine ⟨hc.1.gauge (contMDiff_direction he u hu hu0) hg hu0, ?_⟩
    rw [blownGradient_gauge hu hu0 hq hg hc.1.1, hc.2]
    exact Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [turnTangent, spinorSMul]))
  exact ⟨h1, (Quot.sound ⟨g, hg, rfl⟩).symm⟩

/-- **Gauge transforms of trajectories are trajectories.** -/
theorem IsTrajectory.gauge (hg : g ∈ gaugeGroup Y) (h : IsTrajectory he u q a b γ) :
    IsTrajectory he u q a b fun t => (γ t).gauge (e := e) he u g := by
  have hn := contMDiff_direction he u hu hu0
  have hs (t : ℝ) := (h.2.1 t).1
  have h1 : IsSmoothFamily fun t => gaugeField he u g ((γ t).form, (γ t).spinor) :=
    isSmoothFamily_gaugeField he hu hu0 h.1.1 (G := fun _ => g) (hg.1.comp contMDiff_snd)
      fun _ => hg.2
  refine ⟨⟨h1, h.1.2⟩, fun t => (h.2.1 t).gauge hn hg hu0, fun t => ?_, ?_, ?_⟩
  · rw [blownGradient_gauge hu hu0 hq hg (hs t)]
    rw [tangentTimeDeriv_gauge hu0 hg, h.2.2.1 t]
    exact Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [turnTangent, spinorSMul]))
  · obtain ⟨c, hc, h2⟩ := h.2.2.2.1
    exact ⟨_, hc.gauge hu hu0 hq hg, h2.gauge hn hg hs hc.1.1.1⟩
  · obtain ⟨c, hc, h2⟩ := h.2.2.2.2
    exact ⟨_, hc.gauge hu hu0 hq hg, h2.gauge hn hg hs hc.1.1.1⟩

/-- **The distance from the boundary** is positive along a trajectory if it is so at one time. -/
theorem IsTrajectory.radius_pos (h : IsTrajectory he u q a b γ) {t₀ : ℝ}
    (h0 : 0 < (γ t₀).radius) (t : ℝ) : 0 < (γ t).radius := by
  obtain ⟨c, hc, h1⟩ := h.2.2.2.1
  obtain ⟨c', hc', h2⟩ := h.2.2.2.2
  have h3 := isFlowLine_blowDown hu hu0 hq h hc.1.1 hc'.1.1 h1 h2
  refine (h.2.1 t).2.1.lt_of_ne' fun hr => h0.ne' ?_
  have h4 := spinor_eq_zero_of_flow he hu hu0 hq h3.smooth h3.flow (t₀ := t)
    (by simp [BlownUp.blowDown, hr]) t₀
  exact (smul_eq_zero.1 h4).resolve_right (spinor_ne_zero (h.2.1 t₀))

omit [T2Space Y] hq in
/-- **Gauge transforms of decaying variations decay.** -/
theorem IsDecaying.gauge (hg : g ∈ gaugeGroup Y) (h : IsTrajectory he u q a b γ)
    {v : ℝ → Tangent Y} (hv : IsDecaying he u γ v) :
    IsDecaying he u (fun t => (γ t).gauge (e := e) he u g) fun t => turnTangent he u g (v t) := by
  have hn := contMDiff_direction he u hu hu0
  have hs (t : ℝ) := (h.2.1 t).1
  have key {l : Filter ℝ} [l.NeBot] {c₀ : BlownUp Y} (hc₀ : IsConfiguration e c₀)
      (h₀ : TendsToPoint e l γ c₀)
      (h1 : ∃ c w, TendsToPoint e l γ c ∧ IsOrbitTangent he u c w ∧ TendsToTangent e l v w) :
      ∃ c w, TendsToPoint e l (fun t => (γ t).gauge (e := e) he u g) c ∧
        IsOrbitTangent he u c w ∧ TendsToTangent e l (fun t => turnTangent he u g (v t)) w := by
    obtain ⟨c, w, h1, ⟨f, hf, rfl⟩, h2⟩ := h1
    obtain rfl := h1.unique h₀
    exact ⟨_, _, h1.gauge hn hg hs hc₀.1, ⟨f, hf, turnTangent_gaugeDirection hu0 c f⟩,
      h2.turn hn hg (fun t => (hv.1.2 t).1) (isSmoothField_gaugeDirection he hn hc₀.1 hf)⟩
  obtain ⟨c, hc, h1⟩ := h.2.2.2.1
  obtain ⟨c', hc', h2⟩ := h.2.2.2.2
  exact ⟨hv.1.gauge hn hg hu0, key hc.1.1 h1 hv.2.1, key hc'.1.1 h2 hv.2.2⟩

end Trajectories

end MonopoleFloer
