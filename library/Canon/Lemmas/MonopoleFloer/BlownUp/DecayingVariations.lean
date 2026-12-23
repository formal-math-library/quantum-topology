/-
Sums of solutions of the linearised flow equation on the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.LinearisedFlow

/-!
# Decaying variations along trajectories on the blow-up

The linearised flow equation on the blow-up is additive in the smooth paths of variations, and sums
of paths that decay modulo gauge decay.  Infinitesimal gauge transformations which do not depend on
the time are such paths along each trajectory.

## Main results

* `MonopoleFloer.hessian_add`, `MonopoleFloer.linearisedFlow_add`: sums of variations.
* `MonopoleFloer.IsDecaying.add`: sums of decaying paths.
* `MonopoleFloer.IsTrajectory.isDecaying_gaugeDirection`: infinitesimal gauge transformations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul)

noncomputable section

namespace MonopoleFloer

/-- The derivative of a map of two numbers on the diagonal. -/
private theorem deriv_diagonal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℝ × ℝ → V}
    (hF : Differentiable ℝ F) : deriv (fun s => F (s, s)) 0 =
      deriv (fun s => F (s, 0)) 0 + deriv (fun s => F (0, s)) 0 := by
  have h (a b : ℝ → ℝ) {a' b' : ℝ} (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0)
      (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
      deriv (fun s => F (a s, b s)) 0 = fderiv ℝ F (0, 0) (a', b') :=
    ((hF (0, 0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (ha.prodMk hb) (by rw [ha0, hb0])).deriv
  have h1 := h (fun s => s) (fun s => s) (hasDerivAt_id 0) (hasDerivAt_id 0) rfl rfl
  have h2 := h (fun s => s) (fun _ => 0) (hasDerivAt_id 0) (hasDerivAt_const 0 0) rfl rfl
  have h3 := h (fun _ => 0) (fun s => s) (hasDerivAt_const 0 0) (hasDerivAt_id 0) rfl rfl
  rw [h1, h2, h3, ← map_add]
  simp

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- Gauge directions are additive. -/
theorem gaugeDirection_add (c : BlownUp Y) {f f' : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f') : gaugeDirection (e := e) he u c (f + f') =
      gaugeDirection (e := e) he u c f + gaugeDirection (e := e) he u c f' := by
  refine Prod.ext (funext fun y => funext fun k => ?_)
    (Prod.ext (add_zero _).symm (funext fun y => add_smul _ _ _))
  exact (congrArg (-2 * ·) (frameDeriv_fun_add e k (hf.mdifferentiableAt (by simp))
    (hf'.mdifferentiableAt (by simp)))).trans (mul_add _ _ _)

section Decay

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {a b : CriticalClass he u q}
  {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)

include hn hγ

/-- **Sums of paths of variations that decay modulo gauge.** -/
theorem IsDecaying.add {v w : ℝ → Tangent Y} (hv : IsDecaying he u γ v)
    (hw : IsDecaying he u γ w) : IsDecaying he u γ fun t => v t + w t := by
  have key {l : Filter ℝ} [l.NeBot] {c₀ : BlownUp Y} (hc₀ : IsConfiguration e c₀)
      (h₀ : TendsToPoint e l γ c₀)
      (h1 : ∃ c w, TendsToPoint e l γ c ∧ IsOrbitTangent he u c w ∧ TendsToTangent e l v w)
      (h2 : ∃ c v, TendsToPoint e l γ c ∧ IsOrbitTangent he u c v ∧ TendsToTangent e l w v) :
      ∃ c z, TendsToPoint e l γ c ∧ IsOrbitTangent he u c z ∧
        TendsToTangent e l (fun t => v t + w t) z := by
    obtain ⟨c, -, h1, ⟨f, hf, rfl⟩, h3⟩ := h1
    obtain ⟨c', -, h2, ⟨f', hf', rfl⟩, h4⟩ := h2
    obtain rfl := h1.unique h₀
    obtain rfl := h2.unique h1
    have hs := isSmoothField_gaugeDirection he hn hc₀.1 hf
    have hs' := isSmoothField_gaugeDirection he hn hc₀.1 hf'
    refine ⟨_, _, h1, ⟨f + f', hf.add hf', rfl⟩, ?_⟩
    rw [gaugeDirection_add _ hf hf']
    exact ⟨tendsSmoothly_add he (fun t => (hv.1.2 t).1.1) (fun t => (hw.1.2 t).1.1) hs.1 hs'.1
      h3.1 h4.1, h3.2.1.add h4.2.1, tendsSmoothly_add he (fun t => (hv.1.2 t).1.2)
        (fun t => (hw.1.2 t).1.2) hs.2 hs'.2 h3.2.2 h4.2.2⟩
  obtain ⟨c, hc, h1⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h2⟩ := hγ.2.2.2.2
  refine ⟨⟨⟨isSmoothFamily_add hv.1.1.1 hw.1.1.1, hv.1.1.2.add hw.1.1.2⟩, fun t => ?_⟩,
    key hc.1.1 h1 hv.2.1 hw.2.1, key hc'.1.1 h2 hv.2.2 hw.2.2⟩
  have hφ := (hγ.2.1 t).1.2.continuous
  refine ⟨⟨(hv.1.2 t).1.1.add (hw.1.2 t).1.1, (hv.1.2 t).1.2.add (hw.1.2 t).1.2⟩, ?_⟩
  simp only [Prod.snd_add, Pi.add_apply, inner_add_right]
  rw [integral_add (integrable_frameVolume he (hφ.inner (hv.1.2 t).1.2.continuous))
    (integrable_frameVolume he (hφ.inner (hw.1.2 t).1.2.continuous)), (hv.1.2 t).2, (hw.1.2 t).2,
    add_zero]

/-- **Infinitesimal gauge transformations** which do not depend on the time decay modulo gauge. -/
theorem IsTrajectory.isDecaying_gaugeDirection {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    IsDecaying he u γ fun t => gaugeDirection (e := e) he u (γ t) f := by
  have hs (t : ℝ) := (hγ.2.1 t).1
  have hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => f y • spinorSMul (direction he u y) Complex.I 1 :=
    hf.smul (contMDiff_spinorSMul hn contMDiff_const contMDiff_const)
  have hA' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ fun y =>
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (f y • spinorSMul (direction he u y) Complex.I 1) :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contMDiff.comp hA
  have hφ (c : BlownUp Y) : (gaugeDirection (e := e) he u c f).2.2 = fun y =>
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (f y • spinorSMul (direction he u y) Complex.I 1)
        (c.spinor y) := funext fun y => by
    simp [gaugeDirection, spinorSMul]
  have key {l : Filter ℝ} {c : BlownUp Y} (hc : IsConfiguration e c) (h : TendsToPoint e l γ c) :
      ∃ c w, TendsToPoint e l γ c ∧ IsOrbitTangent he u c w ∧
        TendsToTangent e l (fun t => gaugeDirection (e := e) he u (γ t) f) w := by
    refine ⟨c, _, h, ⟨f, hf, rfl⟩, fun w ε hε => .of_forall fun t x => ?_, tendsto_const_nhds, ?_⟩
    · simpa [gaugeDirection] using hε
    · simp only [hφ]
      exact tendsSmoothly_clm_apply he (fun t => (hs t).2) hc.1.2 hA' h.2.2
  obtain ⟨c, hc, h1⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h2⟩ := hγ.2.2.2.2
  refine ⟨⟨⟨⟨?_, ?_⟩, contDiff_const⟩, fun t => ⟨isSmoothField_gaugeDirection he hn (hs t) hf,
    integral_inner_gaugeDirection _ _⟩⟩, key hc.1.1 h1, key hc'.1.1 h2⟩
  · exact (isSmoothField_gaugeDirection he hn (hs 0) hf).1.comp contMDiff_snd
  · simp only [hφ]
    exact (hA'.comp contMDiff_snd).clm_apply hγ.1.1.2

end Decay

section Flow

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- **The derivative of the vector field on the blow-up is additive.** -/
theorem hessian_add {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) {v w : Tangent Y}
    (hv : IsSmoothField (v.1, v.2.2)) (hw : IsSmoothField (w.1, w.2.2)) :
    hessian he u q c (v + w) = hessian he u q c v + hessian he u q c w := by
  let Z (p : ℝ × ℝ) : Field Y := (c.form, c.spinor) + p.1 • (v.1, v.2.2) + p.2 • (w.1, w.2.2)
  have hZ : IsSmoothFamily Z := isSmoothFamily_add (isSmoothFamily_add (isSmoothFamily_const hc)
    (isSmoothFamily_smul (isSmoothFamily_const hv) contDiff_fst))
    (isSmoothFamily_smul (isSmoothFamily_const hw) contDiff_snd)
  let C (p : ℝ × ℝ) : BlownUp Y := ⟨(Z p).1, c.radius + p.1 * v.2.1 + p.2 * w.2.1, (Z p).2⟩
  obtain ⟨hG, hG'⟩ := isSmoothFamily_blownGradient hu hu0 hq hZ
    (r := fun p => c.radius + p.1 * v.2.1 + p.2 * w.2.1) (by fun_prop)
  have e1 (s : ℝ) : C (s, s) = c.move s (v + w) := BlownUp.ext
    (by simp [C, Z, BlownUp.move, add_assoc]) (by simp [C, BlownUp.move, mul_add, add_assoc])
    (by simp [C, Z, BlownUp.move, add_assoc])
  have e2 (s : ℝ) : C (s, 0) = c.move s v :=
    BlownUp.ext (by simp [C, Z, BlownUp.move]) (by simp [C, BlownUp.move])
      (by simp [C, Z, BlownUp.move])
  have e3 (s : ℝ) : C (0, s) = c.move s w :=
    BlownUp.ext (by simp [C, Z, BlownUp.move]) (by simp [C, BlownUp.move])
      (by simp [C, Z, BlownUp.move])
  have hc (y : Y) := contDiff_of_isSmoothFamily hG y
  have key {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : BlownUp Y → V}
      (hf : ContDiff ℝ ∞ fun p => f (C p)) : deriv (fun s => f (c.move s (v + w))) 0 =
        deriv (fun s => f (c.move s v)) 0 + deriv (fun s => f (c.move s w)) 0 := by
    simpa only [e1, e2, e3] using deriv_diagonal (hf.differentiable (by simp))
  exact Prod.ext (funext fun y => funext fun k => key (f := fun c => (blownGradient he u q c).1 y k)
    (contDiff_pi.1 (hc y).1 k)) (Prod.ext (key (f := fun c => (blownGradient he u q c).2.1) hG')
      (funext fun y => key (f := fun c => (blownGradient he u q c).2.2 y) (hc y).2))

/-- **The linearised flow equation is additive.** -/
theorem linearisedFlow_add {γ : ℝ → BlownUp Y}
    (hγ : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor)) {v w : ℝ → Tangent Y}
    (hv : IsSmoothTangentPath v) (hw : IsSmoothTangentPath w) :
    linearisedFlow he u q γ (fun t => v t + w t) =
      linearisedFlow he u q γ v + linearisedFlow he u q γ w := by
  funext t
  have h1 : tangentTimeDeriv (fun t => v t + w t) t =
      tangentTimeDeriv v t + tangentTimeDeriv w t := by
    have h (y : Y) := contDiff_of_isSmoothFamily hv.1 y
    have h' (y : Y) := contDiff_of_isSmoothFamily hw.1 y
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · exact deriv_fun_add ((contDiff_pi.1 (h y).1 k).differentiable (by simp) t)
        ((contDiff_pi.1 (h' y).1 k).differentiable (by simp) t)
    · exact deriv_fun_add (hv.2.differentiable (by simp) t) (hw.2.differentiable (by simp) t)
    · exact deriv_fun_add ((h y).2.differentiable (by simp) t)
        ((h' y).2.differentiable (by simp) t)
  rw [linearisedFlow, h1, hessian_add hu hu0 hq (hγ t) (isSmoothField_slice hv.1 t)
    (isSmoothField_slice hw.1 t), add_add_add_comm]
  rfl

end Flow

end MonopoleFloer
