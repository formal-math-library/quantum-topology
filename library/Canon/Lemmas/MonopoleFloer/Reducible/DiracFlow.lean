/-
Solutions of the linear flow of the Dirac operator of one connection.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.EarlyEnds
import Canon.Lemmas.MonopoleFloer.BlownUp.NearZero
import Canon.Lemmas.MonopoleFloer.Reducible.Eigenbasis
import Canon.Lemmas.MonopoleFloer.Reducible.SpinorPlane

/-!
# The linear flow of the Dirac operator

The spinors of a trajectory in the boundary of the blow-up whose connection does not move solve a
linear equation.  The solutions that have limits at both ends lie in the plane of two eigenvectors,
if the eigenvalues of these are neighbours.

## Main results

* `MonopoleFloer.IsDiracFlow`: the linear equation.
* `MonopoleFloer.IsTrajectory.isDiracFlow`: the spinors of trajectories.
* `MonopoleFloer.IsDiracFlow.exists_eq_spinorSum`: the solutions with limits.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ComplexConjugate
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

/-- The solutions of linear equations with the factors `ρ - k`. -/
theorem eq_exp_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) {x : ℝ → V} {k : ℝ} (hx : ∀ t, HasDerivAt x ((ρ t - k) • x t) t) (t : ℝ) :
    x t = Real.exp ((∫ s in (0 : ℝ)..t, ρ s) - k * t) • x 0 := by
  have h (t : ℝ) : HasDerivAt (fun t => Real.exp (k * t - ∫ s in (0 : ℝ)..t, ρ s) • x t) 0 t := by
    have h1 := ((((hasDerivAt_id t).const_mul k).fun_sub
      (hρ.integral_hasStrictDerivAt 0 t).hasDerivAt).exp).smul (hx t)
    refine h1.congr_deriv ?_
    module
  have h2 := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0
  simp only [mul_zero, intervalIntegral.integral_same, sub_zero, Real.exp_zero, one_smul] at h2
  rw [← h2, smul_smul, ← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero, one_smul]

/-- Solutions with a limit vanish if those with another number have a limit that is not zero. -/
theorem eq_zero_of_tendsto {ρ : ℝ → ℝ} (hρ : Continuous ρ) {x y : ℝ → ℝ} {k l : ℝ}
    (hx : ∀ t, HasDerivAt x ((ρ t - k) • x t) t) (hy : ∀ t, HasDerivAt y ((ρ t - l) • y t) t)
    {F : Filter ℝ} [F.NeBot] (hF : Tendsto (fun t => (l - k) * t) F atBot) {c d : ℝ} (hc : c ≠ 0)
    (hxc : Tendsto x F (𝓝 c)) (hyd : Tendsto y F (𝓝 d)) (t : ℝ) : y t = 0 := by
  have h1 (t : ℝ) : Real.exp ((l - k) * t) * (x 0 * y t) = y 0 * x t := by
    rw [eq_exp_smul hρ hx t, eq_exp_smul hρ hy t, smul_eq_mul, smul_eq_mul]
    have h2 : Real.exp ((∫ s in (0 : ℝ)..t, ρ s) - k * t) =
        Real.exp ((l - k) * t) * Real.exp ((∫ s in (0 : ℝ)..t, ρ s) - l * t) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h2]
    ring
  have h2 := ((Real.tendsto_exp_atBot.comp hF).mul (hyd.const_mul (x 0)))
  rw [zero_mul] at h2
  have h3 := tendsto_nhds_unique (h2.congr h1) (hxc.const_mul (y 0))
  rw [eq_exp_smul hρ hy t, (mul_eq_zero.1 h3.symm).resolve_right hc, smul_zero]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The spinors `x t` solve the equation `x' = ρ x - D x` for the Dirac operator `D` of the
connection `a`. -/
structure IsDiracFlow (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y) (a : Y → Fin 3 → ℝ) (ρ : ℝ → ℝ)
    (x : ℝ → Y → ℍ[ℝ]) : Prop where
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => x p.1 p.2
  flow (t : ℝ) (y : Y) :
    HasDerivAt (fun t => x t y) (ρ t • x t y - reducibleDirac he u q a (x t) y) t

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ} {ρ : ℝ → ℝ}
  {x : ℝ → Y → ℍ[ℝ]}

omit [CompactSpace Y] [T2Space Y] in
/-- **The spinors of a trajectory** in the boundary over one connection. -/
theorem IsTrajectory.isDiracFlow {b c : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q b c γ) (hr : ∀ t, (γ t).radius = 0) (ha : ∀ t, (γ t).form = a) :
    IsDiracFlow he u q a (fun t => rate he u q (γ t)) fun t => (γ t).spinor := by
  refine ⟨hγ.1.1.2, fun t y => ?_⟩
  have h1 : spinorGradient he u q (γ t) = reducibleDirac he u q a (γ t).spinor := by
    rw [← spinorGradient_reducible]
    exact congrArg _ (BlownUp.ext (ha t) (hr t) rfl)
  rw [← h1, ← neg_sub]
  exact ((contDiff_of_isSmoothFamily hγ.1.1 y).2.differentiable (by simp) t).hasDerivAt.congr_deriv
    (congrFun (congrArg (fun v : Tangent Y => v.2.2) (hγ.2.2.1 t)) y)

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- The components of a solution along eigenvectors. -/
theorem IsDiracFlow.hasDerivAt_integral_inner (hx : IsDiracFlow he u q a ρ x) {χ : Y → ℍ[ℝ]}
    (hχ : IsCriticalPoint he u q ⟨a, 0, χ⟩) (t : ℝ) :
    HasDerivAt (fun t => ∫ y, ⟪χ y, x t y⟫ ∂frameVolume e)
      ((ρ t - rate he u q ⟨a, 0, χ⟩) • ∫ y, ⟪χ y, x t y⟫ ∂frameVolume e) t := by
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ := hχ.1.1.2
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := hχ.1.1.1
  have hxt : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (x t) :=
    hx.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  refine (hasDerivAt_integral he (f := fun p : ℝ × Y => ⟪χ p.2, x p.1 p.2⟫)
    ((contDiff_inner (𝕜 := ℝ) (E := ℍ[ℝ]) (n := ∞)).contMDiff.comp
      ((hs.comp contMDiff_snd).prodMk_space hx.smooth)) t).congr_deriv ?_
  have h1 (y : Y) : deriv (fun s => ⟪χ y, x s y⟫) t =
      ρ t * ⟪χ y, x t y⟫ - ⟪χ y, reducibleDirac he u q a (x t) y⟫ := by
    rw [((hasDerivAt_const t (χ y)).inner ℝ (hx.flow t y)).deriv]
    simp [inner_sub_right, real_inner_smul_right]
  have h2 := integral_inner_reducibleDirac hu hu0 hq ha hs hxt
  rw [hχ.reducibleDirac_eq] at h2
  simp only [Pi.smul_apply, real_inner_smul_left, integral_const_mul] at h2
  simp only [h1]
  rw [integral_sub ((integrable_frameVolume he (hs.continuous.inner hxt.continuous)).const_mul _)
    (integrable_frameVolume he (hs.continuous.inner
      (contMDiff_reducibleDirac hu hu0 hq ha hxt).continuous)), integral_const_mul, ← h2,
    smul_eq_mul, sub_mul]

variable {φ ψ : Y → ℍ[ℝ]}

/-- Below a reducible critical point the gradient vanishes. -/
theorem IsCriticalPoint.gradient_eq_zero (hc : IsCriticalPoint he u q ⟨a, 0, φ⟩) :
    gradient he u q (a, 0) = 0 := by
  refine Prod.ext ?_ (gradient_reducible_snd hu hu0 hq hc.1.1.1)
  have h := congrArg Prod.fst hc.2
  simpa [blownGradient, BlownUp.blowDown] using h

/-- The imaginary multiples of eigenvectors. -/
private theorem isCriticalPoint_I (hc : IsCriticalPoint he u q ⟨a, 0, φ⟩) :
    IsCriticalPoint he u q ⟨a, 0, fun y => spinorSMul (direction he u y) Complex.I (φ y)⟩ ∧
      rate he u q ⟨a, 0, fun y => spinorSMul (direction he u y) Complex.I (φ y)⟩ =
        rate he u q ⟨a, 0, φ⟩ := by
  have hg : (fun _ : Y => Complex.I) ∈ gaugeGroup Y := const_mem_gaugeGroup Complex.norm_I
  have h1 : BlownUp.gauge (e := e) he u (fun _ => Complex.I) ⟨a, 0, φ⟩ =
      ⟨a, 0, fun y => spinorSMul (direction he u y) Complex.I (φ y)⟩ :=
    BlownUp.ext (funext fun y => funext fun k => by
      simp [BlownUp.gauge, gaugeField, FrameHodge.frameDeriv_constant]) rfl rfl
  have h2 : CriticalClass.IsRepresentedBy he u q (Quot.mk _ ⟨_, hc⟩) ⟨a, 0, φ⟩ := ⟨hc, rfl⟩
  rw [← h1]
  exact ⟨(h2.gauge hu hu0 hq hg).1, rate_gauge hu hu0 hq hg hc.1.1⟩

/-- Eigenvectors for other eigenvalues are orthogonal to the plane of two eigenvectors. -/
theorem integral_inner_spinorSum_eq_zero (hc : IsCriticalPoint he u q ⟨a, 0, φ⟩)
    (hc' : IsCriticalPoint he u q ⟨a, 0, ψ⟩) {χ : Y → ℍ[ℝ]}
    (hχ : IsCriticalPoint he u q ⟨a, 0, χ⟩)
    (h1 : rate he u q ⟨a, 0, χ⟩ ≠ rate he u q ⟨a, 0, φ⟩)
    (h2 : rate he u q ⟨a, 0, χ⟩ ≠ rate he u q ⟨a, 0, ψ⟩) (w : ℂ × ℂ) :
    ∫ y, ⟪χ y, spinorSum he u φ ψ w y⟫ ∂frameVolume e = 0 := by
  have hs := contMDiff_spinorSum (contMDiff_direction he u hu hu0) hc.1.1.2 hc'.1.1.2
  have hi (z : ℂ × ℂ) : Integrable (fun y => ⟪χ y, spinorSum he u φ ψ z y⟫) (frameVolume e) :=
    integrable_frameVolume he (hχ.1.1.2.continuous.inner (hs z).continuous)
  have h3 (z : ℂ × ℂ) (μ : ℝ) (hz : (rate he u q ⟨a, 0, φ⟩ • z.1, rate he u q ⟨a, 0, ψ⟩ • z.2) =
      μ • z) (hμ : rate he u q ⟨a, 0, χ⟩ ≠ μ) :
        ∫ y, ⟪χ y, spinorSum he u φ ψ z y⟫ ∂frameVolume e = 0 := by
    refine integral_inner_eq_zero_of_ne hu hu0 hq hc.1.1.1 hχ.1.1.2 (hs z) hμ
      hχ.reducibleDirac_eq ?_
    rw [reducibleDirac_spinorSum hu hu0 hq hc hc', hz, map_smul]
  rw [show w = (w.1, 0) + (0, w.2) by simp, map_add]
  simp only [Pi.add_apply, inner_add_right]
  rw [integral_add (hi _) (hi _), h3 _ _ (by simp) h1, h3 _ _ (by simp) h2, add_zero]

/-- **The components of solutions with limits** vanish along the eigenvectors whose eigenvalues are
not between those of the ends of a trajectory. The factor of the equation is the rate of the
trajectory. -/
theorem IsDiracFlow.integral_inner_eq_zero {b c : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hb : b.IsRepresentedBy he u q ⟨a, 0, φ⟩) (hc : c.IsRepresentedBy he u q ⟨a, 0, ψ⟩)
    (hγ : IsTrajectory he u q b c γ) (hr : ∀ t, (γ t).radius = 0) (hf : ∀ t, (γ t).form = a)
    (hx : IsDiracFlow he u q a (fun t => rate he u q (γ t)) x) {χ : Y → ℍ[ℝ]}
    (hχ : IsCriticalPoint he u q ⟨a, 0, χ⟩)
    (h : rate he u q ⟨a, 0, χ⟩ < rate he u q ⟨a, 0, ψ⟩ ∨
      rate he u q ⟨a, 0, φ⟩ < rate he u q ⟨a, 0, χ⟩)
    (hl : (∃ d, Tendsto (fun t => ∫ y, ⟪χ y, x t y⟫ ∂frameVolume e) atBot (𝓝 d)) ∧
      ∃ d, Tendsto (fun t => ∫ y, ⟪χ y, x t y⟫ ∂frameVolume e) atTop (𝓝 d)) (t : ℝ) :
    ∫ y, ⟪χ y, x t y⟫ ∂frameVolume e = 0 := by
  have hρ : Continuous fun t => rate he u q (γ t) := (contDiff_rate hu hu0 hq hγ.1).continuous
  have hS := hγ.isDiracFlow hr hf
  -- the scalar products with the limits of the trajectory
  have href {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated] {p : BlownUp Y}
      (hp : IsConfiguration e p) (h : TendsToPoint e l γ p) : p = ⟨a, 0, p.spinor⟩ ∧
        Tendsto (fun t => ∫ y, ⟪p.spinor y, (γ t).spinor y⟫ ∂frameVolume e) l (𝓝 1) := by
    refine ⟨BlownUp.ext (funext fun y => tendsto_nhds_unique (tendsto_of_tendsSmoothly h.1 y)
      (by simpa only [hf] using tendsto_const_nhds)) (tendsto_nhds_unique h.2.1
        (by simpa only [hr] using tendsto_const_nhds)) rfl, ?_⟩
    have h1 := tendsto_integral_inner he (fun _ => hp.1.2.continuous)
      (fun t => (hγ.2.1 t).1.2.continuous) hp.1.2.continuous hp.1.2.continuous
        (fun w ε hε => .of_forall fun t y => by simpa using hε) h.2.2
    simpa only [real_inner_self_eq_norm_sq, hp.2.2] using h1
  have h3 := hx.hasDerivAt_integral_inner hu hu0 hq hχ
  obtain ⟨⟨d, hd⟩, d', hd'⟩ := hl
  rcases h with h | h
  · obtain ⟨p, hp, h1⟩ := hγ.2.2.2.2
    obtain ⟨e1, l1⟩ := href hp.1.1 h1
    have r1 := (hc.rate_eq hu hu0 hq hp).2
    obtain ⟨k1, -⟩ := hp
    rw [e1] at k1 r1
    exact eq_zero_of_tendsto hρ (hS.hasDerivAt_integral_inner hu hu0 hq k1) h3
      (tendsto_id.const_mul_atTop_of_neg (by rw [r1]; exact sub_neg.2 h)) one_ne_zero l1 hd' t
  · obtain ⟨p, hp, h1⟩ := hγ.2.2.2.1
    obtain ⟨e1, l1⟩ := href hp.1.1 h1
    have r1 := (hb.rate_eq hu hu0 hq hp).2
    obtain ⟨k1, -⟩ := hp
    rw [e1] at k1 r1
    exact eq_zero_of_tendsto hρ (hS.hasDerivAt_integral_inner hu hu0 hq k1) h3
      (tendsto_id.const_mul_atBot (by rw [r1]; exact sub_pos.2 h)) one_ne_zero l1 hd t

variable [ConnectedSpace Y] (hN : IsNondegenerate he u q ⟨a, 0, φ⟩)

include hN

/-- The projection of a spinor to the complex line of an eigenvector. -/
private theorem exists_projection {η : Y → ℍ[ℝ]} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) :
    ∃ z : ℂ, ∀ χ, IsCriticalPoint he u q ⟨a, 0, χ⟩ →
      (rate he u q ⟨a, 0, χ⟩ ≠ rate he u q ⟨a, 0, φ⟩ → ∫ y, ⟪χ y, η y⟫ ∂frameVolume e = 0) →
        ∫ y, ⟪χ y, η y - spinorSMul (direction he u y) z (φ y)⟫ ∂frameVolume e = 0 := by
  obtain ⟨hc, -⟩ := id hN
  have hn := contMDiff_direction he u hu hu0
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := hc.1.1.1
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.2
  have hs (z : ℂ) := contMDiff_spinorSMul hn (contMDiff_const (c := z)) hφ
  have hi {χ ξ : Y → ℍ[ℝ]} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ)
      (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) : Integrable (fun y => ⟪χ y, ξ y⟫) (frameVolume e) :=
    integrable_frameVolume he (hχ.continuous.inner hξ.continuous)
  set r := ∫ y, ⟪φ y, η y⟫ ∂frameVolume e
  set s := ∫ y, ⟪spinorSMul (direction he u y) Complex.I (φ y), η y⟫ ∂frameVolume e
  refine ⟨⟨r, s⟩, fun χ hχ h => ?_⟩
  by_cases e1 : rate he u q ⟨a, 0, χ⟩ = rate he u q ⟨a, 0, φ⟩
  · obtain ⟨ζ, rfl⟩ := ((isNondegenerate_reducible_iff hu hu0 hq hc).1 hN).2.2 χ hχ.1.1.2
      (e1 ▸ hχ.reducibleDirac_eq)
    have h2 (y : Y) : ⟪spinorSMul (direction he u y) ζ (φ y),
        η y - spinorSMul (direction he u y) ⟨r, s⟩ (φ y)⟫ = ζ.re * ⟪φ y, η y⟫ +
          ζ.im * ⟪spinorSMul (direction he u y) Complex.I (φ y), η y⟫ -
            (ζ.re * r + ζ.im * s) * ‖φ y‖ ^ 2 := by
      have h3 := inner_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y))
        Complex.norm_I (φ y) (φ y)
      rw [spinorSMul_re_add_im _ ζ, spinorSMul_re_add_im _ ⟨r, s⟩]
      simp only [inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, h3, inner_spinorSMul_I, real_inner_comm (φ y) (spinorSMul _ _ _),
        real_inner_self_eq_norm_sq]
      ring
    have h3 : Integrable (fun y => ‖φ y‖ ^ 2) (frameVolume e) := by
      simpa only [real_inner_self_eq_norm_sq] using hi hφ hφ
    have h4 : Integrable (fun y => ζ.re * ⟪φ y, η y⟫ +
        ζ.im * ⟪spinorSMul (direction he u y) Complex.I (φ y), η y⟫) (frameVolume e) :=
      ((hi hφ hη).const_mul _).add ((hi (hs _) hη).const_mul _)
    have h5 : ∫ y, ‖φ y‖ ^ 2 ∂frameVolume e = 1 := hc.1.2.2
    simp only [h2]
    rw [integral_sub h4 (h3.const_mul _), integral_add ((hi hφ hη).const_mul _)
      ((hi (hs _) hη).const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, h5,
      mul_one, sub_self]
  · simp only [inner_sub_right]
    rw [integral_sub (hi hχ.1.1.2 hη) (hi hχ.1.1.2 (hs _)), h e1,
      integral_inner_eq_zero_of_ne hu hu0 hq ha hχ.1.1.2 (hs _) e1 hχ.reducibleDirac_eq, sub_zero]
    rw [reducibleDirac_spinorSMul hu hu0 hq ha hφ, hc.reducibleDirac_eq]
    exact funext fun y => SeibergWitten.spinorSMul_smul _ _ _ _

/-- **The complex line of an eigenvector** consists of the spinors which are orthogonal to the
eigenvectors for all other eigenvalues. -/
theorem exists_eq_spinorSMul {η : Y → ℍ[ℝ]} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η)
    (h : ∀ χ, IsCriticalPoint he u q ⟨a, 0, χ⟩ →
      rate he u q ⟨a, 0, χ⟩ ≠ rate he u q ⟨a, 0, φ⟩ → ∫ y, ⟪χ y, η y⟫ ∂frameVolume e = 0) :
    ∃ z : ℂ, η = fun y => spinorSMul (direction he u y) z (φ y) := by
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := hN.1.1.1.1
  obtain ⟨z, hz⟩ := exists_projection hu hu0 hq hN hη
  have : Nonempty Y := inferInstance
  obtain ⟨f, μ, -, -, -, hf, h1, -, h3⟩ := exists_eigenbasis hu hu0 hq ha
  have h4 (k : ℤ) : IsCriticalPoint he u q ⟨a, 0, f k⟩ :=
    (isCriticalPoint_reducible ha (hf k).1 (hN.1.gradient_eq_zero hu hu0 hq)
      (by simpa only [real_inner_self_eq_norm_sq, if_true] using h1 k k) (hf k).2).1
  have h5 (k : ℤ) := (isCriticalPoint_I hu hu0 hq (h4 k)).1
  exact ⟨z, sub_eq_zero.1 (h3 _ (hη.sub (contMDiff_spinorSMul (contMDiff_direction he u hu hu0)
    contMDiff_const hN.1.1.1.2)) fun k => ⟨hz _ (h4 k) (h _ (h4 k)), hz _ (h5 k) (h _ (h5 k))⟩)⟩

variable (hN' : IsNondegenerate he u q ⟨a, 0, ψ⟩)

include hN'

/-- **The plane of two eigenvectors** consists of the spinors which are orthogonal to the
eigenvectors for all other eigenvalues. -/
theorem exists_eq_spinorSum {η : Y → ℍ[ℝ]} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η)
    (h : ∀ χ, IsCriticalPoint he u q ⟨a, 0, χ⟩ →
      rate he u q ⟨a, 0, χ⟩ ≠ rate he u q ⟨a, 0, φ⟩ →
        rate he u q ⟨a, 0, χ⟩ ≠ rate he u q ⟨a, 0, ψ⟩ → ∫ y, ⟪χ y, η y⟫ ∂frameVolume e = 0) :
    ∃ w, η = spinorSum he u φ ψ w := by
  obtain ⟨w, hw⟩ := exists_projection hu hu0 hq hN' hη
  obtain ⟨z, hz⟩ := exists_eq_spinorSMul hu hu0 hq hN (hη.sub (contMDiff_spinorSMul
    (contMDiff_direction he u hu hu0) (contMDiff_const (c := w)) hN'.1.1.1.2)) fun χ hχ e1 =>
      hw χ hχ (h χ hχ e1)
  exact ⟨(z, w), funext fun y => sub_eq_iff_eq_add.1 (congrFun hz y)⟩

variable (hlt : rate he u q ⟨a, 0, ψ⟩ < rate he u q ⟨a, 0, φ⟩)

include hlt

/-- **Solutions with limits at both ends** lie in the plane of two eigenvectors whose eigenvalues
are neighbours. The factor of the equation is the rate of a trajectory between the eigenvectors. -/
theorem IsDiracFlow.exists_eq_spinorSum {b c : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hb : b.IsRepresentedBy he u q ⟨a, 0, φ⟩) (hc : c.IsRepresentedBy he u q ⟨a, 0, ψ⟩)
    (hgap : ∀ χ, IsCriticalPoint he u q ⟨a, 0, χ⟩ →
      rate he u q ⟨a, 0, χ⟩ ≤ rate he u q ⟨a, 0, ψ⟩ ∨ rate he u q ⟨a, 0, φ⟩ ≤ rate he u q ⟨a, 0, χ⟩)
    (hγ : IsTrajectory he u q b c γ) (hr : ∀ t, (γ t).radius = 0) (hf : ∀ t, (γ t).form = a)
    (hx : IsDiracFlow he u q a (fun t => rate he u q (γ t)) x)
    (hl : ∀ χ, IsCriticalPoint he u q ⟨a, 0, χ⟩ → rate he u q ⟨a, 0, χ⟩ ≠ rate he u q ⟨a, 0, φ⟩ →
      rate he u q ⟨a, 0, χ⟩ ≠ rate he u q ⟨a, 0, ψ⟩ →
        (∃ d, Tendsto (fun t => ∫ y, ⟪χ y, x t y⟫ ∂frameVolume e) atBot (𝓝 d)) ∧
          ∃ d, Tendsto (fun t => ∫ y, ⟪χ y, x t y⟫ ∂frameVolume e) atTop (𝓝 d)) :
    ∃ w : ℂ × ℂ, ∀ t, x t = spinorSum he u φ ψ
      (Real.exp ((∫ s in (0 : ℝ)..t, rate he u q (γ s)) - rate he u q ⟨a, 0, φ⟩ * t) • w.1,
        Real.exp ((∫ s in (0 : ℝ)..t, rate he u q (γ s)) - rate he u q ⟨a, 0, ψ⟩ * t) • w.2) := by
  have hρ : Continuous fun t => rate he u q (γ t) := (contDiff_rate hu hu0 hq hγ.1).continuous
  have hxs (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (x t) :=
    hx.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have h2 (t : ℝ) : ∃ w, x t = spinorSum he u φ ψ w := by
    refine MonopoleFloer.exists_eq_spinorSum hu hu0 hq hN hN' (hxs t) fun χ hχ n0 n1 =>
      hx.integral_inner_eq_zero hu hu0 hq hb hc hγ hr hf hχ ?_ (hl χ hχ n0 n1) t
    exact (hgap χ hχ).imp (fun h => h.lt_of_ne n1) fun h => h.lt_of_ne' n0
  choose w hw using h2
  have h3 (z : ℂ × ℂ) (t : ℝ) : (conj z.1 * (w t).1 + conj z.2 * (w t).2).re =
      ∫ y, ⟪spinorSum he u φ ψ z y, x t y⟫ ∂frameVolume e := by
    rw [hw t]
    exact (integral_inner_spinorSum hu hu0 hq hb.1 hc.1 hlt z (w t)).symm
  have h4 {χ : Y → ℍ[ℝ]} (hχ : IsCriticalPoint he u q ⟨a, 0, χ⟩) {z : ℂ × ℂ}
      (hz : spinorSum he u φ ψ z = χ) (t : ℝ) : (conj z.1 * (w t).1 + conj z.2 * (w t).2).re =
        Real.exp ((∫ s in (0 : ℝ)..t, rate he u q (γ s)) - rate he u q ⟨a, 0, χ⟩ * t) *
          (conj z.1 * (w 0).1 + conj z.2 * (w 0).2).re := by
    rw [h3, h3, hz]
    exact eq_exp_smul hρ (hx.hasDerivAt_integral_inner hu hu0 hq hχ) t
  obtain ⟨i0, i1⟩ := isCriticalPoint_I hu hu0 hq hb.1
  obtain ⟨j0, j1⟩ := isCriticalPoint_I hu hu0 hq hc.1
  refine ⟨w 0, fun t => (hw t).trans (congrArg _ (Prod.ext (Complex.ext ?_ ?_)
    (Complex.ext ?_ ?_)))⟩
  · simpa [-Complex.real_smul, Complex.smul_re] using h4 hb.1 (z := (1, 0))
      (funext fun y => by simp [spinorSum_apply, spinorSMul]) t
  · simpa [-Complex.real_smul, Complex.smul_im, i1] using h4 i0 (z := (Complex.I, 0))
      (funext fun y => by simp [spinorSum_apply, spinorSMul]) t
  · simpa [-Complex.real_smul, Complex.smul_re] using h4 hc.1 (z := (0, 1))
      (funext fun y => by simp [spinorSum_apply, spinorSMul]) t
  · simpa [-Complex.real_smul, Complex.smul_im, j1] using h4 j0 (z := (0, Complex.I))
      (funext fun y => by simp [spinorSum_apply, spinorSMul]) t

end MonopoleFloer
