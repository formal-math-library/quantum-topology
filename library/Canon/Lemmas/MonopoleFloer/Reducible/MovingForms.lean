/-
Rigid trajectories in the boundary of the blow-up are determined by their one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Push.PathProducts
import Canon.Lemmas.MonopoleFloer.Push.UniqueLimits
import Canon.Lemmas.MonopoleFloer.Signs.KernelBasis

/-!
# The one-forms of rigid reducible trajectories

Let two trajectories in the boundary of the blow-up run over the same one-forms and between the same
classes.  The spinors of the second one, multiplied by a positive function of time, solve the linear
equation of the Dirac operator along the first one.  So they are variations of the first one in the
boundary, and so are their multiples by the imaginary unit.  If the moduli space of reducible
trajectories has dimension one at the first one, a combination of the two is an infinitesimal gauge
transformation, and the trajectories are gauge equivalent.  This holds for the translates of a
trajectory whose one-form rests, which is thus constant up to gauge.

## Main results

* `MonopoleFloer.HasReducibleDimension.mem_gaugeOrbit`: **a rigid trajectory in the boundary is
  determined by its one-forms**.
* `MonopoleFloer.HasReducibleDimension.exists_form_ne`: the one-forms move.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

/-- A function converges if its derivative, multiplied by a function which tends to one, is
integrable. -/
private theorem exists_tendsto_of_integrableOn {F f p g : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (f t) t)
    (hf : Continuous f) (hp : Tendsto p atTop (𝓝 1)) (hg : IntegrableOn g (Ioi 0))
    (h : ∀ t ≥ 0, |f t * p t| ≤ g t) : ∃ L, Tendsto F atTop (𝓝 L) := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hp.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1))
  refine ⟨_, tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := max a 0) (fun t _ => hF t)
    (((hg.mono_set (Ioi_subset_Ioi (le_max_right a 0))).const_mul 2).mono' hf.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_))⟩
  have h1 : max a 0 < t := ht
  have h2 := h t (le_of_lt ((le_max_right a 0).trans_lt h1))
  have h3 := ha t (le_of_lt ((le_max_left a 0).trans_lt h1))
  rw [abs_mul, abs_of_pos (by linarith : 0 < p t)] at h2
  rw [Real.norm_eq_abs]
  nlinarith [abs_nonneg (f t)]

section Flow

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  {a b : CriticalClass he u q} {γ γ' : ℝ → BlownUp Y}

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Constant gauge transformations do not move the one-form. -/
private theorem form_gauge_const (z : ℂ) (c : BlownUp Y) :
    (c.gauge (e := e) he u fun _ => z).form = c.form :=
  congrArg Prod.fst (gaugeField_const (he := he) (u := u) z (c.form, c.spinor))

omit [CompactSpace Y] in
/-- A number which takes a unit spinor to a unit spinor has norm one. -/
private theorem norm_eq_one_of_spinor_eq (hu0 : ∀ x, u x ≠ 0) {c c' : BlownUp Y}
    (hc : IsConfiguration e c) (hc' : IsConfiguration e c') {z : ℂ}
    (h : c'.spinor = fun y => spinorSMul (direction he u y) z (c.spinor y)) : ‖z‖ = 1 := by
  have h1 := hc'.2.2
  simp only [h, SeibergWitten.Cylinder.norm_spinorSMul_eq
    (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 _)), mul_pow, integral_const_mul, hc.2.2,
    mul_one] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 h1

/-- The velocities of trajectories decay at both ends. -/
private theorem velocity_mem [T2Space Y] [ConnectedSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
    (h : IsTrajectory he u q a b γ) : velocity γ ∈ decayingPaths Y := by
  obtain ⟨c, hc, h₀⟩ := h.2.2.2.1
  obtain ⟨c', hc', h₁⟩ := h.2.2.2.2
  exact velocity_mem_decayingPaths hu hu0 hq h (hN _ hc.1) (hN _ hc'.1) h₀ h₁

section One

variable (hγ : IsTrajectory he u q a b γ) (hr : ∀ t, (γ t).radius = 0)

include hr

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The Dirac operators along a path in the boundary. -/
private theorem spinorGradient_eq_reducibleDirac (t : ℝ) :
    spinorGradient he u q (γ t) = reducibleDirac he u q (γ t).form (γ t).spinor := by
  rw [← spinorGradient_reducible]
  exact congrArg _ (BlownUp.ext rfl (hr t) rfl)

include hγ

omit [CompactSpace Y] in
/-- The velocity of the spinors of a trajectory in the boundary. -/
private theorem velocity_spinor (t : ℝ) : (velocity γ t).2.2 =
    rate he u q (γ t) • (γ t).spinor - reducibleDirac he u q (γ t).form (γ t).spinor := by
  funext y
  simp only [velocity, hγ.2.2.1 t, blownGradient, hr t, spinorGradient_eq_reducibleDirac hr]
  simp

omit [CompactSpace Y] in
/-- The spinors of a trajectory in the boundary move by this velocity. -/
private theorem hasDerivAt_spinor (t : ℝ) (y : Y) : HasDerivAt (fun s => (γ s).spinor y)
    ((velocity γ t).2.2 y) t := by
  refine ((contDiff_of_isSmoothFamily hγ.1.1 y).2.differentiable (by simp) t).hasDerivAt.congr_deriv
    ?_
  have h1 : (tangentTimeDeriv (coordinates γ) t).2.1 = 0 := by
    rw [hγ.2.2.1 t]
    simp [blownGradient, hr t]
  simp only [velocity, h1, zero_smul, add_zero]
  rfl

variable [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- **Solutions of the linear equation of the Dirac operator** along a trajectory in the boundary
solve the linearised equation, if multiples of the spinors of the trajectory are subtracted. -/
private theorem linearisedFlow_sub_smul {W : ℝ → Y → ℍ[ℝ]}
    (hW : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => W p.1 p.2)
    (hd : ∀ t y, HasDerivAt (fun t => W t y)
      (rate he u q (γ t) • W t y - reducibleDirac he u q (γ t).form (W t) y) t) :
    linearisedFlow he u q γ (fun t => (0, 0, W t -
      (∫ y, ⟪(γ t).spinor y, W t y⟫ ∂frameVolume e) • (γ t).spinor)) = 0 := by
  have hc (t : ℝ) := (hγ.2.1 t).1
  have hWt (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (W t) :=
    hW.comp (contMDiff_const.prodMk contMDiff_id)
  have hI {φ ψ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
      (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) : Integrable (fun y => ⟪φ y, ψ y⟫) (frameVolume e) :=
    integrable_frameVolume he (hφ.continuous.inner hψ.continuous)
  have hK (t : ℝ) {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :=
    contMDiff_reducibleDirac hu hu0 hq (hc t).1 hφ
  set s : ℝ → ℝ := fun t => ∫ y, ⟪(γ t).spinor y, W t y⟫ ∂frameVolume e
  have hs (t : ℝ) : HasDerivAt s (2 * (rate he u q (γ t) * s t -
      ∫ y, ⟪reducibleDirac he u q (γ t).form (γ t).spinor y, W t y⟫ ∂frameVolume e)) t := by
    refine (hasDerivAt_integral he (f := fun p : ℝ × Y => ⟪(γ p.1).spinor p.2, W p.1 p.2⟫)
      ((contDiff_inner (𝕜 := ℝ) (E := ℍ[ℝ]) (n := ∞)).contMDiff.comp
        (hγ.1.1.2.prodMk_space hW)) t).congr_deriv ?_
    have h1 (y : Y) : deriv (fun s => ⟪(γ s).spinor y, W s y⟫) t =
        2 * rate he u q (γ t) * ⟪(γ t).spinor y, W t y⟫ -
          (⟪(γ t).spinor y, reducibleDirac he u q (γ t).form (W t) y⟫ +
            ⟪reducibleDirac he u q (γ t).form (γ t).spinor y, W t y⟫) := by
      rw [((hasDerivAt_spinor hγ hr t y).inner ℝ (hd t y)).deriv, velocity_spinor hγ hr]
      simp only [Pi.sub_apply, Pi.smul_apply, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right]
      ring
    simp only [h1]
    have i1 := hI (hc t).2 (hK t (hWt t))
    have i2 := hI (hK t (hc t).2) (hWt t)
    have i3 : Integrable (fun y => ⟪(γ t).spinor y, reducibleDirac he u q (γ t).form (W t) y⟫ +
      ⟪reducibleDirac he u q (γ t).form (γ t).spinor y, W t y⟫) (frameVolume e) := i1.add i2
    rw [integral_sub ((hI (hc t).2 (hWt t)).const_mul _) i3, integral_const_mul,
      integral_add i1 i2, ← integral_inner_reducibleDirac hu hu0 hq (hc t).1 (hc t).2 (hWt t)]
    ring
  funext t
  have hφs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (-s t • (γ t).spinor) :=
    (-s t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hc t).2
  have hη : W t - s t • (γ t).spinor = W t + -s t • (γ t).spinor := by
    rw [neg_smul, sub_eq_add_neg]
  have h2 := hessian_boundary hu hu0 hq (hc t).1 (b := 0) contMDiff_const (hc t).2
    ((hWt t).add hφs) 0
  have h3 : diracVariation he u q (γ t).form 0 (γ t).spinor = 0 :=
    funext fun y => by simp [diracVariation]
  rw [h3, show (⟨(γ t).form, 0, (γ t).spinor⟩ : BlownUp Y) = γ t from
    BlownUp.ext rfl (hr t).symm rfl] at h2
  refine (congrArg (tangentTimeDeriv (fun t => (0, 0, W t - s t • (γ t).spinor)) t + ·)
    ((congrArg (fun η => hessian he u q (γ t) (0, 0, η)) hη).trans h2)).trans ?_
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · have h4 : (![((0 : Y → Fin 3 → ℝ), (0 : Y → ℍ[ℝ]))] : Fin 1 → Field Y) = fun _ => 0 :=
      funext fun i => by
        fin_cases i
        rfl
    refine (congrArg₂ (· + ·) (deriv_const t (0 : ℝ)) ?_).trans (zero_add 0)
    rw [h4]
    simp [fieldDerivative]
  · exact (congrArg₂ (· + ·) (deriv_const t (0 : ℝ)) (mul_zero _)).trans (zero_add 0)
  · have h4 := ((hd t y).sub ((hs t).smul (hasDerivAt_spinor hγ hr t y))).deriv
    refine (congrArg (· + _) h4).trans ?_
    have h5 : ∫ y, ⟪reducibleDirac he u q (γ t).form (γ t).spinor y,
        (W t + -s t • (γ t).spinor) y⟫ ∂frameVolume e =
          ∫ y, ⟪reducibleDirac he u q (γ t).form (γ t).spinor y, W t y⟫ ∂frameVolume e -
            s t * rate he u q (γ t) := by
      have h6 : rate he u q (γ t) = ∫ y, ⟪reducibleDirac he u q (γ t).form (γ t).spinor y,
          (γ t).spinor y⟫ ∂frameVolume e := by
        rw [rate, spinorGradient_eq_reducibleDirac hr]
        simp only [real_inner_comm]
      simp only [Pi.add_apply, Pi.smul_apply, inner_add_right, real_inner_smul_right]
      rw [integral_add (hI (hK t (hc t).2) (hWt t)) ((hI (hK t (hc t).2) (hc t).2).const_mul _),
        integral_const_mul, ← h6, neg_mul, sub_eq_add_neg]
    rw [h5, reducibleDirac_add hu hu0 hq (hc t).1 (hWt t) hφs,
      reducibleDirac_smul hu hu0 hq (hc t).1 (hc t).2, velocity_spinor hγ hr]
    simp only [Pi.zero_apply, inner_zero_right, integral_zero, zero_add, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, Prod.snd_zero]
    module

end One

variable [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hγ : IsTrajectory he u q a b γ) (hr : ∀ t, (γ t).radius = 0)
  (hγ' : IsTrajectory he u q a b γ') (hr' : ∀ t, (γ' t).radius = 0)
  (hff : ∀ t, (γ' t).form = (γ t).form)

include hu hu0 hq hγ hr hγ' hr' hff

/-- The difference of the rates of two trajectories over the same one-forms. -/
private theorem rate_sub_rate_mul (t : ℝ) : (rate he u q (γ t) - rate he u q (γ' t)) *
    ∫ y, ⟪(γ t).spinor y, (γ' t).spinor y⟫ ∂frameVolume e =
      ∫ y, ⟪(velocity γ t).2.2 y, (γ' t).spinor y⟫ ∂frameVolume e -
        ∫ y, ⟪(γ t).spinor y, (velocity γ' t).2.2 y⟫ ∂frameVolume e := by
  have hc := (hγ.2.1 t).1
  have hc' := (hγ'.2.1 t).1
  have h1 := integral_inner_reducibleDirac hu hu0 hq hc.1 hc.2 hc'.2
  have i0 := integrable_frameVolume he (hc.2.continuous.inner hc'.2.continuous)
  have i1 := integrable_frameVolume he
    ((contMDiff_reducibleDirac hu hu0 hq hc.1 hc.2).continuous.inner hc'.2.continuous)
  have i2 := integrable_frameVolume he (hc.2.continuous.inner
    (contMDiff_reducibleDirac hu hu0 hq hc.1 hc'.2).continuous)
  rw [velocity_spinor hγ hr, velocity_spinor hγ' hr', hff t]
  simp only [Pi.sub_apply, Pi.smul_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [integral_sub (i0.const_mul _) i1, integral_sub (i0.const_mul _) i2, integral_const_mul,
    integral_const_mul, h1]
  ring

/-- **The rates of two trajectories** over the same one-forms with the same limit become equal so
fast that the integral of their difference converges. -/
private theorem exists_tendsto_weight {s : ℝ}
    (hs : (fun t => velocity γ (s * t)) ∈ slowPaths Y 0)
    (hs' : (fun t => velocity γ' (s * t)) ∈ slowPaths Y 0)
    (hp : Tendsto (fun t => ∫ y, ⟪(γ (s * t)).spinor y, (γ' (s * t)).spinor y⟫ ∂frameVolume e)
      atTop (𝓝 1)) {F : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (rate he u q (γ t) - rate he u q (γ' t)) t) :
    ∃ L, Tendsto (fun t => F (s * t)) atTop (𝓝 L) := by
  obtain ⟨-, -, ⟨r, hr0, C, hC⟩, -⟩ := hs
  obtain ⟨-, -, ⟨r', hr0', C', hC'⟩, -⟩ := hs'
  obtain ⟨K, hK⟩ := hγ.exists_norm_spinor_le
  obtain ⟨K', hK'⟩ := hγ'.exists_norm_spinor_le
  have : IsFiniteMeasure (frameVolume e) := SeibergWitten.isFiniteMeasure_frameVolume he
  set V := (frameVolume e).real univ
  have hc := ((contDiff_rate hu hu0 hq hγ.1).continuous.sub
    (contDiff_rate hu hu0 hq hγ'.1).continuous).comp (continuous_const_mul s)
  have key {φ ψ : Y → ℍ[ℝ]} {A B : ℝ} (h : ∀ y, ‖φ y‖ ≤ A) (h' : ∀ y, ‖ψ y‖ ≤ B) :
      ‖∫ y, ⟪φ y, ψ y⟫ ∂frameVolume e‖ ≤ |A| * |B| * V :=
    norm_integral_le_of_norm_le_const (.of_forall fun y => (norm_inner_le_norm _ _).trans
      (mul_le_mul ((h y).trans (le_abs_self A)) ((h' y).trans (le_abs_self B)) (norm_nonneg _)
        (abs_nonneg A)))
  refine exists_tendsto_of_integrableOn (F := fun t => F (s * t))
    (f := fun t => (rate he u q (γ (s * t)) - rate he u q (γ' (s * t))) * s)
    (g := fun t => |s| * (|C * Real.exp (-r * t)| * |K'| * V +
      |K| * |C' * Real.exp (-r' * t)| * V))
    (fun t => (hF (s * t)).comp t (by simpa using (hasDerivAt_id t).const_mul s))
    (hc.mul continuous_const) hp ?_ fun t ht => ?_
  · have h1 {r : ℝ} (hr : 0 < r) (C : ℝ) :
        IntegrableOn (fun t => |C * Real.exp (-r * t)|) (Ioi 0) :=
      ((exp_neg_integrableOn_Ioi 0 hr).const_mul C).abs
    exact ((((h1 hr0 C).mul_const _).mul_const _).add
      (((h1 hr0' C').const_mul _).mul_const _)).const_mul _
  · rw [mul_right_comm, mul_comm, abs_mul, rate_sub_rate_mul hu hu0 hq hγ hr hγ' hr' hff]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
      (key (fun y => ?_) (hK' _)) (key (hK _) fun y => ?_))) (abs_nonneg s)
    · exact (le_add_of_nonneg_left (by positivity)).trans (hC t ht y)
    · exact (le_add_of_nonneg_left (by positivity)).trans (hC' t ht y)

/-- The variation of `γ` in the direction of the spinors of `γ'`, multiplied by `exp F`. -/
private def comparison (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (γ γ' : ℝ → BlownUp Y)
    (F : ℝ → ℝ) (t : ℝ) : Tangent Y :=
  (0, 0, Real.exp (F t) • (γ' t).spinor -
    (∫ y, ⟪(γ t).spinor y, (Real.exp (F t) • (γ' t).spinor) y⟫ ∂frameVolume e) • (γ t).spinor)

section Comparison

variable {F : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (rate he u q (γ t) - rate he u q (γ' t)) t)

include hF

omit hr hr' hff in
/-- The weight is smooth. -/
private theorem contDiff_weight : ContDiff ℝ ∞ F := by
  refine contDiff_infty_iff_deriv.2 ⟨fun t => (hF t).differentiableAt, ?_⟩
  rw [show deriv F = _ from funext fun t => (hF t).deriv]
  exact (contDiff_rate hu hu0 hq hγ.1).sub (contDiff_rate hu hu0 hq hγ'.1)

/-- **The comparison of two trajectories** over the same one-forms solves the linearised
equation. -/
private theorem linearisedFlow_comparison : linearisedFlow he u q γ (comparison e γ γ' F) = 0 := by
  have hE := (contDiff_weight hu hu0 hq hγ hγ' hF).exp
  refine linearisedFlow_sub_smul hγ hr hu hu0 hq (W := fun t => Real.exp (F t) • (γ' t).spinor)
    ((hE.contMDiff.comp contMDiff_fst).smul hγ'.1.1.2) fun t y => ?_
  refine ((hF t).exp.smul (hasDerivAt_spinor hγ' hr' t y)).congr_deriv ?_
  rw [velocity_spinor hγ' hr', hff, reducibleDirac_smul hu hu0 hq (hγ.2.1 t).1.1 (hγ'.2.1 t).1.2]
  simp only [Pi.sub_apply, Pi.smul_apply]
  module

end Comparison

section Ends

variable [ConnectedSpace Y] (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)

include hN

variable {F : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (rate he u q (γ t) - rate he u q (γ' t)) t)

include hF

/-- The comparison of two trajectories tends to a gauge direction at an end at which both tend to
the same class. -/
private theorem exists_tendsToTangent {s : ℝ} (hs : s * s = 1) {l : Filter ℝ} [l.NeBot]
    [l.IsCountablyGenerated] (hl : Tendsto (fun t => s * t) atTop l)
    (hl' : Tendsto (fun t => s * t) l atTop)
    (hv : ∀ v ∈ decayingPaths Y, (fun t => v (s * t)) ∈ slowPaths Y 0) {α : CriticalClass he u q}
    (h : ∃ c, α.IsRepresentedBy he u q c ∧ TendsToPoint e l γ c)
    (h' : ∃ c, α.IsRepresentedBy he u q c ∧ TendsToPoint e l γ' c) :
    ∃ c w, TendsToPoint e l γ c ∧ IsOrbitTangent he u c w ∧
      TendsToTangent e l (comparison e γ γ' F) w := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  have hf : c'.form = c.form := funext fun y => tendsto_nhds_unique
    (tendsto_of_tendsSmoothly h'.1 y) (by simpa only [hff] using tendsto_of_tendsSmoothly h.1 y)
  obtain ⟨z, hz⟩ : ∃ z : ℂ, c'.spinor = fun y => spinorSMul (direction he u y) z (c.spinor y) := by
    have h0 : c = ⟨c.form, 0, c.spinor⟩ :=
      BlownUp.ext rfl (tendsto_nhds_unique h.2.1 (by simp [hr])) rfl
    have h0' : c' = ⟨c.form, 0, c'.spinor⟩ :=
      BlownUp.ext hf (tendsto_nhds_unique h'.2.1 (by simp [hr'])) rfl
    have h1 := hc.1
    have h1' := hc'.1
    have h2 := (hc.rate_eq hu hu0 hq hc').2
    rw [h0] at h1 h2
    rw [h0'] at h1' h2
    exact ((isNondegenerate_reducible_iff hu hu0 hq h1).1 (hN _ h1)).2.2 _ h1'.1.1.2
      (by rw [h1'.reducibleDirac_eq, h2])
  have hz1 := norm_eq_one_of_spinor_eq hu0 hc.1.1 hc'.1.1 hz
  have hcs := hc.1.1.1
  have hcs' := hc'.1.1.1
  have hγs (t : ℝ) := (hγ.2.1 t).1
  have hγs' (t : ℝ) := (hγ'.2.1 t).1
  obtain ⟨L, hL⟩ : ∃ L, Tendsto F l (𝓝 L) := by
    have hg := const_mem_gaugeGroup (Y := Y) hz1
    have h1 := hγ.gauge hu hu0 hq hg
    have h2 := h.gauge hn hg hγs hcs
    have h3 := FurtherProofs.MonopoleKnot.tendsto_integral_inner he
      (fun t => (h1.2.1 t).1.2.continuous) (fun t => (hγs' t).2.continuous)
      (hc.gauge hu hu0 hq hg).1.1.1.2.continuous hcs'.2.continuous h2.2.2 h'.2.2
    have h4 : (c.gauge (e := e) he u fun _ => z).spinor = c'.spinor := hz.symm
    simp only [h4, real_inner_self_eq_norm_sq, hc'.1.1.2.2] at h3
    obtain ⟨L, hL⟩ := exists_tendsto_weight hu hu0 hq h1 hr hγ' hr'
      (fun t => (hff t).trans (form_gauge_const z (γ t)).symm) (hv _ (velocity_mem hu hu0 hq hN h1))
      (hv _ (velocity_mem hu hu0 hq hN hγ')) (h3.comp hl) (F := F) fun t => by
        rw [rate_gauge hu hu0 hq hg (hγs t)]
        exact hF t
    refine ⟨L, (hL.comp hl').congr fun t => ?_⟩
    rw [Function.comp_apply, ← mul_assoc, hs, one_mul]
  refine ⟨c, gaugeDirection (e := e) he u c fun _ => Real.exp L * z.im, h,
    ⟨_, contMDiff_const, rfl⟩, ?_⟩
  have hG : gaugeDirection (e := e) he u c (fun _ => Real.exp L * z.im) = (0, 0, fun y =>
      (Real.exp L * z.im) • spinorSMul (direction he u y) Complex.I (c.spinor y)) :=
    Prod.ext (funext fun y => funext fun k => by
      simp [gaugeDirection, FrameHodge.frameDeriv_constant]) rfl
  have hm (r : ℝ) {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (r • φ) := (r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hφ
  have h1 := tendsSmoothly_smul he (fun t => (hγs' t).2) hcs'.2
    ((Real.continuous_exp.tendsto L).comp hL) h'.2.2
  have h2 := FurtherProofs.MonopoleKnot.tendsto_integral_inner he (fun t => (hγs t).2.continuous)
    (fun t => (hm _ (hγs' t).2).continuous) hcs.2.continuous (hm _ hcs'.2).continuous h.2.2 h1
  have h3 : ∫ y, ⟪c.spinor y, (Real.exp L • c'.spinor) y⟫ ∂frameVolume e = Real.exp L * z.re := by
    have h3 (y : Y) : ⟪c.spinor y, (Real.exp L • c'.spinor) y⟫ =
        Real.exp L * z.re * ‖c.spinor y‖ ^ 2 := by
      rw [Pi.smul_apply, congrFun hz y, spinorSMul_re_add_im, real_inner_smul_right,
        inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        FurtherProofs.MonopoleKnot.inner_spinorSMul_I]
      ring
    simp only [h3]
    rw [integral_const_mul, hc.1.1.2.2, mul_one]
  rw [h3] at h2
  have h4 := tendsSmoothly_add he (fun t => hm _ (hγs' t).2) (fun t => hm _ (hγs t).2)
    (hm _ hcs'.2) (hm _ hcs.2) h1 (tendsSmoothly_smul he (fun t => (hγs t).2) hcs.2 h2.neg h.2.2)
  rw [hG]
  refine ⟨fun w ε hε => .of_forall fun t y => by simpa [comparison] using hε, tendsto_const_nhds,
    ?_⟩
  convert h4 using 1
  · funext t
    simp only [comparison, Function.comp_apply, neg_smul, sub_eq_add_neg]
  · funext y
    rw [hz]
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [spinorSMul_re_add_im _ z]
    module

/-- **The comparison decays** modulo gauge. -/
private theorem isDecaying_comparison : IsDecaying he u γ (comparison e γ γ' F) := by
  have hE := (contDiff_weight hu hu0 hq hγ hγ' hF).exp
  have hγs (t : ℝ) := (hγ.2.1 t).1
  have hγs' (t : ℝ) := (hγ'.2.1 t).1
  have hm (r : ℝ) {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (r • φ) := (r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hφ
  have hW : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y =>
      Real.exp (F p.1) • (γ' p.1).spinor p.2 := (hE.contMDiff.comp contMDiff_fst).smul hγ'.1.1.2
  have hs : ContDiff ℝ ∞ fun t =>
      ∫ y, ⟪(γ t).spinor y, (Real.exp (F t) • (γ' t).spinor) y⟫ ∂frameVolume e := by
    have h := contDiff_fieldInner he (z := fun t => ((0, (γ t).spinor) : Field Y))
      (w := fun t => (0, Real.exp (F t) • (γ' t).spinor)) ⟨contMDiff_const, hγ.1.1.2⟩
      ⟨contMDiff_const, hW⟩
    simpa [fieldInner] using h
  refine ⟨⟨⟨⟨contMDiff_const, hW.sub ((hs.contMDiff.comp contMDiff_fst).smul hγ.1.1.2)⟩,
    contDiff_const⟩, fun t => ⟨⟨contMDiff_const, (hm _ (hγs' t).2).sub (hm _ (hγs t).2)⟩, ?_⟩⟩,
    exists_tendsToTangent hu hu0 hq hγ hr hγ' hr' hff hN hF (s := -1) (by norm_num)
      (by simpa using tendsto_neg_atTop_atBot) (by simpa using tendsto_neg_atBot_atTop)
      (fun v hv => ?_) hγ.2.2.2.1 hγ'.2.2.2.1,
    exists_tendsToTangent hu hu0 hq hγ hr hγ' hr' hff hN hF (s := 1) (by norm_num)
      (by simp only [one_mul]; exact tendsto_id) (by simp only [one_mul]; exact tendsto_id)
      (fun v hv => ?_) hγ.2.2.2.2 hγ'.2.2.2.2⟩
  · have i1 := integrable_frameVolume he ((hγs t).2.continuous.inner (hm (Real.exp (F t))
      (hγs' t).2).continuous)
    have i2 := integrable_frameVolume he ((hγs t).2.continuous.inner (hγs t).2.continuous)
    have h1 := (hγ.2.1 t).2.2
    simp only [← real_inner_self_eq_norm_sq] at h1
    simp only [comparison, Pi.sub_apply, inner_sub_right]
    rw [integral_sub i1]
    · simp only [Pi.smul_apply, real_inner_smul_right]
      rw [integral_const_mul _ (fun y => ⟪(γ t).spinor y, (γ t).spinor y⟫), h1, mul_one, sub_self]
    · simpa only [Pi.smul_apply, real_inner_smul_right] using i2.const_mul _
  · simp only [neg_one_mul]
    exact hv.2
  · simp only [one_mul]
    exact hv.1

end Ends

end Flow

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
  (hr : ∀ t, (γ t).radius = 0) (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
  (h1 : HasReducibleDimension he u q γ 1)

include hu hu0 hq hγ hr hN h1

/-- **A rigid trajectory in the boundary** is determined by its one-forms. -/
theorem HasReducibleDimension.mem_gaugeOrbit {γ' : ℝ → BlownUp Y}
    (hγ' : IsTrajectory he u q a b γ') (hr' : ∀ t, (γ' t).radius = 0)
    (hff : ∀ t, (γ' t).form = (γ t).form) : γ' ∈ gaugeOrbit (e := e) he u γ := by
  have hI := const_mem_gaugeGroup (Y := Y) Complex.norm_I
  have hd (y : Y) := SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ t, HasDerivAt F (rate he u q (γ t) - rate he u q (γ' t)) t :=
    ⟨_, fun t => (((contDiff_rate hu hu0 hq hγ.1).continuous.sub
      (contDiff_rate hu hu0 hq hγ'.1).continuous).integral_hasStrictDerivAt 0 t).hasDerivAt⟩
  obtain ⟨v, -, hv⟩ := h1
  have key {δ : ℝ → BlownUp Y} (hδ : IsTrajectory he u q a b δ) (hδr : ∀ t, (δ t).radius = 0)
      (hδf : ∀ t, (δ t).form = (γ t).form)
      (hδF : ∀ t, HasDerivAt F (rate he u q (γ t) - rate he u q (δ t)) t) :
      ∃ (x : ℝ) (f : Y → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
        ∀ t, comparison e γ δ F t = x • v 0 t + gaugeDirection (e := e) he u (γ t) f := by
    obtain ⟨x, ⟨f, hf, hx⟩, -⟩ := hv _ (fun t => rfl)
      (isDecaying_comparison hu hu0 hq hγ hr hδ hδr hδf hN hδF)
      (linearisedFlow_comparison hu hu0 hq hγ hr hδ hδr hδf hδF)
    exact ⟨x 0, f, hf, fun t => by simpa using hx t⟩
  obtain ⟨x, f, hf, hx⟩ := key hγ' hr' hff hF
  obtain ⟨x', f', hf', hx'⟩ := key (hγ'.gauge hu hu0 hq hI) hr' (fun t =>
    (form_gauge_const Complex.I (γ' t)).trans (hff t)) fun t => by
      rw [rate_gauge hu hu0 hq hI (hγ'.2.1 t).1]
      exact hF t
  -- a combination of the two comparisons is an infinitesimal gauge transformation
  obtain ⟨z, hz, g, hg, hzg⟩ : ∃ z : ℂ, z ≠ 0 ∧ ∃ g : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
      ∀ t, z.re • comparison e γ γ' F t + z.im • comparison e γ
        (fun t => (γ' t).gauge (e := e) he u fun _ => Complex.I) F t =
          gaugeDirection (e := e) he u (γ t) g := by
    by_cases h : x = 0
    · exact ⟨1, one_ne_zero, f, hf, fun t => by simp [hx, h]⟩
    · have hs (r : ℝ) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
          ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (r • f) := contMDiff_const.mul hf
      refine ⟨⟨x', -x⟩, fun h' => h (neg_eq_zero.1 (congrArg Complex.im h')), x' • f - x • f',
        (hs _ hf).sub (hs _ hf'), fun t => ?_⟩
      rw [hx, hx', gaugeDirection_sub _ (hs _ hf) (hs _ hf'), gaugeDirection_smul _ _ hf,
        gaugeDirection_smul _ _ hf']
      module
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  have hgc (y : Y) : g y = g y₀ := eq_of_frameDeriv_eq_zero he (hg.mdifferentiable (by simp))
    (fun k y => by
      have h2 := congrFun (congrFun (congrArg Prod.fst (hzg 0)) y) k
      simpa [comparison, gaugeDirection] using h2.symm) y y₀
  have h2 (t : ℝ) : AreGaugeEquivalent (e := e) he u (γ t) (γ' t) := by
    obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂ, ∀ y, spinorSMul (direction he u y) (Real.exp (F t) * z)
        ((γ' t).spinor y) = spinorSMul (direction he u y) ξ ((γ t).spinor y) := by
      have hs (δ : ℝ → BlownUp Y) : ∃ s : ℝ, ∀ y, (comparison e γ δ F t).2.2 y =
          Real.exp (F t) • (δ t).spinor y - s • (γ t).spinor y := ⟨_, fun y => rfl⟩
      obtain ⟨s, hs1⟩ := hs γ'
      obtain ⟨s', hs2⟩ := hs fun t => (γ' t).gauge (e := e) he u fun _ => Complex.I
      refine ⟨⟨z.re * s + z.im * s', g y₀⟩, fun y => ?_⟩
      have h3 := congrFun (congrArg (fun v : Tangent Y => v.2.2) (hzg t)) y
      simp only [gaugeDirection, hgc y, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
        hs1, hs2] at h3
      have h4 : ((γ' t).gauge (e := e) he u fun _ => Complex.I).spinor y =
        spinorSMul (direction he u y) Complex.I ((γ' t).spinor y) := rfl
      rw [h4] at h3
      rw [spinorSMul_re_add_im _ (_ * z), spinorSMul_re_add_im _ ⟨z.re * s + z.im * s', g y₀⟩,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      linear_combination (norm := module) h3
    have hE : (Real.exp (F t) * z : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hz
    have h3 : (γ' t).spinor = fun y => spinorSMul (direction he u y)
        (ξ * (Real.exp (F t) * z)⁻¹) ((γ t).spinor y) := funext fun y => by
      rw [← SeibergWitten.spinorSMul_spinorSMul (hd y), ← hξ,
        SeibergWitten.spinorSMul_spinorSMul (hd y), mul_inv_cancel₀ hE]
      simp [spinorSMul]
    exact ⟨_, const_mem_gaugeGroup (norm_eq_one_of_spinor_eq hu0 (hγ.2.1 t) (hγ'.2.1 t) h3),
      BlownUp.ext ((hff t).trans (form_gauge_const _ (γ t)).symm) ((hr' t).trans (hr t).symm) h3⟩
  borelize Y
  exact SliceDatum.mem_gaugeOrbit_of_forall
    (D := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩) hγ hγ' h2

/-- **The one-forms of rigid trajectories** in the boundary move. -/
theorem HasReducibleDimension.exists_form_ne (hc : ¬ IsConstantModuloGauge (e := e) he u γ) :
    ∃ t, (γ t).form ≠ (γ 0).form := by
  by_contra! h
  refine hc fun t => ?_
  obtain ⟨g, hg, h2⟩ := h1.mem_gaugeOrbit hu hu0 hq hγ hr hN (hγ.comp_add_const t)
    (fun _ => hr _) fun s => (h _).trans (h s).symm
  exact ⟨g, hg, by simpa using congrFun h2 0⟩

end MonopoleFloer
