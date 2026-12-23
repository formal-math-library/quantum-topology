import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc.Circle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Plane curves as curves in the disc

Smoothness and velocity of a plane curve inside the disc, vectors in the charts, and the round
circles about the centre.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon

namespace SmoothDisc

lemma hasDerivAt_planePoint {f g : ℝ → ℝ} {a b x : ℝ} (hf : HasDerivAt f a x)
    (hg : HasDerivAt g b x) :
    HasDerivAt (fun t => planePoint (f t) (g t)) (planePoint a b) x := by
  have h : HasDerivAt (fun t i => ![f t, g t] i) ![a, b] x :=
    hasDerivAt_pi.2 fun i => by fin_cases i <;> assumption
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt x h

lemma clamp_comp_eventuallyEq {X : Type*} [TopologicalSpace X] {γ : X → EuclideanSpace ℝ (Fin 2)}
    {s : Set X} (hb : ∀ u ∈ s, ‖γ u‖ ≤ 1) {t : X} (ht : t ∈ s) (hc : ContinuousWithinAt γ s t) :
    extChartAt (𝓡∂ 2) (clamp (γ t)) ∘ (clamp ∘ γ) =ᶠ[𝓝[s] t]
      chartFun (chartIndex (clamp (γ t))) ∘ γ := by
  have hm : γ t ∈ chartDomain (chartIndex (clamp (γ t))) := by
    simpa [val_clamp (hb t ht)] using mem_chartDomain_chartIndex (clamp (γ t))
  filter_upwards [hc.preimage_mem_nhdsWithin ((isOpen_chartDomain _).mem_nhds hm),
    self_mem_nhdsWithin] with u hu hus
  have he : ((clamp ∘ γ) u).val = γ u := val_clamp (hb u hus)
  exact (coe_extChartAt (he.symm ▸ hu)).trans (congrArg _ he)

/-- A plane curve or family of curves inside the disc is smooth as a map into the disc. -/
lemma contMDiffOn_clamp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {γ : X → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiff ℝ ∞ γ) {s : Set X}
    (hb : ∀ u ∈ s, ‖γ u‖ ≤ 1) : ContMDiffOn 𝓘(ℝ, X) (𝓡∂ 2) ∞ (clamp ∘ γ) s := fun t ht => by
  have hc : ContinuousWithinAt (clamp ∘ γ) s t :=
    (continuous_clamp.comp hγ.continuous).continuousWithinAt
  refine contMDiffWithinAt_iff_target.2 ⟨hc, ?_⟩
  have hm : γ t ∈ chartDomain (chartIndex (clamp (γ t))) := by
    simpa [val_clamp (hb t ht)] using mem_chartDomain_chartIndex (clamp (γ t))
  have h : ContDiffAt ℝ ∞ (chartFun (chartIndex (clamp (γ t)))) (γ t) := by
    simpa only [val_clamp (hb t ht)] using
      contDiffAt_chartFun (n := ∞) (mem_chartDomain_chartIndex (clamp (γ t)))
  refine (h.comp_contDiffWithinAt t hγ.contDiffAt.contDiffWithinAt).contMDiffWithinAt
    |>.congr_of_eventuallyEq (clamp_comp_eventuallyEq hb ht hγ.continuous.continuousWithinAt) ?_
  exact (clamp_comp_eventuallyEq hb ht hγ.continuous.continuousWithinAt).self_of_nhdsWithin ht

/-- The velocity of a plane curve inside the disc is read through the derivative of the chart. -/
lemma mfderivWithin_clamp {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiff ℝ ∞ γ) {s : Set ℝ}
    (hb : ∀ u ∈ s, ‖γ u‖ ≤ 1) {t : ℝ} (ht : t ∈ s) (hu : UniqueDiffWithinAt ℝ s t) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (clamp ∘ γ) s t (1 : ℝ) =
      chartJac (clamp (γ t)) (deriv γ t) := by
  set z := clamp (γ t) with hzdef
  have hz : z.val = γ t := val_clamp (hb t ht)
  have hd : DifferentiableAt ℝ (chartFun (chartIndex z)) z.val :=
    (hasUnitJacobian_chartFun (mem_chartDomain_chartIndex _)).1
  have h : HasFDerivAt (chartFun (chartIndex z)) (chartJac z) (γ t) := hz ▸ hd.hasFDerivAt
  have hcomp := (h.comp_hasDerivAt t (hγ.differentiable (by simp) t).hasDerivAt).hasDerivWithinAt
    (s := s)
  have heq := clamp_comp_eventuallyEq hb ht hγ.continuous.continuousWithinAt
  have hw : HasDerivWithinAt (extChartAt (𝓡∂ 2) z ∘ (clamp ∘ γ))
      (chartJac z (deriv γ t)) s t :=
    hcomp.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin ht)
  have hm : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (clamp ∘ γ) s t
      (ContinuousLinearMap.toSpanSingleton ℝ (chartJac z (deriv γ t))) := by
    refine ⟨(continuous_clamp.comp hγ.continuous).continuousWithinAt, ?_⟩
    have h' := hw.hasFDerivWithinAt
    simp [writtenInExtChartAt, Function.comp_def, hzdef, chartAt_self_eq] at h' ⊢
    exact h'
  rw [hm.mfderivWithin hu.uniqueMDiffWithinAt]
  exact one_smul ℝ (chartJac z (deriv γ t))

/-- The determinant of two chart vectors decides linear independence. -/
lemma linearIndependent_of_cross {v w : EuclideanSpace ℝ (Fin 2)} (h : cross v w ≠ 0) :
    LinearIndependent ℝ ![v, w] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h0 : a * v 0 + b * w 0 = 0 := by simpa using congrArg (fun u => u 0) hab
  have h1 : a * v 1 + b * w 1 = 0 := by simpa using congrArg (fun u => u 1) hab
  constructor
  · refine (mul_eq_zero.1 (show a * cross v w = 0 by unfold cross; linear_combination w 1 * h0 - w 0 * h1)).resolve_right h
  · refine (mul_eq_zero.1 (show b * cross v w = 0 by unfold cross; linear_combination v 0 * h1 - v 1 * h0)).resolve_right h

/-- At a boundary point the chart sends a vector that is not tangent to the circle off the axis. -/
lemma chartJac_zero_ne {z : SmoothDisc} (hz : ‖z.val‖ = 1) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : z.val 0 * v 0 + z.val 1 * v 1 ≠ 0) : chartJac z v 0 ≠ 0 := by
  set a := z.val 0
  set b := z.val 1
  have hab : a ^ 2 + b ^ 2 = 1 := by
    rw [← norm_sq_plane, hz]; norm_num
  set c : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ =>
    planePoint (a * Real.cos θ - b * Real.sin θ) (b * Real.cos θ + a * Real.sin θ)
  have hc0 : c 0 = z.val := plane_ext (by simp [c, a]) (by simp [c, b])
  have hcd : HasDerivAt c (planePoint (-b) a) 0 := by
    have h0 : HasDerivAt (fun θ => a * Real.cos θ - b * Real.sin θ) (-b) 0 := by
      simpa using ((Real.hasDerivAt_cos 0).const_mul a).fun_sub ((Real.hasDerivAt_sin 0).const_mul b)
    have h1 : HasDerivAt (fun θ => b * Real.cos θ + a * Real.sin θ) a 0 := by
      simpa using ((Real.hasDerivAt_cos 0).const_mul b).fun_add ((Real.hasDerivAt_sin 0).const_mul a)
    exact hasDerivAt_planePoint h0 h1
  have hdom : z.val ∈ chartDomain (chartIndex z) := mem_chartDomain_chartIndex z
  have hd : HasFDerivAt (chartFun (chartIndex z)) (chartJac z) (c 0) :=
    hc0.symm ▸ (hasUnitJacobian_chartFun hdom).1.hasFDerivAt
  have hcomp : HasDerivAt (fun θ => chartFun (chartIndex z) (c θ) 0)
      (chartJac z (planePoint (-b) a) 0) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0
      (hd.comp_hasDerivAt 0 hcd)
  have hzero : (fun θ => chartFun (chartIndex z) (c θ) 0) =ᶠ[𝓝 0] fun _ => 0 := by
    have hcn : ∀ θ, ‖c θ‖ = 1 := fun θ => by
      refine (sq_eq_sq₀ (norm_nonneg _) one_pos.le).1 ?_
      rw [norm_sq_plane, one_pow]
      simp [c]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    filter_upwards [hcd.continuousAt.preimage_mem_nhds
      ((isOpen_chartDomain _).mem_nhds (hc0.symm ▸ hdom))] with θ hθ
    have hsome : ∃ k, chartIndex z = some k := by
      rcases hi : chartIndex z with _ | k
      · rw [hi] at hdom; exact absurd hz (ne_of_lt hdom)
      · exact ⟨k, rfl⟩
    obtain ⟨k, hk⟩ := hsome
    rw [Set.mem_preimage, hk] at hθ
    rw [hk]
    have hn := norm_sq_plane (planeTurn (turnCos k) (turnSin k) (c θ))
    rw [norm_planeTurn, hcn] at hn
    have hpos : 0 < planeTurn (turnCos k) (turnSin k) (c θ) 0 := hθ
    show √(1 - _) - _ = 0
    rw [show 1 - planeTurn (turnCos k) (turnSin k) (c θ) 1 ^ 2 =
      planeTurn (turnCos k) (turnSin k) (c θ) 0 ^ 2 by linarith, Real.sqrt_sq hpos.le, sub_self]
  have ht : chartJac z (planePoint (-b) a) 0 = 0 :=
    hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  intro h0
  have := cross_chartJac z v (planePoint (-b) a)
  simp [cross, h0, ht] at this
  exact hv (by linear_combination -this)

lemma chartJac_injective (z : SmoothDisc) : Function.Injective (chartJac z) := fun v w h => by
  have hc : ∀ u, cross v u = cross w u := fun u => by
    rw [← cross_chartJac z, h, cross_chartJac]
  have h0 := hc (planePoint 0 1)
  have h1 := hc (planePoint 1 0)
  simp [cross] at h0 h1
  exact plane_ext h0 h1

end SmoothDisc

namespace discSurface

open SmoothDisc

/-- The circle of radius `r` about the origin. -/
def circleCurve (r t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planePoint (r * Real.cos (2 * Real.pi * t)) (r * Real.sin (2 * Real.pi * t))

lemma contDiff_planePoint {f g : ℝ → ℝ} {m : ℕ∞ω} (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m fun t => planePoint (f t) (g t) :=
  contDiff_iff_contDiffAt.2 fun _ => contDiffAt_planePoint hf.contDiffAt hg.contDiffAt

lemma norm_planePoint_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : ‖planePoint a b‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) one_pos.le).1 (by rw [norm_sq_plane, one_pow]; simpa using h)

lemma norm_planePoint_lt_one {a b : ℝ} (h : a ^ 2 + b ^ 2 < 1) : ‖planePoint a b‖ < 1 :=
  lt_of_pow_lt_pow_left₀ 2 one_pos.le (by rw [norm_sq_plane, one_pow]; simpa using h)

lemma planePoint_eq_zero {a b : ℝ} : planePoint a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h; exact ⟨by simpa using congrArg (fun v => v 0) h, by simpa using congrArg (fun v => v 1) h⟩
  · rintro ⟨rfl, rfl⟩; exact plane_ext (by simp) (by simp)

lemma hasDerivAt_circleCurve (r t : ℝ) : HasDerivAt (circleCurve r)
    (planePoint (r * (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)))
      (r * (Real.cos (2 * Real.pi * t) * (2 * Real.pi)))) t := by
  have h : HasDerivAt (fun u => 2 * Real.pi * u) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  exact hasDerivAt_planePoint (h.cos.const_mul r) (h.sin.const_mul r)

lemma norm_circleCurve {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖circleCurve r t‖ = r := by
  refine (sq_eq_sq₀ (norm_nonneg _) hr).1 ?_
  rw [norm_sq_plane]
  simp [circleCurve]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t)

lemma circleCurve_eq_iff {r s t : ℝ} (hr : r ≠ 0) :
    circleCurve r s = circleCurve r t ↔ ∃ k : ℤ, t = s + k := by
  have hpi := Real.pi_pos
  constructor
  · intro h
    have h0 : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t) := by
      simpa [circleCurve, hr] using congrArg (fun v => v 0) h
    have h1 : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) := by
      simpa [circleCurve, hr] using congrArg (fun v => v 1) h
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj h0.symm h1.symm)
    refine ⟨k, ?_⟩
    have h2 : (2 * Real.pi) * (t - s) = (2 * Real.pi) * k := by linear_combination hk
    linear_combination mul_left_cancel₀ (by positivity) h2
  · rintro ⟨k, rfl⟩
    simp only [circleCurve]
    rw [show 2 * Real.pi * (s + k) = 2 * Real.pi * s + k * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma circleCurve_surjective {r : ℝ} (hr : 0 < r) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ = r) : ∃ t, circleCurve r t = v := by
  obtain ⟨θ, hc, hs⟩ : ∃ θ : ℝ, v 0 = r * Real.cos θ ∧ v 1 = r * Real.sin θ := by
    have h2 := norm_sq_plane v
    rw [hv] at h2
    set z : ℂ := ⟨v 0, v 1⟩
    have hz : ‖z‖ = r := by
      refine (sq_eq_sq₀ (norm_nonneg _) hr.le).1 ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [z]; linarith
    exact ⟨z.arg, by rw [← hz, Complex.norm_mul_cos_arg], by rw [← hz, Complex.norm_mul_sin_arg]⟩
  refine ⟨θ / (2 * Real.pi), ?_⟩
  have : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
  exact plane_ext (by simp [circleCurve, this, hc]) (by simp [circleCurve, this, hs])

end discSurface

end Canon

end
