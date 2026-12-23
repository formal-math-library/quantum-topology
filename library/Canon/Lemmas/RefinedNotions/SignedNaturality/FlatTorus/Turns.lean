/-
Simple closed curves on the flat torus do not turn.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.CircleTurning
import Canon.Lemmas.RiemannSurface.AngleTorusSurface

/-!
# Simple closed curves on the flat torus

The chords of a closed curve of the plane modulo a lattice, divided by the time between their ends,
join its velocity to the constant period.  When the curve is simple and its period is not zero,
no chord is zero.  So the velocity has no turns.

## Main results

* `RefinedNotions.SignedNaturality.exists_lift_torus`: a closed curve as one of the plane.
* `RefinedNotions.SignedNaturality.circleTurning_torus`: simple closed curves do not turn.
-/

open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace RefinedNotions.SignedNaturality

variable (c : C(Circle, AngleTorus))

/-- The period of a closed curve. -/
def torusPeriod : ℂ :=
  ⟨Circle.degree ⟨fun t => (c t).1, AngleTorus.continuous_fst.comp c.continuous⟩,
    Circle.degree ⟨fun t => (c t).2, AngleTorus.continuous_snd.comp c.continuous⟩⟩

/-- **A closed curve of the torus** comes from a curve of the plane that moves by the period. -/
theorem exists_lift_torus : ∃ L : C(ℝ, ℂ), (∀ θ, AngleTorus.proj (L θ) = c (Circle.exp θ)) ∧
    ∀ θ, L (θ + 2 * π) - L θ = (2 * π) • torusPeriod c := by
  obtain ⟨F, hF⟩ := Circle.exists_lift
    ⟨fun t => (c t).1, AngleTorus.continuous_fst.comp c.continuous⟩
  obtain ⟨G, hG⟩ := Circle.exists_lift
    ⟨fun t => (c t).2, AngleTorus.continuous_snd.comp c.continuous⟩
  refine ⟨⟨fun θ => ⟨F θ, G θ⟩, ?_⟩, fun θ => Prod.ext (hF θ) (hG θ), fun θ => ?_⟩
  · exact Complex.equivRealProdCLM.symm.continuous.comp (F.continuous.prodMk G.continuous)
  · have h₁ := (Circle.exists_degree _).choose_spec F F.continuous hF θ
    have h₂ := (Circle.exists_degree _).choose_spec G G.continuous hG θ
    refine Complex.ext ?_ ?_
    · rw [Complex.smul_re, smul_eq_mul, mul_comm (2 * π)]
      exact sub_eq_iff_eq_add'.2 h₁
    · rw [Complex.smul_im, smul_eq_mul, mul_comm (2 * π)]
      exact sub_eq_iff_eq_add'.2 h₂

/-- A closed curve without period does not wind along any map to the circle. -/
theorem degree_eq_zero_of_torusPeriod (h : torusPeriod c = 0) (u : C(AngleTorus, Circle)) :
    Circle.degree (u.comp c) = 0 := by
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  simp only [torusPeriod, Complex.zero_re, Complex.zero_im, Int.cast_eq_zero] at h₁ h₂
  obtain ⟨F, hF⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero h₁
  obtain ⟨G, hG⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero h₂
  let L : C(Circle, ℂ) := ⟨fun t => ⟨F t, G t⟩,
    Complex.equivRealProdCLM.symm.continuous.comp (F.continuous.prodMk G.continuous)⟩
  have hL : u.comp c = (u.comp ⟨AngleTorus.proj, AngleTorus.continuous_proj⟩).comp L := by
    ext t
    exact congrArg (fun p => (u p : ℂ)) (Prod.ext (hF t) (hG t))
  rw [hL, Circle.degree_eq_zero_iff_nullhomotopic]
  exact ((id_nullhomotopic ℂ).comp_left L).comp_right _

/-- The velocity of a curve of the plane is that of the curve of the torus in each chart. -/
theorem hasDerivAt_lift {L : C(ℝ, ℂ)} (hL : ∀ θ, AngleTorus.proj (L θ) = c (Circle.exp θ))
    {x : AngleTorus} {θ : ℝ} (hx : c (Circle.exp θ) ∈ (chartAt ℂ x).source) {v : ℂ}
    (hv : HasDerivAt (fun φ : ℝ => chartAt ℂ x (c (Circle.exp φ))) v θ) : HasDerivAt L v θ := by
  obtain ⟨k, hk⟩ := AngleTorus.eventually_chartAt_proj x (L θ) (by rwa [hL])
  refine (hv.sub_const k).congr_of_eventuallyEq ?_
  filter_upwards [L.continuous.continuousAt.eventually hk] with φ hφ
  rw [← hL, hφ, add_sub_cancel_right]

variable {c} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
include hc

/-- The velocity of a curve of the torus is continuous. -/
theorem continuous_velocity_torus : Continuous (velocity c) := by
  obtain ⟨L, hL, -⟩ := exists_lift_torus c
  refine continuous_iff_continuousAt.2 fun t => ?_
  have ht := mem_chart_source ℂ (c t)
  refine (continuousAt_coordVelocity hc ht).congr ?_
  filter_upwards [c.continuous.continuousAt.preimage_mem_nhds
    ((chartAt ℂ (c t)).open_source.mem_nhds ht)] with s hs
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  exact (hasDerivAt_lift c hL hs (hasDerivAt_coordVelocity hc hs)).unique
    (hasDerivAt_lift c hL (mem_chart_source ℂ _) (hasDerivAt_velocity hc θ))

/-- **Simple closed curves of the torus do not turn.** -/
theorem circleTurning_torus (hv : ∀ t, velocity c t ≠ 0) (hi : Injective c)
    (hp : torusPeriod c ≠ 0) : circleTurning (fun _ => 1) c = 0 := by
  obtain ⟨L, hL, hL'⟩ := exists_lift_torus c
  have hV := continuous_velocity_torus hc
  have hd : ∀ θ, HasDerivAt L (velocity c (Circle.exp θ)) θ := fun θ =>
    hasDerivAt_lift c hL (mem_chart_source ℂ _) (hasDerivAt_velocity hc θ)
  -- the chords, divided by the time
  set A : ℝ × Circle → ℂ := fun p =>
    ∫ u in (0 : ℝ)..1, velocity c (Circle.exp (2 * π * p.1 * u) * p.2) with hA
  have hAc : Continuous A :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  have hAL : ∀ s θ : ℝ, (2 * π * s) • A (s, Circle.exp θ) = L (θ + 2 * π * s) - L θ := by
    intro s θ
    have h := intervalIntegral.smul_integral_comp_add_mul
      (a := 0) (b := 1) (fun φ => velocity c (Circle.exp φ)) (2 * π * s) θ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hd φ)
      ((hV.comp Circle.exp.continuous).intervalIntegrable _ _), mul_zero, mul_one, add_zero] at h
    rw [← h, hA]
    simp only [Circle.exp_add, mul_comm]
  have h1 : ∀ t, A (1, t) = torusPeriod c := by
    intro t
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
    have e := hAL 1 θ
    rw [mul_one, hL'] at e
    exact smul_right_injective ℂ (by positivity) e
  have h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, A (s, t) ≠ 0 := by
    intro s hs t h
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
    have e := hAL s θ
    rw [h, smul_zero, eq_comm, sub_eq_zero] at e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hi ((hL _).symm.trans ((congrArg _ e).trans (hL θ))))
    have hs' : s = m := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    obtain rfl | rfl : m = 0 ∨ m = 1 := by
      have h₀ : (0 : ℝ) ≤ m := hs' ▸ hs.1
      have h₁ : (m : ℝ) ≤ 1 := hs' ▸ hs.2
      have h₀' : 0 ≤ m := by exact_mod_cast h₀
      have h₁' : m ≤ 1 := by exact_mod_cast h₁
      omega
    · refine hv (Circle.exp θ) ?_
      simpa [hA, hs'] using h
    · exact hp (by rw [← h1, ← h, hs', Int.cast_one])
  have key := loopTurns_eq_of_homotopy (H := fun p => A p ^ 4) (hAc.pow 4).continuousOn
    fun s hs t => pow_ne_zero 4 (h0 s hs t)
  simp only [h1] at key
  rw [loopTurns_const (pow_ne_zero 4 hp)] at key
  rw [circleTurning, ← key]
  congr 1
  ext t
  simp [velocityRatio, hA]

end RefinedNotions.SignedNaturality
