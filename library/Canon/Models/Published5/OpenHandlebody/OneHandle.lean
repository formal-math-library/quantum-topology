/-
A dot gives the handlebody a 1-handle.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Models.Published5.OpenHandlebody.Examples
import Canon.Models.Published5.OpenHandlebody.Properties

/-!
# The handlebody of dotted circles

* `Published5.StandardDiagram.not_simplyConnectedSpace_openHandlebody`: without 2-handles a dot
  keeps the interior of the handlebody from being simply connected.
-/

open Metric Set Topology
open scoped unitInterval

noncomputable section

namespace Published5.StandardDiagram

/-- A space with a continuous map to the circle that has a continuous section is not simply
connected. -/
theorem not_simplyConnectedSpace_of_section {Y : Type*} [TopologicalSpace Y] {r : Y → Circle}
    {s : Circle → Y} (hr : Continuous r) (hs : Continuous s) (h : ∀ u, r (s u) = u) :
    ¬ SimplyConnectedSpace Y := by
  intro hY
  let γ : Path (s 1) (s 1) := ⟨⟨fun t => s (Circle.exp (2 * Real.pi * t)), by fun_prop⟩, by simp,
    by simp [Circle.exp_two_pi]⟩
  have hγ : γ.Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic _ _
  have h1 : (γ.map hr).Homotopic ((Path.refl _).map hr) := hγ.map ⟨r, hr⟩
  have h2 := (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map hr)
    ⟨fun t => 2 * Real.pi * t, by fun_prop⟩ (fun t => (h _).symm) 1).2 (by simp)
  have h3 := (Circle.fundamentalGroupEquiv_apply_eq_iff ((Path.refl (s 1)).map hr)
    ⟨fun t => 0, by fun_prop⟩ (fun t => by simp [h]) 0).2 (by simp)
  rw [show Path.Homotopic.Quotient.mk (γ.map hr) =
    Path.Homotopic.Quotient.mk ((Path.refl (s 1)).map hr) from Quotient.sound h1, h3] at h2
  have : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h2
  exact absurd this (by decide)

/-- Around a removed disc there is a slightly larger circle off the other discs. -/
theorem exists_radius (X : StandardDiagram) (i : X.dotted) :
    ∃ ρ : ℝ, X.radius < ρ ∧ ‖X.centre i‖ + ρ < 1 ∧
      ∀ a ∈ range X.centre, ∀ u : Circle, X.radius < ‖X.centre i + ρ * u - a‖ := by
  obtain ⟨hfin, h0, h1, h2⟩ := X.isDotConfiguration
  have hi' := mem_range_self (f := X.centre) i
  have hev : ∀ᶠ ρ in 𝓝 X.radius, ‖X.centre i‖ + ρ < 1 ∧
      ∀ a ∈ range X.centre, a ≠ X.centre i → ρ + X.radius < ‖X.centre i - a‖ := by
    refine ((continuousAt_const.add continuousAt_id).eventually_lt continuousAt_const
      (h1 _ hi')).and ?_
    rw [Filter.eventually_all_finite hfin]
    intro a ha
    by_cases hai : a = X.centre i
    · exact Filter.Eventually.of_forall fun _ h => absurd hai h
    · have := h2 _ hi' a ha (Ne.symm hai)
      filter_upwards [(continuousAt_id.add continuousAt_const).eventually_lt
        (continuousAt_const (y := ‖X.centre i - a‖))
        (show X.radius + X.radius < _ by linarith)] with ρ hρ _ using hρ
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨h3, h4⟩ := hb (y := X.radius + δ / 2) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith)
  refine ⟨X.radius + δ / 2, by linarith, h3, fun a ha u => ?_⟩
  have hu : ‖((X.radius + δ / 2 : ℝ) : ℂ) * u‖ = X.radius + δ / 2 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  by_cases hai : a = X.centre i
  · rw [hai, add_sub_cancel_left, hu]
    linarith
  · have h5 := h4 a ha hai
    have h6 := norm_sub_norm_le (X.centre i - a) (-(((X.radius + δ / 2 : ℝ) : ℂ) * u))
    rw [norm_neg, hu, sub_neg_eq_add, sub_add_eq_add_sub] at h6
    linarith

/-- Without 2-handles a dot keeps the interior of the handlebody from being simply connected. -/
theorem not_simplyConnectedSpace_openHandlebody {X : StandardDiagram} (h0 : X.numHandles = 0)
    (hd : X.dotted.Nonempty) : ¬ SimplyConnectedSpace X.openHandlebody := by
  obtain ⟨i⟩ := hd.to_subtype
  obtain ⟨ρ, hρ, hρ1, hρa⟩ := X.exists_radius i
  have hr0 : 0 < X.radius := X.isDotConfiguration.2.1
  have he : IsEmpty (Fin X.numHandles) := h0 ▸ Fin.isEmpty'
  obtain ⟨h1, h2⟩ := isHandlebodyEmbedding_id h0 fun j => he.elim j
  obtain ⟨e⟩ := h1.isOpenHandlebodyEmbedding.nonempty_homeomorph
  rw [h2] at e
  -- the loop around the disc
  let s : Circle → X.openBall := fun u =>
    ⟨!₂[0, 0, (X.centre i + ρ * u).re, (X.centre i + ρ * u).im], by
      have hw : Kirby.secondCoord !₂[0, 0, (X.centre i + ρ * u).re, (X.centre i + ρ * u).im] =
        X.centre i + ρ * u := Complex.ext (by simp [Kirby.secondCoord]) (by simp [Kirby.secondCoord])
      refine ⟨?_, fun a ha => ?_⟩
      · have : ‖(!₂[0, 0, (X.centre i + ρ * u).re, (X.centre i + ρ * u).im] :
            EuclideanSpace ℝ (Fin 4))‖ = ‖X.centre i + ρ * u‖ := by
          rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
          simp [Fin.sum_univ_four]
        rw [this]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        exact hρ1
      · rw [hw]
        exact hρa a ha u⟩
  have hs : Continuous s := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop
  have hne : ∀ p : X.openBall, Kirby.secondCoord p - X.centre i ≠ 0 := fun p h => by
    have := p.2.2 _ (mem_range_self i)
    rw [h, norm_zero] at this
    linarith
  let r : X.openBall → Circle := fun p =>
    ⟨(Kirby.secondCoord p - X.centre i) / ‖Kirby.secondCoord p - X.centre i‖,
      mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hne p))])⟩
  have hr : Continuous r := by
    have hc : Continuous fun p : X.openBall => Kirby.secondCoord p - X.centre i :=
      (Kirby.continuous_secondCoord.comp continuous_subtype_val).sub continuous_const
    exact Continuous.subtype_mk (hc.div (Complex.continuous_ofReal.comp hc.norm)
      fun p => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne p))) _
  refine not_simplyConnectedSpace_of_section (r := r ∘ e) (s := e.symm ∘ s) (hr.comp e.continuous)
    (e.symm.continuous.comp hs) fun u => ?_
  rw [Function.comp_apply, Function.comp_apply, e.apply_symm_apply]
  refine Circle.ext ?_
  have hw : Kirby.secondCoord (s u) = X.centre i + ρ * u :=
    Complex.ext (by simp [s, Kirby.secondCoord]) (by simp [s, Kirby.secondCoord])
  show (Kirby.secondCoord (s u) - X.centre i) / ‖Kirby.secondCoord (s u) - X.centre i‖ = u
  rw [hw, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith), mul_div_cancel_left₀]
  exact Complex.ofReal_ne_zero.2 (by linarith)

end Published5.StandardDiagram

end
