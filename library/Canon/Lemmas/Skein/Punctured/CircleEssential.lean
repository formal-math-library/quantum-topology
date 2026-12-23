/-
The loops round the puncture of the once-punctured torus are not contractible.
-/
import Canon.Lemmas.Skein.Punctured.Circle
import Canon.Lemmas.Surface.PeripheralLift
import Canon.Lemmas.Surface.Curve

/-!
# The loops round the puncture are not contractible

The curve of the once-punctured torus covered by a small circle round the origin of the plane
is not contractible.  A contraction of the curve, read on the square, lifts coordinate by
coordinate through `Circle.exp` to a map from the square to the plane which avoids the origin,
is constant on one side, takes the same values on the two adjacent sides and runs once round
the origin on the fourth side.  The direction of this map, seen from the origin, is then a map
from the square to the circle which contradicts `Surface.lift_one_eq_lift_zero`.

## Main results

* `Skein.Punctured.not_isContractibleCurve_circleLoop`: the loops round the puncture are not
  contractible.
-/

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

/-- **The loops round the puncture are not contractible.** -/
theorem not_isContractibleCurve_circleLoop {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1 / 2) :
    ¬ Surface.IsContractibleCurve (range fun s => proj (circleLoop ρ s)) := by
  rintro ⟨γ, hγ, hrange, y, ⟨G⟩⟩
  have hloop := isPLoop_circleLoop h0 h1
  have hoff : ∀ s, circleLoop ρ s ∉ lattice := hloop.2.2.2.1
  have hℓ : Continuous fun t : ℝ => proj (circleLoop ρ t) :=
    (contMDiff_proj_comp hloop.1.contMDiff hoff).continuous
  -- the loop read on the circle which parametrises the curve
  have hex : ∀ t : I, ∃ z : Circle, γ z = proj (circleLoop ρ t) := fun t => by
    have h : proj (circleLoop ρ t) ∈ range γ := by
      rw [hrange]
      exact mem_range_self (t : ℝ)
    exact h
  choose θ hθ using hex
  have hθc : Continuous θ := by
    refine hγ.continuous_iff.2 ?_
    have h : (γ ∘ θ) = fun t : I => proj (circleLoop ρ t) := funext hθ
    rw [h]
    exact hℓ.comp continuous_subtype_val
  have hθ01 : θ 0 = θ 1 := by
    refine hγ.injective ?_
    rw [hθ, hθ]
    have h : circleLoop ρ ((1 : I) : ℝ) = circleLoop ρ ((0 : I) : ℝ) := by
      have h2 := hloop.2.1 0
      rw [zero_add] at h2
      rw [Set.Icc.coe_one, Set.Icc.coe_zero, h2]
      simp
    rw [h]
  -- the contraction read on the square, from the constant to the loop
  let Hx : C(I × I, Circle × Circle) :=
    ⟨fun p => ((G (unitInterval.symm p.1, θ p.2) : Surface.puncturedTorus) : Circle × Circle),
      continuous_subtype_val.comp (G.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (hθc.comp continuous_snd)))⟩
  have hHx : ∀ s t, Hx (s, t) =
      ((G (unitInterval.symm s, θ t) : Surface.puncturedTorus) : Circle × Circle) := fun _ _ => rfl
  have hHx0 : ∀ t, Hx (0, t) = ((y : Surface.puncturedTorus) : Circle × Circle) := fun t => by
    rw [hHx, unitInterval.symm_zero, G.apply_one]
    rfl
  have hHx1 : ∀ t : I, Hx (1, t) = pexp (circleLoop ρ t) := fun t => by
    rw [hHx, unitInterval.symm_one, G.apply_zero, hθ, coe_proj_of_notMem (hoff t)]
  have hHxne : ∀ p, Hx p ≠ 1 := fun p => (G (unitInterval.symm p.1, θ p.2)).2
  have hHxside : ∀ s, Hx (s, 0) = Hx (s, 1) := fun s => by rw [hHx, hHx, hθ01]
  -- the lifts of the two coordinates
  have cov := Circle.isCoveringMap_exp
  have key : ∀ (π : C(Circle × Circle, Circle)) (c : ℝ → ℝ), Continuous c →
      (∀ t : I, π (pexp (circleLoop ρ t)) = Circle.exp (2 * Real.pi * c t)) →
      ∃ W : C(I × I, ℝ), (∀ p, Circle.exp (W p) = π (Hx p)) ∧ (∀ t, W (0, t) = W (0, 0)) ∧
        (∀ s, W (s, 0) = W (s, 1)) ∧ ∀ t : I, W (1, t) = 2 * Real.pi * c t := by
    intro π c hc hπ
    obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (π ((y : Surface.puncturedTorus) : Circle × Circle))
    have H_0 : ∀ t, (π.comp Hx) (0, t) = Circle.exp ((ContinuousMap.const I e₀) t) := fun t => by
      rw [ContinuousMap.comp_apply, hHx0, ContinuousMap.const_apply, he₀]
    obtain ⟨Hl, hHl⟩ : ∃ Hl, Hl = cov.liftHomotopy (π.comp Hx) (ContinuousMap.const I e₀) H_0 :=
      ⟨_, rfl⟩
    have hlifts : ∀ p, Circle.exp (Hl p) = π (Hx p) := fun p => by
      rw [hHl]
      exact congr_fun (cov.liftHomotopy_lifts (π.comp Hx) (ContinuousMap.const I e₀) H_0) p
    have hzero : ∀ t, Hl (0, t) = e₀ := fun t => by
      rw [hHl]
      exact cov.liftHomotopy_zero (π.comp Hx) _ H_0 t
    have hside : (fun s : I => Hl (s, 0)) = fun s : I => Hl (s, 1) :=
      cov.eq_of_comp_eq (Hl.continuous.comp (continuous_id.prodMk continuous_const))
        (Hl.continuous.comp (continuous_id.prodMk continuous_const))
        (funext fun s => by simp only [Function.comp_apply, hlifts, hHxside s]) 0
        (by rw [hzero, hzero])
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hlifts (1, 0)).trans ((congrArg π (hHx1 0)).trans
      (hπ 0)))
    have htop : (fun t : I => Hl (1, t) - m * (2 * Real.pi)) = fun t : I => 2 * Real.pi * c t :=
      cov.eq_of_comp_eq ((Hl.continuous.comp (continuous_const.prodMk continuous_id)).sub
          continuous_const)
        (continuous_const.mul (hc.comp continuous_subtype_val))
        (funext fun t => by
          simp only [Function.comp_apply]
          rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, hlifts, hHx1, hπ]) 0
        (by rw [hm]; ring)
    refine ⟨⟨fun p => Hl p - m * (2 * Real.pi), Hl.continuous.sub continuous_const⟩,
      fun p => ?_, fun t => ?_, fun s => ?_, fun t => congr_fun htop t⟩
    · change Circle.exp (Hl p - m * (2 * Real.pi)) = π (Hx p)
      rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, hlifts]
    · change Hl (0, t) - m * (2 * Real.pi) = Hl (0, 0) - m * (2 * Real.pi)
      rw [hzero, hzero]
    · change Hl (s, 0) - m * (2 * Real.pi) = Hl (s, 1) - m * (2 * Real.pi)
      rw [congr_fun hside s]
  obtain ⟨W₁, hW₁, hW₁0, hW₁s, hW₁1⟩ := key ContinuousMap.fst (fun t => (circleLoop ρ t).1)
    (continuous_fst.comp hloop.1.continuous) fun t => by
      rw [pexp, SmoothCover.torus_apply]
      rfl
  obtain ⟨W₂, hW₂, hW₂0, hW₂s, hW₂1⟩ := key ContinuousMap.snd (fun t => (circleLoop ρ t).2)
    (continuous_snd.comp hloop.1.continuous) fun t => by
      rw [pexp, SmoothCover.torus_apply]
      rfl
  -- the lift avoids the origin
  have hne : ∀ p, (W₁ p : ℂ) + W₂ p * Complex.I ≠ 0 := by
    intro p h
    have h1 : W₁ p = 0 := by simpa using congrArg Complex.re h
    have h2 : W₂ p = 0 := by simpa using congrArg Complex.im h
    refine hHxne p (Prod.ext ?_ ?_)
    · have := hW₁ p
      rw [h1, Circle.exp_zero] at this
      exact this.symm
    · have := hW₂ p
      rw [h2, Circle.exp_zero] at this
      exact this.symm
  -- the direction of the lift
  let D : C(I × I, Circle) := Circle.ofNonzero.comp
    ⟨fun p => ⟨(W₁ p : ℂ) + W₂ p * Complex.I, hne p⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have hD : ∀ p, ((D p : Circle) : ℂ) =
      ((W₁ p : ℂ) + W₂ p * Complex.I) / ‖(W₁ p : ℂ) + W₂ p * Complex.I‖ := fun p => rfl
  have hfinal := Surface.lift_one_eq_lift_zero D (fun t => ?_) (fun s => ?_)
    (a := fun t : I => 2 * Real.pi * (t : ℝ)) (by fun_prop) fun t => ?_
  · simp at hfinal
  · apply Circle.ext
    rw [hD, hD, hW₁0 t, hW₂0 t]
  · apply Circle.ext
    rw [hD, hD, hW₁s s, hW₂s s]
  · apply Circle.ext
    rw [hD, hW₁1 t, hW₂1 t, Circle.coe_exp]
    have hx : ((2 * Real.pi * (circleLoop ρ t).1 : ℝ) : ℂ) +
        ((2 * Real.pi * (circleLoop ρ t).2 : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * ρ : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [circleLoop, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      push_cast
      ring
    have hpos : (0 : ℝ) < 2 * Real.pi * ρ := by positivity
    rw [hx, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, mul_div_cancel_left₀]
    exact_mod_cast hpos.ne'

end Skein.Punctured
