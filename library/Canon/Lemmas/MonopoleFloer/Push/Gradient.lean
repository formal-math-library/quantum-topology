/-
The gradient on the blow-up after a function of the norm of the spinor is added.
-/
import Canon.Lemmas.MonopoleFloer.Push.Basic
import Canon.Lemmas.MonopoleFloer.Reducible.SpinorGradient

/-!
# The vector field of a push

The gradient of a function of the norm of the spinor is radial on the blow-up.

## Main results

* `MonopoleFloer.spinorGradient_add_radialTerm`: the spinor part of the gradient.
* `MonopoleFloer.blownGradient_add_radialTerm`: only the radial part of the vector field changes.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {κ : ℝ → ℝ} {c : BlownUp Y}

/-- The spinor part of the gradient gains a multiple of the spinor. -/
theorem spinorGradient_add_radialTerm (hq : IsTame he u q) (hκ : ContDiff ℝ ∞ κ)
    (hc : IsSmoothField (c.form, c.spinor)) (h1 : ∫ y, ‖c.spinor y‖ ^ 2 ∂frameVolume e = 1)
    (y : Y) : spinorGradient he u (q + radialTerm e κ) c y =
      spinorGradient he u q c y + κ (c.radius ^ 2) • c.spinor y := by
  obtain ⟨a, r, φ⟩ := c
  have hφ (s : ℝ) : ∫ y, ‖s • φ y‖ ^ 2 ∂frameVolume e = s ^ 2 := by
    have h : ∫ y, ‖φ y‖ ^ 2 ∂frameVolume e = 1 := h1
    simp [norm_smul, mul_pow, integral_const_mul, h]
  have h₀ (s : ℝ) : (radialTerm e κ (a, s • φ)).2 y = (κ (s ^ 2) * s) • φ y := by
    simp only [radialTerm, Pi.smul_apply, hφ, smul_smul]
  simp only [spinorGradient, add_assoc, add_right_inj]
  rcases eq_or_ne r 0 with rfl | hr
  · have h₁ := (hasDerivAt_timeDeriv (IsSmoothMap.isSmoothFamily hq.smooth (isSmoothFamily_add_smul
      (x := ((a, 0) : Field Y)) ⟨hc.1, contMDiff_const⟩
      (⟨contMDiff_const, hc.2⟩ : IsSmoothField ((0, φ) : Field Y)))) 0 y).2
    have h₂ (s : ℝ) : ((a, 0) : Field Y) + s • ((0, φ) : Field Y) = (a, s • φ) := by simp
    have h₃ : HasDerivAt (fun s : ℝ => κ (s ^ 2) * s) (κ 0) 0 := by
      have h : DifferentiableAt ℝ (fun s : ℝ => κ (s ^ 2)) 0 :=
        ((hκ.comp (contDiff_id.pow 2)).differentiable (by simp)).differentiableAt
      simpa using h.hasDerivAt.fun_mul (hasDerivAt_id' 0)
    simp only [h₂] at h₁
    have h₄ := h₁.add (h₃.smul_const (φ y))
    simp only [blownPerturbation, BlownUp.radius_mk, ne_eq, not_true_eq_false, if_false,
      BlownUp.form_mk, BlownUp.spinor_mk, Pi.add_apply, Prod.snd_add, h₀, h₁.deriv]
    exact h₄.deriv.trans (by simp)
  · simp [blownPerturbation, hr, BlownUp.blowDown, h₀, smul_smul, mul_comm]

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hκ : ContDiff ℝ ∞ κ)
include hu hu0 hq hκ

/-- The vector field of a push, also where the radius is negative. -/
theorem blownGradient_add_radialTerm_of_isSmoothField (hc : IsSmoothField (c.form, c.spinor))
    (h1 : ∫ y, ‖c.spinor y‖ ^ 2 ∂frameVolume e = 1) :
    rate he u (q + radialTerm e κ) c = rate he u q c + κ (c.radius ^ 2) ∧
      blownGradient he u (q + radialTerm e κ) c =
        blownGradient he u q c + (0, κ (c.radius ^ 2) * c.radius, 0) := by
  have h₁ := spinorGradient_add_radialTerm hq hκ hc h1
  obtain ⟨a, r, φ⟩ := c
  have h₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (spinorGradient he u q ⟨a, r, φ⟩) := by
    have h := contMDiff_spinorGradient_family hu hu0 hq (P := ℝ) (z := fun _ => (a, φ))
      (isSmoothFamily_const hc) (r := fun _ => r) contDiff_const
    have h' : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : ℝ), y) :=
      contMDiff_const.prodMk contMDiff_id
    refine (h.comp h').congr fun y => ?_
    rw [Function.comp_apply]
  have := isLocallyFiniteMeasure_frameVolume he
  have hi {f : Y → ℍ[ℝ]} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) :
      Integrable (fun y => ⟪φ y, f y⟫) (frameVolume e) :=
    (hc.2.continuous.inner hf.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₃ : rate he u (q + radialTerm e κ) ⟨a, r, φ⟩ = rate he u q ⟨a, r, φ⟩ + κ (r ^ 2) := by
    have h : ∫ y, ⟪φ y, φ y⟫ ∂frameVolume e = 1 := by
      simpa only [real_inner_self_eq_norm_sq] using h1
    simp only [rate, h₁, inner_add_right, real_inner_smul_right]
    rw [integral_add (hi h₂) ((hi hc.2).const_mul _), integral_const_mul, h, mul_one]
  refine ⟨h₃, Prod.ext ?_ (Prod.ext ?_ (funext fun y => ?_))⟩
  · simp [blownGradient, gradient, radialTerm]
  · simp [blownGradient, h₃, add_mul]
  · simp [blownGradient, h₁, h₃, add_smul]

/-- **The vector field of a push.** A function of the norm of the spinor changes only the radial
part of the vector field on the blow-up. -/
theorem blownGradient_add_radialTerm (hc : IsConfiguration e c) :
    rate he u (q + radialTerm e κ) c = rate he u q c + κ (c.radius ^ 2) ∧
      blownGradient he u (q + radialTerm e κ) c =
        blownGradient he u q c + (0, κ (c.radius ^ 2) * c.radius, 0) :=
  blownGradient_add_radialTerm_of_isSmoothField hu hu0 hq hκ hc.1 hc.2.2

end MonopoleFloer
