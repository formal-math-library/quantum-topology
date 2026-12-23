/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Goldman.Diagram.System
import Canon.Lemmas.Homfly.FramedSkein.AnnulusDegree
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.Surface.TorusLinkLift

/-!
# Coordinates of a curve of a diagram of the annulus

A curve of period one in `Circle × ℝ` is `t ↦ (exp (2π X t), Y t)` for smooth functions with
`X (t + 1) = X t + k`, `k` the winding number, and `Y (t + 1) = Y t`.  If it is a diagram, `X'` and
`Y'` have no common zero, and `Y'` does not vanish at both parameters of a double point.

## Main results

* `SkeinStructure.Spanning.exists_annulus_coordinates`.
-/

open Set Function Real
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.Spanning

open Goldman

/-- A smooth loop of the circle is the exponential of a smooth function which grows by an integer
over a period. -/
theorem exists_circle_coordinate {f : ℝ → Circle} (hf : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ f)
    (hp : Periodic f 1) :
    ∃ (X : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ X ∧ (∀ s, X (s + 1) = X s + k) ∧
      ∀ s, f s = Circle.exp (2 * π * X s) := by
  obtain ⟨k, L, hL, hLf, hLk⟩ := Homfly.exists_hasDegree hf.continuous hp
  have hLs : ContDiff ℝ ∞ L :=
    contMDiff_iff_contDiff.1 (Manifold.contMDiff_of_circleExp_comp hL (hf.congr hLf))
  have h2 : (2 : ℝ) * π ≠ 0 := by positivity
  refine ⟨fun s => L s / (2 * π), k, hLs.div_const _, fun s => ?_, fun s => ?_⟩
  · simp only [hLk, add_div, mul_div_cancel_right₀ _ h2]
  · rw [mul_div_cancel₀ _ h2, hLf]

/-- The differential of a function of one variable at the unit vector. -/
theorem mfderiv_apply_one (f : ℝ → ℝ) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f s (1 : ℝ) = deriv f s := by
  rw [mfderiv_eq_fderiv]
  exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := f) (x := s)

/-- The velocity of a curve given by coordinates. -/
theorem pathVelocity_annulus {X Y : ℝ → ℝ} (hX : Differentiable ℝ X) (hY : Differentiable ℝ Y)
    (s : ℝ) :
    pathVelocity ((𝓡 1).prod 𝓘(ℝ, ℝ)) (fun t => (Circle.exp (2 * π * X t), Y t)) s =
      ((2 * π * deriv X s) • Manifold.circleExpVelocity (2 * π * X s), deriv Y s) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => 2 * π * X t) s :=
    ((hX s).const_mul (2 * π)).mdifferentiableAt
  have he := Manifold.mdifferentiableAt_circleExp (2 * π * X s)
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun t => Circle.exp (2 * π * X t)) s := he.comp s h1
  rw [pathVelocity, mfderiv_prodMk hc (hY s).mdifferentiableAt]
  refine Prod.ext ?_ ?_
  · show mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ fun t => 2 * π * X t) s (1 : ℝ) = _
    rw [mfderiv_comp s he h1]
    show mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (2 * π * X s)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => 2 * π * X t) s (1 : ℝ)) = _
    rw [mfderiv_apply_one, ((hX s).hasDerivAt.const_mul (2 * π)).deriv]
    exact Manifold.mfderiv_circleExp_apply _ _
  · show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Y s (1 : ℝ) = _
    exact mfderiv_apply_one Y s

/-- **Coordinates of a curve of a diagram of the annulus.** -/
theorem exists_annulus_coordinates {γ : Fin 1 → ℝ → Circle × ℝ}
    (h : IsDiagram ((𝓡 1).prod 𝓘(ℝ, ℝ)) γ) :
    ∃ (X Y : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ Y ∧ (∀ s, X (s + 1) = X s + k) ∧
      Periodic Y 1 ∧ (∀ i s, γ i s = (Circle.exp (2 * π * X s), Y s)) ∧
      (∀ s, deriv Y s = 0 → deriv X s ≠ 0) ∧
      ∀ s t, Y s = Y t → (∃ n : ℤ, X t = X s + n) → deriv Y s = 0 → deriv Y t = 0 →
        ∃ m : ℤ, t = s + m := by
  obtain ⟨X, k, hX, hk, hXf⟩ := exists_circle_coordinate (contMDiff_fst.comp (h.contMDiff 0))
    fun s => congrArg Prod.fst (h.periodic 0 s)
  set Y : ℝ → ℝ := fun s => (γ 0 s).2 with hYdef
  have hY : ContDiff ℝ ∞ Y := contMDiff_iff_contDiff.1 (contMDiff_snd.comp (h.contMDiff 0))
  have hγ : ∀ i s, γ i s = (Circle.exp (2 * π * X s), Y s) := fun i s => by
    rw [Fin.fin_one_eq_zero i]
    exact Prod.ext (hXf s) rfl
  have hv : ∀ i s, pathVelocity ((𝓡 1).prod 𝓘(ℝ, ℝ)) (γ i) s =
      ((2 * π * deriv X s) • Manifold.circleExpVelocity (2 * π * X s), deriv Y s) := fun i s => by
    rw [funext (hγ i)]
    exact pathVelocity_annulus (hX.differentiable (by simp)) (hY.differentiable (by simp)) s
  refine ⟨X, Y, k, hX, hY, hk, fun s => congrArg Prod.snd (h.periodic 0 s), hγ,
    fun s hy hx => ?_, fun s t hy ⟨n, hn⟩ hs ht => ?_⟩
  · refine h.velocity_ne_zero 0 s ?_
    rw [hv, hx, hy, mul_zero, zero_smul]
    rfl
  by_contra hne
  have hexp : Circle.exp (2 * π * X t) = Circle.exp (2 * π * X s) :=
    Circle.exp_eq_exp.2 ⟨n, by rw [hn]; ring⟩
  have heq : γ 0 s = γ 0 t := by rw [hγ, hγ, hy, hexp]
  have hli := h.transverse 0 s 0 t heq fun hs' => hne hs'.2
  rw [hv, hv, hs, ht] at hli
  set v := (2 * π * deriv X s) • Manifold.circleExpVelocity (2 * π * X s)
  set w := (2 * π * deriv X t) • Manifold.circleExpVelocity (2 * π * X t) with hw
  have h0 := (LinearIndependent.pair_iff.1 hli) (w 0) (-(v 0)) (Prod.ext (by
    ext i
    fin_cases i
    simp [mul_comm]) (by simp))
  refine h.velocity_ne_zero 0 t ?_
  rw [hv, ht, ← hw]
  refine Prod.ext ?_ rfl
  ext i
  fin_cases i
  simpa using h0.1

end SkeinStructure.Spanning
