/-
Tangent vectors of the circle and the derivative of a map of the circle along `t ↦ exp (i t)`.
-/
import Canon.Lemmas.Manifold.CircleVelocity
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Tangent vectors of the circle and derivatives of closed curves

A map `f` of the unit circle into a real normed space `F` gives the periodic curve
`t ↦ f (exp (i t))`.  This file compares the differential of `f`, with values in `F`
(`mvfderiv`), with the derivative of this curve.

## Main results

* `Manifold.linearIndependent_pair_smul_iff`: nonzero multiples of two vectors are linearly
  independent exactly when the vectors are.
* `Manifold.mvfderiv_real_apply`: the differential of a curve `γ : ℝ → F` sends `v` to
  `v • deriv γ t`.
* `Manifold.exists_eq_smul_circleExpVelocity`: every tangent vector of the circle at
  `exp (i t)` is a multiple of the velocity of `t ↦ exp (i t)`.
* `Manifold.mvfderiv_circleExpVelocity`: the differential of `f` sends this velocity to the
  derivative of `t ↦ f (exp (i t))`.
* `Manifold.mfderiv_circle_ne_zero_iff`: the differential of `f` at `exp (i t)` is not zero
  exactly when the derivative of the curve at `t` is not zero.
* `Manifold.exists_linearIndependent_mvfderiv_circle_iff`: the images of the tangent lines of
  the circle at two points contain linearly independent vectors exactly when the derivatives
  of the curve at the two parameters are linearly independent.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Nonzero multiples of two vectors are linearly independent exactly when the vectors are. -/
theorem linearIndependent_pair_smul_iff {x y : F} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    LinearIndependent ℝ ![a • x, b • y] ↔ LinearIndependent ℝ ![x, y] := by
  rw [LinearIndependent.pair_iff, LinearIndependent.pair_iff]
  constructor
  · intro h u v huv
    have h3 := h (u / a) (v / b) (by
      rw [smul_smul, smul_smul, div_mul_cancel₀ u ha, div_mul_cancel₀ v hb]; exact huv)
    exact ⟨by simpa [ha] using h3.1, by simpa [hb] using h3.2⟩
  · intro h u v huv
    have h3 := h (u * a) (v * b) (by rw [← smul_smul, ← smul_smul]; exact huv)
    exact ⟨by simpa [ha] using h3.1, by simpa [hb] using h3.2⟩

/-- A linearly independent pair of vectors has no zero entry. -/
theorem ne_zero_of_linearIndependent_pair {x y : F} (h : LinearIndependent ℝ ![x, y]) :
    x ≠ 0 ∧ y ≠ 0 :=
  ⟨h.ne_zero 0, h.ne_zero 1⟩

/-- The differential of a curve `γ : ℝ → F` at `t` sends the tangent vector `v` of the line to
`v • deriv γ t`. -/
theorem mvfderiv_real_apply (γ : ℝ → F) (t v : ℝ) :
    mvfderiv 𝓘(ℝ, ℝ) γ t v = v • deriv γ t := by
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ t = fderiv ℝ γ t := mfderiv_eq_fderiv
  have h1 : (fderiv ℝ γ t : ℝ → F) v = v • deriv γ t := fderiv_eq_smul_deriv v
  exact (congrArg (fun A : ℝ →L[ℝ] F => A v) h).trans h1

/-- The differential of a map into a normed space, with values in that space, is zero exactly
when the differential as a map of tangent spaces is zero. -/
theorem mvfderiv_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] (f : N → F) (x : N) :
    mvfderiv J f x = 0 ↔ mfderiv J 𝓘(ℝ, F) f x = 0 := by
  constructor
  · intro h
    ext v
    exact congrArg (fun A : TangentSpace J x →L[ℝ] F => A v) h
  · intro h
    ext v
    exact congrArg (fun A : TangentSpace J x →L[ℝ] TangentSpace 𝓘(ℝ, F) (f x) => A v) h

/-- Every tangent vector of the circle at `exp (i t)` is a multiple of the velocity of
`t ↦ exp (i t)` at time `t`. -/
theorem exists_eq_smul_circleExpVelocity (t : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    ∃ c : ℝ, v = c • circleExpVelocity t := by
  have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (circleExpVelocity t)
    (circleExpVelocity_ne_zero t)).1 h1 v
  exact ⟨c, hc.symm⟩

/-- The differential of a map `f` of the circle sends the velocity of `t ↦ exp (i t)` to the
derivative of the curve `t ↦ f (exp (i t))`. -/
theorem mvfderiv_circleExpVelocity {f : Circle → F} {t : ℝ}
    (hf : MDifferentiableAt (𝓡 1) 𝓘(ℝ, F) f (Circle.exp t)) :
    mvfderiv (𝓡 1) f (Circle.exp t) (circleExpVelocity t) = deriv (f ∘ Circle.exp) t := by
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (f ∘ Circle.exp) t =
      (mfderiv (𝓡 1) 𝓘(ℝ, F) f (Circle.exp t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) :=
    mfderiv_comp t hf (mdifferentiableAt_circleExp t)
  have h2 := mvfderiv_real_apply (f ∘ Circle.exp) t 1
  rw [one_smul] at h2
  rw [← h2]
  exact (congrArg (fun A : ℝ →L[ℝ] F => A (1 : ℝ)) h1).symm

/-- The differential of a map `f` of the circle at `exp (i t)` is not zero exactly when the
derivative of the curve `t ↦ f (exp (i t))` at `t` is not zero. -/
theorem mfderiv_circle_ne_zero_iff {f : Circle → F} {t : ℝ}
    (hf : MDifferentiableAt (𝓡 1) 𝓘(ℝ, F) f (Circle.exp t)) :
    mfderiv (𝓡 1) 𝓘(ℝ, F) f (Circle.exp t) ≠ 0 ↔ deriv (f ∘ Circle.exp) t ≠ 0 := by
  rw [← mvfderiv_circleExpVelocity hf, not_iff_not]
  constructor
  · intro h
    exact congrArg (fun A : EuclideanSpace ℝ (Fin 1) →L[ℝ] F => A (circleExpVelocity t)) h
  · intro h
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨c, rfl⟩ := exists_eq_smul_circleExpVelocity t v
    have h3 : mfderiv (𝓡 1) 𝓘(ℝ, F) f (Circle.exp t) (c • circleExpVelocity t) =
        c • mvfderiv (𝓡 1) f (Circle.exp t) (circleExpVelocity t) :=
      map_smul (mfderiv (𝓡 1) 𝓘(ℝ, F) f (Circle.exp t)) c (circleExpVelocity t)
    rw [h3, h, smul_zero]
    rfl

/-- For a map `f` of the circle, there are tangent vectors of the circle at `exp (i s)` and at
`exp (i t)` with linearly independent images under the differential of `f` exactly when the
derivatives of the curve `t ↦ f (exp (i t))` at `s` and at `t` are linearly independent. -/
theorem exists_linearIndependent_mvfderiv_circle_iff {f : Circle → F} {s t : ℝ}
    (hs : MDifferentiableAt (𝓡 1) 𝓘(ℝ, F) f (Circle.exp s))
    (ht : MDifferentiableAt (𝓡 1) 𝓘(ℝ, F) f (Circle.exp t)) :
    (∃ (v₁ : TangentSpace (𝓡 1) (Circle.exp s)) (v₂ : TangentSpace (𝓡 1) (Circle.exp t)),
        LinearIndependent ℝ ![mvfderiv (𝓡 1) f (Circle.exp s) v₁,
          mvfderiv (𝓡 1) f (Circle.exp t) v₂]) ↔
      LinearIndependent ℝ ![deriv (f ∘ Circle.exp) s, deriv (f ∘ Circle.exp) t] := by
  constructor
  · rintro ⟨v₁, v₂, h⟩
    obtain ⟨a, rfl⟩ := exists_eq_smul_circleExpVelocity s v₁
    obtain ⟨b, rfl⟩ := exists_eq_smul_circleExpVelocity t v₂
    have h1 : mvfderiv (𝓡 1) f (Circle.exp s) (a • circleExpVelocity s) =
        a • deriv (f ∘ Circle.exp) s := by
      rw [← mvfderiv_circleExpVelocity hs]
      exact map_smul (mvfderiv (𝓡 1) f (Circle.exp s)) a (circleExpVelocity s)
    have h2 : mvfderiv (𝓡 1) f (Circle.exp t) (b • circleExpVelocity t) =
        b • deriv (f ∘ Circle.exp) t := by
      rw [← mvfderiv_circleExpVelocity ht]
      exact map_smul (mvfderiv (𝓡 1) f (Circle.exp t)) b (circleExpVelocity t)
    rw [h1, h2] at h
    have hne := ne_zero_of_linearIndependent_pair h
    have ha : a ≠ 0 := fun h0 => hne.1 (by rw [h0, zero_smul])
    have hb : b ≠ 0 := fun h0 => hne.2 (by rw [h0, zero_smul])
    exact (linearIndependent_pair_smul_iff ha hb).1 h
  · intro h
    refine ⟨circleExpVelocity s, circleExpVelocity t, ?_⟩
    rw [mvfderiv_circleExpVelocity hs, mvfderiv_circleExpVelocity ht]
    exact h

end Manifold
