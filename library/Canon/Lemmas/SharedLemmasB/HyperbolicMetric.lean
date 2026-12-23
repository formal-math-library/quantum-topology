import Canon.Geometry.Hyperbolic.IdealTetrahedron
import Canon.Lemmas.Riemannian.Warped
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Hyperbolic space in horospherical coordinates and as the upper half-space

The metric `dr² + e^{2r} (dμ² + dλ²)` on `ℝ³` is the metric `(dx² + dy² + dz²) / z²` of the upper
half-space, read in the coordinates `x = μ`, `y = λ`, `z = e^{-r}`.

## Main results

* `SharedLemmasB.HyperbolicMetric.exists_isometry`: the isometry.
-/

open scoped ContDiff

namespace SharedLemmasB.HyperbolicMetric

open Riemannian

/-- The coordinates `(r, μ, λ) ↦ (μ, λ, e^{-r})` of the upper half-space. -/
noncomputable def toSpace (p : E3) : E3 := !₂[p 1, p 2, Real.exp (-p 0)]

/-- They are smooth. -/
theorem contDiff_toSpace : ContDiff ℝ ∞ toSpace := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (coord 1).contDiff
  · exact (coord 2).contDiff
  · exact (coord 0).contDiff.neg.exp

/-- Their derivative. -/
theorem fderiv_toSpace (p u : E3) :
    fderiv ℝ toSpace p u = !₂[u 1, u 2, -(Real.exp (-p 0) * u 0)] := by
  have h := (contDiff_toSpace.differentiable (by simp) p).hasFDerivAt
  have hc (i : Fin 3) := (coord i).hasFDerivAt.comp p h
  ext i
  fin_cases i
  · exact congrArg (· u) ((hc 0).unique (coord 1).hasFDerivAt)
  · exact congrArg (· u) ((hc 1).unique (coord 2).hasFDerivAt)
  · refine (congrArg (· u) ((hc 2).unique (coord 0).hasFDerivAt.neg.exp)).trans ?_
    simp

/-- The map `(r, μ, λ) ↦ (μ, λ, e^{-r})` is a homeomorphism of `ℝ³` onto the upper half-space,
smooth with injective derivatives, which carries the metric `dr² + e^{2r} (dμ² + dλ²)` to the
metric `(dx² + dy² + dz²) / z²`. -/
theorem exists_isometry : ∃ φ : E3 ≃ₜ UpperHalfSpace,
    (∀ p, (φ p).coe = !₂[p 1, p 2, Real.exp (-p 0)]) ∧
      ContDiff ℝ ∞ (fun p => (φ p).coe) ∧
        (∀ p, Function.Injective (fderiv ℝ (fun p => (φ p).coe) p)) ∧
          ∀ p (u v : E3), hyperbolicMetric.inner p u v = (φ p).riemannianMetric
            (fderiv ℝ (fun p => (φ p).coe) p u) (fderiv ℝ (fun p => (φ p).coe) p v) := by
  have hind : Topology.IsInducing (UpperHalfSpace.coe (n := 2)) := ⟨rfl⟩
  let φ : E3 ≃ₜ UpperHalfSpace :=
    { toFun := fun p => ⟨toSpace p, Real.exp_pos _⟩
      invFun := fun q => !₂[-Real.log (q.coe 2), q.coe 0, q.coe 1]
      left_inv := fun p => by
        ext i
        fin_cases i <;> simp [toSpace]
      right_inv := fun q => by
        refine UpperHalfSpace.ext ?_
        ext i
        fin_cases i <;> simp [toSpace, Real.exp_log q.height_pos]
      continuous_toFun := hind.continuous_iff.mpr contDiff_toSpace.continuous
      continuous_invFun := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        have hc (i : Fin 3) : Continuous fun q : UpperHalfSpace => q.coe i :=
          (coord i).continuous.comp hind.continuous
        fin_cases i
        · exact ((hc 2).log fun q => q.height_pos.ne').neg
        · exact hc 0
        · exact hc 1 }
  have hφ : (fun p => (φ p).coe) = toSpace := rfl
  refine ⟨φ, fun p => rfl, contDiff_toSpace, fun p u v h => ?_, fun p u v => ?_⟩
  · rw [hφ, fderiv_toSpace, fderiv_toSpace] at h
    have h (i : Fin 3) := congrArg (fun x : E3 => x i) h
    ext i
    fin_cases i
    · simpa using h 2
    · simpa using h 0
    · simpa using h 1
  · rw [hφ, fderiv_toSpace, fderiv_toSpace]
    refine (warpedMetric_apply Real.exp Real.exp p u v).trans ?_
    have he : Real.exp (-p 0) ≠ 0 := Real.exp_ne_zero _
    have h (a b : E3) : (φ p).riemannianMetric a b =
        (Real.exp (-p 0) ^ 2)⁻¹ * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) := by
      refine congrArg ((Real.exp (-p 0) ^ 2)⁻¹ * ·) ((innerSL_apply_apply ℝ a b).trans ?_)
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [mul_comm]
    rw [h, ← inv_inv (Real.exp (p 0)), ← Real.exp_neg]
    simp
    field_simp
    ring

end SharedLemmasB.HyperbolicMetric
