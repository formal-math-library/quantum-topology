/-
Twisted tubes in oriented surgery: twisting preserves orientation and shifts the coefficient.
-/
import Canon.Lemmas.Knot.TubeTwist
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Manifold3.SolidTorusGluing

/-!
# Twisting the tube of a surgery

The surgery coefficient `p / q` of a component is measured against the meridian and the parallel
of a tube.  Twisting the tube `k` times, `(t, w) ↦ T (t, e^{ikt} w)`, keeps the meridian and
adds `k` meridians to the parallel, so the surgery with coefficient `p / q` along the twisted
tube is the surgery with coefficient `(p + k q) / q` along the tube itself.  This file proves the
two facts behind this, for bare maps: the twist of `ℝ × ℂ` preserves the standard orientation,
and the gluing rules of the two surgeries are the same.

## Main results

* `Knot.Tube.hasFDerivAt_twistMap`, `Knot.Tube.det_twistDeriv`: the derivative of the twist of
  `ℝ × ℂ` and its determinant.
* `Knot.Tube.twist_preserves_iff`: a twisted tube preserves orientation exactly when the tube
  does.
* `Knot.SphereTube.tube_eq_twist`: the standard `k` times twisted tube of the great circle of
  the 3-sphere is the twist of the untwisted one.
* `Manifold3.SurgeryData.glue_twist_iff`: the framing law for the gluing rule of a surgery.
-/

open scoped Manifold ContDiff
open Module

namespace Knot.Tube

/-- The derivative of the twist `(t, w) ↦ (t, e^{ikt} w)` of `ℝ × ℂ` at the point `p`. -/
noncomputable def twistDeriv (k : ℤ) (p : ℝ × ℂ) : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    (Complex.exp (k * p.1 * Complex.I) • ContinuousLinearMap.snd ℝ ℝ ℂ +
      (p.2 * (Complex.exp (k * p.1 * Complex.I) * (k * Complex.I))) •
        (Complex.ofRealCLM ∘L ContinuousLinearMap.fst ℝ ℝ ℂ))

/-- The twist of `ℝ × ℂ` is differentiable at every point, with the derivative
`Knot.Tube.twistDeriv`. -/
theorem hasFDerivAt_twistMap (k : ℤ) (p : ℝ × ℂ) :
    HasFDerivAt (twistMap k) (twistDeriv k p) p := by
  have h1 : HasFDerivAt (fun y : ℝ × ℂ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℂ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) p := hasFDerivAt_snd
  have h3 : HasFDerivAt (fun y : ℝ × ℂ => (k : ℂ) * (y.1 : ℂ) * Complex.I)
      ((k * Complex.I : ℂ) • (Complex.ofRealCLM ∘L ContinuousLinearMap.fst ℝ ℝ ℂ)) p := by
    have h := ((Complex.ofRealCLM.hasFDerivAt.comp p h1).const_mul (k : ℂ)).mul_const Complex.I
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
    ring
  have h4 := h3.cexp
  have h5 := h4.mul h2
  refine (h1.prodMk h5).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  refine Prod.ext ?_ ?_
  · simp [twistDeriv]
  · simp [twistDeriv]
    ring

/-- The determinant of the derivative of the twist of `ℝ × ℂ` is the squared modulus of the
rotation factor `e^{ikt}`, which is one. -/
theorem det_twistDeriv (k : ℤ) (p : ℝ × ℂ) :
    LinearMap.det (twistDeriv k p : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) =
      Complex.normSq (Complex.exp (k * p.1 * Complex.I)) := by
  rw [Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, twistDeriv,
    Complex.normSq_apply]

/-- The twist of `ℝ × ℂ` preserves the standard orientation. -/
theorem preservesAt_twistMap (k : ℤ) (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (twistMap k) p := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [(hasFDerivAt_twistMap k p).fderiv]
  change 0 < LinearMap.det (twistDeriv k p : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ))
  rw [det_twistDeriv]
  exact Complex.normSq_pos.mpr (Complex.exp_ne_zero _)

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {L : Link (𝓡 3) Y n}

/-- Twisting a tube by `k` and then by `-k` gives the tube back. -/
theorem twist_neg_twist_apply (T : Tube L) (k : Fin n → ℤ) (i : Fin n) (x : ℝ × ℂ) :
    (T.twist k).twist (fun j => -k j) i x = T i x := by
  have h := twistMap_neg_twistMap (-k i) x
  rw [neg_neg] at h
  exact congrArg (T i) h

/-- A point of a twisted tube in polar coordinates of the disc: the angle `b` at the parameter
`a` of the component becomes `b + k a`. -/
theorem twist_apply_exp (T : Tube L) (k : Fin n → ℤ) (i : Fin n) (a u b : ℝ) :
    T.twist k i (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) =
      T i (a, Complex.exp ((u : ℂ) + ((b + (k i : ℝ) * a : ℝ) : ℂ) * Complex.I)) := by
  rw [twist_apply, ← Complex.exp_add]
  congr 3
  push_cast
  ring

variable [IsManifold (𝓡 3) ∞ Y]

/-- If a parametrization of a tube preserves orientation, so does the same parametrization of
every twist of the tube. -/
theorem twist_preserves {T : Tube L} (k : Fin n → ℤ) {i : Fin n}
    {oY : Manifold.Orientation (𝓡 3) Y}
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      oY (T i)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      oY (T.twist k i) := by
  intro x
  exact Manifold.Orientation.PreservesAt.comp (f := twistMap (k i)) (g := T i) (h _)
    (preservesAt_twistMap (k i) x) ((T.contMDiff_self i).mdifferentiableAt (by simp))
    (hasFDerivAt_twistMap (k i) x).differentiableAt.mdifferentiableAt

/-- A parametrization of a twist of a tube preserves orientation exactly when the same
parametrization of the tube does. -/
theorem twist_preserves_iff {T : Tube L} (k : Fin n → ℤ) {i : Fin n}
    {oY : Manifold.Orientation (𝓡 3) Y} :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
        oY (T.twist k i) ↔
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
        oY (T i) := by
  refine ⟨fun h => ?_, twist_preserves k⟩
  have h1 := twist_preserves (fun j => -k j) h
  have h2 : (T.twist k).twist (fun j => -k j) i = T i := funext (T.twist_neg_twist_apply k i)
  rwa [h2] at h1

end Knot.Tube

namespace Manifold3.SurgeryData

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {L : Knot.Link (𝓡 3) Y n} {M : Type*}

/-- **Framing law for the gluing rule.**  The rule that glues the `i`-th new solid torus along
the twisted tube `T.twist k` by the matrix with entries `p i`, `q i`, `r i`, `s i` is the rule
that glues it along `T` by the matrix with entries `p i + k i * q i`, `q i`, `r i + k i * s i`,
`s i`: twisting the tube `k i` times adds `k i` to the surgery coefficient `p i / q i`. -/
theorem glue_twist_iff (T : Knot.Tube L) (k p q r s : Fin n → ℤ) {e : L.complement → M}
    {h : Fin n → ℝ × ℂ → M} :
    (∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
        (y : Y) = T.twist k i ((q i : ℝ) * θ + (s i : ℝ) * t,
          Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
        e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) ↔
      ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
        (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
          Complex.exp ((u : ℂ) + ((((p i + k i * q i : ℤ) : ℝ) * θ +
            ((r i + k i * s i : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
        e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
  have key : ∀ (i : Fin n) (t u θ : ℝ),
      T.twist k i ((q i : ℝ) * θ + (s i : ℝ) * t,
          Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) =
        T i ((q i : ℝ) * θ + (s i : ℝ) * t,
          Complex.exp ((u : ℂ) + ((((p i + k i * q i : ℤ) : ℝ) * θ +
            ((r i + k i * s i : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
    intro i t u θ
    rw [Knot.Tube.twist_apply_exp]
    congr 5
    push_cast
    ring
  constructor
  · intro hglue i y t u θ hy
    exact hglue i y t u θ (hy.trans (key i t u θ).symm)
  · intro hglue i y t u θ hy
    exact hglue i y t u θ (hy.trans (key i t u θ))

end Manifold3.SurgeryData

namespace Knot.SphereTube

/-- The `k` times twisted tube of the great circle is the untwisted tube after the twist
`(t, w) ↦ (t, e^{ikt} w)` of `ℝ × ℂ`. -/
theorem tubeMap_eq_tubeMap_zero_twistMap (k : ℤ) (p : ℝ × ℂ) :
    tubeMap k p = tubeMap 0 (Knot.Tube.twistMap k p) := by
  apply Subtype.ext
  rw [coe_tubeMap, coe_tubeMap]
  have h1 : twist 0 (Knot.Tube.twistMap k p) = twist k p := by
    simp [twist, Knot.Tube.twistMap]
  have h2 : rho (Knot.Tube.twistMap k p) = rho p := by
    have h3 : ‖(Knot.Tube.twistMap k p).2‖ = ‖p.2‖ := norm_twist k p
    unfold rho
    rw [h3]
  have h4 : (Knot.Tube.twistMap k p).1 = p.1 := rfl
  unfold tubeFun
  rw [h1, h2, h4]

/-- The `k` times twisted tube of the great circle is the twist by `k` of the untwisted tube. -/
theorem tube_eq_twist (k : ℤ) : tube k = (tube 0).twist fun _ => k := by
  have h : (tube k).toFun = ((tube 0).twist fun _ => k).toFun := by
    funext i p
    exact tubeMap_eq_tubeMap_zero_twistMap k p
  cases h1 : tube k
  cases h2 : (tube 0).twist fun _ => k
  rw [h1, h2] at h
  cases h
  rfl

end Knot.SphereTube
