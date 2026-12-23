/-
The projection of a hyperbolic manifold in horospherical coordinates.
-/
import Canon.Lemmas.Hyperbolic.Horospherical
import Canon.Lemmas.Riemannian.Geometrisation.HyperbolicQuotient

/-!
# Horospherical and hyperboloid coordinates of hyperbolic space

* `Hyperbolic.coord_horo_symm`: the hyperboloid coordinates of the point with horospherical
  coordinates `(r, x, y)`.
* `Hyperbolic.metric_fderiv_coord_horo_symm`: the change of coordinates pulls the metric of the
  hyperboloid back to `dr² + e^{2r} (dx² + dy²)`.
* `Hyperbolic.IsDevelopingCover.proj_horo`: the projection of a complete structure with a
  developing cover is a local isometry in horospherical coordinates.
-/

open Riemannian Set
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Hyperbolic

/-- The hyperboloid coordinates of the point with horospherical coordinates `y`. -/
theorem coord_horo_symm (y : E3) : upperHalfSpaceCoord (UpperHalfSpace.horo.symm y) =
    !₂[Real.exp (y 0) * y 1, Real.exp (y 0) * y 2,
      ((y 1 ^ 2 + y 2 ^ 2) * Real.exp (y 0) + Real.exp (-(y 0)) - Real.exp (y 0)) / 2] := by
  have hx : upperHalfSpaceIsometryEquiv (UpperHalfSpace.horo.symm y) =
      ⟨!₂[y 1, y 2, Real.exp (-(y 0))], Real.exp_pos _⟩ := rfl
  rw [upperHalfSpaceCoord, hx]
  have he := Real.exp_ne_zero (y 0)
  ext i
  fin_cases i <;>
    simp [HalfSpaceModel.coord, HalfSpaceModel.height, Fin.snoc, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Real.exp_neg] <;>
    field_simp

/-- The derivative of the change from horospherical to hyperboloid coordinates. -/
theorem hasFDerivAt_coord_horo_symm (y : E3) :
    ∃ L : E3 →L[ℝ] E3,
      HasFDerivAt (fun z => upperHalfSpaceCoord (UpperHalfSpace.horo.symm z)) L y ∧
        ∀ u, L u = !₂[Real.exp (y 0) * (u 1 + y 1 * u 0), Real.exp (y 0) * (u 2 + y 2 * u 0),
          (y 1 ^ 2 + y 2 ^ 2 - 1) * Real.exp (y 0) / 2 * u 0 - Real.exp (-(y 0)) / 2 * u 0 +
            Real.exp (y 0) * (y 1 * u 1 + y 2 * u 2)] := by
  let L : E3 →L[ℝ] E3 :=
    (Real.exp (y 0) • (coord 1 + y 1 • coord 0)).smulRight (EuclideanSpace.single 0 1) +
    (Real.exp (y 0) • (coord 2 + y 2 • coord 0)).smulRight (EuclideanSpace.single 1 1) +
    (((y 1 ^ 2 + y 2 ^ 2 - 1) * Real.exp (y 0) / 2 - Real.exp (-(y 0)) / 2) • coord 0 +
      Real.exp (y 0) • (y 1 • coord 1 + y 2 • coord 2)).smulRight (EuclideanSpace.single 2 1)
  have hL : ∀ u, L u = !₂[Real.exp (y 0) * (u 1 + y 1 * u 0),
      Real.exp (y 0) * (u 2 + y 2 * u 0),
      (y 1 ^ 2 + y 2 ^ 2 - 1) * Real.exp (y 0) / 2 * u 0 - Real.exp (-(y 0)) / 2 * u 0 +
        Real.exp (y 0) * (y 1 * u 1 + y 2 * u 2)] := fun u => by
    ext i
    fin_cases i <;> simp [L] <;> ring
  refine ⟨L, ?_, hL⟩
  simp only [coord_horo_symm]
  have h : ∀ i : Fin 3, HasFDerivAt (fun z : E3 => z i) (coord i) y := fun i =>
    (coord i).hasFDerivAt
  have he := (h 0).exp
  have h3 : HasFDerivAt (fun z : E3 =>
      ((z 1 ^ 2 + z 2 ^ 2) * Real.exp (z 0) + Real.exp (-(z 0)) - Real.exp (z 0)) / 2) _ y :=
    ((((((h 1).pow 2).add ((h 2).pow 2)).mul he).add (h 0).neg.exp).sub he).mul_const (2 : ℝ)⁻¹
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · refine (he.mul (h 1)).congr_fderiv ?_
    ext u
    simp [hL]
    ring
  · refine (he.mul (h 2)).congr_fderiv ?_
    ext u
    simp [hL]
    ring
  · refine h3.congr_fderiv ?_
    ext u
    simp [hL]
    ring

/-- **The change from horospherical to hyperboloid coordinates is an isometry.** -/
theorem metric_fderiv_coord_horo_symm (y a b : E3) :
    HyperboloidCoord.metric (upperHalfSpaceCoord (UpperHalfSpace.horo.symm y))
      (fderiv ℝ (fun z => upperHalfSpaceCoord (UpperHalfSpace.horo.symm z)) y a)
      (fderiv ℝ (fun z => upperHalfSpaceCoord (UpperHalfSpace.horo.symm z)) y b) =
      warpedMetric Real.exp Real.exp y a b := by
  obtain ⟨L, hL, hLu⟩ := hasFDerivAt_coord_horo_symm y
  set v := upperHalfSpaceCoord (UpperHalfSpace.horo.symm y) with hv
  set T := ((y 1 ^ 2 + y 2 ^ 2) * Real.exp (y 0) + Real.exp (-(y 0)) + Real.exp (y 0)) / 2
  let dT : E3 → ℝ := fun u => (y 1 ^ 2 + y 2 ^ 2 + 1) * Real.exp (y 0) / 2 * u 0 -
    Real.exp (-(y 0)) / 2 * u 0 + Real.exp (y 0) * (y 1 * u 1 + y 2 * u 2)
  have hprod : Real.exp (y 0) * Real.exp (-(y 0)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hT0 : 0 < T := by positivity
  have hT : 1 + ‖v‖ ^ 2 = T ^ 2 := by
    simp only [hv, coord_horo_symm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, T]
    simp
    linear_combination (-1) * hprod
  have hin : ∀ u, ⟪v, L u⟫ = T * dT u := fun u => by
    simp only [hv, coord_horo_symm, hLu, PiLp.inner_apply, Fin.sum_univ_three, T, dT,
      RCLike.inner_apply, conj_trivial]
    simp
    ring
  rw [hL.fderiv, HyperboloidCoord.metric_apply, hT, hin, hin, warpedMetric_apply]
  have hquot : (T ^ 2)⁻¹ * (T * dT a * (T * dT b)) = dT a * dT b := by
    field_simp
  rw [hquot, hLu, hLu]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, dT]
  simp
  linear_combination (a 0 * b 0) * hprod

namespace IsDevelopingCover

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)}

/-- **The projection of a hyperbolic manifold in horospherical coordinates** is a smooth local
isometry from `dr² + e^{2r} (dx² + dy²)`. -/
theorem proj_horo {S : CompleteStructure M}
    (hΦ : IsDevelopingCover isModel_upperHalfSpaceCoord g (S.proj ∘ upperHalfSpacePoint)) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) ∧
      ∀ y a b : E3, g.inner (S.proj (UpperHalfSpace.horo.symm y))
        (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y a)
        (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y b) =
          warpedMetric Real.exp Real.exp y a b := by
  set F : E3 → E3 := fun z => upperHalfSpaceCoord (UpperHalfSpace.horo.symm z)
  have hF : ContDiff ℝ ∞ F := by
    simp only [F, coord_horo_symm]
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have he : (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) =
      (S.proj ∘ upperHalfSpacePoint) ∘ F := funext fun y => by
    simp only [F, Function.comp_apply, upperHalfSpacePoint_coord]
  rw [he]
  refine ⟨hΦ.contMDiff.comp hF.contMDiff, fun y a b => ?_⟩
  have hc := mfderiv_comp y ((hΦ.contMDiff (F y)).mdifferentiableAt (by simp))
    ((hF.contMDiff y).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hc
  rw [hc, ← metric_fderiv_coord_horo_symm]
  exact (Riemannian.form_congr g.inner (congrFun he y) _ _).trans (hΦ.metric_eq (F y) _ _)

end IsDevelopingCover

end Hyperbolic
