/-
The areas of flat discs in ℂ³.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BorderedOrientation
import Canon.Lemmas.Manifold.Integral.ProductStokes
import Canon.Lemmas.SkeinCount.FlatModel
import Canon.Lemmas.SkeinCount.UnitDiscArea

/-!
# The areas of flat discs

The image of the closed disc under a linear map `A : ℂ → ℂ³` has the area `π ω(A 1, A i)`.

## Main results

* `SkeinsOnBranes.Flat.area_linear`: the area of a flat disc.
* `SkeinsOnBranes.Flat.area_linear_pos_iff`: its sign.
-/

noncomputable section

open Canon.Models.CayleyDisc (Surface val)
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Flat

variable (A : ℂ →L[ℝ] Fin 3 → ℂ)

/-- The form on a real plane. -/
theorem form_linear (v w : ℂ) :
    form ![A v, A w] = form ![A 1, A Complex.I] * (v.re * w.im - v.im * w.re) := by
  have h (z : ℂ) : A z = z.re • A 1 + z.im • A Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg A (by simp [Complex.re_add_im])
  rw [h v, h w]
  simp [form_apply, Fin.sum_univ_three]
  ring

variable {A} in
/-- A linear map is injective when the form does not vanish on its plane. -/
theorem injective_of_form_ne_zero (h : form ![A 1, A Complex.I] ≠ 0) : Function.Injective A := by
  refine (injective_iff_map_eq_zero A).2 fun v hv => Complex.normSq_eq_zero.1 ?_
  have h1 : form ![A v, A (Complex.I * v)] = 0 := by simp [hv, form_apply]
  rw [form_linear] at h1
  simpa [Complex.normSq_apply] using (mul_eq_zero.1 h1).resolve_left h

/-- The derivative of a flat disc. -/
theorem mfderiv_linear_val (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun q : Surface => A (val q)) p v =
      A (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) val p v) :=
  DFunLike.congr_fun (A.hasFDerivAt.hasMFDerivAt.comp p
    ((Disc.contMDiff_val.mdifferentiable (by norm_num)) p).hasMFDerivAt).mfderiv v

/-- **The area of a flat disc.** -/
theorem area_linear :
    Manifold.integral (𝓡∂ 2) (SkeinCount.BorderedRiemannSurface.orientation Surface)
      (Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun p => A (val p)) symplectic.toFun) =
    form ![A 1, A Complex.I] * Real.pi := by
  refine Eq.trans (congrArg (Manifold.integral (𝓡∂ 2) _) (funext fun p =>
    ContinuousAlternatingMap.ext fun v => ?_)) ((Manifold.integral_smul_top _
      finrank_euclideanSpace_fin.symm (form ![A 1, A Complex.I]) _).trans
        (congrArg (form ![A 1, A Complex.I] * ·) Disc.integral_area))
  let x (k : Fin 2) : ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) val p (v k)
  refine (congrArg form (a₂ := ![A (x 0), A (x 1)]) (funext (Fin.forall_fin_two.2
    ⟨mfderiv_linear_val A p (v 0), mfderiv_linear_val A p (v 1)⟩))).trans
      ((form_linear A _ _).trans (congrArg (form ![A 1, A Complex.I] * ·) ?_))
  exact (Manifold.FlatKahlerPlane.area_apply (x 0) (x 1)).symm.trans
    (congrArg Manifold.FlatKahlerPlane.area (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))

/-- **The sign of the area.** -/
theorem area_linear_pos_iff :
    0 < Manifold.integral (𝓡∂ 2) (SkeinCount.BorderedRiemannSurface.orientation Surface)
      (Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun p => A (val p)) symplectic.toFun) ↔
    0 < form ![A 1, A Complex.I] := by
  rw [area_linear, mul_pos_iff_of_pos_right Real.pi_pos]

end SkeinsOnBranes.Flat
