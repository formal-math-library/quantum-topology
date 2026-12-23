/-
Derivatives along quaternions on the product of the line with a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.SeibergWitten.VortexSurface.Basic

/-!
# Derivatives along quaternions

The tangent vectors of the product of the line with a framed three-manifold are quaternions. The
derivative of a function along such a vector is its differential, and a combination of the
derivatives along the frame of the product.

## Main results

* `SeibergWitten.VortexSurface.unitBasis`: the units as an orthonormal basis.
* `SeibergWitten.VortexSurface.pathDeriv_eq_mfderiv_apply`: the derivatives as a differential.
* `SeibergWitten.VortexSurface.pathDeriv_unit_eq_frameDeriv`: the derivatives along the frame.
-/

open Manifold FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The components of the units. -/
theorem components_unit : ((unit 0).re = 1 ∧ (unit 0).imI = 0 ∧ (unit 0).imJ = 0 ∧
    (unit 0).imK = 0) ∧ ((unit 1).re = 0 ∧ (unit 1).imI = 1 ∧ (unit 1).imJ = 0 ∧ (unit 1).imK = 0) ∧
    ((unit 2).re = 0 ∧ (unit 2).imI = 0 ∧ (unit 2).imJ = 1 ∧ (unit 2).imK = 0) ∧
    ((unit 3).re = 0 ∧ (unit 3).imI = 0 ∧ (unit 3).imJ = 0 ∧ (unit 3).imK = 1) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The components of a quaternion. -/
theorem inner_unit_left (h : ℍ[ℝ]) : ⟪unit 0, h⟫ = h.re ∧ ⟪unit 1, h⟫ = h.imI ∧
    ⟪unit 2, h⟫ = h.imJ ∧ ⟪unit 3, h⟫ = h.imK := by
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  simp [components_unit]

/-- A quaternion is the combination of the units with its components. -/
theorem sum_inner_unit_smul (h : ℍ[ℝ]) : ∑ k, ⟪unit k, h⟫ • unit k = h := by
  obtain ⟨h0, h1, h2, h3⟩ := inner_unit_left h
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  ext <;> simp [components_unit]

/-- The units are an orthonormal basis of the quaternions. -/
def unitBasis : OrthonormalBasis (Fin 4) ℝ ℍ[ℝ] :=
  OrthonormalBasis.mk (v := unit)
    (by
      rw [orthonormal_iff_ite]
      intro i j
      obtain ⟨h0, h1, h2, h3⟩ := inner_unit_left (unit j)
      fin_cases i
      · refine h0.trans ?_
        fin_cases j <;> rfl
      · refine h1.trans ?_
        fin_cases j <;> rfl
      · refine h2.trans ?_
        fin_cases j <;> rfl
      · refine h3.trans ?_
        fin_cases j <;> rfl)
    fun q _ => by
      rw [← sum_inner_unit_smul q]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

@[simp]
theorem unitBasis_apply (k : Fin 4) : unitBasis k = unit k := by
  simp [unitBasis]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W} {t : ℝ} {y : Y}

/-- Tangent vectors are combinations of the frame. -/
theorem tangentVector_eq_sum (p : ℝ × Y) (h : ℍ[ℝ]) :
    tangentVector e p h = ∑ k : Fin 4, ⟪unit k, h⟫ • cylinderFrame e k p := by
  obtain ⟨h0, h1, h2, h3⟩ := inner_unit_left h
  rw [sum_smul_cylinderFrame]
  refine Prod.ext h0.symm (Eq.trans ?_ (Fin.sum_univ_three fun i : Fin 3 =>
    (⟪unit i.succ, h⟫ • e i p.2 : EuclideanSpace ℝ (Fin 3))).symm)
  show _ = (⟪unit 1, h⟫ • e 0 p.2 + ⟪unit 2, h⟫ • e 1 p.2 + ⟪unit 3, h⟫ • e 2 p.2 :
    EuclideanSpace ℝ (Fin 3))
  rw [h1, h2, h3]
  rfl

/-- The frame of the product is that of the units. -/
theorem tangentVector_unit (p : ℝ × Y) (k : Fin 4) :
    tangentVector e p (unit k) = cylinderFrame e k p := by
  rw [tangentVector_eq_sum, Finset.sum_eq_single k]
  · rw [← unitBasis_apply, unitBasis.inner_eq_one, one_smul]
  · intro j _ hj
    rw [← unitBasis_apply, ← unitBasis_apply, unitBasis.inner_eq_zero hj, zero_smul]
  · simp

/-- Derivatives are combinations of those along the units. -/
theorem pathDeriv_eq_sum (f : ℝ → Y → W) (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    pathDeriv e f t y h = ∑ k, ⟪unit k, h⟫ • pathDeriv e f t y (unit k) := by
  obtain ⟨h0, h1, h2, h3⟩ := inner_unit_left h
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  simp [pathDeriv, unit]

/-- The derivative along a unit is the derivative along the frame of the product. -/
theorem pathDeriv_unit_eq_frameDeriv
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun p : ℝ × Y => f p.1 p.2) (t, y))
    (k : Fin 4) : pathDeriv e f t y (unit k) =
      frameDeriv (cylinderFrame e) k (fun p : ℝ × Y => f p.1 p.2) (t, y) := by
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [frameDeriv_cylinderFrame_zero hf]
    simp [pathDeriv, unit]
  · rw [frameDeriv_cylinderFrame_succ hf]
    fin_cases k <;> simp [pathDeriv, unit]

/-- The derivative along a quaternion is the differential of the tangent vector. -/
theorem pathDeriv_eq_mfderiv_apply
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun p : ℝ × Y => f p.1 p.2) (t, y))
    (h : ℍ[ℝ]) : pathDeriv e f t y h =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun p : ℝ × Y => f p.1 p.2) (t, y)
        (tangentVector e (t, y) h) := by
  rw [pathDeriv_eq_sum, tangentVector_eq_sum]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans (map_sum (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W)
    (fun p : ℝ × Y => f p.1 p.2) (t, y)) _ _).symm
  rw [pathDeriv_unit_eq_frameDeriv hf]
  exact ((mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun p : ℝ × Y => f p.1 p.2) (t, y)).map_smul
    _ _).symm

end SeibergWitten.VortexSurface
