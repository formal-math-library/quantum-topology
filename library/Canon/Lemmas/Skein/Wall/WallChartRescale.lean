/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.Fibred.AffineChart

/-!
# Rescaling a wall chart

A wall chart (`Skein.KRel.IsWallChart`) rescaled in the base, by a factor `r > 0`, is a wall
chart: the wall stays the line `x = 0` and heights stay the third coordinate.  So a family of
germs of tangles which moves only over the disc of radius `r` of a wall chart moves only over
the unit disc of another wall chart.

## Main statements

* `Skein.KRel.vertScale`: the scaling of the vertical direction of `ℝ³`, with positive
  determinant for a positive factor (`Skein.KRel.det_vertScale_pos`).
* `Skein.KRel.IsWallChart.exists_rescale`: the rescaled wall chart.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-! ### Vertical scalings of `ℝ³` -/

/-- The scaling `x ↦ (x₀, x₁, μ x₂)` of the vertical direction of `ℝ³` by the factor `μ ≠ 0`,
as a continuous linear equivalence. -/
def vertScale (μ : ℝ) (hμ : μ ≠ 0) : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.id ℝ _ +
      (μ - 1) • (EuclideanSpace.proj 2).smulRight (EuclideanSpace.single 2 1))
    (ContinuousLinearMap.id ℝ _ +
      (μ⁻¹ - 1) • (EuclideanSpace.proj 2).smulRight (EuclideanSpace.single 2 1))
    (fun x => by
      ext i
      fin_cases i
      · simp
      · simp
      · simp
        field_simp
        ring)
    (fun x => by
      ext i
      fin_cases i
      · simp
      · simp
      · simp
        field_simp
        ring)

/-- The coordinates of a vertical scaling. -/
theorem vertScale_apply (μ : ℝ) (hμ : μ ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    vertScale μ hμ x = !₂[x 0, x 1, μ * x 2] := by
  ext i
  fin_cases i
  · simp [vertScale]
  · simp [vertScale]
  · simp [vertScale]
    ring

/-- A vertical scaling by a positive factor has positive determinant: it is the square of the
scaling by the square root. -/
theorem det_vertScale_pos {μ : ℝ} (hμ : 0 < μ) :
    0 < ((vertScale μ hμ.ne' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))).det := by
  have hν : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hsq : ((vertScale μ hμ.ne' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      ((vertScale (Real.sqrt μ) hν.ne' :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
      ((vertScale (Real.sqrt μ) hν.ne' :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    ext1 x
    change vertScale μ hμ.ne' x = vertScale (Real.sqrt μ) hν.ne' (vertScale (Real.sqrt μ) hν.ne' x)
    rw [vertScale_apply, vertScale_apply, vertScale_apply]
    ext i
    fin_cases i
    · simp
    · simp
    · simp
      rw [← mul_assoc, Real.mul_self_sqrt hμ.le]
  change 0 < LinearMap.det ((vertScale μ hμ.ne' :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
  rw [hsq, LinearMap.det_comp]
  have hne : LinearMap.det ((vertScale (Real.sqrt μ) hν.ne' :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
    (LinearEquiv.isUnit_det' (vertScale (Real.sqrt μ) hν.ne').toLinearEquiv).ne_zero
  exact mul_self_pos.2 hne

/-! ### Rescaling a wall chart -/

/-- **A wall chart rescaled in the base.**  For every `r > 0` there is a wall chart whose base
chart is the given one divided by `r`: its closed unit disc is the closed disc of radius `r` of
the given chart. -/
theorem IsWallChart.exists_rescale {o : Manifold.Orientation I S} {W : Set S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ) {r : ℝ} (hr : 0 < r) :
    ∃ e' ψ', IsWallChart o W e' ψ' ∧ ∀ v, e'.symm v = e.symm (r • v) := by
  have hr' : 0 < r⁻¹ := inv_pos.2 hr
  have hB : Reidemeister.shadowL (vertScale r⁻¹ hr'.ne' (EuclideanSpace.single 2 1)) = 0 := by
    rw [vertScale_apply]
    ext i
    fin_cases i <;> simp
  obtain ⟨e', he'⟩ := hψ.isFibreChart.exists_comp_affine (vertScale r⁻¹ hr'.ne') hB
    (det_vertScale_pos hr') 0 hr
  have hcoord : ∀ q : EuclideanSpace ℝ (Fin 3),
      (0 : EuclideanSpace ℝ (Fin 3)) + r • vertScale r⁻¹ hr'.ne' q = !₂[r * q 0, r * q 1, q 2] := by
    intro q
    rw [vertScale_apply, zero_add]
    ext i
    fin_cases i
    · simp
    · simp
    · simp
      field_simp
  have hsymm : ∀ v, e'.symm v = e.symm (r • v) := by
    intro v
    have h1 := he'.proj !₂[v 0, v 1, 0]
    have h2 := hψ.isFibreChart.proj !₂[r * v 0, r * v 1, 0]
    have h3 : (!₂[(!₂[v 0, v 1, 0] : EuclideanSpace ℝ (Fin 3)) 0,
        (!₂[v 0, v 1, 0] : EuclideanSpace ℝ (Fin 3)) 1] : EuclideanSpace ℝ (Fin 2)) = v := by
      ext i
      fin_cases i <;> simp
    have h4 : (!₂[(!₂[r * v 0, r * v 1, 0] : EuclideanSpace ℝ (Fin 3)) 0,
        (!₂[r * v 0, r * v 1, 0] : EuclideanSpace ℝ (Fin 3)) 1] : EuclideanSpace ℝ (Fin 2)) =
        r • v := by
      ext i
      fin_cases i <;> simp
    rw [h3] at h1
    rw [h4] at h2
    rw [← h1, ← h2, hcoord]
    simp
  refine ⟨e', _, ⟨he', fun q => ?_, fun x hx => ?_⟩, hsymm⟩
  · change (ψ ((0 : EuclideanSpace ℝ (Fin 3)) + r • vertScale r⁻¹ hr'.ne' q)).2 = q 2
    rw [hψ.height, hcoord]
    simp
  · have hx' : e.symm (r • e' x) = x := by rw [← hsymm, e'.left_inv hx]
    have hxe : x ∈ e.source := by
      rw [← hx']
      exact e.map_target (by rw [hψ.isFibreChart.target_eq]; exact mem_univ _)
    have hex : e x = r • e' x := by
      rw [← hx', e.right_inv (by rw [hψ.isFibreChart.target_eq]; exact mem_univ _), hx']
    rw [hψ.mem_wall_iff x hxe, hex]
    simp [hr.ne']

end Skein.KRel
