/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.RuledMap
import Canon.Lemmas.Skein.BoundaryOrder

/-!
# The derivative of the ruled map

The ruled map between two arcs of the plane (`Skein.ruledMap`) which are smooth on `[0, 1]` and
are read with speeds at most `1 / 4` is smooth on the half-square `Skein.swapSquare`, and its
derivative within the half-square has the Jacobian of the two coordinates as determinant.

## Main results

* `Skein.contDiffOn_ruledMap`: the ruled map is smooth on the half-square.
* `Skein.exists_hasFDerivWithinAt_ruledMap`: the ruled map has a derivative within the
  half-square at each of its points, with the Jacobian as determinant.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein

/-- A coordinate map with a speed between `0` and `1 / 4` sends the half-square into
`[0, 1]`. -/
theorem mapsTo_mul_swapSquare {c : ℝ} (hc : 0 ≤ c) (hc' : 4 * c ≤ 1) :
    MapsTo (fun x : EuclideanSpace ℝ (Fin 2) => c * x 0) swapSquare (Icc 0 1) := by
  intro x hx
  obtain ⟨h0, h4, -⟩ := hx
  exact ⟨mul_nonneg hc h0, by nlinarith⟩

/-- A function which is smooth on `[0, 1]`, read along the first coordinate with a speed at
most `1 / 4`, is smooth on the half-square. -/
theorem contDiffOn_comp_mul_swapSquare {f : ℝ → ℝ} {c : ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 1))
    (hc : 0 ≤ c) (hc' : 4 * c ≤ 1) :
    ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => f (c * x 0)) swapSquare :=
  hf.comp (contDiff_const.mul
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).contDiffOn
    (mapsTo_mul_swapSquare hc hc')

/-- The derivative within the half-square of a function which is smooth on `[0, 1]`, read along
the first coordinate with a speed at most `1 / 4`. -/
theorem hasFDerivWithinAt_comp_mul_swapSquare {f : ℝ → ℝ} {c : ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 1)) (hc : 0 ≤ c) (hc' : 4 * c ≤ 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ swapSquare) :
    HasFDerivWithinAt (fun y : EuclideanSpace ℝ (Fin 2) => f (c * y 0))
      ((c * derivWithin f (Icc 0 1) (c * x 0)) •
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) swapSquare x := by
  have hd : HasDerivWithinAt f (derivWithin f (Icc 0 1) (c * x 0)) (Icc 0 1) (c * x 0) :=
    (hf.differentiableOn (by simp) _ (mapsTo_mul_swapSquare hc hc' hx)).hasDerivWithinAt
  have hg : HasFDerivWithinAt (fun y : EuclideanSpace ℝ (Fin 2) => c * y 0)
      (c • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) swapSquare x :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivWithinAt.const_mul
      c
  have h := hd.comp_hasFDerivWithinAt x hg (mapsTo_mul_swapSquare hc hc')
  rw [smul_smul, mul_comm] at h
  exact h

/-- The ruled map of arcs which are smooth on `[0, 1]`, read with speeds at
most `1 / 4`, is smooth on the half-square. -/
theorem contDiffOn_ruledMap {φ u₀ u₁ v₀ v₁ : ℝ → ℝ} {ca cb : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hu₀ : ContDiffOn ℝ ∞ u₀ (Icc 0 1)) (hu₁ : ContDiffOn ℝ ∞ u₁ (Icc 0 1))
    (hv₀ : ContDiffOn ℝ ∞ v₀ (Icc 0 1)) (hv₁ : ContDiffOn ℝ ∞ v₁ (Icc 0 1))
    (hca : 0 ≤ ca) (hca' : 4 * ca ≤ 1) (hcb : 0 ≤ cb) (hcb' : 4 * cb ≤ 1) :
    ContDiffOn ℝ ∞ (ruledMap φ u₀ u₁ v₀ v₁ ca cb) swapSquare := by
  have hp : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hm : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => (1 - x 1) / 2) swapSquare :=
    ((contDiff_const.sub hp).div_const 2).contDiffOn
  have hq : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => (1 + x 1) / 2) swapSquare :=
    ((contDiff_const.add hp).div_const 2).contDiffOn
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact ((hφ.comp hp).contDiffOn.add
      (hm.mul ((contDiffOn_comp_mul_swapSquare hu₀ hca hca').sub contDiffOn_const))).add
      (hq.mul ((contDiffOn_comp_mul_swapSquare hv₀ hcb hcb').sub contDiffOn_const))
  · exact (hm.mul (contDiffOn_comp_mul_swapSquare hu₁ hca hca')).add
      (hq.mul (contDiffOn_comp_mul_swapSquare hv₁ hcb hcb'))

/-- The ruled map has a derivative within the half-square at each of its
points, whose determinant is the Jacobian `∂₀Ψ₀ ∂₁Ψ₁ - ∂₁Ψ₀ ∂₀Ψ₁`, written with the derivatives
of the arcs within `[0, 1]`. -/
theorem exists_hasFDerivWithinAt_ruledMap {φ u₀ u₁ v₀ v₁ : ℝ → ℝ} {ca cb : ℝ}
    (hφ : ContDiff ℝ ∞ φ)
    (hu₀ : ContDiffOn ℝ ∞ u₀ (Icc 0 1)) (hu₁ : ContDiffOn ℝ ∞ u₁ (Icc 0 1))
    (hv₀ : ContDiffOn ℝ ∞ v₀ (Icc 0 1)) (hv₁ : ContDiffOn ℝ ∞ v₁ (Icc 0 1))
    (hca : 0 ≤ ca) (hca' : 4 * ca ≤ 1) (hcb : 0 ≤ cb) (hcb' : 4 * cb ≤ 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ swapSquare) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivWithinAt (ruledMap φ u₀ u₁ v₀ v₁ ca cb) D swapSquare x ∧
      LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        ((1 - x 1) / 2 * (ca * derivWithin u₀ (Icc 0 1) (ca * x 0)) +
            (1 + x 1) / 2 * (cb * derivWithin v₀ (Icc 0 1) (cb * x 0))) *
          ((v₁ (cb * x 0) - u₁ (ca * x 0)) / 2) -
        (deriv φ (x 1) - (u₀ (ca * x 0) - u₀ 0) / 2 + (v₀ (cb * x 0) - v₀ 0) / 2) *
          ((1 - x 1) / 2 * (ca * derivWithin u₁ (Icc 0 1) (ca * x 0)) +
            (1 + x 1) / 2 * (cb * derivWithin v₁ (Icc 0 1) (cb * x 0))) := by
  have hp : HasFDerivWithinAt (fun y : EuclideanSpace ℝ (Fin 2) => y 1)
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) swapSquare x :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivWithinAt
  have hm : HasFDerivWithinAt (fun y : EuclideanSpace ℝ (Fin 2) => (1 - y 1) / 2)
      ((-(2 : ℝ)⁻¹) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      swapSquare x := by
    have h := (hp.const_sub 1).mul_const (2 : ℝ)⁻¹
    rw [neg_smul, ← smul_neg]
    exact h
  have hq : HasFDerivWithinAt (fun y : EuclideanSpace ℝ (Fin 2) => (1 + y 1) / 2)
      ((2 : ℝ)⁻¹ • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      swapSquare x :=
    (hp.const_add 1).mul_const (2 : ℝ)⁻¹
  have hφ' : HasFDerivWithinAt (fun y : EuclideanSpace ℝ (Fin 2) => φ (y 1))
      (deriv φ (x 1) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      swapSquare x :=
    ((hφ.differentiable (by simp)).differentiableAt.hasDerivAt).comp_hasFDerivWithinAt x hp
  obtain ⟨D₀, h0, h00, h01⟩ : ∃ D₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivWithinAt (fun y => ruledMap φ u₀ u₁ v₀ v₁ ca cb y 0) D₀ swapSquare x ∧
      D₀ (EuclideanSpace.single 0 1) =
        (1 - x 1) / 2 * (ca * derivWithin u₀ (Icc 0 1) (ca * x 0)) +
          (1 + x 1) / 2 * (cb * derivWithin v₀ (Icc 0 1) (cb * x 0)) ∧
      D₀ (EuclideanSpace.single 1 1) =
        deriv φ (x 1) - (u₀ (ca * x 0) - u₀ 0) / 2 + (v₀ (cb * x 0) - v₀ 0) / 2 := by
    refine ⟨_, (hφ'.add (hm.mul ((hasFDerivWithinAt_comp_mul_swapSquare hu₀ hca hca' hx).sub_const
      (u₀ 0)))).add (hq.mul ((hasFDerivWithinAt_comp_mul_swapSquare hv₀ hcb hcb' hx).sub_const
      (v₀ 0))), ?_, ?_⟩
    · simp
    · simp
      ring
  obtain ⟨D₁, h1, h10, h11⟩ : ∃ D₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivWithinAt (fun y => ruledMap φ u₀ u₁ v₀ v₁ ca cb y 1) D₁ swapSquare x ∧
      D₁ (EuclideanSpace.single 0 1) =
        (1 - x 1) / 2 * (ca * derivWithin u₁ (Icc 0 1) (ca * x 0)) +
          (1 + x 1) / 2 * (cb * derivWithin v₁ (Icc 0 1) (cb * x 0)) ∧
      D₁ (EuclideanSpace.single 1 1) = (v₁ (cb * x 0) - u₁ (ca * x 0)) / 2 := by
    refine ⟨_, (hm.mul (hasFDerivWithinAt_comp_mul_swapSquare hu₁ hca hca' hx)).add
      (hq.mul (hasFDerivWithinAt_comp_mul_swapSquare hv₁ hcb hcb' hx)), ?_, ?_⟩
    · simp
    · simp
      ring
  refine ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![D₀, D₁]), ?_, ?_⟩
  · rw [hasFDerivWithinAt_euclidean]
    intro i
    fin_cases i
    · exact h0
    · exact h1
  · rw [HalfPlaneBoundary.det_eq]
    change D₀ (EuclideanSpace.single 0 1) * D₁ (EuclideanSpace.single 1 1) -
      D₀ (EuclideanSpace.single 1 1) * D₁ (EuclideanSpace.single 0 1) = _
    rw [h00, h01, h10, h11]

end Skein
