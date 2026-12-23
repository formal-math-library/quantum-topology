/-
Infinitesimal invariance of functions of two points.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.Points

/-!
# Infinitesimal invariance

Tangent vectors at the unit of an affine group act on pairs of linear forms by convolution from the
left and from the right. Both actions agree at functions that are invariant under conjugation.

## Main results

* `StatementNotions.CommutingPairs.dualDistrib_add_eq`
-/

noncomputable section

open AffineGroup HopfAlgebra TensorProduct Coalgebra

namespace StatementNotions.CommutingPairs

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H]

/-- The product of two points in terms of the comultiplication. -/
theorem hom_mul_eq {A : Type*} [CommRing A] [Algebra ℂ A] (x y : Points ℂ H A) (a : H) :
    (x * y).hom a = ∑ i ∈ (ℛ ℂ a).index, x.hom ((ℛ ℂ a).left i) * y.hom ((ℛ ℂ a).right i) := by
  rw [Points.mul_hom]
  simp [← (ℛ ℂ a).eq]

/-- **Infinitesimal invariance**: a function of two points that is invariant under conjugation is
invariant under tangent vectors at the unit. -/
theorem dualDistrib_add_eq {F : H ⊗[ℂ] H}
    (hF : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g x y : Points ℂ H A),
      Algebra.TensorProduct.productMap (g * x * g⁻¹).hom (g * y * g⁻¹).hom F =
        Algebra.TensorProduct.productMap x.hom y.hom F)
    (ξ : PointDerivation ℂ H) (u v : WithConv (H →ₗ[ℂ] ℂ)) :
    dualDistrib ℂ H H ((.toConv (PointDerivation.toForm ℂ H ξ) * u).ofConv ⊗ₜ v.ofConv) F +
        dualDistrib ℂ H H (u.ofConv ⊗ₜ (.toConv (PointDerivation.toForm ℂ H ξ) * v).ofConv) F =
      dualDistrib ℂ H H ((u * .toConv (PointDerivation.toForm ℂ H ξ)).ofConv ⊗ₜ v.ofConv) F +
        dualDistrib ℂ H H (u.ofConv ⊗ₜ (v * .toConv (PointDerivation.toForm ℂ H ξ)).ofConv) F := by
  let g : Points ℂ H (H ⊗[ℂ] (H ⊗[ℂ] H)) := .of Algebra.TensorProduct.includeLeft
  let x : Points ℂ H (H ⊗[ℂ] (H ⊗[ℂ] H)) :=
    .of (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft)
  let y : Points ℂ H (H ⊗[ℂ] (H ⊗[ℂ] H)) :=
    .of (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight)
  let Φ : H ⊗[ℂ] (H ⊗[ℂ] H) →ₗ[ℂ] ℂ := dualDistrib ℂ H (H ⊗[ℂ] H)
    (PointDerivation.toForm ℂ H ξ ⊗ₜ dualDistrib ℂ H H (u.ofConv ⊗ₜ v.ofConv))
  have h := congrArg Φ (hF _ g (x * g) (y * g))
  rw [show g * (x * g) * g⁻¹ = g * x by group, show g * (y * g) * g⁻¹ = g * y by group] at h
  have hε (u : WithConv (H →ₗ[ℂ] ℂ)) (a : H) :
      u a = ∑ i ∈ (ℛ ℂ a).index, counit (R := ℂ) ((ℛ ℂ a).left i) * u ((ℛ ℂ a).right i) := by
    conv_lhs => rw [← one_mul u, (ℛ ℂ a).convMul_apply]
    rfl
  have hε' (u : WithConv (H →ₗ[ℂ] ℂ)) (a : H) :
      u a = ∑ i ∈ (ℛ ℂ a).index, u ((ℛ ℂ a).left i) * counit (R := ℂ) ((ℛ ℂ a).right i) := by
    conv_lhs => rw [← mul_one u, (ℛ ℂ a).convMul_apply]
    rfl
  have h1 : dualDistrib ℂ H H ((.toConv (PointDerivation.toForm ℂ H ξ) * u).ofConv ⊗ₜ v.ofConv) +
      dualDistrib ℂ H H (u.ofConv ⊗ₜ (.toConv (PointDerivation.toForm ℂ H ξ) * v).ofConv) =
        Φ ∘ₗ (Algebra.TensorProduct.productMap (g * x).hom (g * y).hom).toLinearMap :=
    TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.add_apply,
        Algebra.TensorProduct.productMap_apply_tmul, hom_mul_eq, Finset.sum_mul_sum, map_sum]
      change (WithConv.toConv (PointDerivation.toForm ℂ H ξ) * u) a * v b +
        u a * (WithConv.toConv (PointDerivation.toForm ℂ H ξ) * v) b = _
      rw [(ℛ ℂ a).convMul_apply, (ℛ ℂ b).convMul_apply, hε u a, hε v b]
      simp only [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Φ, g, x, y, PointDerivation.toForm_mul]
      ring
  have h2 : dualDistrib ℂ H H ((u * .toConv (PointDerivation.toForm ℂ H ξ)).ofConv ⊗ₜ v.ofConv) +
      dualDistrib ℂ H H (u.ofConv ⊗ₜ (v * .toConv (PointDerivation.toForm ℂ H ξ)).ofConv) =
        Φ ∘ₗ (Algebra.TensorProduct.productMap (x * g).hom (y * g).hom).toLinearMap :=
    TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.add_apply,
        Algebra.TensorProduct.productMap_apply_tmul, hom_mul_eq, Finset.sum_mul_sum, map_sum]
      change (u * WithConv.toConv (PointDerivation.toForm ℂ H ξ)) a * v b +
        u a * (v * WithConv.toConv (PointDerivation.toForm ℂ H ξ)) b = _
      rw [(ℛ ℂ a).convMul_apply, (ℛ ℂ b).convMul_apply, hε' u a, hε' v b]
      simp only [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Φ, g, x, y, PointDerivation.toForm_mul]
      ring
  exact (LinearMap.congr_fun h1 F).trans (h.trans (LinearMap.congr_fun h2 F).symm)

end StatementNotions.CommutingPairs

end
