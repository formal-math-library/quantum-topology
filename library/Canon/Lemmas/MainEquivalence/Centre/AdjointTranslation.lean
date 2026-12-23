import Canon.ClassicalLanglands.AdjointComodule
import Canon.Lemmas.SatakeTheory.Centre.Ideal

/-!
# The adjoint representation and central points

Points of an affine group that differ by a central point act alike on its Lie algebra.

## Main results

* `HopfAlgebra.lTensor_adjointCoact_mul`.
-/

noncomputable section

universe u

open WithConv SatakeTheory
open scoped TensorProduct

namespace HopfAlgebra

variable {k : Type u} [Field k] {H R : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing R] [Algebra k R]

/-- The action of a point on the Lie algebra is given by its conjugations. -/
theorem evalTensor_lTensor_adjointCoact (g : H →ₐ[k] R) (ξ : PointDerivation k H) (f : H) :
    evalTensor k H R (g.toLinearMap.lTensor _ (adjointCoact k H ξ)) f =
      TensorProduct.lid k R ((PointDerivation.toForm k H ξ).rTensor R
        (Algebra.TensorProduct.map (AlgHom.id k H) g (conjugationAlgHom k H f))) := by
  have h (z : PointDerivation k H ⊗[k] H) :
      evalTensor k H R (g.toLinearMap.lTensor _ z) f = g (evalTensor k H H z f) := by
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul ξ a => simp
  rw [h, evalTensor_adjointCoact, conjugatedForm_apply]
  induction conjugationAlgHom k H f with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp

/-- **Points that differ by a central point act alike** on the Lie algebra. -/
theorem lTensor_adjointCoact_mul {z : WithConv (H →ₐ[k] R)} (hz : IsCentralPoint z)
    (g : WithConv (H →ₐ[k] R)) (ξ : PointDerivation k H) :
    (g * z).ofConv.toLinearMap.lTensor _ (adjointCoact k H ξ) =
      g.ofConv.toLinearMap.lTensor _ (adjointCoact k H ξ) := by
  refine evalTensor_injective (LinearMap.ext fun f => ?_)
  rw [evalTensor_lTensor_adjointCoact, evalTensor_lTensor_adjointCoact]
  let r : R →ₐ[k] H ⊗[k] R := Algebra.TensorProduct.includeRight
  have key (a : WithConv (H →ₐ[k] R)) := comp_conjugationAlgHom
    (Algebra.TensorProduct.map (AlgHom.id k H) a.ofConv)
  simp only [Algebra.TensorProduct.map_comp_includeRight,
    Algebra.TensorProduct.map_comp_includeLeft] at key
  have hm : Points.ofAlgHom k H (r.comp (g * z).ofConv) =
      Points.ofAlgHom k H (r.comp g.ofConv) * Points.ofAlgHom k H (r.comp z.ofConv) :=
    Units.ext (by
      rw [Units.val_mul, Points.val_ofAlgHom, Points.val_ofAlgHom, Points.val_ofAlgHom]
      exact congrArg toConv (AlgHom.comp_convMul_distrib r g z))
  have hc : Commute (Points.ofAlgHom k H (r.comp z.ofConv))
      (Points.ofAlgHom k H (Algebra.TensorProduct.includeLeft.comp (AlgHom.id k H))) :=
    Units.ext (by
      rw [Units.val_mul, Units.val_mul, Points.val_ofAlgHom, Points.val_ofAlgHom]
      exact hz _ r _)
  have h : (Algebra.TensorProduct.map (AlgHom.id k H) (g * z).ofConv).comp
      (conjugationAlgHom k H) =
        (Algebra.TensorProduct.map (AlgHom.id k H) g.ofConv).comp (conjugationAlgHom k H) := by
    have e := (key (g * z)).trans (Eq.trans ?_ (key g).symm)
    · simpa [Points.val_ofAlgHom] using congrArg (fun p => p.val.ofConv) e
    · change Points.ofAlgHom k H (r.comp _) * _ * (Points.ofAlgHom k H (r.comp _))⁻¹ = _
      rw [hm, mul_inv_rev, mul_assoc (Points.ofAlgHom k H (r.comp g.ofConv)), hc.eq, mul_assoc,
        mul_assoc, mul_inv_cancel_left, ← mul_assoc]
  exact congrArg (fun φ : H →ₐ[k] H ⊗[k] R => TensorProduct.lid k R
    ((PointDerivation.toForm k H ξ).rTensor R (φ f))) h

end HopfAlgebra

end
