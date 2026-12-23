import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.NilpotentVector
import Canon.Lemmas.SatakeTheory.Parabolic.Layer

/-!
# The torus acts on weight vectors

A point of a maximal torus with values in an algebra acts on the tangent vectors of a weight space
by the value of the character.

## Main result

* `HopfAlgebra.BorelTorus.tangentAdjoint_weightVector`
-/

noncomputable section

universe u

open TensorProduct

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

/-- **Torus points act on weight vectors by characters.** -/
theorem tangentAdjoint_weightVector {β : X} {ξ : PointDerivation k H} (hξ : ξ ∈ P.weightSpace β)
    {R : Type u} [CommRing R] [Algebra k R] (s : Multiplicative X →* R) :
    tangentAdjoint (Points.ofAlgHom k H ((AddMonoidAlgebra.lift k R X s).comp
        (P.torus : H →ₐ[k] AddMonoidAlgebra k X)))
        (tangentBaseChange (Algebra.ofId k R) (pointTangent k H ξ)) =
      s (Multiplicative.ofAdd β) • tangentBaseChange (Algebra.ofId k R) (pointTangent k H ξ) := by
  let θ : H ⊗[k] H →ₗ[k] AddMonoidAlgebra k X := (TensorProduct.lid k _).toLinearMap ∘ₗ
    TensorProduct.map (PointDerivation.toForm k H ξ)
      (P.torus : H →ₐ[k] AddMonoidAlgebra k X).toLinearMap
  have hθ (a : H) : θ (conjugationCoaction k H a) =
      AddMonoidAlgebra.single β (PointDerivation.toForm k H ξ a) := by
    refine sub_eq_zero.1 (eq_zero_of_forall_lift (fun x hx =>
      let ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℤ hx
      ⟨φ.toAddMonoidHom, hφ⟩) fun s => ?_)
    have h := LinearMap.congr_fun (congrArg (PointDerivation.toForm k H)
      (P.mem_weightSpace.1 hξ s)) a
    rw [PointDerivation.adjoint_apply, ← rid_lTensor_conjugationCoaction] at h
    have h' (t : H ⊗[k] H) : AddMonoidAlgebra.lift k k X s (θ t) = PointDerivation.toForm k H ξ
        (TensorProduct.rid k H ((P.torusPoint s).toLinearMap.lTensor H t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => simp [θ, torusPoint, mul_comm]
    rw [map_sub, h', h]
    simp [mul_comm]
  refine Subtype.ext (LinearMap.ext fun a => ?_)
  have hv (x : H) : (tangentBaseChange (Algebra.ofId k R) (pointTangent k H ξ) : H →ₗ[k] R) x =
      algebraMap k R (PointDerivation.toForm k H ξ x) := rfl
  have h (t : H ⊗[k] H) : (Algebra.TensorProduct.lift
      (tangentAlgHom (tangentBaseChange (Algebra.ofId k R) (pointTangent k H ξ)))
      ((inlAlgHom k R).comp ((AddMonoidAlgebra.lift k R X s).comp
        (P.torus : H →ₐ[k] AddMonoidAlgebra k X))) (fun _ _ => Commute.all _ _) t).snd =
      AddMonoidAlgebra.lift k R X s (θ t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, TrivSqZeroExt.snd_add, hx, hy]
    | tmul x y => simp [θ, hv, Algebra.smul_def, mul_comm]
  refine (SatakeTheory.Parabolic.tangentAdjoint_apply _ _ a).trans ((h _).trans ?_)
  rw [hθ]
  simp [hv, Algebra.smul_def, mul_comm]

end HopfAlgebra.BorelTorus

end
