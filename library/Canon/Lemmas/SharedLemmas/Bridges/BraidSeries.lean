/-
The braiding of dimodules is the braiding of modules over the double.
-/
import Canon.Lemmas.SharedLemmas.Bridges.LieDouble
import Canon.Lemmas.DrinfeldCategory.ConstantAction
import Canon.Lemmas.Quantization.DrinfeldYetter.Constraints

/-!
# The braiding of dimodules and that of modules over the double

`LieBialgebra.Dimodule.braidSeries` is the braiding of two dimodules of a Lie bialgebra `g`, and
`TopologicallyFreeLieModule.braidHom` that of two topologically free modules of a Lie algebra with
an invariant tensor.  This file shows that, for `g` free of finite rank, the first is the second:
the Lie algebra is the double of `g`, with its canonical tensor, and a dimodule `V` gives the module
`V[[ℏ]]` of the double.

## Main results

* `SharedLemmas.casimir_eq_pairEnd`: the infinitesimal braiding of two dimodules is the action of the
  canonical tensor of the double.
* `SharedLemmas.braidSeries_eq_braidHom`: the braiding of two dimodules is that of two modules of the
  double.
-/

open TensorProduct LieBialgebra TopologicallyFreeLieModule

universe u

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SharedLemmas

variable {k g A B : Type u} [CommRing k] [LieRing g] [LieAlgebra k g] {L : LieBialgebra k g}
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] (a : Dimodule L A) (b : Dimodule L B)
  {ι : Type*} [Fintype ι] (e : Module.Basis ι k g)

/-- The infinitesimal braiding of two dimodules is the action of the canonical tensor of the
double. -/
theorem casimir_eq_pairEnd :
    Dimodule.casimir (a.rTensor B) (b.lTensor A) =
      pairEnd (Double.action a).toLinearMap (Double.action b).toLinearMap
        (Double.canonicalTensor L e) := by
  refine TensorProduct.ext' fun v w => ?_
  have h₁ := congrArg (fun t => (a.rTensor B).actMap (TensorProduct.leftComm k A g B (v ⊗ₜ[k] t)))
    (Double.sum_tmul_contractFst e (b.coact w))
  have h₂ := congrArg (fun t => (b.lTensor A).actMap (TensorProduct.assoc k g A B (t ⊗ₜ[k] w)))
    (Double.sum_tmul_contractFst e (a.coact v))
  simp only [tmul_sum, sum_tmul, map_sum, TensorProduct.leftComm_tmul, TensorProduct.assoc_tmul,
    Dimodule.actMap_tmul] at h₁ h₂
  have h₃ : ∀ X Y : Double L, pairEnd (Double.action a).toLinearMap (Double.action b).toLinearMap
      (X ⊗ₜ[k] Y) (v ⊗ₜ[k] w) = Double.action a X v ⊗ₜ[k] Double.action b Y w := fun X Y => rfl
  rw [Dimodule.casimir, Dimodule.contract, Dimodule.contract, Dimodule.rTensor_coact,
    Dimodule.lTensor_coact, Double.canonicalTensor, map_sum, LinearMap.sum_apply]
  simp only [map_add, LinearMap.add_apply, h₃, Double.action_inl, Double.action_inr,
    Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) h₁.symm h₂.symm

/-- **The braiding of two dimodules is the braiding of two modules of the double**, for the
canonical tensor of the double. -/
theorem braidSeries_eq_braidHom [Algebra ℚ k] [Module.Free k A] [Module.Free k B] :
    Dimodule.braidSeries a b =
      (braidHom k (Double L) (Double.canonicalTensor L e) (constModule A (Double.action a))
        (constModule B (Double.action b))).1 := by
  rw [braidHom_val, braidSeries_constModule (Double.action a) (Double.action b)
    (Double.lie_canonicalTensor e), Dimodule.braidSeries, FormalHom.const_comp]
  funext n
  rw [FormalHom.ofSeries_apply, PowerSeries.coeff_halfExp, casimir_eq_pairEnd a b e]

end SharedLemmas
