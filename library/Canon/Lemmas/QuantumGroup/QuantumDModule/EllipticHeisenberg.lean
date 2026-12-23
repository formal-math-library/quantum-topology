/-
The elliptic double of a factorizable ribbon Hopf algebra is the Heisenberg double.
-/
import Canon.Lemmas.FurtherTheory.QuantumDModule.EllipticBasis
import Canon.Lemmas.QuantumGroup.QuantumDModule.DiffOpBasis
import Canon.Lemmas.QuantumGroup.QuantumDModule.Factorizable
import Canon.Lemmas.QuantumGroup.QuantumDModule.RestrictedOperators
import Canon.QuantumGroup.QuantumDModule.LocallyFinitePart

/-!
# The elliptic double and the Heisenberg double

Multiplication identifies the elliptic double `D_q(U)` with `O ⊗ O` and Jordan's algebra `D_U`, the
Heisenberg double, with `O ⊗ U`.  Under these identifications the homomorphism `D_q(U) → D_U` that
extends Rosso's map `f ↦ (f ⊗ id)(R₂₁ R)` is the identity on the first factor and Rosso's map on
the second.  So it is injective where Rosso's map is, as for every factorizable `U`, and an
isomorphism onto `O ⊗ U'` where Rosso's map is one of `O` onto the locally finite part `U'`.

## Main results

* `Hopf.RibbonCompletion.DiffOp.ofEllipticDouble_mulGenerators`: the values of the homomorphism.
* `Hopf.RibbonCompletion.IsFactorizable.injective_ofEllipticDouble`: it is injective for
  factorizable `U`.
* `Hopf.RibbonCompletion.DiffOp.injective_and_range_ofEllipticDouble`: the isomorphism of the
  elliptic double with the Heisenberg double `U' ⋉ O`.
-/

open TensorProduct FurtherTheory

noncomputable section

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  [𝓡.LOperators]

namespace DiffOp

/-- **The values of the homomorphism.**  It is the identity on the first copy of `O` and Rosso's map
`e` on the second. -/
theorem ofEllipticDouble_mulGenerators {e : 𝓡.coefficientSpace →ₗ[k] U}
    (he : ∀ W hW ω, e (𝓡.coefficient W hW ω) = entry U ω (𝓡.monodromy W hW)) :
    (ofEllipticDouble 𝓡).toLinearMap ∘ₗ mulGenerators 𝓡 =
      (LinearMap.mul' k 𝓡.DiffOp ∘ₗ TensorProduct.map (ofA 𝓡) (ofU 𝓡).toLinearMap) ∘ₗ
        e.lTensor 𝓡.coefficientSpace := by
  refine TensorProduct.ext' fun c d => ?_
  obtain ⟨V, hV, ω, rfl⟩ := exists_coefficient c
  obtain ⟨W, hW, ψ, rfl⟩ := exists_coefficient d
  have h : ∀ (b : Bool) (Z : FDRep k U) (hZ : 𝓡.category Z) (χ : Module.Dual k (Module.End k Z.V)),
      ofEllipticDouble 𝓡 (EllipticDouble.proj 𝓡
        (EllipticDouble.generator 𝓡 b (𝓡.coefficient Z hZ χ))) =
      entry _ χ (Algebra.TensorProduct.map (AlgHom.id k (Module.End k Z.V)) (ofEllipticDouble 𝓡)
        ((EllipticDouble.proj 𝓡).toLinearMap.lTensor _
          (EllipticDouble.generatorMatrix 𝓡 b Z hZ))) := fun b Z hZ χ => by
    rw [← EllipticAction.entry_proj]
    exact (lid_rTensor_lTensor χ (ofEllipticDouble 𝓡).toLinearMap _).symm
  refine (map_mul (ofEllipticDouble 𝓡) _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · refine (h false V hV ω).trans ((congrArg _ (map_ofEllipticDouble V hV).1).trans ?_)
    exact entry_matA 𝓡 V hV ω
  · refine (h true W hW ψ).trans ((congrArg _ (map_ofEllipticDouble W hW).2).trans ?_)
    rw [he]
    exact lid_rTensor_lTensor ψ _ _

set_option maxSynthPendingDepth 3 in
/-- The homomorphism is injective where Rosso's map is. -/
theorem injective_ofEllipticDouble {e : 𝓡.coefficientSpace →ₗ[k] U}
    (he : ∀ W hW ω, e (𝓡.coefficient W hW ω) = entry U ω (𝓡.monodromy W hW))
    (hi : Function.Injective e) : Function.Injective (ofEllipticDouble 𝓡) := by
  have h : Function.Injective ((ofEllipticDouble 𝓡).toLinearMap ∘ₗ mulGenerators 𝓡) := by
    rw [ofEllipticDouble_mulGenerators he]
    exact (injective_mul_ofA_ofU 𝓡).comp
      (Module.Flat.lTensor_preserves_injective_linearMap e hi)
  exact (Function.Injective.of_comp_iff' _ (bijective_mulGenerators 𝓡)).1 h

/-- **The elliptic double is the Heisenberg double.**  If Rosso's map `f ↦ (f ⊗ id)(R₂₁ R)` is an
isomorphism `e` of the space `O` of matrix coefficients onto the locally finite part `U'` of `U`,
then its extension `D_q(U) → D_U` is an isomorphism onto the part `O ⊗ U'` of `D_U = O ⊗ U`. -/
theorem injective_and_range_ofEllipticDouble
    {e : 𝓡.coefficientSpace ≃ₗ[k] (locallyFinitePart k U).1}
    (he : ∀ W hW ω, (e (𝓡.coefficient W hW ω) : U) = entry U ω (𝓡.monodromy W hW)) :
    Function.Injective (ofEllipticDouble 𝓡) ∧
      LinearMap.range (ofEllipticDouble 𝓡).toLinearMap = LinearMap.range (ofA 𝓡) *
        (locallyFinitePart k U).1.toSubmodule.map (ofU 𝓡).toLinearMap := by
  let e' : 𝓡.coefficientSpace →ₗ[k] U := (locallyFinitePart k U).1.val.toLinearMap ∘ₗ e.toLinearMap
  refine ⟨injective_ofEllipticDouble (e := e') he (Subtype.val_injective.comp e.injective), ?_⟩
  rw [← LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (bijective_mulGenerators 𝓡).2), ofEllipticDouble_mulGenerators
    (e := e') he]
  refine le_antisymm ?_ (Submodule.mul_le.2 ?_)
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
    | tmul c d => exact Submodule.mul_mem_mul ⟨c, rfl⟩ ⟨e' d, (e d).2, rfl⟩
  · rintro _ ⟨c, rfl⟩ _ ⟨u, hu, rfl⟩
    exact ⟨c ⊗ₜ[k] e.symm ⟨u, hu⟩, by simp [e']⟩

end DiffOp

/-- **For factorizable `U` the elliptic double embeds in the Heisenberg double.** -/
theorem IsFactorizable.injective_ofEllipticDouble (h : 𝓡.IsFactorizable) :
    Function.Injective (DiffOp.ofEllipticDouble 𝓡) :=
  let ⟨_, hi, he⟩ := h.exists_injective
  DiffOp.injective_ofEllipticDouble he hi

end Hopf.RibbonCompletion

end
