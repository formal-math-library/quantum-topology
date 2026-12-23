/-
The quantum moment map of a finite-dimensional factorizable ribbon Hopf algebra.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.Factorizable
import Canon.Lemmas.QuantumGroup.QuantumDModule.RossoMomentMap

/-!
# The quantum moment map of a factorizable ribbon Hopf algebra

The locally finite part of a finite-dimensional Hopf algebra is all of it
(`Hopf.locallyFinitePart_eq_top`).  If the Hopf algebra is factorizable, then Rosso's map is a
bijection onto it (`exists_rossoEquiv`), and there is a quantum moment map to the algebra of quantum
differential operators (`exists_momentMap_of_isFactorizable`).
-/

open TensorProduct FurtherTheory

universe u

namespace Hopf

/-- The locally finite part of a finite-dimensional Hopf algebra is all of it. -/
theorem locallyFinitePart_eq_top (k : Type*) {U : Type*} [Field k] [Ring U] [HopfAlgebra k U]
    [Module.Finite k U] : (locallyFinitePart k U).1 = ⊤ :=
  eq_top_iff.2 fun _ _ =>
    HopfAlgebra.mem_adLocallyFinitePart_of_forall ⊤ fun _ => Submodule.mem_top

namespace RibbonCompletion

variable {k U : Type u} [Field k] [Ring U] [HopfAlgebra k U] [Module.Finite k U]
  {𝓡 : RibbonCompletion k U} [𝓡.LOperators] (hF : 𝓡.IsFactorizable)

include hF

/-- Rosso's map of a factorizable ribbon Hopf algebra of finite dimension is a bijection. -/
theorem exists_rossoEquiv : ∃ e : 𝓡.coefficientSpace ≃ₗ[k] U, ∀ (W : FDRep k U)
    (hW : 𝓡.category W) (ω : Module.Dual k (Module.End k W.V)),
      e (𝓡.coefficient W hW ω) = entry U ω (𝓡.monodromy W hW) := by
  obtain ⟨e, hinj, he⟩ := hF.exists_injective
  have hdim : Module.finrank k 𝓡.coefficientSpace = Module.finrank k U :=
    (LinearEquiv.ofTop _ hF.coefficientSpace_eq_top).finrank_eq.trans Subspace.dual_finrank_eq
  exact ⟨LinearEquiv.ofBijective e ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (K := k) (V := 𝓡.coefficientSpace) (V₂ := U) hdim).1 hinj⟩, he⟩

/-- Every element of a factorizable ribbon Hopf algebra of finite dimension is an entry of
`(ρ_W ⊗ id)(R₂₁ R)` for some module `W`. -/
theorem exists_eq_entry_monodromy (x : U) :
    ∃ (W : FDRep k U) (hW : 𝓡.category W) (ω : Module.Dual k (Module.End k W.V)),
      x = entry U ω (𝓡.monodromy W hW) := by
  obtain ⟨e, he⟩ := exists_rossoEquiv hF
  obtain ⟨W, hW, ω, h⟩ := exists_coefficient (e.symm x)
  exact ⟨W, hW, ω, by rw [← he, h, LinearEquiv.apply_symm_apply]⟩

/-- **The quantum moment map of a factorizable ribbon Hopf algebra** of finite dimension takes the
matrices `(ρ_W ⊗ id)(R₂₁ R)` to `ν² B A⁻¹ B⁻¹ A`. -/
theorem exists_momentMap_of_isFactorizable : ∃ μ : (locallyFinitePart k U).1 →ₐ[k] 𝓡.EllipticDouble,
    IsQuantumMomentMap (locallyFinitePart k U).2.1 (locallyFinitePart k U).2.2
      𝓡.EllipticDouble.2.1 μ ∧
    ∀ W hW (t : Module.End k W.V ⊗[k] (locallyFinitePart k U).1),
      (locallyFinitePart k U).1.val.toLinearMap.lTensor _ t = 𝓡.monodromy W hW →
        μ.toLinearMap.lTensor _ t =
          𝓡.momentMatrix W hW (EllipticDouble.matA 𝓡 W hW) (EllipticDouble.matB 𝓡 W hW) := by
  obtain ⟨e, he⟩ := exists_rossoEquiv hF
  exact exists_momentMap (e := e.trans ((Subalgebra.topEquiv.symm.trans
    (Subalgebra.equivOfEq _ _ (locallyFinitePart_eq_top k).symm)).toLinearEquiv)) he

omit hF in
/-- Such a moment map takes the entries of `(ρ_W ⊗ id)(R₂₁ R)` to those of `ν² B A⁻¹ B⁻¹ A`. -/
theorem momentMap_entry {μ : (locallyFinitePart k U).1 →ₐ[k] 𝓡.EllipticDouble}
    (hval : ∀ W hW (t : Module.End k W.V ⊗[k] (locallyFinitePart k U).1),
      (locallyFinitePart k U).1.val.toLinearMap.lTensor _ t = 𝓡.monodromy W hW →
        μ.toLinearMap.lTensor _ t =
          𝓡.momentMatrix W hW (EllipticDouble.matA 𝓡 W hW) (EllipticDouble.matB 𝓡 W hW))
    {W : FDRep k U} {hW : 𝓡.category W} {ω : Module.Dual k (Module.End k W.V)}
    {x : (locallyFinitePart k U).1} (hx : (x : U) = entry U ω (𝓡.monodromy W hW)) :
    μ x = entry _ ω
      (𝓡.momentMatrix W hW (EllipticDouble.matA 𝓡 W hW) (EllipticDouble.matB 𝓡 W hW)) := by
  obtain ⟨t, ht⟩ := LinearMap.lTensor_surjective (Module.End k W.V)
    (g := (locallyFinitePart k U).1.val.toLinearMap)
    (fun y => ⟨⟨y, locallyFinitePart_eq_top k (U := U) ▸ Algebra.mem_top⟩, rfl⟩) (𝓡.monodromy W hW)
  have hx' : x = entry _ ω t := Subtype.ext (hx.trans
    (ht ▸ lid_rTensor_lTensor ω (locallyFinitePart k U).1.val.toLinearMap t))
  rw [hx', ← hval W hW t ht]
  exact (lid_rTensor_lTensor ω μ.toLinearMap t).symm

end RibbonCompletion

end Hopf
