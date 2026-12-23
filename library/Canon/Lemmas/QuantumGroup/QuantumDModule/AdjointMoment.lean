/-
The adjoint action in Jordan's algebra as a quantum moment map.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.AdjointMonodromy
import Canon.Lemmas.QuantumGroup.QuantumDModule.RestrictedOperators
import Canon.Lemmas.QuantumGroup.QuantumDModule.RossoMomentMap

/-!
# The adjoint action and the quantum moment map

The adjoint action `U' → D_U` takes an entry of `(ρ_W ⊗ id)(R₂₁ R)` to the same entry of
`ν² B A⁻¹ B⁻¹ A` (`Hopf.RibbonCompletion.DiffOp.adjoint_entry`).  If `U'` consists of these entries,
then it is the quantum moment map `μ : U' → D_q(U)` with these values followed by `D_q(U) → D_U`
(`Hopf.RibbonCompletion.DiffOp.ofEllipticDouble_comp`).
-/

open TensorProduct FurtherTheory

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}

/-- An algebra map takes `ν² b a⁻¹ b⁻¹ a` to the same expression in the images. -/
theorem map_momentMatrix {X Y : Type*} [Ring X] [Algebra k X] [Ring Y] [Algebra k Y]
    (φ : X →ₐ[k] Y) {W : FDRep k U} (hW : 𝓡.category W) {a b : Module.End k W.V ⊗[k] X}
    (ha : IsUnit a) (hb : IsUnit b) :
    Algebra.TensorProduct.map (AlgHom.id k _) φ (𝓡.momentMatrix W hW a b) =
      𝓡.momentMatrix W hW (Algebra.TensorProduct.map (AlgHom.id k _) φ a)
        (Algebra.TensorProduct.map (AlgHom.id k _) φ b) := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨t, rfl⟩ := hb
  have hinv : ∀ x : (Module.End k W.V ⊗[k] X)ˣ,
      Algebra.TensorProduct.map (AlgHom.id k _) φ (Ring.inverse x.val) =
        Ring.inverse (Algebra.TensorProduct.map (AlgHom.id k _) φ x.val) := fun x => by
    rw [Ring.inverse_unit]
    exact (Ring.inverse_unit (Units.map
      (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ).toMonoidHom x)).symm
  rw [momentMatrix, momentMatrix, map_mul, map_id_tmul_one, map_mul, map_mul, map_mul, hinv, hinv]

namespace DiffOp

variable [𝓡.LOperators]

/-- The adjoint action of an entry of `(ρ_W ⊗ id)(R₂₁ R)`. -/
theorem adjoint_entry {W : FDRep k U} {hW : 𝓡.category W} {ω : Module.Dual k (Module.End k W.V)}
    {x : (locallyFinitePart k U).1} (hx : (x : U) = entry U ω (𝓡.monodromy W hW)) :
    adjoint 𝓡 x = entry _ ω (𝓡.momentMatrix W hW (matA 𝓡 W hW) (matB 𝓡 W hW)) := by
  obtain ⟨t, ht⟩ := exists_lTensor_eq_monodromy (𝓡 := 𝓡) W hW
  have hx' : x = entry _ ω t := Subtype.ext (hx.trans
    (ht ▸ lid_rTensor_lTensor ω (locallyFinitePart k U).1.val.toLinearMap t))
  rw [hx', ← adjoint_monodromy W hW ht]
  exact (lid_rTensor_lTensor ω (adjoint 𝓡).toLinearMap t).symm

/-- **The adjoint action is the quantum moment map** with the values `ν² B A⁻¹ B⁻¹ A`, followed by
`D_q(U) → D_U`, if `U'` consists of the entries of the matrices `(ρ_W ⊗ id)(R₂₁ R)`. -/
theorem ofEllipticDouble_comp {μ : (locallyFinitePart k U).1 →ₐ[k] 𝓡.EllipticDouble}
    (hR : ∀ x : (locallyFinitePart k U).1, ∃ (W : FDRep k U) (hW : 𝓡.category W)
      (ω : Module.Dual k (Module.End k W.V)), (x : U) = entry U ω (𝓡.monodromy W hW))
    (hμ : ∀ W hW (t : Module.End k W.V ⊗[k] (locallyFinitePart k U).1),
      (locallyFinitePart k U).1.val.toLinearMap.lTensor _ t = 𝓡.monodromy W hW →
        μ.toLinearMap.lTensor _ t =
          𝓡.momentMatrix W hW (EllipticDouble.matA 𝓡 W hW) (EllipticDouble.matB 𝓡 W hW)) :
    (ofEllipticDouble 𝓡).comp μ = adjoint 𝓡 := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨W, hW, ω, hx⟩ := hR x
  obtain ⟨t, ht⟩ := exists_lTensor_eq_monodromy (𝓡 := 𝓡) W hW
  have hx' : x = entry _ ω t := Subtype.ext (hx.trans
    (ht ▸ lid_rTensor_lTensor ω (locallyFinitePart k U).1.val.toLinearMap t))
  obtain ⟨hA, hB⟩ := map_ofEllipticDouble (𝓡 := 𝓡) W hW
  rw [adjoint_entry hx, ← hA, ← hB, ← map_momentMatrix (ofEllipticDouble 𝓡) hW
    ((EllipticDouble.isFusionFamily_matA 𝓡).isUnit W hW)
    ((EllipticDouble.isFusionFamily_matB 𝓡).isUnit W hW), ← hμ W hW t ht, hx']
  refine (lid_rTensor_lTensor ω ((ofEllipticDouble 𝓡).comp μ).toLinearMap t).symm.trans
    (congrArg (entry _ ω) ?_)
  exact LinearMap.lTensor_comp_apply _ (ofEllipticDouble 𝓡).toLinearMap μ.toLinearMap t

/-- Where Rosso's map is a bijection onto `U'`, the adjoint action is a quantum moment map followed
by `D_q(U) → D_U`. -/
theorem exists_momentMap_comp_eq {e : 𝓡.coefficientSpace ≃ₗ[k] (locallyFinitePart k U).1}
    (he : ∀ W hW ω, (e (𝓡.coefficient W hW ω) : U) = entry U ω (𝓡.monodromy W hW)) :
    ∃ μ : (locallyFinitePart k U).1 →ₐ[k] 𝓡.EllipticDouble,
      IsQuantumMomentMap (locallyFinitePart k U).2.1 (locallyFinitePart k U).2.2
        𝓡.EllipticDouble.2.1 μ ∧ (ofEllipticDouble 𝓡).comp μ = adjoint 𝓡 := by
  obtain ⟨μ, hμ, hval⟩ := exists_momentMap he
  refine ⟨μ, hμ, ofEllipticDouble_comp (fun x => ?_) hval⟩
  obtain ⟨W, hW, ω, h⟩ := exists_coefficient (e.symm x)
  exact ⟨W, hW, ω, by rw [← he, h, LinearEquiv.apply_symm_apply]⟩

end DiffOp

end Hopf.RibbonCompletion
