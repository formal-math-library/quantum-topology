/-
Modules over the algebra of differential operators, restricted to the part with locally finite
second factor.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.EllipticHeisenberg

/-!
# Restriction to `A ⊗ U'`

Jordan's algebra of differential operators is `D_U = A ⊗ U`.  Where Rosso's map is an isomorphism of
`A` onto the locally finite part `U'` of `U`, the part `A ⊗ U'` is a subalgebra isomorphic with the
elliptic double `D_q(U)`, and `Hopf.RibbonCompletion.DiffOp.restrict` is the restriction of modules
from `D_U` to this subalgebra.  For quantum groups of finite type with a parameter that is no root
of unity, Rosso's map is such an isomorphism by the theorem of Joseph and Letzter
(`StatementNotions.exists_rossoEquiv`).

## Main results

* `Hopf.RibbonCompletion.DiffOp.exists_algEquiv_restrict`.
-/

namespace Hopf.RibbonCompletion.DiffOp

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  [𝓡.LOperators]

/-- **`restrict` is restriction to the subalgebra `A ⊗ U'` of `D_U`.**  If Rosso's map
`f ↦ (f ⊗ id)(R₂₁ R)` is an isomorphism `e` of `A` onto the locally finite part `U'` of `U`, then
`A ⊗ U'` is a subalgebra `S` of `D_U = A ⊗ U`, there is an isomorphism `φ` of `D_q(U)` with `S` that
takes the canonical matrices `A_W` and `B_W` to `A_W` and `(ρ_W ⊗ id)(R₂₁ R)`, and along `φ` the
module `restrict 𝓡 α` is the restriction of the `D_U`-module `α` to `S`. -/
theorem exists_algEquiv_restrict {e : 𝓡.coefficientSpace ≃ₗ[k] (locallyFinitePart k U).1}
    (he : ∀ W hW ω, (e (𝓡.coefficient W hW ω) : U) = entry U ω (𝓡.monodromy W hW)) :
    ∃ (S : Subalgebra k 𝓡.DiffOp) (φ : 𝓡.EllipticDouble ≃ₐ[k] S),
      Subalgebra.toSubmodule S = LinearMap.range (ofA 𝓡) *
        (locallyFinitePart k U).1.toSubmodule.map (ofU 𝓡).toLinearMap ∧
      (∀ W hW, Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) (S.val.comp φ)
          (EllipticDouble.matA 𝓡 W hW) = matA 𝓡 W hW ∧
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) (S.val.comp φ)
          (EllipticDouble.matB 𝓡 W hW) = matB 𝓡 W hW) ∧
      ∀ {M : Type*} [AddCommGroup M] [Module k M] (α : 𝓡.DiffOp →ₐ[k] Module.End k M)
        (x : 𝓡.EllipticDouble), restrict 𝓡 α x = α (φ x) := by
  obtain ⟨hi, hr⟩ := injective_and_range_ofEllipticDouble he
  exact ⟨(ofEllipticDouble 𝓡).range, AlgEquiv.ofInjective _ hi, hr, fun W hW =>
    map_ofEllipticDouble W hW, fun _ _ => rfl⟩

end Hopf.RibbonCompletion.DiffOp
