/-
The operators on the last factor for a module over Jordan's algebra, seen over `D_q(U)`.
-/
import Canon.QuantumGroup.QuantumDModule.DiffOpHom
import Canon.QuantumGroup.QuantumDModule.Operators

/-!
# Modules over `D_U` as modules over `D_q(U)`

The map `D_q(U) → D_U` takes the canonical elements `A_W`, `B_W` to `A_W` and to the image of
`(ρ_W ⊗ id)(R₂₁ R)` (`Hopf.RibbonCompletion.DiffOp.map_ofEllipticDouble`).  So a module over `D_U`
has the same operators `∂_A` and `∂_B` on the last factor as over `D_q(U)`
(`Hopf.RibbonCompletion.DiffOp.lastFactorOperator_ofEllipticDouble`).
-/

open TensorProduct

namespace Hopf.RibbonCompletion.DiffOp

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  [𝓡.LOperators]

/-- The map `D_q(U) → D_U` takes the canonical elements to the canonical elements. -/
theorem map_ofEllipticDouble (W : FDRep k U) (hW : 𝓡.category W) :
    Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) (ofEllipticDouble 𝓡)
        (EllipticDouble.matA 𝓡 W hW) = matA 𝓡 W hW ∧
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) (ofEllipticDouble 𝓡)
        (EllipticDouble.matB 𝓡 W hW) = matB 𝓡 W hW :=
  Classical.choose_spec
    (p := fun φ : 𝓡.EllipticDouble →ₐ[k] 𝓡.DiffOp => ∀ (W : FDRep k U) (hW : 𝓡.category W),
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ (EllipticDouble.matA 𝓡 W hW) =
          matA 𝓡 W hW ∧
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ
            (EllipticDouble.matB 𝓡 W hW) = matB 𝓡 W hW)
    (EllipticDouble.exists_algHom (isFusionFamily_matA 𝓡) (isFusionFamily_matB 𝓡)
      (isCrossed_matA_matB 𝓡)) W hW

variable {M : Type*} [AddCommGroup M] [Module k M] (α : 𝓡.DiffOp →ₐ[k] Module.End k M)

/-- A matrix over `D_q(U)` acts on a module over `D_U` as its image. -/
theorem map_restrict {W : Type*} [AddCommGroup W] [Module k W]
    (t : Module.End k W ⊗[k] 𝓡.EllipticDouble) :
    Algebra.TensorProduct.map (AlgHom.id k (Module.End k W)) (restrict 𝓡 α) t =
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k W)) α
        (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W)) (ofEllipticDouble 𝓡) t) := by
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
  rfl

/-- A module over `D_U`, seen over `D_q(U)`, has the same operators `∂_A` and `∂_B` on the last
factor. -/
theorem lastFactorOperator_ofEllipticDouble (V : FDRep k U) (hV : 𝓡.category V) (n : ℕ) :
    lastFactorOperator (restrict 𝓡 α) V n (EllipticDouble.matA 𝓡 V hV) =
        lastFactorOperator α V n (matA 𝓡 V hV) ∧
      lastFactorOperator (restrict 𝓡 α) V n (EllipticDouble.matB 𝓡 V hV) =
        lastFactorOperator α V n (matB 𝓡 V hV) := by
  obtain ⟨hA, hB⟩ := map_ofEllipticDouble V hV (𝓡 := 𝓡)
  simp only [lastFactorOperator, actOn, AlgHom.comp_apply, map_restrict, hA, hB]
  exact ⟨rfl, rfl⟩

end Hopf.RibbonCompletion.DiffOp
