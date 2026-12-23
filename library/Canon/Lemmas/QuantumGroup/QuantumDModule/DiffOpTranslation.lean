/-
A representation of Jordan's algebra of differential operators on the Hopf algebra itself.
-/
import Canon.Lemmas.FurtherTheory.QuantumDModule.RegularPair
import Canon.Lemmas.QuantumGroup.QuantumDModule.DiffOpLift

/-!
# `D_U` acting on `U`

Let `U` be a ribbon Hopf algebra with L-operators `L_W`, and `P_W ∈ End W ⊗ End U` the matrix with
the values `h ↦ (ρ_W ⊗ id) Δ(h) R₂₁`. These matrices are a diagonal family for left multiplication,
so Jordan's algebra `D_U` acts on `U` with `U` acting by left multiplication
(`DiffOp.exists_algHom_regular`). In particular `U` maps injectively to `D_U`.
-/

open FurtherTheory

namespace Hopf.RibbonCompletion.DiffOp

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  [𝓡.LOperators]

/-- **`D_U` acts on `U`, with `U` acting by left multiplication.** -/
theorem exists_algHom_regular :
    ∃ ψ : 𝓡.DiffOp →ₐ[k] Module.End k U, ∀ x : U, ψ (ofU 𝓡 x) = Algebra.lmul k U x :=
  let ⟨ψ, hψ, _⟩ := exists_algHom (σ := Algebra.lmul k U) (P := regularDiag 𝓡)
    { trivial := (regularDiag_trivial 𝓡).1
      natural := fun _ _ hV hW _ hf => intertwines_regularDiag 𝓡 hV hW hf
      tensor := fun V W hV hW => regularDiag_tensor 𝓡 V W hV hW
      move := fun V W hV hW =>
        (move_of_diagHom 𝓡 V hV hW (diagHom_mul_regularDiag 𝓡 W hW)).1 }
    fun W hW u => diagHom_mul_regularDiag 𝓡 W hW u
  ⟨ψ, hψ⟩

end Hopf.RibbonCompletion.DiffOp
