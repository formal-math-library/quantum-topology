/-
The functions on the group of order three as a quantum D-module.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.CyclicThreeFunctions
import Canon.Lemmas.QuantumGroup.QuantumDModule.FunctionRep
import Canon.Lemmas.QuantumGroup.QuantumDModule.RestrictedOperators

/-!
# The functions on `ℤ/3` as a quantum D-module

For the completion of the bicharacter R-matrix the functions on `ℤ/3` are a module over `D_U`, in
which the group translates and matrix coefficients multiply (`CyclicThree.exists_functionRep`).
Over `D_q(U)`, `A_W` acts as the matrix of functions and `B_W` as the translations by the monodromy
(`CyclicThree.exists_functionHom`).
-/

noncomputable section

open TensorProduct

namespace Hopf.RibbonCompletion.CyclicThree

open Hopf.CyclicThree

variable {k : Type} [Field k] [Invertible (3 : k)] {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- The functions on `ℤ/3` are a module over `D_U`: the group translates them and matrix
coefficients multiply them. -/
theorem exists_functionRep :
    ∃ α : (completion hζ).DiffOp →ₐ[k] Module.End k (Multiplicative (ZMod 3) → k),
      (∀ g ψ p, α (DiffOp.ofU _ (MonoidAlgebra.of k _ g)) ψ p = ψ (g⁻¹ * p)) ∧
      (∀ W hW ω ψ p, α (entry _ ω (DiffOp.matA _ W hW)) ψ p =
        ω (W.ρ (MonoidAlgebra.of k _ p)) * ψ p) ∧
      ∀ W hW, Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) α (DiffOp.matA _ W hW) =
            functionMatrix W ∧
          Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) α (DiffOp.matB _ W hW) =
            Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
              (translation k (Multiplicative (ZMod 3))) ((completion hζ).monodromy W hW) := by
  obtain ⟨α, hU, hA, hB⟩ :=
    FunctionRep.exists_functionRep_commGroup (completion hζ) fun _ => trivial
  refine ⟨α, hU, fun W _ => hA W, fun W hW => ⟨lid_rTensor_ext fun ω => LinearMap.ext fun ψ =>
    funext fun p => ?_, hB W⟩⟩
  rw [map_id_eq_lTensor, lid_rTensor_lTensor, AlgHom.toLinearMap_apply]
  refine (hA W ω ψ p).trans ?_
  simp [functionMatrix, indicator, Pi.single_apply, Finset.sum_apply]

/-- The functions on `ℤ/3` are a module over `D_q(U)`: `A_W` multiplies by the matrix
coefficients and `B_W` translates by the monodromy. -/
theorem exists_functionHom :
    ∃ α : (completion hζ).EllipticDouble →ₐ[k] Module.End k (Multiplicative (ZMod 3) → k),
      ∀ W : FDRep k (MonoidAlgebra k (Multiplicative (ZMod 3))),
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) α
            (EllipticDouble.matA _ W trivial) = functionMatrix W ∧
          Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) α
              (EllipticDouble.matB _ W trivial) =
            Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
              (translation k (Multiplicative (ZMod 3)))
              ((completion hζ).monodromy W trivial) :=
  let ⟨α, _, _, h⟩ := exists_functionRep hζ
  ⟨DiffOp.restrict _ α, fun W => by
    rw [DiffOp.map_restrict, DiffOp.map_restrict, (DiffOp.map_ofEllipticDouble W trivial).1,
      (DiffOp.map_ofEllipticDouble W trivial).2]
    exact h W trivial⟩

end Hopf.RibbonCompletion.CyclicThree

end
