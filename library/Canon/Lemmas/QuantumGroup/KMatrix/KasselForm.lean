/-
The universal R-matrix with its legs in Kassel's order.
-/
import Canon.QuantumGroup.IntegrableRep
import Canon.QuantumGroup.Triangular
import Canon.QuantumGroup.Grading
import Canon.QuantumInvariant.WeightForm
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The universal R-matrix in Kassel's order of legs

The proofs work with `R = R^U₂₁`, for which `R Δ(u) = Δᵒᵖ(u) R` and `flip ∘ R` is the braiding.
`QuantumGroup.OIntRep.IsKasselRMatrix` collects its properties.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {s : kˣ} [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

/-- The map `flip ∘ R_{M,N} : M ⊗ N → N ⊗ M` of an element `R` of `𝒰⁽²⁾`. -/
noncomputable def exchange (R : completionTwo C (s ^ C.index))
    (M N : OIntRep C (s ^ C.index)) : M.V ⊗[k] N.V →ₗ[k] N.V ⊗[k] M.V :=
  (TensorProduct.comm k M.V N.V).toLinearMap ∘ₗ R.1 M N

/-- The identities `(Δ ⊗ id) R = R₁₃ R₂₃` and `(id ⊗ Δ) R = R₁₃ R₁₂` on all triples of objects,
written in the equivalent form of the two hexagon identities of the maps `c = flip ∘ R`:

* `c_{M ⊗ N, P} = (c_{M,P} ⊗ id_N) (id_M ⊗ c_{N,P})`;
* `c_{M, N ⊗ P} = (id_N ⊗ c_{M,P}) (c_{M,N} ⊗ id_P)`,

with the associators inserted. -/
def HexagonIdentities (R : completionTwo C (s ^ C.index)) : Prop :=
  (∀ M N P : OIntRep C (s ^ C.index), exchange R (M.tensor N) P =
      (TensorProduct.assoc k P.V M.V N.V).toLinearMap ∘ₗ (exchange R M P).rTensor N.V ∘ₗ
        (TensorProduct.assoc k M.V P.V N.V).symm.toLinearMap ∘ₗ (exchange R N P).lTensor M.V ∘ₗ
          (TensorProduct.assoc k M.V N.V P.V).toLinearMap) ∧
    ∀ M N P : OIntRep C (s ^ C.index), exchange R M (N.tensor P) =
      (TensorProduct.assoc k N.V P.V M.V).symm.toLinearMap ∘ₗ (exchange R M P).lTensor N.V ∘ₗ
        (TensorProduct.assoc k N.V M.V P.V).toLinearMap ∘ₗ (exchange R M N).rTensor P.V ∘ₗ
          (TensorProduct.assoc k M.V N.V P.V).symm.toLinearMap

/-- The standard form `R = Θ κ⁻¹`: there are elements `Θ_ν` of `U ⊗ U`, for `ν` in `Q⁺`, with
`Θ_0 = 1 ⊗ 1` and `Θ_ν` in `U⁺_ν ⊗ U⁻_(-ν)`, such that on `v ⊗ w`, for vectors of weights `x`
and `y`, only finitely many `Θ_ν` are not zero and `R` is `q ^ (-(x, y)) ∑ Θ_ν`. -/
def HasFlippedForm (R : completionTwo C (s ^ C.index)) : Prop :=
  ∃ θ : (I →₀ ℕ) → Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
      Uq k (s ^ C.index) (RootDatum.rootLattice C),
    θ 0 = 1 ∧
    (∀ ν, θ ν ∈ Submodule.map₂
      (TensorProduct.mk k (Uq k (s ^ C.index) (RootDatum.rootLattice C))
        (Uq k (s ^ C.index) (RootDatum.rootLattice C)))
      ((Uq.posPart k (s ^ C.index) (RootDatum.rootLattice C)).toSubmodule ⊓
        Uq.gradedPart k (s ^ C.index) (RootDatum.rootLattice C)
          (ν.mapRange Nat.cast Nat.cast_zero))
      ((Uq.negPart k (s ^ C.index) (RootDatum.rootLattice C)).toSubmodule ⊓
        Uq.gradedPart k (s ^ C.index) (RootDatum.rootLattice C)
          (-ν.mapRange Nat.cast Nat.cast_zero))) ∧
    (∀ (M N : OIntRep C (s ^ C.index)) (x y : I → ℤ), ∀ v ∈ M.weightPiece x,
      ∀ w ∈ N.weightPiece y,
      {ν | Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map M.ρ N.ρ (θ ν)) (v ⊗ₜ[k] w) ≠ 0}.Finite ∧
        R.1 M N (v ⊗ₜ[k] w) = ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) •
          ∑ᶠ ν, Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
            (Algebra.TensorProduct.map M.ρ N.ρ (θ ν)) (v ⊗ₜ[k] w))

/-- `R Δ(u) = Δᵒᵖ(u) R` for every `u` in `U`, `Δ` the comultiplication that forms the tensor
products of `O_int` and `Δᵒᵖ` that of the Hopf algebra `Uq.hopfAlgebra`. -/
def IntertwinesOp (R : completionTwo C (s ^ C.index)) : Prop :=
  ∀ (M N : OIntRep C (s ^ C.index)) (u : Uq k (s ^ C.index) (RootDatum.rootLattice C)),
    R.1 M N * tensorRho M.ρ N.ρ u = Hopf.tensorRep M.ρ N.ρ u * R.1 M N

/-- The properties of the universal R-matrix with its legs in Kassel's order: it is invertible,
`R Δ(u) = Δᵒᵖ(u) R`, `(Δ ⊗ id) R = R₁₃ R₂₃`, `(id ⊗ Δ) R = R₁₃ R₁₂`, and it is
`q ^ (-(x, y)) ∑ Θ_ν` with `Θ_ν` in `U⁺_ν ⊗ U⁻_(-ν)`. -/
def IsKasselRMatrix (R : completionTwo C (s ^ C.index)) : Prop :=
  IsUnit R ∧ IntertwinesOp R ∧ HexagonIdentities R ∧ HasFlippedForm R

end QuantumGroup.OIntRep
