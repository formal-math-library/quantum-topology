/-
The comultiplication of Berenstein and Zelevinsky on the quantum group.
-/
import Canon.QuantumGroup.CoOpposite
import Canon.QuantumGroup.Hopf

/-!
# The comultiplication of `U_q(𝔤)` given by its values on the generators

## Main results

* `QuantumGroup.Uq.eq_bialgebraCop_comul_iff`: the comultiplication of `Uq.bialgebraCop` is the
  algebra map with the values of Berenstein and Zelevinsky on the generators.
* `QuantumGroup.Uq.bialgebraCop_comul_eq_comm`: it is the comultiplication of the Hopf algebra
  `U_q(𝔤)` followed by the exchange of the two tensor factors.
-/

open scoped TensorProduct

namespace QuantumGroup.Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
  (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- **The comultiplication is determined by the generators.**  An algebra map `U → U ⊗ U` is the
comultiplication of `Uq.bialgebraCop` exactly when it sends `E_i` to `E_i ⊗ 1 + K_{α_i} ⊗ E_i`,
`F_i` to `F_i ⊗ K_{-α_i} + 1 ⊗ F_i` and `K_λ` to `K_λ ⊗ K_λ`. -/
theorem eq_bialgebraCop_comul_iff (φ : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R) :
    (∀ x, φ x = (bialgebraCop k q R).comul x) ↔
      (∀ i, φ (E k q R i) = E k q R i ⊗ₜ[k] 1 + K k q R (R.root i) ⊗ₜ[k] E k q R i) ∧
      (∀ i, φ (F k q R i) = F k q R i ⊗ₜ[k] K k q R (-R.root i) + 1 ⊗ₜ[k] F k q R i) ∧
      ∀ μ, φ (K k q R μ) = K k q R μ ⊗ₜ[k] K k q R μ := by
  refine ⟨fun h => ⟨fun i => (h _).trans (comulOp_E i), fun i => (h _).trans (comulOp_F i),
    fun μ => (h _).trans (comulOp_K μ)⟩, fun ⟨hE, hF, hK⟩ => DFunLike.congr_fun ?_⟩
  exact hom_ext (fun i => (hE i).trans (comulOp_E i).symm)
    (fun i => (hF i).trans (comulOp_F i).symm) fun μ => (hK μ).trans (comulOp_K μ).symm

/-- The comultiplication of `Uq.bialgebraCop` is that of the Hopf algebra `U_q(𝔤)` followed by the
exchange of the two tensor factors. -/
theorem bialgebraCop_comul_eq_comm (x : Uq k q R) :
    (bialgebraCop k q R).comul x =
      TensorProduct.comm k (Uq k q R) (Uq k q R) ((hopfAlgebra k q R).comul x) :=
  DFunLike.congr_fun comulOp_eq x

end QuantumGroup.Uq
