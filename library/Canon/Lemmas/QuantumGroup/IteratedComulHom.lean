/-
The iterated coproduct of a quantum group as a homomorphism of algebras.
-/
import Canon.Lemmas.QuantumGroup.IteratedComul
import Canon.Lemmas.QuantumGroup.HopfOpposite
import Canon.Lemmas.PiTensorProduct.SnocAlgHom

/-!
# The iterated coproduct of `U_q(𝔤)` as a homomorphism of algebras

The elements `QuantumGroup.Uq.iteratedComulE` and `QuantumGroup.Uq.iteratedComulF` of the tensor
powers of a quantum group are the values on `E_i` and `F_i` of a homomorphism of algebras
`Δ^(ℓ)` from `U_q(𝔤)` to its `ℓ`-fold tensor power with the multiplication factor by factor:
the counit for `ℓ = 0`, and `Δ^(ℓ+1) = (Δ^(ℓ) ⊗ 1) ∘ Δ'` for the coproduct `Δ'` with
`Δ' E_i = E_i ⊗ 1 + K_i ⊗ E_i` and `Δ' F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` (`Uq.comulOp`).

## Main results

* `QuantumGroup.Uq.iteratedComul`: the homomorphism `Δ^(ℓ)`.
* `QuantumGroup.Uq.iteratedComul_E`, `iteratedComul_F`, `iteratedComul_K`: its values on the
  generators.
* `QuantumGroup.Uq.existsUnique_algHom_iteratedComul`: it is the only homomorphism of algebras
  with these values.
* `QuantumGroup.Uq.iteratedComulE_mul_iteratedComulF_sub`,
  `QuantumGroup.Uq.iteratedComulE_mul_iteratedComulF_comm`: the commutation relations of the
  elements in the tensor power.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The iterated coproduct `Δ^(ℓ)` of `U_q(𝔤)`, a homomorphism of algebras to the `ℓ`-fold
tensor power: the counit for `ℓ = 0`, and `Δ^(ℓ+1) = (Δ^(ℓ) ⊗ 1) ∘ Δ'` with the coproduct
`Δ' E_i = E_i ⊗ 1 + K_i ⊗ E_i`, `Δ' F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
noncomputable def iteratedComul : ∀ l : ℕ, Uq k q R →ₐ[k] ⨂[k] _ : Fin l, Uq k q R
  | 0 => (Algebra.ofId k (⨂[k] _ : Fin 0, Uq k q R)).comp (counit k q R)
  | l + 1 =>
    (PiTensorProduct.snocAlgHom (fun _ : Fin (l + 1) => Uq k q R)).comp
      ((Algebra.TensorProduct.map (iteratedComul l) (AlgHom.id k (Uq k q R))).comp
        (comulOp k q R))

/-- `Δ^(ℓ)(K_μ) = K_μ ⊗ ⋯ ⊗ K_μ`. -/
theorem iteratedComul_K (l : ℕ) (μ : Λ) :
    iteratedComul k q R l (K k q R μ) = PiTensorProduct.tprod k fun _ => K k q R μ := by
  induction l with
  | zero =>
    rw [iteratedComul, AlgHom.comp_apply, counit_K, map_one, PiTensorProduct.one_def]
    congr 1
    funext m
    exact m.elim0
  | succ l ih =>
    rw [iteratedComul, AlgHom.comp_apply, AlgHom.comp_apply, comulOp_K,
      Algebra.TensorProduct.map_tmul, ih, AlgHom.id_apply, PiTensorProduct.snocAlgHom_tmul,
      PiTensorProduct.snocTensor_tprod]
    congr 1
    funext m
    cases m using Fin.lastCases with
    | last => rw [Fin.snoc_last]
    | cast j => rw [Fin.snoc_castSucc]

/-- The value of `Δ^(ℓ)` on `E_i` is the element `Uq.iteratedComulE`. -/
theorem iteratedComul_E (l : ℕ) (i : I) :
    iteratedComul k q R l (E k q R i) = iteratedComulE k q R l i := by
  induction l with
  | zero =>
    rw [iteratedComul, AlgHom.comp_apply, counit_E, map_zero, iteratedComulE_zero]
  | succ l ih =>
    rw [iteratedComul, AlgHom.comp_apply, AlgHom.comp_apply, comulOp_E, map_add, map_add,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, iteratedComul_K, ih,
      PiTensorProduct.snocAlgHom_tmul, PiTensorProduct.snocAlgHom_tmul, iteratedComulE_succ]
    rfl

/-- The value of `Δ^(ℓ)` on `F_i` is the element `Uq.iteratedComulF`. -/
theorem iteratedComul_F (l : ℕ) (i : I) :
    iteratedComul k q R l (F k q R i) = iteratedComulF k q R l i := by
  induction l with
  | zero =>
    rw [iteratedComul, AlgHom.comp_apply, counit_F, map_zero, iteratedComulF_zero]
  | succ l ih =>
    rw [iteratedComul, AlgHom.comp_apply, AlgHom.comp_apply, comulOp_F, map_add, map_add,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, ih, map_one,
      PiTensorProduct.snocAlgHom_tmul, PiTensorProduct.snocAlgHom_tmul, iteratedComulF_succ,
      PiTensorProduct.one_def]
    rfl

/-- There is exactly one homomorphism of algebras from `U_q(𝔤)` to its `ℓ`-fold tensor power
that sends `E_i`, `F_i` to the elements `Δ^(ℓ)(E_i)`, `Δ^(ℓ)(F_i)` and `K_μ` to
`K_μ ⊗ ⋯ ⊗ K_μ`. -/
theorem existsUnique_algHom_iteratedComul (l : ℕ) :
    ∃! Δ : Uq k q R →ₐ[k] ⨂[k] _ : Fin l, Uq k q R,
      (∀ i, Δ (E k q R i) = iteratedComulE k q R l i) ∧
        (∀ i, Δ (F k q R i) = iteratedComulF k q R l i) ∧
          ∀ μ, Δ (K k q R μ) = PiTensorProduct.tprod k fun _ => K k q R μ := by
  refine ⟨iteratedComul k q R l,
    ⟨iteratedComul_E k q R l, iteratedComul_F k q R l, iteratedComul_K k q R l⟩, ?_⟩
  rintro Δ ⟨hE, hF, hK⟩
  exact hom_ext (fun i => (hE i).trans (iteratedComul_E k q R l i).symm)
    (fun i => (hF i).trans (iteratedComul_F k q R l i).symm)
    (fun μ => (hK μ).trans (iteratedComul_K k q R l μ).symm)

/-- The relation of `E_i` and `F_i` holds for the elements in the tensor power:
`Δ^(ℓ)(E_i) Δ^(ℓ)(F_i) - Δ^(ℓ)(F_i) Δ^(ℓ)(E_i) =
(K_i ⊗ ⋯ ⊗ K_i - K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹) / (q_i - q_i⁻¹)`. -/
theorem iteratedComulE_mul_iteratedComulF_sub (l : ℕ) (i : I) :
    iteratedComulE k q R l i * iteratedComulF k q R l i -
        iteratedComulF k q R l i * iteratedComulE k q R l i =
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ •
        ((PiTensorProduct.tprod k fun _ : Fin l => K k q R (R.root i)) -
          PiTensorProduct.tprod k fun _ : Fin l => K k q R (-R.root i)) := by
  rw [← iteratedComul_E, ← iteratedComul_F, ← map_mul, ← map_mul, ← map_sub, E_mul_F_sub,
    map_smul, map_sub, iteratedComul_K, iteratedComul_K]

/-- For `i ≠ j` the elements `Δ^(ℓ)(E_i)` and `Δ^(ℓ)(F_j)` commute in the tensor power. -/
theorem iteratedComulE_mul_iteratedComulF_comm (l : ℕ) {i j : I} (hij : i ≠ j) :
    iteratedComulE k q R l i * iteratedComulF k q R l j =
      iteratedComulF k q R l j * iteratedComulE k q R l i := by
  rw [← iteratedComul_E, ← iteratedComul_F, ← map_mul, ← map_mul, E_mul_F_comm hij]

end Uq

end QuantumGroup
