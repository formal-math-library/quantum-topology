/-
Bases of the integral lattice of a tensor product of integrable highest weight modules.
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Canon.QuantumGroup.TensorLattice
import Canon.Lemmas.QuantumGroup.IntegrableTensor
import Canon.Lemmas.QuantumGroup.IntegrableFormString
import Canon.Lemmas.Crystal.Global.IntegralFormFree
import Canon.Lemmas.Crystal.WeightLatticeSl2

/-!
# Bases of the lattice `V_λ^ℤ`

The lattice `QuantumGroup.IntegrableModule.TensorLattice W lam hlam` is the tensor product over
`ℤ[q, q⁻¹]` of Lusztig's integral forms of the modules `V(λ_m)`.  Bases of the integral forms
whose vectors are independent over `ℚ(q)` give a basis of the lattice, and the natural map to
the tensor product over `ℚ(q)` sends it to a family that is independent over `ℚ(q)`
(`exists_basis_toPiTensor_eq`).  With the canonical bases of the integral forms this shows that
the lattice is free (`free`) and that the natural map is injective (`toPiTensor_injective`); its
image is the span of the pure tensors of integral vectors (`range_toPiTensor`).  For `𝔰𝔩₂` the
divided powers give the basis `θ^(p₁) • v ⊗ ⋯ ⊗ θ^(p_ℓ) • v` (`exists_basis_sl2`).
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule

namespace TensorLattice

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)

section One

variable (lam : P) (hlam : W.IsDominant lam)

/-- The vectors of a basis over `ℤ[q, q⁻¹]` of Lusztig's form of `V(λ)` span `V(λ)` over
`ℚ(q)`. -/
theorem span_ratFunc_range_basis {κ : Type*}
    (b : Module.Basis κ (laurentSubalgebra ℤ ℚ) (integralForm W lam hlam)) :
    Submodule.span (RatFunc ℚ) (Set.range fun k => (b k : IntegrableModule W lam hlam)) = ⊤ := by
  have htop : Submodule.span (RatFunc ℚ)
      (integralForm W lam hlam : Set (IntegrableModule W lam hlam)) = ⊤ :=
    RootForm.span_dividedPowerSpan C (labels W lam) _
  refine eq_top_iff.2 (htop.ge.trans (Submodule.span_le.2 fun x hx => ?_))
  have h1 : (⟨x, hx⟩ : integralForm W lam hlam) ∈
      Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range b) := b.mem_span _
  have h2 := Submodule.apply_mem_span_image_of_mem_span (integralForm W lam hlam).subtype h1
  rw [← Set.range_comp] at h2
  exact Submodule.span_le_restrictScalars (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)
    (Set.range fun k => (b k : IntegrableModule W lam hlam)) h2

/-- A basis over `ℤ[q, q⁻¹]` of Lusztig's form of `V(λ)` whose vectors are linearly independent
over `ℚ(q)` is a basis of `V(λ)` over `ℚ(q)`. -/
theorem exists_basis_ratFunc {κ : Type*}
    (b : Module.Basis κ (laurentSubalgebra ℤ ℚ) (integralForm W lam hlam))
    (hb : LinearIndependent (RatFunc ℚ) fun k => (b k : IntegrableModule W lam hlam)) :
    ∃ B : Module.Basis κ (RatFunc ℚ) (IntegrableModule W lam hlam),
      ∀ k, (b k : IntegrableModule W lam hlam) = B k :=
  ⟨Module.Basis.mk hb (span_ratFunc_range_basis W lam hlam b).ge,
    fun k => (Module.Basis.mk_apply hb _ k).symm⟩

end One

variable {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- The natural map sends a pure tensor of integral vectors to the same pure tensor. -/
theorem toPiTensor_tprod (y : ∀ m, integralForm W (lam m) (hlam m)) :
    toPiTensor W lam hlam (PiTensorProduct.tprod (laurentSubalgebra ℤ ℚ) y) =
      PiTensorProduct.tprod (RatFunc ℚ) fun m => (y m : IntegrableModule W (lam m) (hlam m)) := by
  rw [toPiTensor]
  exact (PiTensorProduct.lift.tprod _).trans rfl

/-- The image of the natural map is the span of the pure tensors of integral vectors. -/
theorem range_toPiTensor :
    LinearMap.range (toPiTensor W lam hlam) = piTensorIntegralForm W lam hlam :=
  RootForm.range_integralPiTensorMap C fun m => labels W (lam m)

/-- A vector of the tensor product over `ℚ(q)` comes from the lattice `V_λ^ℤ` exactly when it
lies in the span of the pure tensors of integral vectors. -/
theorem exists_toPiTensor_eq_iff (z : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :
    (∃ x, toPiTensor W lam hlam x = z) ↔ z ∈ piTensorIntegralForm W lam hlam := by
  rw [← range_toPiTensor, LinearMap.mem_range]

/-- Bases `b m` of the integral forms over `ℤ[q, q⁻¹]` whose vectors are linearly independent
over `ℚ(q)` give a basis of the lattice `V_λ^ℤ`, indexed by the families of indices, that the
natural map sends to the pure tensors of the basis vectors; these are linearly independent over
`ℚ(q)`. -/
theorem exists_basis_toPiTensor_eq {κ : Fin l → Type*}
    (b : ∀ m, Module.Basis (κ m) (laurentSubalgebra ℤ ℚ) (integralForm W (lam m) (hlam m)))
    (hb : ∀ m, LinearIndependent (RatFunc ℚ)
      fun k => (b m k : IntegrableModule W (lam m) (hlam m))) :
    ∃ S : Module.Basis (∀ m, κ m) (laurentSubalgebra ℤ ℚ) (TensorLattice W lam hlam),
      (∀ p, toPiTensor W lam hlam (S p) = PiTensorProduct.tprod (RatFunc ℚ)
        fun m => (b m (p m) : IntegrableModule W (lam m) (hlam m))) ∧
      LinearIndependent (RatFunc ℚ) fun p => toPiTensor W lam hlam (S p) := by
  choose B hB using fun m => exists_basis_ratFunc W (lam m) (hlam m) (b m) (hb m)
  have key : ∀ p, toPiTensor W lam hlam (Basis.piTensorProduct b p) =
      PiTensorProduct.tprod (RatFunc ℚ)
        fun m => (b m (p m) : IntegrableModule W (lam m) (hlam m)) := fun p =>
    (congrArg (toPiTensor W lam hlam) (Basis.piTensorProduct_apply b p)).trans
      (toPiTensor_tprod W lam hlam _)
  refine ⟨Basis.piTensorProduct b, key, ?_⟩
  have h2 : (fun p => toPiTensor W lam hlam (Basis.piTensorProduct b p)) =
      Basis.piTensorProduct B := by
    funext p
    exact (key p).trans ((congrArg _ (funext fun m => hB m (p m))).trans
      (Basis.piTensorProduct_apply B p).symm)
  exact h2 ▸ (Basis.piTensorProduct B).linearIndependent

/-- The natural map from the lattice `V_λ^ℤ` to the tensor product over `ℚ(q)` is injective. -/
theorem toPiTensor_injective : Function.Injective (toPiTensor W lam hlam) := by
  choose b hb using fun m => RootForm.exists_basis_integralForm C (labels W (lam m))
  obtain ⟨S, -, hS⟩ := exists_basis_toPiTensor_eq W lam hlam b fun m => by
    have h := RootForm.linearIndependent_ratFunc_canonicalBasis_smul_vector C (labels W (lam m))
    exact (funext (hb m) ▸ h : _)
  exact LinearMap.injective_of_linearIndependent S.span_eq
    (hS.restrict_scalars' (laurentSubalgebra ℤ ℚ))

/-- The lattice `V_λ^ℤ` is a free module over `ℤ[q, q⁻¹]`. -/
theorem free : Module.Free (laurentSubalgebra ℤ ℚ) (TensorLattice W lam hlam) := by
  choose b hb using fun m => RootForm.exists_basis_integralForm C (labels W (lam m))
  exact Module.Free.of_basis (Basis.piTensorProduct b)

/-- For `𝔰𝔩₂` with its weight lattice `ℤ` and weights `m₁, …, m_ℓ`, the lattice `V_λ^ℤ` is free
of rank `(m₁ + 1) ⋯ (m_ℓ + 1)` over `ℤ[q, q⁻¹]`: it has a basis that the natural map sends to
the pure tensors `θ^(p₁) • v ⊗ ⋯ ⊗ θ^(p_ℓ) • v`, `0 ≤ p_j ≤ m_j`, of divided powers
`θ^(k) • v = ([k]!)⁻¹ • θ ^ k • v`. -/
theorem exists_basis_sl2 (m : Fin l → ℕ) (hm : ∀ j, WeightLattice.sl2.IsDominant (m j : ℤ)) :
    ∃ S : Module.Basis (∀ j, Fin (m j + 1)) (laurentSubalgebra ℤ ℚ)
        (TensorLattice WeightLattice.sl2 (fun j => (m j : ℤ)) hm),
      ∀ p, toPiTensor WeightLattice.sl2 (fun j => (m j : ℤ)) hm (S p) =
        PiTensorProduct.tprod (RatFunc ℚ) fun j =>
          (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (p j))⁻¹ •
            LusztigAlgebraB.theta (CartanDatum.typeA 1) 0 ^ (p j : ℕ) •
              vector WeightLattice.sl2 (m j : ℤ) (hm j) := by
  have hd1 : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have hb : ∀ j, ∃ B : Module.Basis (Fin (m j + 1)) (laurentSubalgebra ℤ ℚ)
      (integralForm WeightLattice.sl2 (m j : ℤ) (hm j)),
      ∀ k, (B k : IntegrableModule WeightLattice.sl2 (m j : ℤ) (hm j)) =
        (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) k)⁻¹ •
          LusztigAlgebraB.theta (CartanDatum.typeA 1) 0 ^ (k : ℕ) •
            vector WeightLattice.sl2 (m j : ℤ) (hm j) := fun j => by
    obtain ⟨B, hB⟩ := RootForm.exists_basis_dividedPowerSpan_of_subsingleton
      (CartanDatum.typeA 1) (fun _ => m j) (laurentSubalgebra ℤ ℚ) (X_mem_laurentSubalgebra ℤ)
      (inv_X_mem_laurentSubalgebra ℤ) 0
    refine ⟨B, fun k => ?_⟩
    have h := hB k
    rw [hd1, pow_one, dividedPower_eq_inv_smul, smul_assoc] at h
    exact h
  choose B hB using hb
  have hli : ∀ j, LinearIndependent (RatFunc ℚ)
      fun k => (B j k : IntegrableModule WeightLattice.sl2 (m j : ℤ) (hm j)) := fun j => by
    have h := RootForm.linearIndependent_dividedPower_smul_vector
      (CartanDatum.typeA 1) (fun _ => m j) 0
    have h2 : (fun k => (B j k : IntegrableModule WeightLattice.sl2 (m j : ℤ) (hm j))) =
        fun k : Fin (m j + 1) => dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 1).d 0)
          (LusztigAlgebraB.theta (CartanDatum.typeA 1) 0) k •
            RootForm.vector (CartanDatum.typeA 1) (fun _ => m j) := by
      funext k
      rw [hB j k, hd1, pow_one, dividedPower_eq_inv_smul, smul_assoc]
      rfl
    rw [h2]
    exact h
  obtain ⟨S, hS, -⟩ := exists_basis_toPiTensor_eq WeightLattice.sl2 (fun j => (m j : ℤ)) hm B hli
  exact ⟨S, fun p => (hS p).trans (congrArg _ (funext fun j => hB j (p j)))⟩

end TensorLattice

end IntegrableModule

end QuantumGroup
