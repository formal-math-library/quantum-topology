/-
First properties of the unrolled quantum group of `sl(2)`: the Hopf structure on the generators
and the action of the generators on tensor products, duals and the trivial representation.
-/
import Canon.QuantumGroup.UnrolledHopf
import Canon.Lemmas.CGP.Scalars
import Canon.Lemmas.Hopf.Representation

/-!
# The unrolled quantum group: coproduct, counit and antipode on the generators

The Hopf algebra structure of `QuantumGroup.UnrolledSl2 k q` in the vocabulary of Mathlib's
`Coalgebra.comul`, `Coalgebra.counit` and `HopfAlgebra.antipode`, and what it gives for
representations `ρ : UnrolledSl2 k q →ₐ[k] Module.End k V`:

* on a tensor product, `E` acts as `1 ⊗ E + E ⊗ K`, `F` as `K⁻¹ ⊗ F + F ⊗ 1`, `H` as
  `H ⊗ 1 + 1 ⊗ H`, `K` as `K ⊗ K`;
* on a dual, `E` acts as the transpose of `-E K⁻¹`, `F` as that of `-K F`, `H` as that of `-H`,
  `K` as that of `K⁻¹`;
* on the trivial representation, `E`, `F`, `H` act as `0` and `K` as `1`.

The last section is about the quantum parameter `rootQ r = exp (π i / r)` in terms of the powers
`q ^ x` of `CGP.qPow`.
-/

open TensorProduct

namespace QuantumGroup

namespace UnrolledSl2

variable {k : Type*} [Field k] {q : kˣ}

/-! ### The coproduct -/

/-- `Δ E = 1 ⊗ E + E ⊗ K`. -/
@[simp] theorem comul_E :
    Coalgebra.comul (R := k) (E : UnrolledSl2 k q) = 1 ⊗ₜ E + E ⊗ₜ K := comulAlgHom_E

/-- `Δ F = K⁻¹ ⊗ F + F ⊗ 1`. -/
@[simp] theorem comul_F :
    Coalgebra.comul (R := k) (F : UnrolledSl2 k q) = Kinv ⊗ₜ F + F ⊗ₜ 1 := comulAlgHom_F

/-- `Δ K = K ⊗ K`. -/
@[simp] theorem comul_K :
    Coalgebra.comul (R := k) (K : UnrolledSl2 k q) = K ⊗ₜ K := comulAlgHom_K

/-- `Δ K⁻¹ = K⁻¹ ⊗ K⁻¹`. -/
@[simp] theorem comul_Kinv :
    Coalgebra.comul (R := k) (Kinv : UnrolledSl2 k q) = Kinv ⊗ₜ Kinv := comulAlgHom_Kinv

/-- `Δ H = H ⊗ 1 + 1 ⊗ H`. -/
@[simp] theorem comul_H :
    Coalgebra.comul (R := k) (H : UnrolledSl2 k q) = H ⊗ₜ 1 + 1 ⊗ₜ H := comulAlgHom_H

/-! ### The counit -/

/-- `ε E = 0`. -/
@[simp] theorem counit_E : Coalgebra.counit (R := k) (E : UnrolledSl2 k q) = 0 := counitAlgHom_E

/-- `ε F = 0`. -/
@[simp] theorem counit_F : Coalgebra.counit (R := k) (F : UnrolledSl2 k q) = 0 := counitAlgHom_F

/-- `ε K = 1`. -/
@[simp] theorem counit_K : Coalgebra.counit (R := k) (K : UnrolledSl2 k q) = 1 := counitAlgHom_K

/-- `ε K⁻¹ = 1`. -/
@[simp] theorem counit_Kinv :
    Coalgebra.counit (R := k) (Kinv : UnrolledSl2 k q) = 1 := counitAlgHom_Kinv

/-- `ε H = 0`. -/
@[simp] theorem counit_H : Coalgebra.counit (R := k) (H : UnrolledSl2 k q) = 0 := counitAlgHom_H

/-! ### The antipode -/

/-- The antipode is the anti-endomorphism `antipodeAlgHom`, read in the algebra itself. -/
theorem antipode_apply (x : UnrolledSl2 k q) :
    HopfAlgebra.antipode k x = (antipodeAlgHom x).unop := rfl

/-- `S E = -E K⁻¹`. -/
@[simp] theorem antipode_E :
    HopfAlgebra.antipode k (E : UnrolledSl2 k q) = -(E * Kinv) := by
  rw [antipode_apply, antipodeAlgHom_E, MulOpposite.unop_op]

/-- `S F = -K F`. -/
@[simp] theorem antipode_F :
    HopfAlgebra.antipode k (F : UnrolledSl2 k q) = -(K * F) := by
  rw [antipode_apply, antipodeAlgHom_F, MulOpposite.unop_op]

/-- `S K = K⁻¹`. -/
@[simp] theorem antipode_K : HopfAlgebra.antipode k (K : UnrolledSl2 k q) = Kinv := by
  rw [antipode_apply, antipodeAlgHom_K, MulOpposite.unop_op]

/-- `S K⁻¹ = K`. -/
@[simp] theorem antipode_Kinv : HopfAlgebra.antipode k (Kinv : UnrolledSl2 k q) = K := by
  rw [antipode_apply, antipodeAlgHom_Kinv, MulOpposite.unop_op]

/-- `S H = -H`. -/
@[simp] theorem antipode_H : HopfAlgebra.antipode k (H : UnrolledSl2 k q) = -H := by
  rw [antipode_apply, antipodeAlgHom_H, MulOpposite.unop_op]

/-- The antipode reverses products. -/
theorem antipode_mul (x y : UnrolledSl2 k q) :
    HopfAlgebra.antipode k (x * y) = HopfAlgebra.antipode k y * HopfAlgebra.antipode k x := by
  simp only [antipode_apply, map_mul, MulOpposite.unop_mul]

/-- `K` is group-like. -/
theorem isGroupLikeElem_K : IsGroupLikeElem k (K : UnrolledSl2 k q) :=
  ⟨counit_K, comul_K⟩

/-- `K⁻¹` is group-like. -/
theorem isGroupLikeElem_Kinv : IsGroupLikeElem k (Kinv : UnrolledSl2 k q) :=
  ⟨counit_Kinv, comul_Kinv⟩

/-! ### Representations -/

section Rep

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : UnrolledSl2 k q →ₐ[k] Module.End k V) (σ : UnrolledSl2 k q →ₐ[k] Module.End k W)

/-- On a tensor product `E` acts as `1 ⊗ E + E ⊗ K`. -/
theorem tensorRep_E :
    Hopf.tensorRep ρ σ E =
      TensorProduct.map LinearMap.id (σ E) + TensorProduct.map (ρ E) (σ K) := by
  rw [Hopf.tensorRep_eq_extTensorRep, comul_E, map_add, Hopf.extTensorRep_tmul,
    Hopf.extTensorRep_tmul, map_one, Module.End.one_eq_id]

/-- On a tensor product `F` acts as `K⁻¹ ⊗ F + F ⊗ 1`. -/
theorem tensorRep_F :
    Hopf.tensorRep ρ σ F =
      TensorProduct.map (ρ Kinv) (σ F) + TensorProduct.map (ρ F) LinearMap.id := by
  rw [Hopf.tensorRep_eq_extTensorRep, comul_F, map_add, Hopf.extTensorRep_tmul,
    Hopf.extTensorRep_tmul, map_one, Module.End.one_eq_id]

/-- On a tensor product `K` acts as `K ⊗ K`. -/
theorem tensorRep_K : Hopf.tensorRep ρ σ K = TensorProduct.map (ρ K) (σ K) := by
  rw [Hopf.tensorRep_eq_extTensorRep, comul_K, Hopf.extTensorRep_tmul]

/-- On a tensor product `K⁻¹` acts as `K⁻¹ ⊗ K⁻¹`. -/
theorem tensorRep_Kinv : Hopf.tensorRep ρ σ Kinv = TensorProduct.map (ρ Kinv) (σ Kinv) := by
  rw [Hopf.tensorRep_eq_extTensorRep, comul_Kinv, Hopf.extTensorRep_tmul]

/-- On a tensor product `H` acts as `H ⊗ 1 + 1 ⊗ H`. -/
theorem tensorRep_H :
    Hopf.tensorRep ρ σ H =
      TensorProduct.map (ρ H) LinearMap.id + TensorProduct.map LinearMap.id (σ H) := by
  rw [Hopf.tensorRep_eq_extTensorRep, comul_H, map_add, Hopf.extTensorRep_tmul,
    Hopf.extTensorRep_tmul, map_one, map_one, Module.End.one_eq_id, Module.End.one_eq_id]

/-- On the dual `E` acts as the transpose of `-E K⁻¹`. -/
theorem dualRep_E (φ : Module.Dual k V) : Hopf.dualRep ρ E φ = -(φ ∘ₗ (ρ E * ρ Kinv)) := by
  rw [Hopf.dualRep_apply, antipode_E, map_neg, map_mul, LinearMap.comp_neg]

/-- On the dual `F` acts as the transpose of `-K F`. -/
theorem dualRep_F (φ : Module.Dual k V) : Hopf.dualRep ρ F φ = -(φ ∘ₗ (ρ K * ρ F)) := by
  rw [Hopf.dualRep_apply, antipode_F, map_neg, map_mul, LinearMap.comp_neg]

/-- On the dual `K` acts as the transpose of `K⁻¹`. -/
theorem dualRep_K (φ : Module.Dual k V) : Hopf.dualRep ρ K φ = φ ∘ₗ ρ Kinv := by
  rw [Hopf.dualRep_apply, antipode_K]

/-- On the dual `K⁻¹` acts as the transpose of `K`. -/
theorem dualRep_Kinv (φ : Module.Dual k V) : Hopf.dualRep ρ Kinv φ = φ ∘ₗ ρ K := by
  rw [Hopf.dualRep_apply, antipode_Kinv]

/-- On the dual `H` acts as the transpose of `-H`. -/
theorem dualRep_H (φ : Module.Dual k V) : Hopf.dualRep ρ H φ = -(φ ∘ₗ ρ H) := by
  rw [Hopf.dualRep_apply, antipode_H, map_neg, LinearMap.comp_neg]

/-- On the trivial representation `E` acts as zero. -/
theorem trivialRep_E : Hopf.trivialRep k (UnrolledSl2 k q) E = 0 := by
  ext; simp

/-- On the trivial representation `F` acts as zero. -/
theorem trivialRep_F : Hopf.trivialRep k (UnrolledSl2 k q) F = 0 := by
  ext; simp

/-- On the trivial representation `H` acts as zero. -/
theorem trivialRep_H : Hopf.trivialRep k (UnrolledSl2 k q) H = 0 := by
  ext; simp

/-- On the trivial representation `K` acts as the identity. -/
theorem trivialRep_K : Hopf.trivialRep k (UnrolledSl2 k q) K = 1 := by
  ext; simp

/-- On the trivial representation `K⁻¹` acts as the identity. -/
theorem trivialRep_Kinv : Hopf.trivialRep k (UnrolledSl2 k q) Kinv = 1 := by
  ext; simp

end Rep

/-! ### The quantum parameter at `q = exp (π i / r)` -/

section RootQ

variable (r : ℕ)

/-- The quantum parameter is `q ^ 1`. -/
theorem val_rootQ : (rootQ r : ℂ) = CGP.qPow r 1 := rfl

/-- The quantum parameter is `exp (π i / r)`. -/
theorem val_rootQ_eq_exp : (rootQ r : ℂ) = Complex.exp (Real.pi * Complex.I / r) :=
  CGP.qPow_one_eq_exp r

/-- The inverse of the quantum parameter is `q ^ (-1)`. -/
theorem val_rootQ_inv : (((rootQ r)⁻¹ : ℂˣ) : ℂ) = CGP.qPow r (-1) := by
  rw [Units.val_inv_eq_inv_val, val_rootQ, CGP.qPow_neg_eq_inv]

/-- Natural powers of the quantum parameter. -/
theorem val_rootQ_pow (n : ℕ) : (rootQ r : ℂ) ^ n = CGP.qPow r n := by
  rw [val_rootQ, CGP.qPow_natCast_eq_pow]

/-- Integer powers of the quantum parameter. -/
theorem val_rootQ_zpow (n : ℤ) : ((rootQ r ^ n : ℂˣ) : ℂ) = CGP.qPow r n := by
  rw [Units.val_zpow_eq_zpow_val, val_rootQ, CGP.qPow_intCast_eq_zpow]

/-- `q - q⁻¹ = {1}`. -/
theorem val_rootQ_sub_inv : (rootQ r : ℂ) - (((rootQ r)⁻¹ : ℂˣ) : ℂ) = CGP.qBrace r 1 := by
  rw [val_rootQ_inv, val_rootQ, CGP.qBrace]

end RootQ

end UnrolledSl2

end QuantumGroup
