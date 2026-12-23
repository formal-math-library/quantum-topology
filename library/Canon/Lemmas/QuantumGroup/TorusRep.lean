/-
The generators of the quantum group with torus `P*` on the module `V(lam)`.
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Canon.QuantumGroup.IntegrableModule

/-!
# The generators of the quantum group on `V(lam)`

Let `W` be a weight lattice on `P` and `lam` a dominant weight.  The quantum group of the lattice
datum `W.torusDatum`, whose torus consists of the `K_h = q ^ h` with `h` in `P* = Hom (P, ℤ)`,
acts on `V(lam) = QuantumGroup.IntegrableModule W lam hlam`.  On the space of `V(lam)`, the
quotient of the negative part by the left ideal of the `θ_i ^ (⟨h_i, lam⟩ + 1)`, the generators
act by the operators `opE`, `opF` and `opTorus`, and `K_i = q ^ (d_i h_i)` and its inverse by
`opK` and `opKInv`, and a pure tensor of elements of the quantum group acts on a tensor product of
such modules factor by factor.
-/

namespace QuantumGroup

namespace IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  (lam : P) (hlam : W.IsDominant lam)

/-- The generator `E_i` acts on `V(lam)` by the operator `E_i` of its space. -/
theorem uq_E_smul_eq_opE (i : I) (x : IntegrableModule W lam hlam) :
    Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i • x =
      opE C (labels W lam) i x :=
  DFunLike.congr_fun (rep_E C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) i) x

/-- The generator `F_i` acts on `V(lam)` by the operator `F_i` of its space, the multiplication
by `θ_i`. -/
theorem uq_F_smul_eq_opF (i : I) (x : IntegrableModule W lam hlam) :
    Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i • x =
      opF C (labels W lam) i x :=
  DFunLike.congr_fun (rep_F C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) i) x

/-- The generator `K_h = q ^ h`, for `h` in `P*`, acts on `V(lam)` by the operator that multiplies
the image of the part `f_ν` by `q ^ (⟨h, lam⟩ - ∑ i, ν i * ⟨h, α_i⟩)`. -/
theorem uq_K_smul_eq_opTorus (h : P →+ ℤ) (x : IntegrableModule W lam hlam) :
    Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum h • x =
      opTorus C (labels W lam) W.torusDatum (AddMonoidHom.eval lam) h x :=
  DFunLike.congr_fun (rep_K C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) h) x

/-- The generator `K_i = q ^ (d_i h_i)` acts on `V(lam)` by the operator `K_i` of its space. -/
theorem uq_K_root_smul_eq_opK (i : I) (x : IntegrableModule W lam hlam) :
    Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (W.torusDatum.root i) • x = opK C (labels W lam) i x :=
  DFunLike.congr_fun (rep_K_root C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) i) x

/-- The generator `K_i⁻¹ = q ^ (-d_i h_i)` acts on `V(lam)` by the operator `K_i⁻¹` of its
space. -/
theorem uq_K_neg_root_smul_eq_opKInv (i : I) (x : IntegrableModule W lam hlam) :
    Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (-W.torusDatum.root i) • x = opKInv C (labels W lam) i x := by
  rw [uq_K_smul_eq_opTorus,
    opTorus_neg_root C (labels W lam) W.torusDatum (eval_torus_root W lam hlam)]

/-- The element `q_i⁻¹ K_i E_i` of the quantum group, the image of `F_i` under the
antiautomorphism `τ`, acts on `V(lam)` by `q_i⁻¹ K_i E_i` in terms of the operators of its
space. -/
theorem uq_tau_F_smul_eq (i : I) (x : IntegrableModule W lam hlam) :
    (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
      (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
          (W.torusDatum.root i) *
        Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
          i)) • x =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • opK C (labels W lam) i (opE C (labels W lam) i x) := by
  show rep C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) _ x = _
  rw [map_smul, map_mul, rep_K_root, rep_E]
  rfl

/-- The element `q_i⁻¹ K_i⁻¹ F_i` of the quantum group, the image of `E_i` under the
antiautomorphism `τ`, acts on `V(lam)` by `q_i⁻¹ K_i⁻¹ F_i` in terms of the operators of its
space. -/
theorem uq_tau_E_smul_eq (i : I) (x : IntegrableModule W lam hlam) :
    (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
      (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
          (-W.torusDatum.root i) *
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
          i)) • x =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        opKInv C (labels W lam) i (opF C (labels W lam) i x) := by
  show rep C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) _ x = _
  rw [map_smul, map_mul, rep_K, rep_F,
    opTorus_neg_root C (labels W lam) W.torusDatum (eval_torus_root W lam hlam)]
  rfl

include hlam in
/-- For a dominant weight `lam`, the power `q_i ^ ⟨h_i, lam⟩` with the pairing as a natural number
is `q ^ (d_i ⟨h_i, lam⟩)`, with the exponent in `ℤ`. -/
theorem X_pow_labels (i : I) :
    (RatFunc.X : RatFunc ℚ) ^ (C.d i * labels W lam i) =
      (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * W.coroot i lam) := by
  rw [← zpow_natCast, Nat.cast_mul, labels, Int.toNat_of_nonneg (hlam i)]

/-- The generator `E_i` acts on `V(lam)` by the operator `opE` of its space, as an equality of
operators. -/
theorem lsmul_uq_E (i : I) :
    Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W lam hlam)
        (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i) =
      opE C (labels W lam) i :=
  LinearMap.ext fun x => uq_E_smul_eq_opE W lam hlam i x

/-- The generator `F_i` acts on `V(lam)` by the operator `opF` of its space, as an equality of
operators. -/
theorem lsmul_uq_F (i : I) :
    Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W lam hlam)
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i) =
      opF C (labels W lam) i :=
  LinearMap.ext fun x => uq_F_smul_eq_opF W lam hlam i x

/-- The generator `K_i = q ^ (d_i h_i)` acts on `V(lam)` by the operator `opK` of its space, as
an equality of operators. -/
theorem lsmul_uq_K_root (i : I) :
    Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W lam hlam)
        (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
          (W.torusDatum.root i)) = opK C (labels W lam) i :=
  LinearMap.ext fun x => uq_K_root_smul_eq_opK W lam hlam i x

/-- The generator `K_i⁻¹ = q ^ (-d_i h_i)` acts on `V(lam)` by the operator `opKInv` of its
space, as an equality of operators. -/
theorem lsmul_uq_K_neg_root (i : I) :
    Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W lam hlam)
        (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
          (-W.torusDatum.root i)) = opKInv C (labels W lam) i :=
  LinearMap.ext fun x => uq_K_neg_root_smul_eq_opKInv W lam hlam i x

open scoped TensorProduct in
/-- A pure tensor `u₁ ⊗ ⋯ ⊗ u_ℓ` of elements of the quantum group acts on the tensor product of
the modules `V(λ_m)` by `u_m` on the factor `m`. -/
theorem piTensorHomMap₂_lsmul_uq_tprod {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m))
    (u : Fin l → Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      W.torusDatum) :
    PiTensorProduct.piTensorHomMap₂
        (PiTensorProduct.tprod (RatFunc ℚ) fun m =>
          (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ)
            (IntegrableModule W (lam m) (hlam m))).toLinearMap)
        (PiTensorProduct.tprod (RatFunc ℚ) u) =
      PiTensorProduct.map fun m =>
        Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m)) (u m) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod]
  exact PiTensorProduct.piTensorHomMap₂_tprod_tprod_tprod _ _ _

end IntegrableModule

end QuantumGroup
