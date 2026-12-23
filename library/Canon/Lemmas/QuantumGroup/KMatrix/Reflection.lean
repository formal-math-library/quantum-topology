/-
The reflection equation for a universal K-matrix.
-/
import Canon.QuantumGroup.UniversalKMatrix
import Canon.Lemmas.QuantumGroup.KMatrix.RMatrix
import Canon.Lemmas.QuantumGroup.KMatrix.LegExchange

/-!
# The reflection equation

* `QuantumGroup.OIntRep.IsUniversalKMatrix.reflection_equation`: a `φ`-universal K-matrix
  satisfies `R K₁ R^φ₂₁ K₂ = K₂ R^φ K₁ R₂₁` on every `M ⊗ N`.

The braiding `flip ∘ R : M ⊗ N → N ⊗ M` is a homomorphism of representations, so it intertwines
`K_{M ⊗ N}` with `K_{N ⊗ M}`.  Write both with the coproduct formula, exchange the factors in the
second and cancel the invertible `R`.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {q s : kˣ}

variable [CharZero k] [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]
  {φ : Uq k (s ^ C.index) (RootDatum.rootLattice C) ≃ₐc[k]
    Uq k (s ^ C.index) (RootDatum.rootLattice C)}
  {B : Subalgebra k (Uq k (s ^ C.index) (RootDatum.rootLattice C))}
  {K : completion C (s ^ C.index)}

omit [CharZero k] in
/-- Exchanging the legs twice changes nothing. -/
theorem flipTwo_flipTwo (X : ∀ M N : OIntRep C (s ^ C.index), Module.End k (M.V ⊗[k] N.V)) :
    flipTwo (flipTwo X) = X := by
  funext M N
  refine LinearMap.ext fun t => ?_
  simp [flipTwo, TensorProduct.comm_comm]

/-- The universal R-matrix with its legs exchanged, as a family. -/
theorem flipTwo_universalRMatrix :
    flipTwo (universalRMatrix C s).1 = (kasselRMatrix C s).1 :=
  comm_conj_universalRMatrix

omit [CharZero k] in
/-- The exchange of the legs turns the coproduct of `O_int` into that of the Hopf algebra. -/
theorem flipTwo_comul_ofUq (u : Uq k (s ^ C.index) (RootDatum.rootLattice C))
    (M N : OIntRep C (s ^ C.index)) :
    flipTwo (comul C _ (ofUq C _ u)).1 M N = Hopf.tensorRep M.ρ N.ρ u :=
  LinearMap.ext fun t => (congrArg (TensorProduct.comm k N.V M.V)
    (LinearMap.congr_fun (comm_comp_tensorRep M N u) t).symm).trans (TensorProduct.comm_comm _ _ _ _)

omit [CharZero k] in
/-- The product on the right of the coproduct formula, written with exchanges of the factors. -/
theorem rTensor_comp_exchange (R : completionTwo C (s ^ C.index)) (M N : OIntRep C (s ^ C.index)) :
    (K.1 M).rTensor N.V ∘ₗ exchange R (N.twist φ) M ∘ₗ (K.1 N).rTensor M.V ∘ₗ exchange R M N =
      (K.1 M).rTensor N.V * flipTwo (twistTwo φ R.1) M N * (K.1 N).lTensor M.V * R.1 M N := by
  refine LinearMap.ext fun t => ?_
  have h : (K.1 N).rTensor M.V (TensorProduct.comm k M.V N.V (R.1 M N t)) =
      TensorProduct.comm k M.V N.V ((K.1 N).lTensor M.V (R.1 M N t)) := by
    rw [← comm_comp_rTensor, TensorProduct.comm_comm]
  exact congrArg (fun y => (K.1 M).rTensor N.V
    (TensorProduct.comm k N.V M.V (R.1 (N.twist φ) M y))) h

/-- The coproduct formula of a universal K-matrix, with the R-matrix of the other order. -/
theorem IsUniversalKMatrix.comul_eq (hK : IsUniversalKMatrix φ B K)
    (M N : OIntRep C (s ^ C.index)) :
    (comul C (s ^ C.index) K).1 M N =
      (K.1 M).rTensor N.V * flipTwo (twistTwo φ (kasselRMatrix C s).1) M N *
        (K.1 N).lTensor M.V * (kasselRMatrix C s).1 M N := by
  rw [← rTensor_comp_exchange, ← braiding_eq_exchange, ← braiding_eq_exchange]
  exact hK.2.2.1 M N

/-- **The twisted reflection equation** of a universal K-matrix. -/
theorem IsUniversalKMatrix.reflection_equation
    (hK : IsUniversalKMatrix φ B K) (M N : OIntRep C (s ^ C.index)) :
    (kasselRMatrix C s).1 M N * (K.1 M).rTensor N.V *
        flipTwo (twistTwo φ (kasselRMatrix C s).1) M N * (K.1 N).lTensor M.V =
      (K.1 N).lTensor M.V * twistTwo φ (kasselRMatrix C s).1 M N * (K.1 M).rTensor N.V *
        flipTwo (kasselRMatrix C s).1 M N := by
  have hR := (isKasselRMatrix_kasselRMatrix C s).isBasicRMatrix
  have hΔ := hK.comul_eq
  set R := kasselRMatrix C s
  have hunit : IsUnit (R.1 M N) := (Module.End.isUnit_iff _).2 (hR.bijective M N)
  refine hunit.mul_left_injective ?_
  have hnat := K.2 (M.tensor N) (N.tensor M) _ (hR.isRepHom_braiding M N)
  have h1 : (comul C (s ^ C.index) K).1 M N = K.1 (M.tensor N) := rfl
  have h2 : (comul C (s ^ C.index) K).1 N M = K.1 (N.tensor M) := rfl
  rw [← h1, ← h2, hΔ M N, hΔ N M] at hnat
  refine LinearMap.ext fun t => (TensorProduct.comm k M.V N.V).injective ?_
  refine (LinearMap.congr_fun hnat t).trans ?_
  simp only [exchange, flipTwo, Module.End.mul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  simp only [← comm_comp_rTensor, TensorProduct.comm_comm]
  change (K.1 N).rTensor M.V (TensorProduct.comm k M.V N.V (twistTwo φ R.1 M N
    (TensorProduct.comm k N.V M.V ((K.1 M).lTensor N.V (R.1 N M
      (TensorProduct.comm k M.V N.V (R.1 M N t))))))) = _
  simp only [← comm_comp_rTensor, TensorProduct.comm_comm]

end QuantumGroup.OIntRep
