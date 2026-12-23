/-
The enveloping algebra acts on representations, and combinations with fixed values are invariant.
-/
import Canon.Lemmas.ShortProofs.GoodLocus.RegularRepresentation
import Canon.Lemmas.StatementNotions.QuantumReduction.CentralDerivation
import Canon.Lemmas.StatementNotions.QuantumReduction.CentralVector

/-!
# Averaging with the quantum Frobenius

The enveloping algebra `U(𝔤)` acts on the functions on representations by conjugation, and central
elements of `𝔤` act by zero.  So a combination of moved functions that has the value expected of an
invariant at the image of the quantum Frobenius has it on all of `U(𝔤)`, hence also after averaging
over the group.

* `StatementNotions.QuantumReduction.sum_reynolds_eq`: the averaging.
-/

noncomputable section

open Coalgebra TensorProduct QuantumGroup QuantumGroup.ReductiveDatum.envelopingAlgebra
open ChainFactorization ChainFactorization.ClassicalCharacterVariety ShortProofs.GoodLocus

namespace StatementNotions.QuantumReduction

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The action of `U(𝔤)` on a comodule of `O(G)`. -/
theorem reynolds_evalAt_mul {M : Type*} [AddCommGroup M] [Module ℂ M]
    (P : RightComodule ℂ (ClassicalFunctions G) M) (a b : G.envelopingAlgebra ℂ) (m : M) :
    P.reynolds (evalAt G (a * b)) m = P.reynolds (evalAt G a) (P.reynolds (evalAt G b) m) := by
  have h : P.coact (P.reynolds (evalAt G b) m) = (translate G b).lTensor M (P.coact m) := by
    rw [RightComodule.reynolds_apply, ← RightComodule.rid_lTensor_rTensor,
      RightComodule.rid_lTensor_tensor, P.assoc_rTensor_coact, ← LinearMap.lTensor_comp_apply]
    rfl
  rw [RightComodule.reynolds_apply, RightComodule.reynolds_apply P (evalAt G a), h,
    ← LinearMap.lTensor_comp_apply]
  congr 3
  exact LinearMap.ext fun f => (functional_translate G b a f).symm

/-- An element of the Lie algebra is a point derivation. -/
theorem isPointDerivation_evalAt (x : G.lieAlgebra ℂ) :
    RightComodule.IsPointDerivation (evalAt G (ι G ℂ x)) := fun a b => by
  refine (Hopf.DualSubalgebra.val_mul a b _).trans ?_
  rw [show comul (R := ℂ) (ι G ℂ x) = ι G ℂ x ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] ι G ℂ x from
    UniversalEnvelopingAlgebra.hopfAlgebra.comul_ι ℂ _ x]
  simp only [map_add, TensorProduct.map_tmul, LinearMap.mul'_apply]
  exact add_comm _ _

-- the module structures of `O(G)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false in
/-- A central element of the Lie algebra is the same on both legs. -/
theorem evalAt_comul_comm {z : G.lieAlgebra ℂ} (hz : ∀ x : G.lieAlgebra ℂ, ⁅x, z⁆ = 0)
    (f : ClassicalFunctions G) :
    TensorProduct.lid ℂ _ ((evalAt G (ι G ℂ z)).rTensor _ (comul f)) =
      TensorProduct.rid ℂ _ ((evalAt G (ι G ℂ z)).lTensor _ (comul f)) := by
  let O := Hopf.FDRep.coeffSubalgebra (isGroupRep G)
  have h (a b : G.envelopingAlgebra ℂ) (t : ClassicalFunctions G ⊗[ℂ] ClassicalFunctions G) :
      functional G (TensorProduct.lid ℂ _ ((evalAt G a).rTensor _ t)) b =
        Hopf.DualSubalgebra.tensor O t (a ⊗ₜ[ℂ] b) := by
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [show Hopf.DualSubalgebra.tensor O 0 = 0 from
        LinearMap.map_zero (Hopf.DualSubalgebra.tensor O)]
      simp
    | add x y hx hy =>
      rw [show Hopf.DualSubalgebra.tensor O (x + y) =
        Hopf.DualSubalgebra.tensor O x + Hopf.DualSubalgebra.tensor O y from
          LinearMap.map_add (Hopf.DualSubalgebra.tensor O) x y]
      simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul x y =>
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, LinearMap.smul_apply,
        evalAt_apply, smul_eq_mul]
      rfl
  refine functional_injective G (LinearMap.ext fun b => ?_)
  rw [h]
  refine (Hopf.DualSubalgebra.tensor_comul
    (Hopf.FDRep.isClosed_coeffSubalgebra (isGroupRep_dual G)) f _ b).trans ?_
  rw [ι_mul_comm hz]
  exact (functional_translate G _ b f).symm

/-- **Averaging.** If a combination of functions on representations moved by the image of the
quantum Frobenius has the value expected of an invariant, then so has the average over the group. -/
theorem sum_reynolds_eq (hq : G.IsFrobeniusOrder q) {μ : ClassicalFunctions G →ₗ[ℂ] ℂ}
    (hμ : μ 1 = 1) {g : ℕ} {ι' : Type*} (s : Finset ι')
    (l : ι' → RepRing (ClassicalFunctions G) g →ₗ[ℂ] ℂ) (r : ι' → RepRing (ClassicalFunctions G) g)
    (a : ℂ) (h : ∀ u, ∑ i ∈ s, l i ((repComodule _ g).reynolds (evalAt G (G.quantumFrobenius q u))
      (r i)) = counit (R := ℂ) u * a) :
    ∑ i ∈ s, l i ((repComodule _ g).reynolds μ (r i)) = a := by
  have hc (ξ : ClassicalFunctions G →ₗ[ℂ] ℂ) (l : RepRing (ClassicalFunctions G) g →ₗ[ℂ] ℂ)
      (t : RepRing (ClassicalFunctions G) g ⊗[ℂ] ClassicalFunctions G) :
      ξ (TensorProduct.lid ℂ _ (l.rTensor _ t)) = l (TensorProduct.rid ℂ _ (ξ.lTensor _ t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [mul_comm]
  let y : ClassicalFunctions G :=
    ∑ i ∈ s, TensorProduct.lid ℂ _ ((l i).rTensor _ ((repComodule _ g).coact (r i)))
  have hy (ξ : ClassicalFunctions G →ₗ[ℂ] ℂ) :
      ξ y = ∑ i ∈ s, l i ((repComodule _ g).reynolds ξ (r i)) := by
    simp only [y, map_sum, hc, RightComodule.reynolds_apply]
  suffices y = a • 1 by rw [← hy, this, map_smul, hμ, smul_eq_mul, mul_one]
  refine sub_eq_zero.1 (functional_injective G ((eq_zero_of_apply_quantumFrobenius hq
    (fun u => ?_) fun z hz b => ?_).trans (map_zero _).symm))
  · change evalAt G _ (y - a • 1) = 0
    rw [map_sub, hy, h, map_smul, sub_eq_zero, smul_eq_mul, mul_comm]
    refine congrArg (a * ·) (Eq.symm ?_)
    exact CoalgHomClass.counit_comp_apply (G.quantumFrobenius q) u
  · change evalAt G _ (y - a • 1) = 0
    have h₀ (r : RepRing (ClassicalFunctions G) g) :
        (repComodule _ g).reynolds (evalAt G (b * ι G ℂ z)) r = 0 := by
      rw [reynolds_evalAt_mul]
      refine (congrArg _ (infinitesimal_repComodule_eq_zero (isPointDerivation_evalAt z)
        (evalAt_comul_comm hz) r)).trans (map_zero _)
    have h₁ : evalAt G (b * ι G ℂ z) 1 = 0 := by
      change counit (R := ℂ) (b * ι G ℂ z) = 0
      rw [Bialgebra.counit_mul, show counit (R := ℂ) (ι G ℂ z) = 0 from
        UniversalEnvelopingAlgebra.hopfAlgebra.counit_ι ℂ _ z, mul_zero]
    rw [map_sub, hy, map_smul, h₁, smul_zero, sub_zero]
    exact Finset.sum_eq_zero fun i _ => by rw [h₀, map_zero]

end StatementNotions.QuantumReduction

end
