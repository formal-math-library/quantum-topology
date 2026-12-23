/-
Central derivations act trivially on representations.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Infinitesimal
import Canon.Lemmas.ShortProofs.GoodLocus.CharacterVariety
import Mathlib.Algebra.DualNumber

/-!
# Central derivations act trivially on representations

A point derivation of an affine group that is the same on both legs of the comultiplication is
a central element of the Lie algebra.  As a point with values in the dual numbers it is central, so
conjugation by it is trivial.

* `StatementNotions.QuantumReduction.infinitesimal_repComodule_eq_zero`.
-/

noncomputable section

open Coalgebra TensorProduct AffineGroup ChainFactorization.ClassicalCharacterVariety
open ShortProofs.GoodLocus TrivSqZeroExt

namespace StatementNotions.QuantumReduction

variable {H R : Type*} [CommRing H] [HopfAlgebra ℂ H] [CommRing R] [Algebra ℂ R]

variable (R) in
/-- A point derivation as a point with values in the dual numbers. -/
def infinitesimalPoint {ξ : H →ₗ[ℂ] ℂ} (hξ : RightComodule.IsPointDerivation ξ) :
    H →ₐ[ℂ] DualNumber R :=
  AlgHom.ofLinearMap ((counit (R := ℂ) (A := H)).smulRight 1 + ξ.smulRight DualNumber.eps)
    (by simp [hξ.map_one])
    (fun a b => by
      simp only [LinearMap.add_apply, LinearMap.smulRight_apply, Bialgebra.counit_mul, hξ a b,
        mul_add, add_mul, smul_mul_smul_comm, mul_one, one_mul, DualNumber.eps_mul_eps, smul_zero,
        add_zero, add_smul]
      abel)

theorem infinitesimalPoint_apply {ξ : H →ₗ[ℂ] ℂ} (hξ : RightComodule.IsPointDerivation ξ) (h : H) :
    infinitesimalPoint R hξ h = counit (R := ℂ) h • 1 + ξ h • DualNumber.eps :=
  rfl

/-- **Central derivations act trivially on representations.** -/
theorem infinitesimal_repComodule_eq_zero {g : ℕ} {ξ : H →ₗ[ℂ] ℂ}
    (hξ : RightComodule.IsPointDerivation ξ)
    (hc : ∀ h : H, TensorProduct.lid ℂ H (ξ.rTensor H (comul h)) =
      TensorProduct.rid ℂ H (ξ.lTensor H (comul h)))
    (r : RepRing H g) : (repComodule H g).infinitesimal ξ r = 0 := by
  let e : Points ℂ H (DualNumber (RepRing H g)) := Points.of (infinitesimalPoint _ hξ)
  let j : RepRing H g →ₐ[ℂ] DualNumber (RepRing H g) := inlAlgHom ℂ _ _
  let Φ : RepRing H g ⊗[ℂ] H →ₐ[ℂ] DualNumber (RepRing H g) :=
    Algebra.TensorProduct.productMap j e.hom
  have hsnd (t : RepRing H g ⊗[ℂ] H) : (Φ t).snd = TensorProduct.rid ℂ _ (ξ.lTensor _ t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x h => simp [Φ, j, e, infinitesimalPoint_apply]
    | add s t hs ht => simp only [map_add, snd_add, hs, ht]
  have hcomm (p : Points ℂ H (RepRing H g)) : e * Points.map j p = Points.map j p * e := by
    refine Points.ext fun h => ?_
    have hl (t : H ⊗[ℂ] H) : Algebra.TensorProduct.lmul' ℂ
        (Algebra.TensorProduct.map e.hom (Points.map j p).hom t) =
        j (p.hom (TensorProduct.lid ℂ H ((counit (R := ℂ) (A := H)).rTensor H t))) +
          j (p.hom (TensorProduct.lid ℂ H (ξ.rTensor H t))) * DualNumber.eps := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [e, infinitesimalPoint_apply, add_mul, mul_comm]
      | add s t hs ht => simp only [map_add, hs, ht, add_mul]; abel
    have hr (t : H ⊗[ℂ] H) : Algebra.TensorProduct.lmul' ℂ
        (Algebra.TensorProduct.map (Points.map j p).hom e.hom t) =
        j (p.hom (TensorProduct.rid ℂ H ((counit (R := ℂ) (A := H)).lTensor H t))) +
          j (p.hom (TensorProduct.rid ℂ H (ξ.lTensor H t))) * DualNumber.eps := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [e, infinitesimalPoint_apply, mul_add]
      | add s t hs ht => simp only [map_add, hs, ht, add_mul]; abel
    refine (hl _).trans (Eq.trans ?_ (hr _).symm)
    simp [hc]
  have h : Φ.comp (repCoact H g) = j := repRing_algHom_ext fun i => by
    have h₁ : Points.map Φ (conjugator H g) = e := Points.ext fun x => by simp [Φ, conjugator]
    have h₂ : Φ.comp Algebra.TensorProduct.includeLeft = j := AlgHom.ext fun x => by simp [Φ]
    rw [map_repCoact, h₁, h₂, mul_assoc, ← hcomm, inv_mul_cancel_left]
  rw [RightComodule.infinitesimal_apply, ← hsnd]
  exact congrArg snd (DFunLike.congr_fun h r)

end StatementNotions.QuantumReduction

end
