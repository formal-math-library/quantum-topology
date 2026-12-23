/-
A Morita context between an algebra and its opposite that is not isomorphic to its conjugate.
-/
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Logic.Equiv.Fin.Rotate
import Canon.Morita.Companion
import Canon.Morita.Conjugate

/-!
# The Morita context of a cyclic permutation

The cyclic permutation of the three factors of `ℚ × ℚ × ℚ` is an isomorphism of this
commutative algebra onto its opposite algebra. Its Morita context is not isomorphic to its
conjugate, which is the Morita context of the inverse permutation
(`Morita.Context.isEmpty_iso_conj_rotEquiv`): a Morita context between an algebra and its
opposite need not be isomorphic to its conjugate.
-/

open CategoryTheory MulOpposite

namespace Morita

namespace Context

open Bimodule

/-- The cyclic permutation of the three factors of `ℚ × ℚ × ℚ`, as an isomorphism onto the
opposite algebra. -/
def rotEquiv : (Fin 3 → ℚ) ≃ₐ[ℚ] (Fin 3 → ℚ)ᵐᵒᵖ :=
  (AlgEquiv.ofLinearEquiv (LinearEquiv.funCongrLeft ℚ ℚ (finRotate 3)) rfl fun _ _ => rfl).trans
    (AlgEquiv.toOpposite ℚ (Fin 3 → ℚ))

theorem rotEquiv_symm_apply (a : Fin 3 → ℚ) (i : Fin 3) :
    rotEquiv.symm (op a) i = a ((finRotate 3).symm i) :=
  rfl

/-- The map on the bimodule `N` of an isomorphism from the Morita context of the cyclic
permutation to its conjugate, as a map of `ℚ × ℚ × ℚ`. -/
def rotIsoMap (p : ofAlgEquiv (A := Alg2.of ℚ (Fin 3 → ℚ)) rotEquiv ≅
    (ofAlgEquiv (A := Alg2.of ℚ (Fin 3 → ℚ)) rotEquiv).conj) (x : Fin 3 → ℚ) : Fin 3 → ℚ :=
  p.hom.g x

/-- The Morita context of the cyclic permutation of the three factors of `ℚ × ℚ × ℚ` is not
isomorphic to its conjugate. -/
theorem isEmpty_iso_conj_rotEquiv :
    IsEmpty (ofAlgEquiv (A := Alg2.of ℚ (Fin 3 → ℚ)) rotEquiv ≅
      (ofAlgEquiv (A := Alg2.of ℚ (Fin 3 → ℚ)) rotEquiv).conj) := by
  refine ⟨fun p => ?_⟩
  have hL : ∀ a x : Fin 3 → ℚ, rotIsoMap p (a * x) = rotIsoMap p x * rotEquiv.symm (op a) :=
    fun a x => BimoduleCat.Hom.map_lsmul p.hom.g a x
  have hR : ∀ c x : Fin 3 → ℚ, rotIsoMap p (x * rotEquiv.symm (op c)) = c * rotIsoMap p x :=
    fun c x => BimoduleCat.Hom.map_rsmul p.hom.g (op (op c)) x
  have hg : ∀ a : Fin 3 → ℚ, rotIsoMap p a = rotIsoMap p 1 * rotEquiv.symm (op a) := fun a => by
    have := hL a 1
    rwa [mul_one] at this
  have h₁ : rotIsoMap p (p.inv.g (1 : Fin 3 → ℚ)) = 1 :=
    congrArg (fun q : (ofAlgEquiv (A := Alg2.of ℚ (Fin 3 → ℚ)) rotEquiv).conj ⟶
      (ofAlgEquiv (A := Alg2.of ℚ (Fin 3 → ℚ)) rotEquiv).conj => q.g (1 : Fin 3 → ℚ))
      p.inv_hom_id
  have hu : ∀ i : Fin 3, rotIsoMap p 1 i ≠ 0 := fun i hi => by
    have h₂ := congrFun ((hg _).symm.trans h₁) i
    rw [Pi.mul_apply, hi, zero_mul] at h₂
    exact zero_ne_one h₂
  have h₃ := (hg (rotEquiv.symm (op (Pi.single 0 1)))).symm.trans
    ((congrArg (rotIsoMap p) (one_mul _).symm).trans (hR (Pi.single 0 1) 1))
  have h₄ := congrFun h₃ 0
  rw [Pi.mul_apply, Pi.mul_apply, rotEquiv_symm_apply, rotEquiv_symm_apply, mul_comm] at h₄
  have h₅ := mul_right_cancel₀ (hu 0) h₄
  have h₆ : (finRotate 3).symm ((finRotate 3).symm 0) = 1 := by decide
  rw [h₆] at h₅
  simp at h₅

end Context

end Morita
