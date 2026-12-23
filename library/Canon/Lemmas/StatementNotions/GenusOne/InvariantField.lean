/-
Class functions and germs of the torus are constant along the conjugation fields.
-/
import Canon.Lemmas.SatakeCategory.DualGroup.ClassFunctions
import Canon.Lemmas.StatementNotions.GenusOne.ConjugationField
import Canon.Lemmas.StatementNotions.GenusOne.TorusGerm

/-!
# Functions that are constant along the conjugation

## Main results

* `HopfAlgebra.PointDerivation.conjugationField_eq_zero`: class functions are constant along the
  conjugation by a tangent vector.
* `StatementNotions.GenusOne.apply_torusGerm_eq_zero`: a derivation that kills generating characters
  kills the germs of the torus.
-/

open Coalgebra WithConv
open Multiplicative (ofAdd)

namespace HopfAlgebra

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The left and right translations of a class function are equal. -/
theorem leftShift_eq_rightShift {f : H} (hf : f ∈ SatakeCategory.classFunctions k H)
    (g : H →ₐ[k] k) : leftShift g f = rightShift g f := by
  have h := SatakeCategory.mem_classFunctions.1 hf (pointInv g)
  rw [pointConjugation, AlgHom.comp_apply,
    show pointInv (pointInv g) = g from congrArg ofConv (inv_inv (toConv g))] at h
  conv_lhs => rw [← h]
  rw [← AlgHom.comp_apply, leftShift_comp_leftShift, toConv_pointInv, inv_mul_cancel, leftShift_one,
    AlgHom.id_apply]

/-- Class functions are constant along the conjugation. -/
theorem PointDerivation.conjugationField_eq_zero [IsAlgClosed k] [Algebra.FiniteType k H]
    [IsReduced H] {f : H} (hf : f ∈ SatakeCategory.classFunctions k H) (v : PointDerivation k H) :
    conjugationField v f = 0 := by
  refine OpenOrbit.eq_zero_of_forall_point (k := k) _ fun g => ?_
  have h1 : (toConv (toForm k H v) * toConv g.toLinearMap).ofConv f =
      toForm k H v (rightShift g f) := by
    rw [LinearMap.convMul_apply]
    simp only [rightShift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Bialgebra.comulAlgHom_apply]
    induction comul (R := k) f using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [mul_comm]
  have h2 : (toConv g.toLinearMap * toConv (toForm k H v)).ofConv f =
      toForm k H v (leftShift g f) := by
    rw [LinearMap.convMul_apply]
    simp only [leftShift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Bialgebra.comulAlgHom_apply]
    induction comul (R := k) f using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  rw [← AlgHom.toLinearMap_apply, apply_conjugationField, ofConv_sub, LinearMap.sub_apply, h1, h2,
    leftShift_eq_rightShift hf, sub_self]

end HopfAlgebra

namespace StatementNotions.GenusOne

/-- A derivation that kills generating characters kills the germs of the torus. -/
theorem apply_torusGerm_eq_zero {k Λ L : Type*} [Field k] [AddCommGroup Λ] [Field L]
    [Algebra k L] [Algebra (torusGerm k Λ) L] [IsScalarTower k (torusGerm k Λ) L]
    {ξ : Derivation k L L} {s : Set Λ} (hs : AddSubgroup.closure s = ⊤)
    (h : ∀ x ∈ s, ξ (algebraMap _ L (torusGerm.char k Λ (ofAdd x))) = 0) (a : torusGerm k Λ) :
    ξ (algebraMap _ L a) = 0 := by
  have h1 (x : Λ) : ξ (algebraMap _ L (torusGerm.char k Λ (ofAdd x))) = 0 := by
    have hx : x ∈ AddSubgroup.closure s := hs ▸ AddSubgroup.mem_top x
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | neg x _ hx =>
      have h2 : algebraMap _ L (torusGerm.char k Λ (ofAdd (-x))) =
          (algebraMap _ L (torusGerm.char k Λ (ofAdd x)))⁻¹ :=
        eq_inv_of_mul_eq_one_left (by simp [← map_mul])
      rw [h2, Derivation.leibniz_inv, hx, smul_zero]
  have h2 : (ξ : L →ₗ[k] L) ∘ₗ (IsScalarTower.toAlgHom k (torusGerm k Λ) L).toLinearMap ∘ₗ
      (IsScalarTower.toAlgHom k (AddMonoidAlgebra k Λ) (torusGerm k Λ)).toLinearMap = 0 :=
    AddMonoidAlgebra.lhom_ext' fun x => LinearMap.ext_ring (h1 x)
  replace h2 (f : AddMonoidAlgebra k Λ) : ξ (algebraMap _ L (algebraMap _ (torusGerm k Λ) f)) = 0 :=
    LinearMap.congr_fun h2 f
  obtain ⟨⟨f, d⟩, hf⟩ := IsLocalization.surj (unitIdeal k Λ).primeCompl a
  have hd : algebraMap _ L (algebraMap _ (torusGerm k Λ) d.1) ≠ 0 :=
    ((IsLocalization.map_units (torusGerm k Λ) d).map (algebraMap _ L)).ne_zero
  have h3 := congrArg (fun b => ξ (algebraMap _ L b)) hf
  simpa [h2, hd] using h3

end StatementNotions.GenusOne
