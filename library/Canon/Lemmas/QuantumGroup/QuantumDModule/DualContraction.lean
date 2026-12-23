/-
Inverses of matrices from their behaviour on the coevaluation and the evaluation.
-/
import Canon.Lemmas.Hopf.RepCoevaluation
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Inverses from the coevaluation and the evaluation

Let `V` be finite-dimensional, `X` an algebra, `a ∈ End V ⊗ X`, `a' ∈ End V* ⊗ X` and `R`, `R'`
endomorphisms of `V ⊗ V*`, `V* ⊗ V`, all acting through `applyVec`, `postForm`.

* If `a₁ R a'₂` and `R` agree on the coevaluation and the contraction `coevContract R` is a unit,
  then `a` has a right inverse (`exists_right_inverse_of_coevaluation`).
* If `S a'₁ R' a₂` and the identity agree after the evaluation, then `a` has a left inverse
  (`exists_left_inverse_of_evaluation`).
* For a representation `ρ` the contraction of an intertwiner `R` of `Δ` and `Δᵒᵖ` on `V ⊗ V*` whose
  inverse has its first leg in the image of `ρ` is a unit (`isUnit_coevContract`), as for the
  action of the Drinfeld element.

These give the inverse of the canonical matrix of a braided Hopf algebra of matrix coefficients.
-/

open TensorProduct LinearMap

namespace QuantumDModule

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {X : Type*} [Ring X] [Algebra k X]

variable (k V) in
/-- The inverse of the transpose, `End V* → End V`. -/
noncomputable def untranspose : Module.End k (Module.Dual k V) →ₗ[k] Module.End k V where
  toFun g := (Module.evalEquiv k V).symm.toLinearMap ∘ₗ Module.Dual.transpose (R := k) g ∘ₗ
    (Module.evalEquiv k V).toLinearMap
  map_add' g h := by simp [map_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c g := by simp [LinearMap.smul_comp, LinearMap.comp_smul]

/-- A functional composed with `untranspose g` is its image under `g`. -/
theorem apply_untranspose (g : Module.End k (Module.Dual k V)) (φ : Module.Dual k V) (v : V) :
    φ (untranspose k V g v) = g φ v := by
  change φ ((Module.evalEquiv k V).symm
    (Module.Dual.transpose (R := k) g (Module.evalEquiv k V v))) = g φ v
  rw [Module.apply_evalEquiv_symm_apply]
  rfl

/-- The transpose of `untranspose g` is `g`. -/
theorem transpose_untranspose (g : Module.End k (Module.Dual k V)) :
    Module.Dual.transpose (R := k) (untranspose k V g) = g :=
  LinearMap.ext fun φ => LinearMap.ext fun v => apply_untranspose g φ v

/-- `untranspose` undoes the transpose. -/
theorem untranspose_transpose (h : Module.End k V) :
    untranspose k V (Module.Dual.transpose (R := k) h) = h :=
  LinearMap.ext fun v => (Module.evalEquiv k V).injective <| LinearMap.ext fun φ => by
    simp [apply_untranspose, Module.Dual.transpose_apply]

variable (k V) in
/-- An endomorphism of `V ⊗ V*` applied to the coevaluation, read as an endomorphism of `V`. -/
noncomputable def coevContract :
    Module.End k (V ⊗[k] Module.Dual k V) →ₗ[k] Module.End k V :=
  tensorDualToEnd k V ∘ₗ LinearMap.applyₗ (coevaluation k V 1)

/-- The contraction of `(f ⊗ g) Y` is `f ∘ Y' ∘ gᵗ`. -/
theorem coevContract_map_mul (f : Module.End k V) (g : Module.End k (Module.Dual k V))
    (Y : Module.End k (V ⊗[k] Module.Dual k V)) :
    coevContract k V (TensorProduct.map f g * Y) =
      f * coevContract k V Y * untranspose k V g := by
  have h := tensorDualToEnd_map f (untranspose k V g) (Y (coevaluation k V 1))
  rw [transpose_untranspose] at h
  simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
  exact h

/-- The contraction of the identity is the identity. -/
theorem coevContract_one : coevContract k V 1 = 1 := tensorDualToEnd_coevaluation

variable (k V) in
/-- The endomorphism `h` of `V` with `ev ∘ Y = ev ∘ (id ⊗ h)` for the evaluation on `V* ⊗ V`. -/
noncomputable def evContract :
    Module.End k (Module.Dual k V ⊗[k] V) →ₗ[k] Module.End k V where
  toFun Y := untranspose k V (TensorProduct.curry (contractLeft k V ∘ₗ Y))
  map_add' Y Z := by
    rw [← map_add]
    refine congrArg _ (LinearMap.ext fun φ => LinearMap.ext fun v => ?_)
    simp
  map_smul' c Y := by
    rw [RingHom.id_apply, ← map_smul]
    refine congrArg _ (LinearMap.ext fun φ => LinearMap.ext fun v => ?_)
    simp

/-- The defining property of `evContract`. -/
theorem apply_evContract (Y : Module.End k (Module.Dual k V ⊗[k] V)) (φ : Module.Dual k V)
    (v : V) : φ (evContract k V Y v) = contractLeft k V (Y (φ ⊗ₜ v)) :=
  apply_untranspose _ φ v

/-- The contraction of `Y (f ⊗ g)` is `fᵗ ∘ Y' ∘ g`. -/
theorem evContract_mul_map (f : Module.End k (Module.Dual k V)) (g : Module.End k V)
    (Y : Module.End k (Module.Dual k V ⊗[k] V)) :
    evContract k V (Y * TensorProduct.map f g) =
      untranspose k V f * evContract k V Y * g :=
  LinearMap.ext fun v => (Module.evalEquiv k V).injective <| LinearMap.ext fun φ => by
    simp [Module.End.mul_apply, apply_untranspose, apply_evContract]

/-- The contraction of the identity is the identity. -/
theorem evContract_one : evContract k V 1 = 1 :=
  LinearMap.ext fun v => (Module.evalEquiv k V).injective <| LinearMap.ext fun φ => by
    simp [apply_evContract, contractLeft_apply]

/-- A matrix over `X` applied to a vector. -/
noncomputable def applyVec {W : Type*} [AddCommGroup W] [Module k W] (w : W) :
    Module.End k W ⊗[k] X →ₗ[k] W ⊗[k] X :=
  (LinearMap.applyₗ w).rTensor X

/-- A matrix over `X` followed by a linear form. -/
noncomputable def postForm {W : Type*} [AddCommGroup W] [Module k W] (ψ : Module.Dual k W) :
    Module.End k W ⊗[k] X →ₗ[k] Module.Dual k W ⊗[k] X :=
  (LinearMap.llcomp k W W k ψ).rTensor X

/-- The first leg acts on the contracted matrix from the left. -/
theorem coevContract_rTensor_firstLeg_mul (a : Module.End k V ⊗[k] X)
    (Y : Module.End k (V ⊗[k] Module.Dual k V) ⊗[k] X) :
    (coevContract k V).rTensor X
        (Algebra.TensorProduct.map (Module.End.rTensorAlgHom k V (Module.Dual k V)) (AlgHom.id k X)
          a * Y) =
      a * (coevContract k V).rTensor X Y := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul f x =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul T y =>
      have h := coevContract_map_mul f LinearMap.id T
      have h1 : untranspose k V LinearMap.id = 1 := untranspose_transpose LinearMap.id
      rw [h1, mul_one] at h
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul]
      exact congrArg (· ⊗ₜ[k] (x * y)) h
    | add Y Z hY hZ => simp only [mul_add, map_add, hY, hZ]
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]

/-- The second leg acts on the contracted matrix from the right. -/
theorem evContract_rTensor_mul_secondLeg (a : Module.End k V ⊗[k] X)
    (Y : Module.End k (Module.Dual k V ⊗[k] V) ⊗[k] X) :
    (evContract k V).rTensor X
        (Y * Algebra.TensorProduct.map (Module.End.lTensorAlgHom k V (Module.Dual k V))
          (AlgHom.id k X) a) =
      (evContract k V).rTensor X Y * a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul f x =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul T y =>
      have h := evContract_mul_map LinearMap.id f T
      have h1 : untranspose k V LinearMap.id = 1 := untranspose_transpose LinearMap.id
      rw [h1, one_mul] at h
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul]
      exact congrArg (· ⊗ₜ[k] (y * x)) h
    | add Y Z hY hZ => simp only [add_mul, map_add, hY, hZ]
  | add a b ha hb => simp only [map_add, mul_add, ha, hb]

/-- If `a₁ R a'₂` and `R` agree on the coevaluation and the contraction of `R` is a unit, then
`a` has a right inverse. -/
theorem exists_right_inverse_of_coevaluation (a : Module.End k V ⊗[k] X)
    (a' : Module.End k (Module.Dual k V) ⊗[k] X) (R : Module.End k (V ⊗[k] Module.Dual k V))
    (h : applyVec (coevaluation k V 1)
        (Algebra.TensorProduct.map (Module.End.rTensorAlgHom k V (Module.Dual k V)) (AlgHom.id k X)
            a * R ⊗ₜ[k] 1 *
          Algebra.TensorProduct.map (Module.End.lTensorAlgHom k (Module.Dual k V) V)
            (AlgHom.id k X) a') =
      applyVec (coevaluation k V 1) (R ⊗ₜ[k] (1 : X)))
    (hR : IsUnit (coevContract k V R)) : ∃ b, a * b = 1 := by
  obtain ⟨u, hu⟩ := hR
  refine ⟨(coevContract k V).rTensor X (R ⊗ₜ[k] 1 *
      Algebra.TensorProduct.map (Module.End.lTensorAlgHom k (Module.Dual k V) V) (AlgHom.id k X)
        a') * (u⁻¹).val ⊗ₜ[k] 1, ?_⟩
  rw [← mul_assoc, ← coevContract_rTensor_firstLeg_mul, coevContract, LinearMap.rTensor_comp,
    LinearMap.comp_apply, ← mul_assoc]
  change (tensorDualToEnd k V).rTensor X (applyVec _ _) * _ = _
  rw [h, applyVec, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  change (coevContract k V R * (u⁻¹).val) ⊗ₜ[k] (1 : X) = 1
  rw [← hu, u.mul_inv, Algebra.TensorProduct.one_def]

/-- If `Z a₂` and `1` agree after the evaluation, then `a` has a left inverse. -/
theorem exists_left_inverse_of_evaluation (a : Module.End k V ⊗[k] X)
    (Z : Module.End k (Module.Dual k V ⊗[k] V) ⊗[k] X)
    (h : postForm (W := Module.Dual k V ⊗[k] V) (contractLeft k V)
        (Z * Algebra.TensorProduct.map (Module.End.lTensorAlgHom k V (Module.Dual k V))
          (AlgHom.id k X) a) =
      postForm (W := Module.Dual k V ⊗[k] V) (contractLeft k V) 1) :
    ∃ b, b * a = 1 := by
  refine ⟨(evContract k V).rTensor X Z, ?_⟩
  have e : evContract k V = (untranspose k V ∘ₗ
      (TensorProduct.lift.equiv (RingHom.id k) (Module.Dual k V) V k).symm.toLinearMap) ∘ₗ
        LinearMap.llcomp k _ _ k (contractLeft k V) :=
    LinearMap.ext fun Y => rfl
  rw [← evContract_rTensor_mul_secondLeg, e, LinearMap.rTensor_comp, LinearMap.comp_apply]
  change _ = (1 : Module.End k V ⊗[k] X)
  change LinearMap.rTensor X _ (postForm (W := Module.Dual k V ⊗[k] V) _ _) = _
  rw [h, Algebra.TensorProduct.one_def, postForm, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
    Algebra.TensorProduct.one_def]
  exact congrArg (· ⊗ₜ[k] (1 : X)) ((LinearMap.congr_fun e 1).symm.trans evContract_one)

section Rep

open Coalgebra HopfAlgebra

variable {U : Type*} [Ring U] [HopfAlgebra k U]

/-- Contracting an endomorphism of `V ⊗ V*` after the action of a tensor. -/
theorem coevContract_mul_tensorRep (ρ : U →ₐ[k] Module.End k V)
    (R : Module.End k (V ⊗[k] Module.Dual k V)) (x : U) :
    coevContract k V (R * Hopf.tensorRep ρ (Hopf.dualRep ρ) x) =
      counit (R := k) x • coevContract k V R := by
  have h := LinearMap.congr_fun (Hopf.isRepHom_coevaluation ρ x) 1
  simp only [LinearMap.comp_apply] at h
  rw [coevContract, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, Module.End.mul_apply, ← h,
    Hopf.trivialRep_apply, mul_one, ← map_smul, LinearMap.comp_apply]
  refine congrArg (tensorDualToEnd k V) ?_
  rw [LinearMap.applyₗ_apply_apply, LinearMap.smul_apply, ← map_smul, ← map_smul, smul_eq_mul,
    mul_one]

/-- The contraction `K` of an intertwiner of `Δ` and `Δᵒᵖ` on `V ⊗ V*` satisfies
`ρ(x) K = K ρ(S² x)`. -/
theorem mul_coevContract_eq (ρ : U →ₐ[k] Module.End k V)
    (R : Module.End k (V ⊗[k] Module.Dual k V))
    (hR : ∀ x, R * Hopf.tensorRep ρ (Hopf.dualRep ρ) x =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (Algebra.TensorProduct.map ρ
        (Hopf.dualRep ρ) (TensorProduct.comm k U U (comul x))) * R)
    (x : U) :
    ρ x * coevContract k V R = coevContract k V R * ρ (antipode k (antipode k x)) := by
  set K := coevContract k V R
  -- the map `a ⊗ b ↦ ρ(b) K ρ(S a)` sends `Δ y` to `ε(y) K`
  let B : U →ₗ[k] U →ₗ[k] Module.End k V :=
    LinearMap.mk₂ k (fun a b => ρ b * K * ρ (antipode k a))
      (fun a a' b => by simp [mul_add]) (fun c a b => by simp)
      (fun a b b' => by simp [add_mul]) (fun c a b => by simp)
  let Φ : U ⊗[k] U →ₗ[k] Module.End k V := TensorProduct.lift B
  have hΦ : ∀ y, Φ (comul y) = counit (R := k) y • K := by
    intro y
    rw [← coevContract_mul_tensorRep ρ R y, hR]
    generalize comul (R := k) y = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul,
        Module.endTensorEndAlgHom_apply]
      change _ = coevContract k V (TensorProduct.map (ρ b) (Hopf.dualRep ρ a) * R)
      rw [coevContract_map_mul]
      exact congrArg (ρ b * K * ·) (untranspose_transpose (ρ (antipode k a))).symm
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  -- apply `a ⊗ b ⊗ c ↦ ρ(c) K ρ(S b) ρ(S² a)` to both sides of coassociativity
  let Ψ : U ⊗[k] (U ⊗[k] U) →ₗ[k] Module.End k V :=
    TensorProduct.lift (LinearMap.mk₂ k (fun a t => Φ t * ρ (antipode k (antipode k a)))
      (fun a a' t => by simp [mul_add]) (fun c a t => by simp)
      (fun a t t' => by simp [add_mul]) (fun c a t => by simp))
  have key := congrArg Ψ (LinearMap.congr_fun (coassoc (R := k) (A := U)) x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at key
  have hr : Ψ ((comul (R := k) (A := U)).lTensor U (comul x)) =
      K * ρ (antipode k (antipode k x)) := by
    have e : Ψ ∘ₗ (comul (R := k) (A := U)).lTensor U =
        LinearMap.mulLeft k K ∘ₗ ρ.toLinearMap ∘ₗ antipode k ∘ₗ antipode k ∘ₗ
          (TensorProduct.rid k U).toLinearMap ∘ₗ (counit (R := k) (A := U)).lTensor U :=
      TensorProduct.ext' fun a b => by
        simp [Ψ, hΦ]
    have := LinearMap.congr_fun e (comul x)
    rw [LinearMap.comp_apply] at this
    rw [this]
    simp [lTensor_counit_comul]
  have hl : Ψ (TensorProduct.assoc k U U U ((comul (R := k) (A := U)).rTensor U (comul x))) =
      ρ x * K := by
    have e : Ψ ∘ₗ (TensorProduct.assoc k U U U).toLinearMap ∘ₗ
        (comul (R := k) (A := U)).rTensor U =
        LinearMap.mulRight k K ∘ₗ ρ.toLinearMap ∘ₗ (TensorProduct.lid k U).toLinearMap ∘ₗ
          (counit (R := k) (A := U)).rTensor U :=
      TensorProduct.ext' fun t c => by
        have e' : ∀ s : U ⊗[k] U, Ψ (TensorProduct.assoc k U U U (s ⊗ₜ[k] c)) =
            ρ c * K * ρ (antipode k (LinearMap.mul' k U ((antipode k).rTensor U s))) := by
          intro s
          induction s using TensorProduct.induction_on with
          | zero => simp
          | tmul a b => simp [Ψ, Φ, B, antipode_mul_antidistrib, mul_assoc]
          | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq, mul_add]
        simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, e',
          mul_antipode_rTensor_comul_apply]
        simp [Algebra.algebraMap_eq_smul_one]
    have := LinearMap.congr_fun e (comul x)
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at this
    simp only [LinearEquiv.coe_coe] at this
    rw [this]
    simp [rTensor_counit_comul]
  rw [← hl, ← hr]
  exact key

/-- **The contraction of such an intertwiner is a unit** if it has an inverse whose first leg lies
in the image of the representation. -/
theorem isUnit_coevContract (ρ : U →ₐ[k] Module.End k V)
    (R : Module.End k (V ⊗[k] Module.Dual k V))
    (hR : ∀ x, R * Hopf.tensorRep ρ (Hopf.dualRep ρ) x =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (Algebra.TensorProduct.map ρ
        (Hopf.dualRep ρ) (TensorProduct.comm k U U (comul x))) * R)
    (l : Module.End k (Module.Dual k V) ⊗[k] U)
    (hl : Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map ρ (AlgHom.id k _) (TensorProduct.comm k _ U l)) * R = 1) :
    IsUnit (coevContract k V R) := by
  set K := coevContract k V R
  let B : Module.End k (Module.Dual k V) →ₗ[k] U →ₗ[k] Module.End k V :=
    LinearMap.mk₂ k (fun g u => ρ (antipode k (antipode k u)) * untranspose k V g)
      (fun g g' u => by simp [mul_add]) (fun c g u => by simp)
      (fun g u u' => by simp [add_mul]) (fun c g u => by simp)
  have h : K * TensorProduct.lift B l = 1 := by
    rw [← coevContract_one, ← hl]
    generalize l = s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul g u =>
      rw [TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul,
        Module.endTensorEndAlgHom_apply]
      change _ = coevContract k V (TensorProduct.map (ρ u) g * R)
      rw [coevContract_map_mul, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        mul_coevContract_eq ρ R hR, mul_assoc]
    | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
  exact ⟨⟨K, TensorProduct.lift B l, h, mul_eq_one_comm.mp h⟩, rfl⟩

end Rep

end QuantumDModule
