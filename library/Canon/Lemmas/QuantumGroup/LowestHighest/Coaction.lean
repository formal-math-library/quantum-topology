/-
The isometry of Lusztig's algebra into its tensor product with an integrable highest weight module.
-/
import Canon.Lemmas.QuantumGroup.GabberKac.Main
import Canon.Lemmas.QuantumGroup.LusztigOperators
import Canon.Lemmas.QuantumGroup.IntegrableAction
import Canon.Lemmas.QuantumGroup.IdempotentedTensorRep
import Canon.Lemmas.QuantumGroup.CanonicalCommutator
import Canon.Lemmas.Crystal.Loop.Polarization

/-!
# Lusztig's algebra inside `f ⊗ V(m)`

Let `V(m)` be an integrable highest weight module with highest weight vector `v_m`.  Lusztig's
algebra `f` acts on `f ⊗ V(m)` through `θ_i ↦ 1 ⊗ F_i + θ_i ⊗ K_i`, and the map `f → f ⊗ V(m)`,
`x ↦ x (1 ⊗ v_m)`, is an isometry for Lusztig's form of `f` and the product of Lusztig's form with
the polarization of `V(m)`.  It is the limit of the embedding of a highest weight module into a
tensor product of two highest weight modules.

## Main definitions and results

* `QuantumGroup.LowestHighest.mixHom`: the action of `f` on `f ⊗ V(m)`.
* `QuantumGroup.LowestHighest.coaction`: the map `x ↦ x (1 ⊗ v_m)`.
* `QuantumGroup.LowestHighest.coaction_der`, `coaction_twist`, `coaction_derTw`: the operators of
  `f` on its image.
* `QuantumGroup.LowestHighest.mixForm_coaction`: it is an isometry.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace LowestHighest

open IntegrableModule IntegrableModule.RootForm LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I) (m : I → ℕ)

/-- Induction on the elements of `f`: a property of `1` that is stable under linear combinations and
under left multiplication by the generators holds everywhere. -/
theorem theta_induction {P : LusztigAlgebraB C → Prop} (x : LusztigAlgebraB C) (one : P 1)
    (add : ∀ x y, P x → P y → P (x + y)) (smul : ∀ (c : RatFunc ℚ) (x), P x → P (c • x))
    (theta : ∀ i x, P x → P (theta C i * x)) : P x := by
  induction x using LusztigAlgebraB.induction_on with
  | h a =>
    induction a using LusztigFree.induction_word with
    | hw w =>
      induction w with
      | nil => rw [LusztigFree.word_nil, map_one]; exact one
      | cons i w ih => rw [LusztigFree.word_cons, map_mul, mk_ι]; exact theta i _ ih
    | hadd x y hx hy => rw [map_add]; exact add _ _ hx hy
    | hsmul c x hx => rw [map_smul]; exact smul c _ hx

/-- The tensor product of Lusztig's algebra with an integrable highest weight module. -/
abbrev Mix : Type _ := LusztigAlgebraB C ⊗[RatFunc ℚ] IntegrableModule.RootForm C m

/-- The operator `1 ⊗ F_i + θ_i ⊗ K_i` on `f ⊗ V(m)`. -/
noncomputable def mixTheta (i : I) : Module.End (RatFunc ℚ) (Mix C m) :=
  TensorProduct.map 1 (opF C m i) + TensorProduct.map (mulTheta C i) (opK C m i)

theorem mixTheta_tmul (i : I) (x : LusztigAlgebraB C) (y : IntegrableModule.RootForm C m) :
    mixTheta C m i (x ⊗ₜ[RatFunc ℚ] y) =
      x ⊗ₜ[RatFunc ℚ] opF C m i y + (theta C i * x) ⊗ₜ[RatFunc ℚ] opK C m i y :=
  rfl

/-- `F_i K_j = q^(i·j) K_j F_i`. -/
theorem opF_mul_opK (i j : I) :
    opF C m i * opK C m j =
      ((RatFunc.X : RatFunc ℚ) ^ C.pairing i j) • (opK C m j * opF C m i) := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply, opK_opF_general, smul_smul,
    C.pairing_symm j i, ← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel, zpow_zero, one_smul]

/-- The operators `K_i` commute. -/
theorem opK_mul_opK (i j : I) : opK C m i * opK C m j = opK C m j * opK C m i := by
  refine ext_weightSpace C m fun ν x hx => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, opK_of_mem_weightSpace C m j hx,
    opK_of_mem_weightSpace C m i hx, map_smul, map_smul, opK_of_mem_weightSpace C m j hx,
    opK_of_mem_weightSpace C m i hx, smul_comm]

/-- The operators `1 ⊗ F_i + θ_i ⊗ K_i` satisfy the quantum Serre relations. -/
theorem qSerre_mixTheta (i j : I) (hij : i ≠ j) :
    qSerre (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j)
      (mixTheta C m i) (mixTheta C m j) = 0 := by
  obtain ⟨k, hk, hkc⟩ := Udot.TensorRep.exists_serreExp_eq C hij
  have hii : C.pairing i i = (C.d i : ℤ) * 2 := by rw [CartanDatum.pairing, C.cartan_diag]
  have hij' : C.pairing i j = (C.d i : ℤ) * (-(k : ℤ)) := by
    rw [CartanDatum.pairing, hkc, neg_neg]
  have h0 := map_qSerre (B := Module.End (RatFunc ℚ) (Mix C m))
    (Module.End.lTensorAlgHom (RatFunc ℚ) (Carrier C m) (LusztigAlgebraB C))
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j) (opF C m i)
    (opF C m j)
  rw [qSerre_opF C m i j hij, map_zero] at h0
  have h1 := map_qSerre (B := Module.End (RatFunc ℚ) (Mix C m))
    (Module.End.rTensorAlgHom (RatFunc ℚ) (LusztigAlgebraB C) (Carrier C m))
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j) (mulTheta C i)
    (mulTheta C j)
  rw [qSerre_mulTheta C hij, map_zero] at h1
  have e : ∀ l, TensorProduct.map (mulTheta C l) (opK C m l) =
      TensorProduct.map (mulTheta C l) 1 * TensorProduct.map 1 (opK C m l) := fun l => by
    rw [← TensorProduct.map_mul, one_mul, mul_one]
  have h2 : qSerre (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j)
      (TensorProduct.map (mulTheta C i) (opK C m i))
      (TensorProduct.map (mulTheta C j) (opK C m j)) = 0 := by
    have e' : ∀ l l', TensorProduct.map 1 (opK C m l) *
        TensorProduct.map (mulTheta C l')
            (1 : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C m)) =
        (1 : RatFunc ℚ) • (TensorProduct.map (mulTheta C l') 1 *
          TensorProduct.map 1 (opK C m l)) := fun l l' => by
      rw [one_smul, ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul, one_mul, mul_one,
        mul_one]
    rw [e i, e j]
    refine qSerre_mul_right_eq_zero _ _ (e' i i) (e' i j) (e' j i) ?_ h1.symm
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, opK_mul_opK]
  rw [hk] at h0 h2 ⊢
  rw [mixTheta, mixTheta, qSerre_add_add _ k ?hxy ?hxw ?hyz, h2, add_zero]
  · exact h0.symm
  case hxy =>
    rw [val_mk0_X_pow_zpow, ← hii, ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul,
      mul_one, opF_mul_opK, TensorProduct.map_smul_right]
  case hxw =>
    rw [val_mk0_X_pow_zpow, ← hij', ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul,
      mul_one, opF_mul_opK, TensorProduct.map_smul_right]
  case hyz =>
    have e'' : (C.d i : ℤ) * (k : ℤ) = -C.pairing i j := by rw [hij']; ring
    rw [val_mk0_X_pow_zpow, e'', ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul,
      mul_one, opF_mul_opK, TensorProduct.map_smul_right, smul_smul, C.pairing_symm j i,
      ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, one_smul]

/-- The action of Lusztig's algebra `f` on `f ⊗ V(m)` in which `θ_i` acts by
`1 ⊗ F_i + θ_i ⊗ K_i`. -/
noncomputable def mixHom : LusztigAlgebraB C →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (Mix C m) :=
  (existsUnique_algHom_of_qSerre C (mixTheta C m) (qSerre_mixTheta C m)).choose

theorem mixHom_theta (i : I) : mixHom C m (theta C i) = mixTheta C m i :=
  (existsUnique_algHom_of_qSerre C (mixTheta C m) (qSerre_mixTheta C m)).choose_spec.1 i

/-- The map `f → f ⊗ V(m)`, `x ↦ x (1 ⊗ v_m)`. -/
noncomputable def coaction : LusztigAlgebraB C →ₗ[RatFunc ℚ] Mix C m :=
  (LinearMap.applyₗ ((1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] vector C m)).comp
    (mixHom C m).toLinearMap

theorem coaction_one :
    coaction C m 1 = (1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] vector C m := by
  rw [coaction, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one]
  rfl

theorem coaction_theta_mul (i : I) (x : LusztigAlgebraB C) :
    coaction C m (theta C i * x) = mixTheta C m i (coaction C m x) := by
  rw [coaction, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, mixHom_theta]
  rfl

/-- The operator `D_i = _i r ⊗ K_i + (1 - q_i²) q_i⁻¹ (1 ⊗ K_i E_i)` on `f ⊗ V(m)`. -/
noncomputable def mixDer (i : I) : Module.End (RatFunc ℚ) (Mix C m) :=
  TensorProduct.map (der C i) (opK C m i) +
    (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) • TensorProduct.map 1 (opG C m i)

theorem mixDer_tmul (i : I) (x : LusztigAlgebraB C) (y : IntegrableModule.RootForm C m) :
    mixDer C m i (x ⊗ₜ[RatFunc ℚ] y) = der C i x ⊗ₜ[RatFunc ℚ] opK C m i y +
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) • (x ⊗ₜ[RatFunc ℚ] opG C m i y) :=
  rfl

open Classical in
/-- The commutator of `q_i⁻¹ K_i E_i` and `F_j` on `V(m)`, multiplied by `1 - q_i²`. -/
theorem one_sub_smul_opG_mul_opF (i j : I) :
    (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) • (opG C m i * opF C m j) =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) •
          (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) • (opF C m j * opG C m i) +
        if j = i then 1 - opK C m i * opK C m i else 0 := by
  refine ext_weightSpace C m fun ν x hx => ?_
  have hne := LusztigFree.one_sub_sq_ne_zero C i
  have hX : (RatFunc.X : RatFunc ℚ) ^ C.d i ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.mul_apply]
  rw [opG_opF C m i j hx, smul_add, smul_comm]
  congr 1
  split_ifs with h
  · have e : ∀ a : RatFunc ℚ, x - a • x = (1 - a) • x := fun a => by rw [sub_smul, one_smul]
    rw [LinearMap.sub_apply, Module.End.one_apply, Module.End.mul_apply,
      opK_of_mem_weightSpace C m i hx, map_smul, opK_of_mem_weightSpace C m i hx, smul_smul,
      smul_smul, e, polarScalar, two_mul, zpow_add₀ RatFunc.X_ne_zero, ← mul_assoc, ← mul_assoc]
    congr 1
    have h3 : (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) * ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ *
        ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ = -1 := by
      rw [mul_right_comm, mul_comm (1 - _), inv_X_pow_sub_inv_mul_one_sub_sq, neg_mul,
        mul_inv_cancel₀ hX]
    rw [h3, neg_one_mul, neg_sub]
  · rw [smul_zero, LinearMap.zero_apply]

open Classical in
/-- `D_i` is a twisted derivation for the action of `f`: `D_i θ_j = δ_ij + q^(-i·j) θ_j D_i`. -/
theorem mixDer_mixTheta (i j : I) (z : Mix C m) :
    mixDer C m i (mixTheta C m j z) = (if j = i then z else 0) +
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • mixTheta C m j (mixDer C m i z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have h1 := LinearMap.congr_fun (one_sub_smul_opG_mul_opF C m i j) y
    simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.mul_apply] at h1
    have h2 : opG C m i (opK C m j y) =
        ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • opK C m j (opG C m i y) := by
      have h3 := LinearMap.congr_fun (opK_mul_opE_pair C m j i) y
      have h4 := LinearMap.congr_fun (opK_mul_opK C m i j) (opE C m i y)
      simp only [LinearMap.smul_apply, Module.End.mul_apply] at h3 h4
      have hX : (RatFunc.X : RatFunc ℚ) ^ C.pairing i j ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
      rw [opG_apply, opG_apply, map_smul, ← h4, h3, map_smul, smul_comm _ ((_ : RatFunc ℚ)⁻¹),
        smul_smul (_ ^ (-C.pairing i j)), C.pairing_symm j i, zpow_neg, inv_mul_cancel₀ hX,
        one_smul]
    rw [mixTheta_tmul, map_add, mixDer_tmul, mixDer_tmul, mixDer_tmul, map_add, mixTheta_tmul,
      map_smul, mixTheta_tmul, opK_opF_general, h2, der_theta_mul, ← TensorProduct.tmul_smul, h1]
    have h5 := LinearMap.congr_fun (opK_mul_opK C m i j) y
    rw [Module.End.mul_apply, Module.End.mul_apply] at h5
    rw [h5]
    by_cases h : j = i
    · subst h
      simp only [if_true, TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', LinearMap.sub_apply, Module.End.one_apply,
        Module.End.mul_apply, TensorProduct.tmul_sub, smul_add]
      rw [smul_comm (1 - _) (_ ^ (-C.pairing j j)) ((theta C j * x) ⊗ₜ[RatFunc ℚ] _)]
      abel
    · simp only [if_neg h, TensorProduct.tmul_add, TensorProduct.add_tmul,
        TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', LinearMap.zero_apply,
        TensorProduct.tmul_zero, TensorProduct.zero_tmul, smul_add]
      rw [smul_comm (1 - _) (_ ^ (-C.pairing i j)) ((theta C j * x) ⊗ₜ[RatFunc ℚ] _)]
      abel
  | add x y hx hy =>
    simp only [map_add, hx, hy, smul_add]
    split_ifs <;> abel

/-- The operator `_i r` of `f` becomes the operator `D_i` on the image of `f`. -/
theorem coaction_der (i : I) (x : LusztigAlgebraB C) :
    coaction C m (der C i x) = mixDer C m i (coaction C m x) := by
  classical
  induction x using theta_induction with
  | one =>
    rw [der_one, map_zero, coaction_one, mixDer_tmul, der_one, TensorProduct.zero_tmul,
      opG_vector, TensorProduct.tmul_zero, smul_zero, add_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul c x hx => simp only [map_smul, hx]
  | theta j x hx =>
    rw [der_theta_mul, map_add, map_smul, coaction_theta_mul, coaction_theta_mul, hx,
      mixDer_mixTheta]
    split_ifs
    · rfl
    · rw [map_zero]

/-- The twist `τ_i` of `f` becomes `q_i^(-m i) (τ_i ⊗ K_i)` on the image of `f`. -/
theorem coaction_twist (i : I) (x : LusztigAlgebraB C) :
    coaction C m (twist C i x) = ((RatFunc.X : RatFunc ℚ) ^ (-((C.d i : ℤ) * m i))) •
      TensorProduct.map (twistEnd C i) (opK C m i) (coaction C m x) := by
  induction x using theta_induction with
  | one =>
    rw [map_one, coaction_one, TensorProduct.map_tmul, twistEnd_apply, map_one, opK_vector,
      TensorProduct.tmul_smul, smul_smul, ← Nat.cast_mul, ← zpow_natCast,
      ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, one_smul]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | smul c x hx => simp only [map_smul, hx, smul_comm c]
  | theta j x hx =>
    have key : ∀ z : Mix C m, TensorProduct.map (twistEnd C i) (opK C m i) (mixTheta C m j z) =
        ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) •
          mixTheta C m j (TensorProduct.map (twistEnd C i) (opK C m i) z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero, smul_zero]
      | tmul u v =>
        have h5 := LinearMap.congr_fun (opK_mul_opK C m i j) v
        rw [Module.End.mul_apply, Module.End.mul_apply] at h5
        rw [mixTheta_tmul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
          TensorProduct.map_tmul, mixTheta_tmul, opK_opF_general, TensorProduct.tmul_smul, h5,
          twistEnd_apply, twistEnd_apply, map_mul, twist_theta, smul_mul_assoc,
          ← TensorProduct.smul_tmul', smul_add]
      | add u v hu hv => simp only [map_add, hu, hv, smul_add]
    rw [map_mul, twist_theta, smul_mul_assoc, map_smul, coaction_theta_mul, hx, map_smul,
      coaction_theta_mul, key, smul_comm]

/-- The inverse twist `τ_i⁻¹` of `f` becomes `q_i^(m i) (τ_i⁻¹ ⊗ K_i⁻¹)` on the image of `f`. -/
theorem coaction_twistInv (i : I) (x : LusztigAlgebraB C) :
    coaction C m (twistInv C i x) = ((RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * m i)) •
      TensorProduct.map (twistInvEnd C i) (opKInv C m i) (coaction C m x) := by
  have h1 := coaction_twist C m i (twistInv C i x)
  rw [twist_twistInv] at h1
  have h2 : TensorProduct.map (twistInvEnd C i) (opKInv C m i) *
      TensorProduct.map (twistEnd C i) (opK C m i) = 1 := by
    rw [← TensorProduct.map_mul, twistInvEnd_mul_twistEnd, opKInv_mul_opK_eq_one,
      TensorProduct.map_one]
  rw [h1, map_smul, ← Module.End.mul_apply, h2, Module.End.one_apply, smul_smul,
    ← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel, zpow_zero, one_smul]

/-- The operator `_i r τ_i⁻¹` of `f` becomes
`q_i^(m i) (_i r τ_i⁻¹ ⊗ 1 + (1 - q_i²) q_i (τ_i⁻¹ ⊗ E_i))` on the image of `f`. -/
theorem coaction_derTw (i : I) (x : LusztigAlgebraB C) :
    coaction C m (derTw C i x) = ((RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * m i)) •
      (TensorProduct.map (derTw C i) 1 (coaction C m x) +
        ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) * (RatFunc.X : RatFunc ℚ) ^ C.d i) •
          TensorProduct.map (twistInvEnd C i) (opE C m i) (coaction C m x)) := by
  rw [derTw_apply, coaction_der, coaction_twistInv, map_smul]
  congr 1
  generalize coaction C m x = z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero, add_zero]
  | tmul u v =>
    have h1 : opG C m i (opKInv C m i v) = (RatFunc.X : RatFunc ℚ) ^ C.d i • opE C m i v := by
      have hX : (RatFunc.X : RatFunc ℚ) ^ C.d i ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
      have h2 := LinearMap.congr_fun (opE_mul_opKInv C m i i) v
      simp only [LinearMap.smul_apply, Module.End.mul_apply] at h2
      have h3 : (RatFunc.X : RatFunc ℚ) ^ C.pairing i i =
          (RatFunc.X : RatFunc ℚ) ^ C.d i * (RatFunc.X : RatFunc ℚ) ^ C.d i := by
        rw [← pow_add, ← zpow_natCast, CartanDatum.pairing, C.cartan_diag]
        congr 1
        push_cast
        ring
      rw [opG_apply, h2, map_smul, opK_opKInv, smul_smul, h3, inv_mul_cancel_left₀ hX]
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, mixDer_tmul,
      opK_opKInv, h1, TensorProduct.tmul_smul, smul_smul]
    rfl
  | add a b ha hb => simp only [map_add, smul_add, ha, hb]; abel

/-- The component of `x (1 ⊗ v_m)` along `1 ⊗ V(m)` is `x v_m`. -/
theorem lid_map_form_one_coaction (x : LusztigAlgebraB C) :
    TensorProduct.lid (RatFunc ℚ) (IntegrableModule.RootForm C m)
      (TensorProduct.map (form C 1) LinearMap.id (coaction C m x)) = x • vector C m := by
  induction x using theta_induction with
  | one =>
    rw [coaction_one, TensorProduct.map_tmul, form_one_one, TensorProduct.lid_tmul, one_smul,
      one_smul, LinearMap.id_apply]
  | add x y hx hy => simp only [map_add, add_smul, hx, hy]
  | smul c x hx => rw [map_smul, map_smul, map_smul, hx, smul_assoc]
  | theta i x hx =>
    rw [coaction_theta_mul, mul_smul, ← hx, ← opF_apply]
    generalize coaction C m x = z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul u v =>
      rw [mixTheta_tmul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, LusztigAlgebraB.form_symm C 1 (theta C i * u), form_theta_mul,
        der_one, map_zero, mul_zero, TensorProduct.zero_tmul, add_zero, TensorProduct.lid_tmul,
        TensorProduct.lid_tmul, map_smul]
      rfl
    | add a b ha hb => simp only [map_add, ha, hb]

/-- The product of Lusztig's form of `f` and the polarization of `V(m)`. -/
noncomputable def mixForm : LinearMap.BilinForm (RatFunc ℚ) (Mix C m) :=
  LinearMap.BilinForm.tmul (form C) (polarization C m)

theorem mixForm_tmul (x x' : LusztigAlgebraB C) (y y' : IntegrableModule.RootForm C m) :
    mixForm C m (x ⊗ₜ[RatFunc ℚ] y) (x' ⊗ₜ[RatFunc ℚ] y') =
      form C x x' * polarization C m y y' := by
  rw [mixForm, LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul, mul_comm]

/-- `θ_i` and `(1 - q_i²)⁻¹ D_i` are adjoint. -/
theorem mixForm_mixTheta (i : I) (z z' : Mix C m) :
    mixForm C m (mixTheta C m i z) z' =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ * mixForm C m z (mixDer C m i z') := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, mul_zero]
  | tmul x y =>
    induction z' using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | tmul x' y' =>
      have hne := LusztigFree.one_sub_sq_ne_zero C i
      rw [mixTheta_tmul, mixDer_tmul, map_add, map_add, map_smul, LinearMap.add_apply,
        mixForm_tmul, mixForm_tmul, mixForm_tmul, mixForm_tmul, polarization_opF, polarization_opK,
        form_theta_mul, smul_eq_mul]
      field_simp
      ring
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, mul_add, ha, hb]

theorem mixForm_symm (z z' : Mix C m) : mixForm C m z z' = mixForm C m z' z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul x y =>
    induction z' using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | tmul x' y' =>
      rw [mixForm_tmul, mixForm_tmul, LusztigAlgebraB.form_symm C x, polarization_symm C m y]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- **The map `x ↦ x (1 ⊗ v_m)` is an isometry** of `f` into `f ⊗ V(m)`. -/
theorem mixForm_coaction (x y : LusztigAlgebraB C) :
    mixForm C m (coaction C m x) (coaction C m y) = form C x y := by
  induction x using theta_induction generalizing y with
  | one =>
    induction y using theta_induction with
    | one => rw [coaction_one, mixForm_tmul, polarization_vector, mul_one]
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul c x hx => simp only [map_smul, hx]
    | theta j x hx =>
      rw [mixForm_symm, LusztigAlgebraB.form_symm, coaction_theta_mul, mixForm_mixTheta,
        ← coaction_der, der_one, map_zero, map_zero, form_theta_mul, der_one, map_zero]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul c x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | theta i x hx =>
    rw [coaction_theta_mul, mixForm_mixTheta, ← coaction_der, hx, form_theta_mul]

end LowestHighest

end QuantumGroup
