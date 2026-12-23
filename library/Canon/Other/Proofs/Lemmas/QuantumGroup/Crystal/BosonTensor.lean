import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Polarisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralTwistedBialgebra
import Canon.Other.Proofs.Lemmas.QuantumGroup.KashiwaraStrings
import Canon.Other.Proofs.Lemmas.QuantumGroup.NegativeHalf.Nondegenerate
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# The boson tensor product

For a module `M` of the quantum group, `M ⊗ f` carries the operators
`Θ_i = F_i ⊗ 1 + K_i ⊗ θ_i` and `e_i = (q_i⁻¹ - q_i) K_i E_i ⊗ 1 + K_i ⊗ e'_i`, which satisfy the
relations of `θ_i` and `e'_i`. The map `x ↦ x (v_λ ⊗ 1)` from `f` to `V(λ) ⊗ f` intertwines them
and is an isometry; its two extreme components are `x v_λ ⊗ 1` and `v_λ ⊗ x`, the latter
multiplied by `q ^ (λ, ν)` in degree `ν`.

## Main definitions

* `Canon.BosonTensor.thetaT`, `Canon.BosonTensor.eDer`: the operators.
* `Canon.BosonTensor.embed`: `x ↦ x (v ⊗ 1)`.
* `Canon.BosonTensor.bosonForm`: the form on `V(λ) ⊗ f`.
* `Canon.BosonTensor.embedAdjoint`: the adjoint of `x ↦ x (v_λ ⊗ 1)`, a left inverse of it.
-/

noncomputable section

open scoped TensorProduct

namespace Canon.QuantumGroup

variable {I : Type*} {D : CartanDatum I}

lemma Ki_mul_E_dot (i j : I) : (Ki i : QuantumGroup D.rootLattice qVar) * E j =
    ((qVar ^ D.dot i j : (RatFunc ℚ)ˣ) : RatFunc ℚ) • (E j * Ki i) := by
  rw [Ki_mul_E, ← zpow_natCast qVar (D.d i), ← zpow_mul, CartanDatum.dot]

lemma Ki_mul_F_dot (i j : I) : (Ki i : QuantumGroup D.rootLattice qVar) * F j =
    ((qVar ^ (-D.dot i j) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • (F j * Ki i) := by
  rw [Ki_mul_F, ← zpow_natCast qVar (D.d i), ← zpow_mul, mul_neg, CartanDatum.dot]

lemma adjointF_eq (i : I) : adjointF D i =
    ((qVar ^ (-(D.d i : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • (Ki i * E i) := by
  rw [adjointF, Ki_mul_E_dot, smul_smul, D.dot_self, ← Units.val_mul, ← zpow_add,
    show -(D.d i : ℤ) + 2 * D.d i = D.d i by ring, zpow_natCast]

lemma polarisation_highestWeightVector_proj (n : I → ℕ) (x : NegativeHalf D) :
    polarisation D n (highestWeightVector D n) (projHighestWeight D n x) =
      NegativeHalf.augmentation D x := by
  rw [← projHighestWeight_one, polarisation_proj, polarisationPullback_one_left]
  rfl

end Canon.QuantumGroup

namespace Canon.BosonTensor

open NegativeHalf QuantumGroup VermaModule

variable {I : Type*} {D : CartanDatum I}

variable (D) in
/-- The image of `θ_i` in `U_q ⊗ f`. -/
def coactionGen (i : I) : QuantumGroup D.rootLattice qVar ⊗[RatFunc ℚ] NegativeHalf D :=
  F i ⊗ₜ[RatFunc ℚ] 1 + Ki i ⊗ₜ[RatFunc ℚ] theta i

lemma quantumSerre_coactionGen {i j : I} (h : i ≠ j) :
    D.quantumSerre qVar (coactionGen D) i j = 0 := by
  let U := QuantumGroup D.rootLattice qVar
  have hL : D.quantumSerre qVar
      (fun l => (F l : U) ⊗ₜ[RatFunc ℚ] (1 : NegativeHalf D)) i j = 0 := by
    have e := congrArg
      (Algebra.TensorProduct.includeLeft (R := RatFunc ℚ) (S := RatFunc ℚ) (A := U)
        (B := NegativeHalf D)) (quantumSerre_F (R := D.rootLattice) (q := qVar) h)
    rwa [CartanDatum.map_quantumSerre, map_zero] at e
  have hR : D.quantumSerre qVar
      (fun l => (1 : U) ⊗ₜ[RatFunc ℚ] theta (D := D) l) i j = 0 := by
    have e := congrArg
      (Algebra.TensorProduct.includeRight (R := RatFunc ℚ) (A := U) (B := NegativeHalf D))
      (quantumSerre_theta (D := D) h)
    rwa [CartanDatum.map_quantumSerre, map_zero] at e
  have hY : D.quantumSerre qVar
      (fun l => (Ki l : U) ⊗ₜ[RatFunc ℚ] theta (D := D) l) i j = 0 := by
    obtain ⟨z, m, e⟩ := D.exists_quantumSerre_mul qVar
      (fun l => (1 : U) ⊗ₜ[RatFunc ℚ] theta (D := D) l)
      (fun l => (Ki l : U) ⊗ₜ[RatFunc ℚ] (1 : NegativeHalf D)) i j (u := 1) (w := 1)
      (by simp) (by simp) (by simp)
      (by simp only [Algebra.TensorProduct.tmul_mul_tmul, Ki_eq]; rw [K_comm])
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at e
    rw [e, hR, zero_mul, smul_zero]
  have hc : ∀ a b : I, ((F a : U) ⊗ₜ[RatFunc ℚ] (1 : NegativeHalf D)) * (Ki b ⊗ₜ theta b) =
      ((qVar ^ D.dot b a : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (((Ki b : U) ⊗ₜ[RatFunc ℚ] theta b) * (F a ⊗ₜ (1 : NegativeHalf D))) := fun a b => by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [TensorProduct.smul_tmul', Ki_mul_F_dot, smul_smul, ← Units.val_mul, ← zpow_add,
      add_neg_cancel, zpow_zero, Units.val_one, one_smul]
  rw [show coactionGen D = fun l => (F l : U) ⊗ₜ[RatFunc ℚ] (1 : NegativeHalf D) +
    Ki l ⊗ₜ theta l from rfl, D.quantumSerre_add qVar _ _ h ?_ ?_ ?_, hL, hY, add_zero]
  · rw [hc, D.dot_self, ← zpow_natCast qVar (D.d i), ← zpow_mul, mul_comm]
  · rw [hc, D.dot_comm, CartanDatum.dot, ← zpow_natCast qVar (D.d i), ← zpow_mul]
  · rw [hc, CartanDatum.dot, ← zpow_natCast qVar (D.d i), ← zpow_mul]

variable (D) in
/-- The homomorphism `f → U_q ⊗ f`, `θ_i ↦ F_i ⊗ 1 + K_i ⊗ θ_i`. -/
def coaction : NegativeHalf D →ₐ[RatFunc ℚ]
    QuantumGroup D.rootLattice qVar ⊗[RatFunc ℚ] NegativeHalf D :=
  lift (coactionGen D) fun _ _ h => quantumSerre_coactionGen h

@[simp] lemma coaction_theta (i : I) : coaction D (theta i) = coactionGen D i := lift_theta _ _ i

variable (D) (M : Type*) [AddCommGroup M] [Module (RatFunc ℚ) M]
  [Module (QuantumGroup D.rootLattice qVar) M]
  [IsScalarTower (RatFunc ℚ) (QuantumGroup D.rootLattice qVar) M]

/-- The action of `U_q ⊗ f` on `M ⊗ f`, the second factor by left multiplication. -/
def rep : QuantumGroup D.rootLattice qVar ⊗[RatFunc ℚ] NegativeHalf D →ₐ[RatFunc ℚ]
    Module.End (RatFunc ℚ) (M ⊗[RatFunc ℚ] NegativeHalf D) :=
  (Module.endTensorEndAlgHom (R := RatFunc ℚ) (S := RatFunc ℚ) (A := RatFunc ℚ)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) M)
      (Algebra.lmul (RatFunc ℚ) (NegativeHalf D)))

/-- The action of `θ_i` on `M ⊗ f`. -/
def thetaT (i : I) : Module.End (RatFunc ℚ) (M ⊗[RatFunc ℚ] NegativeHalf D) :=
  rep D M (coactionGen D i)

/-- The adjoint of the action of `θ_i` on `M ⊗ f`. -/
def adjTheta (i : I) : Module.End (RatFunc ℚ) (M ⊗[RatFunc ℚ] NegativeHalf D) :=
  TensorProduct.map
      (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) M (adjointF D i)) LinearMap.id +
    formWeight D i • TensorProduct.map
      (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) M (Ki i : QuantumGroup D.rootLattice qVar))
      (skewDerivation i)

variable {D} {M}

@[simp] lemma thetaT_tmul (i : I) (m : M) (x : NegativeHalf D) :
    thetaT D M i (m ⊗ₜ x) = ((F i : QuantumGroup D.rootLattice qVar) • m) ⊗ₜ x +
      ((Ki i : QuantumGroup D.rootLattice qVar) • m) ⊗ₜ (theta i * x) := by
  simp [thetaT, rep, coactionGen, Module.endTensorEndAlgHom_apply]

@[simp] lemma adjTheta_tmul (i : I) (m : M) (x : NegativeHalf D) :
    adjTheta D M i (m ⊗ₜ x) = (adjointF D i • m) ⊗ₜ x +
      formWeight D i •
        (((Ki i : QuantumGroup D.rootLattice qVar) • m) ⊗ₜ skewDerivation i x) := by
  simp [adjTheta]

/-- The map `x ↦ x (v ⊗ 1)` from `f` to `M ⊗ f`. -/
def embed (v : M) : NegativeHalf D →ₗ[RatFunc ℚ] M ⊗[RatFunc ℚ] NegativeHalf D :=
  LinearMap.applyₗ (v ⊗ₜ (1 : NegativeHalf D)) ∘ₗ
    ((rep D M).comp (coaction D)).toLinearMap

variable {v : M}

@[simp] lemma embed_one : embed v (1 : NegativeHalf D) = v ⊗ₜ 1 := by
  simp [embed]

@[simp] lemma embed_theta_mul (i : I) (x : NegativeHalf D) :
    embed v (theta i * x) = thetaT D M i (embed v x) := by
  simp [embed, thetaT]

/-- The component in `M ⊗ 1` of `x (v ⊗ 1)` is `x v`. -/
lemma rid_lTensor_augmentation_embed (x : NegativeHalf D) :
    TensorProduct.rid (RatFunc ℚ) M
        (LinearMap.lTensor M (augmentation D).toLinearMap (embed v x)) =
      toQuantumGroup D.rootLattice x • v := by
  induction x using induction_left with
  | one => simp
  | theta l x ih =>
    rw [embed_theta_mul, map_mul, toQuantumGroup_theta, mul_smul, ← ih]
    generalize embed v x = A
    induction A using TensorProduct.induction_on with
    | zero => simp
    | tmul m b => simp [smul_comm (augmentation D b)]
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  | add a b ha hb => simp only [map_add, ha, hb, add_smul]
  | smul c a ha => simp only [map_smul, ha, smul_assoc]

section Relation

lemma formWeight_mul_inv_sub (i : I) :
    formWeight D i * ((((qVar ^ D.d i : (RatFunc ℚ)ˣ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      ((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ)) =
      (((qVar ^ D.d i : (RatFunc ℚ)ˣ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  have h : (1 : RatFunc ℚ) - ((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 ≠ 0 := fun h => by
    have h2 : (qVar ^ D.d i) ^ (2 : ℤ) = (1 : (RatFunc ℚ)ˣ) := Units.ext (by
      rw [zpow_ofNat, Units.val_pow_eq_pow_val, ← sub_eq_zero.1 h, Units.val_one])
    exact absurd (qi_zpow_injective D i (h2.trans (zpow_zero _).symm)) (by norm_num)
  rw [formWeight, inv_mul_eq_iff_eq_mul₀ h, Units.val_inv_eq_inv_val]
  field_simp

variable [DecidableEq I]

/-- The boson relation on `M ⊗ f`. -/
lemma adjTheta_thetaT (l m : I) (A : M ⊗[RatFunc ℚ] NegativeHalf D) :
    adjTheta D M l (thetaT D M m A) =
      ((qVar ^ (-D.dot l m) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          thetaT D M m (adjTheta D M l A) +
        if l = m then formWeight D l • A else 0 := by
  induction A using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, ha, hb, smul_add]
    split_ifs <;> simp [add_comm, add_left_comm, add_assoc]
  | tmul u x =>
    set c := ((qVar ^ (-D.dot l m) : (RatFunc ℚ)ˣ) : RatFunc ℚ) with hc
    set U := QuantumGroup D.rootLattice qVar
    have hKF : (Ki l : U) • (F m : U) • u = c • (F m : U) • (Ki l : U) • u := by
      rw [← mul_smul, Ki_mul_F_dot, smul_assoc, mul_smul]
    have hXK : adjointF D l • (Ki m : U) • u = c • (Ki m : U) • adjointF D l • u := by
      rw [← mul_smul, ← mul_smul, ← smul_assoc]
      congr 1
      rw [hc, adjointF, smul_mul_assoc, mul_smul_comm, ← mul_assoc, Ki_mul_E_dot,
        smul_mul_assoc, smul_smul, smul_smul, D.dot_comm m l, mul_assoc, mul_assoc, Ki_eq, Ki_eq,
        K_comm, ← mul_assoc]
      congr 1
      rw [mul_comm _ (((qVar ^ D.dot l m : (RatFunc ℚ)ˣ) : RatFunc ℚ)), ← mul_assoc,
        ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_mul]
    have hKK : (Ki l : U) • (Ki m : U) • u = (Ki m : U) • (Ki l : U) • u := by
      rw [← mul_smul, ← mul_smul, Ki_eq, Ki_eq, K_comm]
    have hd : skewDerivation l (theta m * x) =
        (if m = l then x else 0) + c • (theta m * skewDerivation l x) := by
      rw [skewDerivation_mul, twist_theta, smul_mul_assoc, skewDerivation_theta, hc]
      split_ifs <;> simp
    have hcomm : ∀ (a : U) (r : RatFunc ℚ) (y : M), a • r • y = r • a • y := fun a r y =>
      smul_comm a r y
    by_cases h : l = m
    · subst h
      have hXF : adjointF D l • (F l : U) • u = c • (F l : U) • adjointF D l • u +
          formWeight D l • u - formWeight D l • (Ki l : U) • (Ki l : U) • u := by
        have hw := formWeight_mul_inv_sub (D := D) l
        rw [D.dot_self] at hc
        suffices e : adjointF D l * F l =
            c • ((F l : U) * adjointF D l) + formWeight D l • (1 : U) -
              formWeight D l • ((Ki l : U) * Ki l) by
          rw [← mul_smul, e, sub_smul, add_smul, smul_assoc, smul_assoc, smul_assoc, one_smul,
            mul_smul, mul_smul]
        rw [adjointF_eq, smul_mul_assoc, mul_assoc,
          show (E l : U) * F l = F l * E l +
            (((qVar ^ D.d l : (RatFunc ℚ)ˣ) : RatFunc ℚ) - ((qVar ^ D.d l)⁻¹ : (RatFunc ℚ)ˣ))⁻¹ •
              ((Ki l : U) - K (-D.rootLattice.root l)) from
            eq_add_of_sub_eq' (E_mul_F_self l), mul_add, mul_smul_comm, mul_sub,
          ← mul_assoc, Ki_mul_F_dot, D.dot_self, ← hc, Ki_eq, K_mul_K_neg, smul_mul_assoc,
          mul_smul_comm, mul_assoc, smul_add, smul_smul, smul_smul, smul_smul, smul_sub,
          ← Ki_eq, mul_comm c]
        rw [zpow_neg, zpow_natCast]
        generalize hpinv : (((qVar ^ D.d l)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) = pinv at hw ⊢
        generalize ((qVar ^ D.d l : (RatFunc ℚ)ˣ) : RatFunc ℚ) = p at hw ⊢
        have hne : pinv - p ≠ 0 := fun e => by
          rw [e, mul_zero, ← hpinv] at hw
          exact Units.ne_zero _ hw.symm
        have hk : pinv * (p - pinv)⁻¹ = -formWeight D l := by
          rw [← neg_sub pinv p, inv_neg, mul_neg, ← div_eq_mul_inv, eq_div_iff hne |>.2 hw]
        rw [hk, neg_smul, neg_smul]
        abel
      simp only [thetaT_tmul, adjTheta_tmul, map_add, hd, hXK, hKF, hXF,
        TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        TensorProduct.add_tmul, TensorProduct.sub_tmul, ↓reduceIte, smul_add, hcomm,
        smul_comm c (formWeight D l)]
      simp only [← TensorProduct.smul_tmul']
      abel
    · have hXF : adjointF D l • (F m : U) • u = c • (F m : U) • adjointF D l • u := by
        rw [← mul_smul, ← mul_smul, ← smul_assoc]
        congr 1
        rw [adjointF_eq, smul_mul_assoc, mul_smul_comm, mul_assoc, E_mul_F_of_ne h,
          ← mul_assoc, Ki_mul_F_dot, ← hc, smul_mul_assoc, smul_comm, mul_assoc]
      simp only [thetaT_tmul, adjTheta_tmul, map_add, hd, hXK, hKF, hXF,
        hKK, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_add, hcomm,
        smul_comm c (formWeight D l), if_neg h,
        if_neg (Ne.symm h), zero_add, add_zero]
      simp only [← TensorProduct.smul_tmul']
      abel

end Relation

variable (D M) in
/-- The operator `e_i = (q_i⁻¹ - q_i) K_i E_i ⊗ 1 + K_i ⊗ e'_i`. -/
def eDer (i : I) : Module.End (RatFunc ℚ) (M ⊗[RatFunc ℚ] NegativeHalf D) :=
  (formWeight D i)⁻¹ • adjTheta D M i

lemma formWeight_smul_eDer (i : I) (A : M ⊗[RatFunc ℚ] NegativeHalf D) :
    formWeight D i • eDer D M i A = adjTheta D M i A := by
  simp [eDer, smul_smul, mul_inv_cancel₀ (formWeight_ne_zero i)]

@[simp] lemma eDer_tmul (i : I) (m : M) (x : NegativeHalf D) :
    eDer D M i (m ⊗ₜ x) = ((((qVar ^ D.d i : (RatFunc ℚ)ˣ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        ((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ)) •
          ((((Ki i : QuantumGroup D.rootLattice qVar) * E i) • m) ⊗ₜ[RatFunc ℚ] x) +
      ((Ki i : QuantumGroup D.rootLattice qVar) • m) ⊗ₜ skewDerivation i x := by
  have hw := formWeight_mul_inv_sub (D := D) i
  have h0 := formWeight_ne_zero (D := D) i
  rw [eDer, LinearMap.smul_apply, adjTheta_tmul, smul_add, inv_smul_smul₀ h0, adjointF_eq,
    smul_assoc, TensorProduct.smul_tmul', smul_smul, zpow_neg, zpow_natCast,
    (inv_mul_eq_iff_eq_mul₀ h0).2 hw.symm, TensorProduct.smul_tmul']

/-- The relation of `e_l` and `Θ_m`, the one of `e'_l` and `θ_m`. -/
lemma eDer_thetaT [DecidableEq I] (l m : I) (A : M ⊗[RatFunc ℚ] NegativeHalf D) :
    eDer D M l (thetaT D M m A) =
      (if l = m then A else 0) + ((qVar ^ (-D.dot l m) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          thetaT D M m (eDer D M l A) := by
  simp only [eDer, LinearMap.smul_apply, map_smul, adjTheta_thetaT, smul_add]
  rw [smul_comm, add_comm]
  split_ifs with h
  · rw [inv_smul_smul₀ (formWeight_ne_zero l)]
  · rw [smul_zero]

/-- `x ↦ x (v ⊗ 1)` intertwines `e'_i` and `e_i` when every `E_i` kills `v`. -/
lemma embed_skewDerivation
    (hv : ∀ i, (E i : QuantumGroup D.rootLattice qVar) • v = 0) (l : I) (x : NegativeHalf D) :
    embed v (skewDerivation l x) = eDer D M l (embed v x) := by
  classical
  induction x using induction_left with
  | one => simp [mul_smul, hv]
  | theta m x ih =>
    rw [embed_theta_mul, eDer_thetaT, ← ih, skewDerivation_mul, twist_theta, smul_mul_assoc,
      skewDerivation_theta, map_add, map_smul, embed_theta_mul]
    by_cases h : l = m
    · subst h
      simp
    · simp [h, Ne.symm h]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul c a ha => simp only [map_smul, ha]

section HighestWeight

variable {n : I → ℕ}

variable (D n) in
/-- The form on `V(λ) ⊗ f`. -/
def bosonForm : LinearMap.BilinForm (RatFunc ℚ)
    (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D) :=
  LinearMap.BilinForm.tmul (polarisation D n) (form D)

@[simp] lemma bosonForm_tmul (a b : HighestWeightModule D n) (x y : NegativeHalf D) :
    bosonForm D n (a ⊗ₜ x) (b ⊗ₜ y) = form D x y * polarisation D n a b := by
  simp [bosonForm]

lemma bosonForm_thetaT (i : I) (A B : HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D) :
    bosonForm D n (thetaT D _ i A) B = formWeight D i * bosonForm D n A (eDer D _ i B) := by
  rw [← smul_eq_mul, ← map_smul, formWeight_smul_eDer]
  induction A using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul a x =>
    induction B using TensorProduct.induction_on with
    | zero => simp
    | add b c hb hc => simp only [map_add, hb, hc]
    | tmul b y =>
      simp [polarisation_F_smul, form_theta_mul,
        polarisation_K_smul _ a, Ki_eq]
      ring

/-- The map `x ↦ x (v_λ ⊗ 1)` is an isometry. -/
lemma bosonForm_embed (x y : NegativeHalf D) :
    bosonForm D n (embed (highestWeightVector D n) x)
      (embed (highestWeightVector D n) y) = form D x y := by
  induction x using induction_left generalizing y with
  | one =>
    rw [embed_one, form_one_left]
    have key : ∀ B : HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D,
        bosonForm D n (highestWeightVector D n ⊗ₜ 1) B = polarisation D n
          (highestWeightVector D n) (TensorProduct.rid (RatFunc ℚ) _
            (LinearMap.lTensor _ (augmentation D).toLinearMap B)) := fun B => by
      induction B using TensorProduct.induction_on with
      | zero => simp
      | tmul b z => simp [form_one_left]
      | add b c hb hc => simp only [map_add, hb, hc]
    rw [key, rid_lTensor_augmentation_embed, ← projHighestWeight_apply,
      polarisation_highestWeightVector_proj]
  | theta l x ih =>
    rw [embed_theta_mul, bosonForm_thetaT,
      ← embed_skewDerivation E_smul_highestWeightVector, ih, form_theta_mul]
  | add a b ha hb => simp [ha, hb]
  | smul c a ha => simp [ha]

/-- The component in `v_λ ⊗ f` of `x (v_λ ⊗ 1)` is `x` rescaled. -/
lemma lid_rTensor_polarisation_embed (x : NegativeHalf D) :
    TensorProduct.lid (RatFunc ℚ) (NegativeHalf D)
        (LinearMap.rTensor _ (polarisation D n (highestWeightVector D n))
          (embed (highestWeightVector D n) x)) =
      rescale (fun l => (((qVar ^ D.d l) ^ (n l : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) x := by
  induction x using induction_left with
  | one => simp
  | theta l x ih =>
    rw [embed_theta_mul, map_mul, rescale_theta, smul_mul_assoc, ← ih]
    generalize embed (highestWeightVector D n) x = A
    induction A using TensorProduct.induction_on with
    | zero => simp
    | tmul m b =>
      have h1 : polarisation D n (highestWeightVector D n)
          ((F l : QuantumGroup D.rootLattice qVar) • m) = 0 := by
        rw [polarisation_comm, polarisation_F_smul, adjointF_eq, smul_assoc,
          mul_smul, E_smul_highestWeightVector, smul_zero, smul_zero, map_zero]
      have h2 : polarisation D n (highestWeightVector D n)
          ((Ki l : QuantumGroup D.rootLattice qVar) • m) =
          (((qVar ^ D.d l) ^ (n l : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
            polarisation D n (highestWeightVector D n) m := by
        rw [Ki_eq, ← polarisation_K_smul, ← Ki_eq, Ki_smul_highestWeightVector]
        simp
      simp [h1, h2, smul_smul]
    | add a b ha hb => simp only [map_add, mul_add, smul_add, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul c a ha => simp only [map_smul, ha]

lemma bosonForm_comm (A B : HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D) :
    bosonForm D n A B = bosonForm D n B A := by
  induction A using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul a x =>
    induction B using TensorProduct.induction_on with
    | zero => simp
    | add b c hb hc => simp only [map_add, LinearMap.add_apply, hb, hc]
    | tmul b y => simp [polarisation_comm, form_comm]

variable (D n) in
/-- Multiplication by `q ^ (λ, ν)` in degree `ν`. -/
def pairingTwist : NegativeHalf D →ₐ[RatFunc ℚ] NegativeHalf D :=
  rescale fun l => (((qVar ^ D.d l) ^ (n l : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ)

lemma pairingTwist_eq {ν : I →₀ ℕ} {x : NegativeHalf D} (hx : x ∈ weightSpace ν) :
    pairingTwist D n x =
      ((qVar ^ (degreePairing D n ν : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil => simp [degreePairing]
    | cons l w ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, pairingTwist, rescale_theta, wordWeight_cons,
        smul_mul_smul_comm, ← Units.val_mul, ← zpow_natCast qVar (D.d l), ← zpow_mul, ← zpow_add]
      congr 3
      rw [degreePairing, degreePairing, Finsupp.sum_add_index' (by simp)
        (fun a b c => by ring), Finsupp.sum_single_index (by simp)]
      push_cast
      ring
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
  | smul c a _ ha => rw [map_smul, ha, smul_comm]

lemma skewDerivation_pairingTwist (l : I) (x : NegativeHalf D) :
    skewDerivation l (pairingTwist D n x) =
      (((qVar ^ D.d l) ^ (n l : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        pairingTwist D n (skewDerivation l x) := by
  induction x using induction_left with
  | one => simp
  | theta m x ih =>
    simp only [pairingTwist] at ih ⊢
    rw [map_mul, rescale_theta, smul_mul_assoc, map_smul, skewDerivation_mul, skewDerivation_mul,
      ih, skewDerivation_theta, twist_theta, map_add, map_mul, map_mul, map_smul, rescale_theta]
    by_cases h : m = l
    · subst h
      simp [smul_smul]
      ring_nf
    · simp [h, smul_smul]
      ring_nf
  | add a b ha hb => simp [ha, hb]
  | smul c a ha => simp [ha, smul_comm c]

/-- The twist is self-adjoint. -/
lemma form_pairingTwist (x y : NegativeHalf D) :
    form D (pairingTwist D n x) y = form D x (pairingTwist D n y) := by
  induction x using induction_left generalizing y with
  | one =>
    rw [map_one, form_one_left, form_one_left]
    induction y using induction_left with
    | one => simp
    | theta m y _ => simp [pairingTwist]
    | add a b ha hb => simp only [map_add, ha, hb]
    | smul c a ha => simp only [map_smul, ha]
  | theta l x ih =>
    rw [map_mul, form_theta_mul, skewDerivation_pairingTwist, pairingTwist, rescale_theta,
      smul_mul_assoc, map_smul, LinearMap.smul_apply, form_theta_mul, ← pairingTwist, ih,
      map_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  | add a b ha hb => simp [ha, hb]
  | smul c a ha => simp [ha]

lemma exists_adjoint (A : HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D) :
    ∃ x : NegativeHalf D, ∀ y,
      form D x y = bosonForm D n A (embed (highestWeightVector D n) y) := by
  suffices key : ∀ a γ b, ∃ x : NegativeHalf D, ∀ y, form D x y = bosonForm D n
      (projHighestWeight D n (opK D (fun l => (n l : ℤ)) γ a) ⊗ₜ b)
      (embed (highestWeightVector D n) y) by
    induction A using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨x, hx⟩ := ha
      obtain ⟨x', hx'⟩ := hb
      exact ⟨x + x', fun y => by simp [hx, hx']⟩
    | tmul m b =>
      obtain ⟨a, rfl⟩ := projHighestWeight_surjective m
      simpa [opK_zero] using key a 0 b
  intro a
  induction a using induction_left with
  | one =>
    intro γ b
    refine ⟨((qVar ^ weightExp D (fun l => (n l : ℤ)) γ : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      pairingTwist D n b, fun y => ?_⟩
    rw [opK_one, map_smul (projHighestWeight D n), projHighestWeight_one, map_smul,
      LinearMap.smul_apply,
      ← TensorProduct.smul_tmul', LinearMap.map_smul, LinearMap.smul_apply, form_pairingTwist,
      pairingTwist, ← lid_rTensor_polarisation_embed]
    congr 1
    generalize embed (highestWeightVector D n) y = B
    induction B using TensorProduct.induction_on with
    | zero => simp
    | tmul m z => simp [polarisation_comm, mul_comm]
    | add u v hu hv => simp only [map_add, hu, hv]
  | theta l a ih =>
    intro γ b
    obtain ⟨x, hx⟩ := ih γ b
    obtain ⟨x', hx'⟩ := ih (D.rootLattice.root l + γ) (theta l * b)
    refine ⟨((qVar ^ rescaleExp D γ l : (RatFunc ℚ)ˣ) : RatFunc ℚ) • (theta l * x - x'),
      fun y => ?_⟩
    rw [opK_mul, map_smul (projHighestWeight D n), projHighestWeight_theta_mul, map_smul,
      LinearMap.smul_apply,
      ← TensorProduct.smul_tmul', LinearMap.map_smul, LinearMap.smul_apply, map_sub,
      LinearMap.sub_apply, form_theta_mul, hx, hx', embed_skewDerivation E_smul_highestWeightVector,
      ← bosonForm_thetaT, ← LinearMap.sub_apply, ← map_sub, thetaT_tmul, Ki_eq, ← opK_opK,
      Module.End.mul_apply, projHighestWeight_opK, projHighestWeight_opK,
      projHighestWeight_opK, add_sub_cancel_right]
  | add a b ha hb =>
    intro γ c
    obtain ⟨x, hx⟩ := ha γ c
    obtain ⟨x', hx'⟩ := hb γ c
    exact ⟨x + x', fun y => by simp [hx, hx', TensorProduct.add_tmul]⟩
  | smul r a ha =>
    intro γ c
    obtain ⟨x, hx⟩ := ha γ c
    exact ⟨r • x, fun y => by simp [hx, ← TensorProduct.smul_tmul']⟩

lemma eq_of_forall_form_eq {x x' : NegativeHalf D} (h : ∀ y, form D x y = form D x' y) :
    x = x' :=
  sub_eq_zero.1 (eq_zero_of_form_eq_zero fun y => by simp [h])

variable (D n) in
/-- The adjoint `Ψ` of `x ↦ x (v_λ ⊗ 1)`. -/
def embedAdjoint :
    HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D →ₗ[RatFunc ℚ] NegativeHalf D where
  toFun A := (exists_adjoint A).choose
  map_add' A B := eq_of_forall_form_eq fun y => by
    rw [(exists_adjoint (A + B)).choose_spec y]
    simp [(exists_adjoint A).choose_spec, (exists_adjoint B).choose_spec]
  map_smul' c A := eq_of_forall_form_eq fun y => by
    rw [(exists_adjoint (c • A)).choose_spec y]
    simp [(exists_adjoint A).choose_spec]

lemma form_embedAdjoint (A : HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D)
    (y : NegativeHalf D) : form D (embedAdjoint D n A) y =
      bosonForm D n A (embed (highestWeightVector D n) y) :=
  (exists_adjoint A).choose_spec y

@[simp] lemma embedAdjoint_embed (x : NegativeHalf D) :
    embedAdjoint D n (embed (highestWeightVector D n) x) = x :=
  eq_of_forall_form_eq fun y => by rw [form_embedAdjoint, bosonForm_embed]

lemma embedAdjoint_thetaT (i : I) (A : HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D) :
    embedAdjoint D n (thetaT D _ i A) = theta i * embedAdjoint D n A :=
  eq_of_forall_form_eq fun y => by
    rw [form_embedAdjoint, bosonForm_thetaT, form_theta_mul, form_embedAdjoint,
      embed_skewDerivation E_smul_highestWeightVector]

lemma embedAdjoint_eDer (i : I) (A : HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D) :
    embedAdjoint D n (eDer D _ i A) = skewDerivation i (embedAdjoint D n A) :=
  eq_of_forall_form_eq fun y => by
    refine mul_left_cancel₀ (formWeight_ne_zero (D := D) i) ?_
    rw [form_embedAdjoint, ← form_mul_theta, form_embedAdjoint, embed_theta_mul,
      bosonForm_comm (eDer D _ i A), ← bosonForm_thetaT, bosonForm_comm]

/-- On `v_λ ⊗ f` the adjoint is the twist. -/
lemma embedAdjoint_highestWeightVector_tmul (x : NegativeHalf D) :
    embedAdjoint D n (highestWeightVector D n ⊗ₜ x) = pairingTwist D n x :=
  eq_of_forall_form_eq fun y => by
    rw [form_embedAdjoint, form_pairingTwist, pairingTwist, ← lid_rTensor_polarisation_embed]
    generalize embed (highestWeightVector D n) y = B
    induction B using TensorProduct.induction_on with
    | zero => simp
    | tmul m z => simp [mul_comm]
    | add u v hu hv => simp only [map_add, hu, hv]

lemma thetaT_highestWeightVector_tmul {i : I} (hi : n i = 0) (x : NegativeHalf D) :
    thetaT D _ i (highestWeightVector D n ⊗ₜ x) = highestWeightVector D n ⊗ₜ (theta i * x) := by
  have hF := F_pow_smul_highestWeightVector (D := D) (n := n) i
  rw [hi, zero_add, pow_one] at hF
  simp [hF, hi]

lemma eDer_highestWeightVector_tmul {i : I} (hi : n i = 0) (x : NegativeHalf D) :
    eDer D _ i (highestWeightVector D n ⊗ₜ x) =
      highestWeightVector D n ⊗ₜ skewDerivation i x := by
  simp [mul_smul, hi]

end HighestWeight

end Canon.BosonTensor

end
