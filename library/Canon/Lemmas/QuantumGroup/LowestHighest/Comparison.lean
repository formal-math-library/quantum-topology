/-
The comparison of the tensor square of Lusztig's algebra with the tensor product of a lowest weight
module and a highest weight module.
-/
import Canon.Lemmas.QuantumGroup.LowestHighest.Coaction
import Canon.Lemmas.QuantumGroup.LowestHighest.Operators
import Canon.Lemmas.QuantumGroup.IdempotentedTensorForm

/-!
# From `f ⊗ f` to the tensor product of a lowest and a highest weight module

The idempotented quantum group acts on `f ⊗ f` (`QuantumGroup.Udot.TensorRep`), the limit of the
tensor products of a lowest weight module and a highest weight module.  This file gives the map from
the limit to its finite levels: it commutes with the generators and sends `1 ⊗ 1` to the tensor
product of the two extremal vectors.  So every element `u` of `U̇ 1_ζ` acts on this vector, for all
finite levels of weight `ζ`.

## Main definitions and results

* `QuantumGroup.LowestHighest.trivialForm`: the bilinear form of `f` with
  `(x, y) ↦ (σ x, y)`, where `σ θ_i = - q_i θ_i`.
* `QuantumGroup.LowestHighest.toSpace`: the map from `f ⊗ f`.
* `QuantumGroup.LowestHighest.toSpace_eOp`, `toSpace_fOp`, `toSpace_vac`: it commutes with the
  generators and preserves the extremal vectors.
* `QuantumGroup.LowestHighest.onVac`: the vector `u (ξ ⊗ η)` for `u` in `U̇ 1_ζ`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace LowestHighest

open IntegrableModule IntegrableModule.RootForm LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The multiples `-q_i θ_i` of the generators satisfy the quantum Serre relations. -/
theorem qSerre_smul_theta (c : I → RatFunc ℚ) (i j : I) (hij : i ≠ j) :
    qSerre (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j)
      (c i • theta C i) (c j • theta C j) = 0 := by
  have e : ∀ k, c k • theta C k = theta C k * algebraMap (RatFunc ℚ) (LusztigAlgebraB C) (c k) :=
    fun k => by rw [Algebra.smul_def, Algebra.commutes]
  have e' : ∀ k l, algebraMap (RatFunc ℚ) (LusztigAlgebraB C) (c k) * theta C l =
      (1 : RatFunc ℚ) • (theta C l * algebraMap (RatFunc ℚ) (LusztigAlgebraB C) (c k)) :=
    fun k l => by rw [one_smul, Algebra.commutes]
  rw [e i, e j]
  exact qSerre_mul_right_eq_zero _ _ (e' i i) (e' i j) (e' j i) (Algebra.commutes _ _)
    (qSerre_theta C hij)

/-- The automorphism `σ` of `f` with `σ θ_i = -q_i θ_i`. -/
noncomputable def scale : LusztigAlgebraB C →ₐ[RatFunc ℚ] LusztigAlgebraB C :=
  (existsUnique_algHom_of_qSerre C (fun i => (-(RatFunc.X : RatFunc ℚ) ^ C.d i) • theta C i)
    (qSerre_smul_theta C _)).choose

theorem scale_theta (i : I) :
    scale C (theta C i) = (-(RatFunc.X : RatFunc ℚ) ^ C.d i) • theta C i :=
  (existsUnique_algHom_of_qSerre C (fun i => (-(RatFunc.X : RatFunc ℚ) ^ C.d i) • theta C i)
    (qSerre_smul_theta C _)).choose_spec.1 i

theorem der_scale (i : I) (x : LusztigAlgebraB C) :
    der C i (scale C x) = (-(RatFunc.X : RatFunc ℚ) ^ C.d i) • scale C (der C i x) := by
  classical
  induction x using theta_induction with
  | one => simp only [map_one, der_one, map_zero, smul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | smul c x hx => simp only [map_smul, hx, smul_comm c]
  | theta j x hx =>
    rw [map_mul, scale_theta, smul_mul_assoc, map_smul, der_theta_mul, der_theta_mul, hx, map_add,
      map_smul, map_mul, scale_theta, smul_mul_assoc, mul_smul_comm, smul_add, smul_add]
    congr 1
    · split_ifs with h
      · rw [h]
      · simp only [map_zero, smul_zero]
    · rw [smul_comm _ (-(RatFunc.X : RatFunc ℚ) ^ C.d i),
        smul_comm _ (-(RatFunc.X : RatFunc ℚ) ^ C.d i)]
      congr 1
      rw [smul_comm]

theorem twist_scale (i : I) (x : LusztigAlgebraB C) :
    twist C i (scale C x) = scale C (twist C i x) := by
  have h : (twist C i).comp (scale C) = (scale C).comp (twist C i) := algHom_ext C fun j => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, scale_theta, map_smul, twist_theta, map_smul,
      scale_theta, smul_comm]
  exact DFunLike.congr_fun h x

theorem form_scale (x y : LusztigAlgebraB C) :
    form C (scale C x) y = form C x (scale C y) := by
  induction x using theta_induction generalizing y with
  | one =>
    rw [map_one]
    induction y using theta_induction with
    | one => rw [map_one (scale C)]
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul c x hx => simp only [map_smul, hx]
    | theta j x hx =>
      rw [map_mul (scale C), scale_theta, smul_mul_assoc, map_smul, LusztigAlgebraB.form_symm,
        LusztigAlgebraB.form_symm C 1 (theta C j * scale C x), form_theta_mul, form_theta_mul,
        der_one, map_zero, map_zero, mul_zero, smul_zero]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul c x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | theta i x hx =>
    rw [map_mul, scale_theta, smul_mul_assoc, map_smul, LinearMap.smul_apply, form_theta_mul, hx,
      form_theta_mul, der_scale, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The bilinear form `(x, y) ↦ (σ x, y)` of `f`. -/
noncomputable def trivialForm : LusztigAlgebraB C →ₗ[RatFunc ℚ] LusztigAlgebraB C →ₗ[RatFunc ℚ]
    RatFunc ℚ :=
  (form C).comp (scale C).toLinearMap

theorem trivialForm_apply (x y : LusztigAlgebraB C) :
    trivialForm C x y = form C (scale C x) y :=
  rfl

theorem trivialForm_symm (x y : LusztigAlgebraB C) : trivialForm C x y = trivialForm C y x := by
  rw [trivialForm_apply, trivialForm_apply, LusztigAlgebraB.form_symm, form_scale]

/-- The form is invariant: `(θ_i x, y) = - q_i⁻¹ (1 - q_i²)⁻¹ (τ_i x, _i r τ_i⁻¹ y)`. -/
theorem trivialForm_theta_mul (i : I) (x y : LusztigAlgebraB C) :
    trivialForm C (theta C i * x) y =
      -(((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ * (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) *
        trivialForm C (twist C i x) (derTw C i y) := by
  have hX : (RatFunc.X : RatFunc ℚ) ^ C.d i ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have h3 : (RatFunc.X : RatFunc ℚ) ^ C.pairing i i =
      (RatFunc.X : RatFunc ℚ) ^ C.d i * (RatFunc.X : RatFunc ℚ) ^ C.d i := by
    rw [← pow_add, ← zpow_natCast, CartanDatum.pairing, C.cartan_diag]
    congr 1
    push_cast
    ring
  rw [trivialForm_apply, trivialForm_apply, map_mul (scale C), scale_theta, smul_mul_assoc,
    map_smul, LinearMap.smul_apply, form_theta_mul, ← twist_scale, form_twist,
    Udot.TensorRep.twist_derTw, map_smul, smul_eq_mul, smul_eq_mul, h3]
  field_simp

/-- `(τ_i x, τ_i⁻¹ y) = (x, y)`. -/
theorem trivialForm_twist_twistInv (i : I) (x y : LusztigAlgebraB C) :
    trivialForm C (twist C i x) (twistInv C i y) = trivialForm C x y := by
  rw [trivialForm_apply, ← twist_scale, form_twist, twist_twistInv, trivialForm_apply]

variable (n n' : I → ℕ)

/-- The contraction `(x ⊗ v) ⊗ (y ⊗ w) ↦ (σ x, y) v ⊗ w`. -/
noncomputable def contract :
    Mix C n ⊗[RatFunc ℚ] Mix C n' →ₗ[RatFunc ℚ] Space C n n' :=
  (TensorProduct.lid (RatFunc ℚ) (Space C n n')).toLinearMap ∘ₗ
    TensorProduct.map (TensorProduct.lift (trivialForm C)) LinearMap.id ∘ₗ
      (TensorProduct.tensorTensorTensorComm (RatFunc ℚ) (LusztigAlgebraB C)
        (IntegrableModule.RootForm C n) (LusztigAlgebraB C)
        (IntegrableModule.RootForm C n')).toLinearMap

theorem contract_tmul (x y : LusztigAlgebraB C) (v : IntegrableModule.RootForm C n)
    (w : IntegrableModule.RootForm C n') :
    contract C n n' ((x ⊗ₜ[RatFunc ℚ] v) ⊗ₜ[RatFunc ℚ] (y ⊗ₜ[RatFunc ℚ] w)) =
      trivialForm C x y • (v ⊗ₜ[RatFunc ℚ] w) :=
  rfl

/-- The action of `E_i` after the contraction. -/
theorem actE_contract (i : I) (X : Mix C n) (Y : Mix C n') :
    actE C n n' i (contract C n n' (X ⊗ₜ[RatFunc ℚ] Y)) =
      contract C n n' (mixTheta C n i X ⊗ₜ[RatFunc ℚ] Y) +
        (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ * (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) •
          contract C n n' (TensorProduct.map (twistEnd C i) (opK C n i) X ⊗ₜ[RatFunc ℚ]
            (TensorProduct.map (derTw C i) 1 Y +
              ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) * (RatFunc.X : RatFunc ℚ) ^ C.d i) •
                TensorProduct.map (twistInvEnd C i) (opE C n' i) Y)) := by
  have hX : (RatFunc.X : RatFunc ℚ) ^ C.d i ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hne := LusztigFree.one_sub_sq_ne_zero C i
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul, smul_zero, add_zero]
  | tmul x v =>
    induction Y using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero, smul_zero, add_zero]
    | tmul y w =>
      rw [contract_tmul, map_smul, actE_tmul, mixTheta_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.add_tmul, map_add,
        contract_tmul, contract_tmul, trivialForm_theta_mul, TensorProduct.tmul_add,
        TensorProduct.tmul_smul, map_add, map_smul, contract_tmul, contract_tmul, smul_add,
        smul_add, smul_smul, smul_smul, twistEnd_apply, twistInvEnd_apply,
        trivialForm_twist_twistInv, Module.End.one_apply, neg_mul, neg_smul]
      have e : ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ * (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ *
          ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) * (RatFunc.X : RatFunc ℚ) ^ C.d i) = 1 := by
        field_simp
      rw [e, one_smul]
      abel
    | add a b ha hb =>
      simp only [map_add, TensorProduct.tmul_add, smul_add] at ha hb ⊢
      rw [ha, hb]
      abel
  | add a b ha hb =>
    simp only [map_add, TensorProduct.add_tmul, smul_add] at ha hb ⊢
    rw [ha, hb]
    abel

/-- The contraction with the two factors exchanged. -/
theorem comm_contract (X : Mix C n) (Y : Mix C n') :
    TensorProduct.comm (RatFunc ℚ) _ _ (contract C n n' (X ⊗ₜ[RatFunc ℚ] Y)) =
      contract C n' n (Y ⊗ₜ[RatFunc ℚ] X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  | tmul x v =>
    induction Y using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    | tmul y w =>
      rw [contract_tmul, map_smul, TensorProduct.comm_tmul, contract_tmul, trivialForm_symm]
    | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, ha, hb]
  | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, ha, hb]

/-- Exchanging the two factors exchanges `E_i` and `F_i`. -/
theorem comm_actF (i : I) (z : Space C n n') :
    TensorProduct.comm (RatFunc ℚ) _ _ (actF C n n' i z) =
      actE C n' n i (TensorProduct.comm (RatFunc ℚ) _ _ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul v w =>
    rw [actF_tmul, map_add, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
      TensorProduct.comm_tmul, actE_tmul]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The map from `f ⊗ f` to the tensor product of the lowest weight module and the highest weight
module: `x ⊗ y` is sent to the contraction of `x (1 ⊗ ξ)` and `y (1 ⊗ η)`. -/
noncomputable def toSpace :
    LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C →ₗ[RatFunc ℚ] Space C n n' :=
  contract C n n' ∘ₗ TensorProduct.map (coaction C n) (coaction C n')

theorem toSpace_tmul (x y : LusztigAlgebraB C) :
    toSpace C n n' (x ⊗ₜ[RatFunc ℚ] y) =
      contract C n n' (coaction C n x ⊗ₜ[RatFunc ℚ] coaction C n' y) :=
  rfl

/-- The map sends `1 ⊗ 1` to the tensor product of the two extremal vectors. -/
theorem toSpace_vac : toSpace C n n' (Udot.TensorRep.vac C) = vac C n n' := by
  rw [Udot.TensorRep.vac, toSpace_tmul, coaction_one, coaction_one, contract_tmul,
    trivialForm_apply, map_one (scale C), form_one_one, one_smul]
  rfl

/-- The map is compatible with the exchange of the two factors. -/
theorem comm_toSpace (t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :
    TensorProduct.comm (RatFunc ℚ) _ _ (toSpace C n n' t) =
      toSpace C n' n (TensorProduct.comm (RatFunc ℚ) _ _ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y => rw [toSpace_tmul, comm_contract, TensorProduct.comm_tmul, toSpace_tmul]
  | add a b ha hb => simp only [map_add, ha, hb]

variable {X : Type*} [AddCommGroup X] (h : I → X →+ ℤ) {ζ : X}

/-- The map commutes with the generators `E_i`, when `⟨h_i, ζ⟩ = n' i - n i`. -/
theorem toSpace_eOp (i : I) (hζ : h i ζ = (n' i : ℤ) - n i)
    (t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :
    toSpace C n n' (Udot.TensorRep.eOp C h ζ i t) = actE C n n' i (toSpace C n n' t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    have e : Udot.TensorRep.coeffE C h ζ i * (((RatFunc.X : RatFunc ℚ) ^ (-((C.d i : ℤ) * n i))) *
        (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * n' i)) =
        ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ * (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ := by
      rw [Udot.TensorRep.coeffE, mul_right_comm, ← zpow_add₀ RatFunc.X_ne_zero,
        ← zpow_add₀ RatFunc.X_ne_zero, hζ, ← zpow_natCast (RatFunc.X : RatFunc ℚ) (C.d i),
        ← zpow_neg]
      congr 2
      ring
    rw [Udot.TensorRep.eOp_tmul, map_add, map_smul, toSpace_tmul, toSpace_tmul, toSpace_tmul,
      coaction_theta_mul, coaction_twist, coaction_derTw, TensorProduct.smul_tmul_smul, map_smul,
      smul_smul, e, actE_contract]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The map commutes with the generators `F_i`, when `⟨h_i, ζ⟩ = n' i - n i`. -/
theorem toSpace_fOp (i : I) (hζ : h i ζ = (n' i : ℤ) - n i)
    (t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :
    toSpace C n n' (Udot.TensorRep.fOp C h ζ i t) = actF C n n' i (toSpace C n n' t) := by
  have e : TensorProduct.comm (RatFunc ℚ) _ _ (Udot.TensorRep.fOp C h ζ i t) =
      Udot.TensorRep.eOp C h (-ζ) i (TensorProduct.comm (RatFunc ℚ) _ _ t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y =>
      have e1 : Udot.TensorRep.coeffE C h (-ζ) i = Udot.TensorRep.coeffF C h ζ i := by
        rw [Udot.TensorRep.coeffE, Udot.TensorRep.coeffF, map_neg, ← sub_eq_add_neg]
      rw [Udot.TensorRep.fOp_tmul, map_add, map_smul, TensorProduct.comm_tmul,
        TensorProduct.comm_tmul, TensorProduct.comm_tmul, Udot.TensorRep.eOp_tmul, e1]
    | add a b ha hb => simp only [map_add, ha, hb]
  refine (TensorProduct.comm (RatFunc ℚ) _ _).injective ?_
  rw [comm_toSpace, e, toSpace_eOp C n' n h i (by rw [map_neg, hζ, neg_sub]), ← comm_toSpace,
    comm_actF]

/-- The action of the free algebra on the letters `E_i`, `F_i` on the tensor product. -/
noncomputable def act :
    FreeAlgebra (RatFunc ℚ) (ℤˣ × I) →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (Space C n n') :=
  FreeAlgebra.lift (RatFunc ℚ) fun s => if s.1 = 1 then actE C n n' s.2 else actF C n n' s.2

theorem act_ι_one (i : I) :
    act C n n' (FreeAlgebra.ι (RatFunc ℚ) (1, i)) = actE C n n' i := by
  rw [act, FreeAlgebra.lift_ι_apply, if_pos rfl]

theorem act_ι_neg_one (i : I) :
    act C n n' (FreeAlgebra.ι (RatFunc ℚ) (-1, i)) = actF C n n' i := by
  rw [act, FreeAlgebra.lift_ι_apply, if_neg (by decide : ¬ (-1 : ℤˣ) = 1)]

/-- The map from `f ⊗ f` commutes with the action of the free algebra on the letters `E_i`,
`F_i`. -/
theorem toSpace_rep (hζ : ∀ i, h i ζ = (n' i : ℤ) - n i) (a : FreeAlgebra (RatFunc ℚ) (ℤˣ × I))
    (t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :
    toSpace C n n' (Udot.TensorRep.rep C h ζ a t) = act C n n' a (toSpace C n n' t) := by
  induction a using FreeAlgebra.induction generalizing t with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul]
  | grade1 s =>
    obtain ⟨e, i⟩ := s
    rcases Int.units_eq_one_or e with rfl | rfl
    · rw [Udot.TensorRep.rep_ι_one, act_ι_one, toSpace_eOp C n n' h i (hζ i)]
    · rw [Udot.TensorRep.rep_ι_neg_one, act_ι_neg_one, toSpace_fOp C n n' h i (hζ i)]
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]

variable (α : I → X)

/-- The map `U̇ 1_ζ → V`, `u ↦ u (ξ ⊗ η)`, into the tensor product `V` of the lowest weight module
of lowest weight `-n` and the highest weight module of highest weight `n'`, with `ζ = n' - n`. -/
noncomputable def onVac (hα : ∀ i j, h i (α j) = C.cartan i j) (ζ : X) :
    UdotOver.From C α h (RatFunc ℚ) Udot.indeterminate ζ →ₗ[RatFunc ℚ] Space C n n' :=
  toSpace C n n' ∘ₗ Udot.TensorRep.toTensor C α h hα ζ

/-- The value `u (ξ ⊗ η)` on the class `u` of a noncommutative polynomial in the `E_i`, `F_i` is the
value of the polynomial at the operators `E_i`, `F_i` on `ξ ⊗ η`. -/
theorem onVac_mkFrom (hα : ∀ i j, h i (α j) = C.cartan i j) (hζ : ∀ i, h i ζ = (n' i : ℤ) - n i)
    (a : FreeAlgebra (RatFunc ℚ) (ℤˣ × I)) :
    onVac C n n' h α hα ζ (UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate ζ a) =
      act C n n' a (vac C n n') := by
  rw [onVac, LinearMap.comp_apply, Udot.TensorRep.toTensor_mkFrom, toSpace_rep C n n' h hζ,
    toSpace_vac]

end LowestHighest

end QuantumGroup
