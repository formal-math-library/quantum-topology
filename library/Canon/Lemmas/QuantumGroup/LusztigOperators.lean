/-
Operators on Lusztig's algebra `f`: multiplications, twists and skew derivations.
-/
import Canon.Lemmas.QuantumGroup.LusztigSerre
import Canon.Lemmas.QuantumGroup.SerreTwisted
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# Operators on Lusztig's algebra `f`

The left multiplications `L_i` by the generators `θ_i`, the twists `τ_i` and their inverses, and
the skew derivations `_i r` of Lusztig's algebra `f`, as elements of the ring of linear
endomorphisms of `f`: their commutation relations, their adjoints for Lusztig's form, and the
quantum Serre relations that they satisfy.

## Main results

* `QuantumGroup.LusztigAlgebraB.twistInv`: the inverse of the twist `τ_i`.
* `QuantumGroup.LusztigAlgebraB.qSerre_mulTheta`: the `L_i` satisfy the quantum Serre relations.
* `QuantumGroup.LusztigAlgebraB.qSerre_derTw`: the operators `_i r τ_i⁻¹` satisfy the quantum
  Serre relations, being adjoint to multiples of `τ_i⁻¹ L_i` for the nondegenerate form.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

open FreeAlgebra

variable {I : Type*} (C : CartanDatum I)

/-- Two algebra maps out of `f` that agree on the generators `θ_i` are equal. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra (RatFunc ℚ) A]
    {f g : LusztigAlgebraB C →ₐ[RatFunc ℚ] A} (h : ∀ i, f (theta C i) = g (theta C i)) :
    f = g := by
  have h1 : f.comp (mk C) = g.comp (mk C) := FreeAlgebra.hom_ext (funext fun i => h i)
  refine AlgHom.ext fun x => ?_
  induction x using induction_on with
  | h a => exact DFunLike.congr_fun h1 a

/-- The inverse `τ_i⁻¹` of the twist automorphism of `f`, with `τ_i⁻¹ θ_j = q^(i·j) θ_j`: it
multiplies an element of weight `ν` by `q^(i·ν)`. -/
noncomputable def twistInv (i : I) : LusztigAlgebraB C →ₐ[RatFunc ℚ] LusztigAlgebraB C :=
  Ideal.Quotient.liftₐ (LusztigFree.formRadical C) ((mk C).comp (LusztigFree.twistInv C i))
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (LusztigFree.form_twistInv_eq_zero C i hx))

/-- `τ_i⁻¹` on a class is the class of `τ_i⁻¹`. -/
theorem twistInv_mk (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    twistInv C i (mk C x) = mk C (LusztigFree.twistInv C i x) := rfl

/-- `τ_i⁻¹ θ_j = q^(i·j) θ_j`. -/
@[simp] theorem twistInv_theta (i j : I) :
    twistInv C i (theta C j) = ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i j)) • theta C j := by
  rw [← mk_ι, twistInv_mk, LusztigFree.twistInv_ι, map_smul]

/-- `τ_i τ_i⁻¹ = id` on `f`. -/
@[simp] theorem twist_twistInv (i : I) (x : LusztigAlgebraB C) :
    twist C i (twistInv C i x) = x := by
  induction x using induction_on with
  | h a => rw [twistInv_mk, twist_mk, LusztigFree.twist_twistInv]

/-- `τ_i⁻¹ τ_i = id` on `f`. -/
@[simp] theorem twistInv_twist (i : I) (x : LusztigAlgebraB C) :
    twistInv C i (twist C i x) = x := by
  have h : (twistInv C i).comp (twist C i) = AlgHom.id (RatFunc ℚ) (LusztigAlgebraB C) := by
    refine algHom_ext C fun j => ?_
    have hX : ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i j)) ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
    rw [AlgHom.comp_apply, twist_theta, map_smul, twistInv_theta, smul_smul, zpow_neg,
      inv_mul_cancel₀ hX, one_smul, AlgHom.id_apply]
  exact DFunLike.congr_fun h x

/-- `_i r τ_j = q^(-j·i) τ_j _i r` on `f`. -/
theorem der_twist (i j : I) (x : LusztigAlgebraB C) :
    der C i (twist C j x) =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing j i)) • twist C j (der C i x) := by
  induction x using induction_on with
  | h a => rw [twist_mk, der_mk, LusztigFree.der_twist, map_smul, der_mk, twist_mk]

/-- `_i r τ_j⁻¹ = q^(j·i) τ_j⁻¹ _i r` on `f`. -/
theorem der_twistInv (i j : I) (x : LusztigAlgebraB C) :
    der C i (twistInv C j x) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.pairing j i)) • twistInv C j (der C i x) := by
  induction x using induction_on with
  | h a => rw [twistInv_mk, der_mk, LusztigFree.der_twistInv, map_smul, der_mk, twistInv_mk]

/-- `τ_i` is self-adjoint for the form of `f`. -/
theorem form_twist (i : I) (x y : LusztigAlgebraB C) :
    form C (twist C i x) y = form C x (twist C i y) := by
  induction x using induction_on with
  | h a =>
    induction y using induction_on with
    | h b => rw [twist_mk, twist_mk, form_mk, form_mk, LusztigFree.form_twist]

/-- `τ_i⁻¹` is self-adjoint for the form of `f`. -/
theorem form_twistInv (i : I) (x y : LusztigAlgebraB C) :
    form C (twistInv C i x) y = form C x (twistInv C i y) := by
  induction x using induction_on with
  | h a =>
    induction y using induction_on with
    | h b => rw [twistInv_mk, twistInv_mk, form_mk, form_mk, LusztigFree.form_twistInv]

/-- If `A`, `A'` have adjoints `B`, `B'` for a bilinear form, then the quantum Serre element of
`(A, A')` has for adjoint the quantum Serre element of `(B, B')` with the products reversed. -/
theorem _root_.QuantumGroup.form_qSerre_apply {k : Type*} [CommRing k] {M : Type*}
    [AddCommGroup M] [Module k M] (Φ : M →ₗ[k] M →ₗ[k] k) (v : kˣ) (n : ℕ)
    {A A' B B' : Module.End k M} (h : ∀ x y, Φ (A x) y = Φ x (B y))
    (h' : ∀ x y, Φ (A' x) y = Φ x (B' y)) (x y : M) :
    Φ (qSerre k v n A A' x) y =
      Φ x ((MulOpposite.unop (qSerre k v n (MulOpposite.op B) (MulOpposite.op B'))) y) := by
  have hpow : ∀ (m : ℕ) (x y : M), Φ ((A ^ m) x) y = Φ x ((B ^ m) y) := by
    intro m
    induction m with
    | zero => intro x y; rfl
    | succ m ih =>
      intro x y
      rw [pow_succ, Module.End.mul_apply, ih, h, pow_succ', Module.End.mul_apply]
  simp only [qSerre, Finset.unop_sum, MulOpposite.unop_smul, MulOpposite.unop_mul,
    MulOpposite.unop_pow, MulOpposite.unop_op, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul, Module.End.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hpow, h', hpow]

/-- Left multiplication by the generator `θ_i`, as a linear endomorphism of `f`. -/
noncomputable def mulTheta (i : I) : Module.End (RatFunc ℚ) (LusztigAlgebraB C) :=
  Algebra.lmul (RatFunc ℚ) (LusztigAlgebraB C) (theta C i)

theorem mulTheta_apply (i : I) (x : LusztigAlgebraB C) : mulTheta C i x = theta C i * x :=
  rfl

/-- The twist `τ_i`, as a linear endomorphism of `f`. -/
noncomputable def twistEnd (i : I) : Module.End (RatFunc ℚ) (LusztigAlgebraB C) :=
  (twist C i).toLinearMap

theorem twistEnd_apply (i : I) (x : LusztigAlgebraB C) : twistEnd C i x = twist C i x :=
  rfl

/-- The inverse twist `τ_i⁻¹`, as a linear endomorphism of `f`. -/
noncomputable def twistInvEnd (i : I) : Module.End (RatFunc ℚ) (LusztigAlgebraB C) :=
  (twistInv C i).toLinearMap

theorem twistInvEnd_apply (i : I) (x : LusztigAlgebraB C) : twistInvEnd C i x = twistInv C i x :=
  rfl

/-- The operator `_i r τ_i⁻¹` of `f`: it sends an element `x` of weight `ν` to
`q^(i·ν) _i r (x)`. -/
noncomputable def derTw (i : I) : Module.End (RatFunc ℚ) (LusztigAlgebraB C) :=
  der C i * twistInvEnd C i

theorem derTw_apply (i : I) (x : LusztigAlgebraB C) : derTw C i x = der C i (twistInv C i x) :=
  rfl

/-- `τ_k L_l = q^(-k·l) L_l τ_k`. -/
theorem twistEnd_mul_mulTheta (k l : I) :
    twistEnd C k * mulTheta C l =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing k l)) • (mulTheta C l * twistEnd C k) := by
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, mulTheta_apply,
    twistEnd_apply, map_mul, twist_theta, smul_mul_assoc, mulTheta_apply, twistEnd_apply]

/-- `τ_k⁻¹ L_l = q^(k·l) L_l τ_k⁻¹`. -/
theorem twistInvEnd_mul_mulTheta (k l : I) :
    twistInvEnd C k * mulTheta C l =
      ((RatFunc.X : RatFunc ℚ) ^ (C.pairing k l)) • (mulTheta C l * twistInvEnd C k) := by
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, mulTheta_apply,
    twistInvEnd_apply, map_mul, twistInv_theta, smul_mul_assoc, mulTheta_apply,
    twistInvEnd_apply]

/-- `τ_i τ_i⁻¹ = 1`. -/
theorem twistEnd_mul_twistInvEnd (i : I) : twistEnd C i * twistInvEnd C i = 1 :=
  LinearMap.ext fun x => twist_twistInv C i x

/-- `τ_i⁻¹ τ_i = 1`. -/
theorem twistInvEnd_mul_twistEnd (i : I) : twistInvEnd C i * twistEnd C i = 1 :=
  LinearMap.ext fun x => twistInv_twist C i x

/-- The twists commute with each other. -/
theorem twistEnd_comm (k l : I) : twistEnd C k * twistEnd C l = twistEnd C l * twistEnd C k := by
  have h : (twist C k).comp (twist C l) = (twist C l).comp (twist C k) := by
    refine algHom_ext C fun j => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, twist_theta, twist_theta, map_smul, map_smul,
      twist_theta, twist_theta, smul_comm]
  exact LinearMap.ext fun x => DFunLike.congr_fun h x

/-- The inverse twists commute with each other. -/
theorem twistInvEnd_comm (k l : I) :
    twistInvEnd C k * twistInvEnd C l = twistInvEnd C l * twistInvEnd C k := by
  have h : (twistInv C k).comp (twistInv C l) = (twistInv C l).comp (twistInv C k) := by
    refine algHom_ext C fun j => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, twistInv_theta, twistInv_theta, map_smul, map_smul,
      twistInv_theta, twistInv_theta, smul_comm]
  exact LinearMap.ext fun x => DFunLike.congr_fun h x

/-- The twists commute with the inverse twists. -/
theorem twistEnd_twistInvEnd_comm (k l : I) :
    twistEnd C k * twistInvEnd C l = twistInvEnd C l * twistEnd C k := by
  have h : (twist C k).comp (twistInv C l) = (twistInv C l).comp (twist C k) := by
    refine algHom_ext C fun j => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, twist_theta, twistInv_theta, map_smul, map_smul,
      twist_theta, twistInv_theta, smul_comm]
  exact LinearMap.ext fun x => DFunLike.congr_fun h x

open Classical in
/-- `(_i r τ_i⁻¹) L_j = L_j (_i r τ_i⁻¹) + δ_ij q^(i·i) τ_i⁻¹`. -/
theorem derTw_mul_mulTheta (i j : I) :
    derTw C i * mulTheta C j = mulTheta C j * derTw C i +
      (if j = i then ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i i)) • twistInvEnd C i else 0) := by
  refine LinearMap.ext fun x => ?_
  have hX : ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i j)) ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
  rw [Module.End.mul_apply, LinearMap.add_apply, Module.End.mul_apply, derTw_apply, derTw_apply,
    mulTheta_apply, mulTheta_apply, map_mul, twistInv_theta, smul_mul_assoc, map_smul,
    der_theta_mul, smul_add, smul_smul, zpow_neg, mul_inv_cancel₀ hX, one_smul, add_comm]
  congr 1
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl, if_pos rfl, LinearMap.smul_apply, twistInvEnd_apply]
  · rw [if_neg hji, if_neg hji, smul_zero, LinearMap.zero_apply]

/-- `τ_k (_i r τ_i⁻¹) = q^(k·i) (_i r τ_i⁻¹) τ_k`. -/
theorem twistEnd_mul_derTw (k i : I) :
    twistEnd C k * derTw C i =
      ((RatFunc.X : RatFunc ℚ) ^ (C.pairing k i)) • (derTw C i * twistEnd C k) := by
  have hX : ((RatFunc.X : RatFunc ℚ) ^ (C.pairing k i)) ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
  refine LinearMap.ext fun x => ?_
  have h2 := DFunLike.congr_fun (twistEnd_twistInvEnd_comm C k i) x
  rw [Module.End.mul_apply, Module.End.mul_apply, twistEnd_apply, twistEnd_apply,
    twistInvEnd_apply, twistInvEnd_apply] at h2
  rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, derTw_apply, derTw_apply,
    twistEnd_apply, twistEnd_apply, ← h2, der_twist C i k (twistInv C i x), smul_smul, zpow_neg,
    mul_inv_cancel₀ hX, one_smul]

/-- `τ_k⁻¹ (_i r τ_i⁻¹) = q^(-k·i) (_i r τ_i⁻¹) τ_k⁻¹`. -/
theorem twistInvEnd_mul_derTw (k i : I) :
    twistInvEnd C k * derTw C i =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing k i)) • (derTw C i * twistInvEnd C k) := by
  have hX : ((RatFunc.X : RatFunc ℚ) ^ (C.pairing k i)) ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
  refine LinearMap.ext fun x => ?_
  have h2 := DFunLike.congr_fun (twistInvEnd_comm C k i) x
  rw [Module.End.mul_apply, Module.End.mul_apply, twistInvEnd_apply, twistInvEnd_apply,
    twistInvEnd_apply, twistInvEnd_apply] at h2
  rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, derTw_apply, derTw_apply,
    twistInvEnd_apply, twistInvEnd_apply, ← h2, der_twistInv C i k (twistInv C i x), smul_smul,
    zpow_neg, inv_mul_cancel₀ hX, one_smul]

/-- The left multiplications `L_i` satisfy the quantum Serre relations. -/
theorem qSerre_mulTheta {i j : I} (hij : i ≠ j) :
    qSerre (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j)
      (mulTheta C i) (mulTheta C j) = 0 := by
  have h := map_qSerre (Algebra.lmul (RatFunc ℚ) (LusztigAlgebraB C))
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j) (theta C i) (theta C j)
  rw [qSerre_theta C hij, map_zero] at h
  exact h.symm

/-- The adjoint of `_i r τ_i⁻¹` for the form of `f` is `(1 - q_i²) τ_i⁻¹ L_i`. -/
theorem form_derTw (i : I) (x y : LusztigAlgebraB C) :
    form C (derTw C i x) y =
      form C x (((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) •
        (twistInvEnd C i * mulTheta C i)) y) := by
  have hne := LusztigFree.one_sub_sq_ne_zero C i
  rw [derTw_apply, form_symm, LinearMap.smul_apply, Module.End.mul_apply, twistInvEnd_apply,
    mulTheta_apply, map_smul, smul_eq_mul, ← form_twistInv, form_symm C (twistInv C i x),
    form_theta_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- The pairing of a Cartan datum is symmetric. -/
theorem _root_.QuantumGroup.CartanDatum.pairing_symm (i j : I) : C.pairing i j = C.pairing j i :=
  C.symm i j

/-- The operators `_i r τ_i⁻¹` satisfy the quantum Serre relations: their adjoints for the
nondegenerate form of `f` are multiples of `τ_i⁻¹ L_i`, which satisfy them with the products
reversed. -/
theorem qSerre_derTw {i j : I} (hij : i ≠ j) :
    qSerre (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j)
      (derTw C i) (derTw C j) = 0 := by
  have hG : qSerre (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j)
      ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) • (twistInvEnd C i * mulTheta C i))
      ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2) • (twistInvEnd C j * mulTheta C j)) = 0 := by
    have e : ∀ k, (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d k) ^ 2) •
        (twistInvEnd C k * mulTheta C k) =
        mulTheta C k * (((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d k) ^ 2) *
          (RatFunc.X : RatFunc ℚ) ^ (C.pairing k k)) • twistInvEnd C k) := by
      intro k
      rw [twistInvEnd_mul_mulTheta, mul_smul_comm, smul_smul]
    rw [e i, e j]
    refine qSerre_mul_right_eq_zero _ _ (a := (RatFunc.X : RatFunc ℚ) ^ (C.pairing i i))
      (b := (RatFunc.X : RatFunc ℚ) ^ (C.pairing i j)) ?_ ?_ ?_ ?_ (qSerre_mulTheta C hij)
    · rw [smul_mul_assoc, twistInvEnd_mul_mulTheta, mul_smul_comm, smul_comm]
    · rw [smul_mul_assoc, twistInvEnd_mul_mulTheta, mul_smul_comm, smul_comm]
    · rw [smul_mul_assoc, twistInvEnd_mul_mulTheta, mul_smul_comm, smul_comm,
        C.pairing_symm j i]
    · rw [smul_mul_smul_comm, smul_mul_smul_comm, twistInvEnd_comm, mul_comm]
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.zero_apply]
  refine eq_zero_of_form_eq_zero C fun y => ?_
  rw [form_qSerre_apply (form C) _ _ (form_derTw C i) (form_derTw C j),
    qSerre_op_eq_zero _ _ hG, MulOpposite.unop_zero, LinearMap.zero_apply, map_zero]

end LusztigAlgebraB

end QuantumGroup
