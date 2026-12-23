/-
The negative part of a quantum group on a tensor product: the radical acts by zero.
-/
import Canon.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.LusztigComul
import Canon.Lemmas.QuantumGroup.LusztigAlgebra

/-!
# Operators that satisfy the relations of `f`, and the coproduct

Lusztig's algebra `f = QuantumGroup.LusztigAlgebraB C` is the quotient of the free algebra `'f` by
the radical of a bilinear form.  A family of operators `A i` of a vector space satisfies the
relations of the generators `θ_i` of `f` when the radical is sent to zero by the homomorphism
`θ_i ↦ A i`.  The lemmas of this file produce new such families from old ones; they are the
steps by which the operators `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` of a tensor product are seen to satisfy the
relations of `f`.

* `QuantumGroup.LusztigFree.torus a`: the endomorphism `θ_j ↦ a j • θ_j` of `'f`; it is
  self-adjoint for the form and preserves the radical (`form_torus`, `torus_mem_radical`).
* `QuantumGroup.LusztigFree.lift_mul_eq_zero`: if the `A i` satisfy the relations of `f` and
  commute with operators `k j` that are simultaneously diagonalisable, the `A i * k i` satisfy
  them.
* `QuantumGroup.LusztigFree.lift_add_eq_zero`: if the `A i` and the `B i` satisfy the relations
  of `f` and `B i * A j = q ^ (-i·j) • A j * B i`, the `A i + B i` satisfy them.  This is the
  comultiplication `r` of `f` read on operators.
-/

open FreeAlgebra

open scoped TensorProduct

namespace QuantumGroup

namespace LusztigFree

variable {I : Type*} (C : CartanDatum I)

/-- The algebra endomorphism of the free algebra `'f` that multiplies each generator `θ_j` by
the scalar `a j`. -/
noncomputable def torus (a : I → RatFunc ℚ) :
    FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I :=
  FreeAlgebra.lift (RatFunc ℚ) fun j => a j • ι (RatFunc ℚ) j

/-- The endomorphism `torus a` multiplies `θ_j` by `a j`. -/
@[simp] theorem torus_ι (a : I → RatFunc ℚ) (j : I) :
    torus a (ι (RatFunc ℚ) j) = a j • ι (RatFunc ℚ) j := by
  simp [torus]

/-- The constant term is unchanged by `torus a`. -/
theorem algebraMapInv_torus (a : I → RatFunc ℚ) (x : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.algebraMapInv (torus a x) = FreeAlgebra.algebraMapInv x := by
  have : (FreeAlgebra.algebraMapInv : FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).comp
      (torus a) = FreeAlgebra.algebraMapInv := by
    ext j
    simp [FreeAlgebra.algebraMapInv]
  exact congrArg (fun f => f x) this

/-- `_i r (torus a x) = a i • torus a (_i r x)`. -/
theorem der_torus (a : I → RatFunc ℚ) (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    der C i (torus a x) = a i • torus a (der C i x) := by
  classical
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil]
    | cons k w ih =>
      rw [word_cons, map_mul, torus_ι, smul_mul_assoc, map_smul, der_ι_mul, ih, der_ι_mul,
        map_add, map_smul, map_mul, torus_ι]
      by_cases h : k = i
      · subst h
        simp only [if_true, smul_add, smul_smul, mul_smul_comm, smul_mul_assoc]
      · simp only [if_neg h, zero_add, smul_smul, mul_smul_comm, smul_mul_assoc, map_zero]
        congr 1
        ring
  | hadd x y hx hy => simp only [map_add, hx, hy, smul_add]
  | hsmul c x hx => simp only [map_smul, hx, smul_comm c]

/-- The endomorphism `torus a` is self-adjoint for Lusztig's form. -/
theorem form_torus (a : I → RatFunc ℚ) (x y : FreeAlgebra (RatFunc ℚ) I) :
    form C (torus a x) y = form C x (torus a y) := by
  induction x using induction_word generalizing y with
  | hw w =>
    induction w generalizing y with
    | nil => simp [word_nil, algebraMapInv_torus]
    | cons k w ih =>
      rw [word_cons, map_mul, torus_ι, smul_mul_assoc, map_smul, LinearMap.smul_apply, form_ι_mul,
        ih, form_ι_mul, der_torus, map_smul, smul_eq_mul, smul_eq_mul]
      ring
  | hadd b c hb hc => simp only [map_add, LinearMap.add_apply, hb, hc]
  | hsmul c b hb => simp only [map_smul, LinearMap.smul_apply, hb]

/-- The radical of Lusztig's form is stable under `torus a`. -/
theorem torus_mem_radical (a : I → RatFunc ℚ) {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : x ∈ formRadical C) : torus a x ∈ formRadical C := by
  intro y
  rw [form_torus]
  exact hx _

variable {W : Type*} [AddCommGroup W] [Module (RatFunc ℚ) W]

/-- An operator that commutes with the operators `A i` commutes with every polynomial in
them. -/
theorem commute_lift {A : I → Module.End (RatFunc ℚ) W} {g : Module.End (RatFunc ℚ) W}
    (h : ∀ i, Commute g (A i)) (x : FreeAlgebra (RatFunc ℚ) I) :
    Commute g (FreeAlgebra.lift (RatFunc ℚ) A x) := by
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => rw [word_nil, map_one]; exact Commute.one_right g
    | cons i w ih =>
      rw [word_cons, map_mul, lift_ι_apply]
      exact (h i).mul_right ih
  | hadd x y hx hy => rw [map_add]; exact hx.add_right hy
  | hsmul c x hx => rw [map_smul]; exact hx.smul_right c

/-- On a simultaneous eigenvector of the operators `k i`, with eigenvalues `a i`, a polynomial
in the `A i * k i` acts as the polynomial with `θ_i` replaced by `a i • θ_i` in the `A i`,
when the `k i` commute with the `A j`. -/
theorem lift_mul_apply_of_eigen (A k : I → Module.End (RatFunc ℚ) W)
    (hAk : ∀ i j, Commute (k i) (A j)) {w : W} {a : I → RatFunc ℚ} (hw : ∀ i, k i w = a i • w)
    (x : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.lift (RatFunc ℚ) (fun i => A i * k i) x w =
      FreeAlgebra.lift (RatFunc ℚ) A (torus a x) w := by
  induction x using induction_word with
  | hw u =>
    induction u with
    | nil => simp [word_nil]
    | cons i u ih =>
      have hc := commute_lift (fun j => hAk i j) (torus a (word u))
      rw [word_cons, map_mul, map_mul, map_mul, lift_ι_apply, torus_ι, map_smul, lift_ι_apply,
        Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, ih,
        ← Module.End.mul_apply (k i), hc.eq, Module.End.mul_apply, hw i, map_smul, map_smul,
        LinearMap.smul_apply]
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hsmul c x hx => simp only [map_smul, LinearMap.smul_apply, hx]

/-- If operators `A i` satisfy the relations of `f`, and commute with operators `k j` whose
simultaneous eigenvectors span the space, then the operators `A i * k i` satisfy the relations
of `f`. -/
theorem lift_mul_eq_zero (A k : I → Module.End (RatFunc ℚ) W)
    (hA : ∀ P ∈ formRadical C, FreeAlgebra.lift (RatFunc ℚ) A P = 0)
    (hAk : ∀ i j, Commute (k i) (A j))
    (hW : Submodule.span (RatFunc ℚ) {w : W | ∃ a : I → RatFunc ℚ, ∀ i, k i w = a i • w} = ⊤)
    {P : FreeAlgebra (RatFunc ℚ) I} (hP : P ∈ formRadical C) :
    FreeAlgebra.lift (RatFunc ℚ) (fun i => A i * k i) P = 0 := by
  refine LinearMap.ext fun w => ?_
  have hw : w ∈ Submodule.span (RatFunc ℚ)
      {w : W | ∃ a : I → RatFunc ℚ, ∀ i, k i w = a i • w} := by
    rw [hW]
    trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, ha⟩ := hw
    rw [lift_mul_apply_of_eigen A k hAk ha, hA _ (torus_mem_radical C a hP)]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, map_add]
  | smul c x _ hx => rw [map_smul, hx, map_smul]

/-- If `B i * A j = q ^ (-i·j) • A j * B i`, then `B i` moves through a polynomial in the `A j`
at the cost of the twist `τ_i`. -/
theorem lift_twist_mul (A B : I → Module.End (RatFunc ℚ) W)
    (hBA : ∀ i j, B i * A j = ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (A j * B i))
    (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.lift (RatFunc ℚ) A (twist C i x) * B i =
      B i * FreeAlgebra.lift (RatFunc ℚ) A x := by
  induction x using induction_word with
  | hw u =>
    induction u with
    | nil => simp [word_nil]
    | cons j u ih =>
      rw [word_cons, map_mul, map_mul, map_mul, twist_ι, map_smul, lift_ι_apply,
        mul_assoc, ih, ← mul_assoc, smul_mul_assoc, ← hBA, mul_assoc]
  | hadd x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]
  | hsmul c x hx => simp only [map_smul, smul_mul_assoc, mul_smul_comm, hx]

/-- The linear map `x ⊗ y ↦ x(A) y(B)` from `'f ⊗ 'f` to the operators. -/
noncomputable def liftTensor (A B : I → Module.End (RatFunc ℚ) W) :
    FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
      Module.End (RatFunc ℚ) W :=
  TensorProduct.lift ((LinearMap.mul (RatFunc ℚ) (Module.End (RatFunc ℚ) W)).compl₁₂
    (FreeAlgebra.lift (RatFunc ℚ) A).toLinearMap (FreeAlgebra.lift (RatFunc ℚ) B).toLinearMap)

@[simp] theorem liftTensor_tmul (A B : I → Module.End (RatFunc ℚ) W)
    (x y : FreeAlgebra (RatFunc ℚ) I) :
    liftTensor A B (x ⊗ₜ[RatFunc ℚ] y) =
      FreeAlgebra.lift (RatFunc ℚ) A x * FreeAlgebra.lift (RatFunc ℚ) B y := by
  simp [liftTensor]

/-- A polynomial in the operators `A i + B i` is the image of its comultiplication under
`x ⊗ y ↦ x(A) y(B)`, when `B i * A j = q ^ (-i·j) • A j * B i`. -/
theorem lift_add_eq_liftTensor_comul (A B : I → Module.End (RatFunc ℚ) W)
    (hBA : ∀ i j, B i * A j = ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (A j * B i))
    (x : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.lift (RatFunc ℚ) (fun i => A i + B i) x = liftTensor A B (comul C x) := by
  have key1 : ∀ (i : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      liftTensor A B (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i))
        LinearMap.id t) = A i * liftTensor A B t := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [mul_assoc]
    | add s t hs ht => simp only [map_add, hs, ht, mul_add]
  have key2 : ∀ (i : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      liftTensor A B (TensorProduct.map (twist C i).toLinearMap
        (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) t) = B i * liftTensor A B t := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [TensorProduct.map_tmul, liftTensor_tmul, liftTensor_tmul, AlgHom.toLinearMap_apply,
        LinearMap.mulLeft_apply, map_mul, lift_ι_apply, ← mul_assoc, lift_twist_mul C A B hBA,
        mul_assoc]
    | add s t hs ht => simp only [map_add, hs, ht, mul_add]
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil]
    | cons i w ih =>
      rw [word_cons, map_mul, lift_ι_apply, ih, comul_ι_mul, map_add, key1, key2, add_mul]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul c x hx => simp only [map_smul, hx]

/-- If the operators `A i` and the operators `B i` satisfy the relations of `f`, and
`B i * A j = q ^ (-i·j) • A j * B i`, then the operators `A i + B i` satisfy the relations of
`f`. -/
theorem lift_add_eq_zero (A B : I → Module.End (RatFunc ℚ) W)
    (hA : ∀ P ∈ formRadical C, FreeAlgebra.lift (RatFunc ℚ) A P = 0)
    (hB : ∀ P ∈ formRadical C, FreeAlgebra.lift (RatFunc ℚ) B P = 0)
    (hBA : ∀ i j, B i * A j = ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (A j * B i))
    {P : FreeAlgebra (RatFunc ℚ) I} (hP : P ∈ formRadical C) :
    FreeAlgebra.lift (RatFunc ℚ) (fun i => A i + B i) P = 0 := by
  let φA : LusztigAlgebraB C →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) W :=
    Ideal.Quotient.liftₐ (formRadical C) (FreeAlgebra.lift (RatFunc ℚ) A) hA
  let φB : LusztigAlgebraB C →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) W :=
    Ideal.Quotient.liftₐ (formRadical C) (FreeAlgebra.lift (RatFunc ℚ) B) hB
  let S : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C →ₗ[RatFunc ℚ]
      Module.End (RatFunc ℚ) W :=
    TensorProduct.lift ((LinearMap.mul (RatFunc ℚ) (Module.End (RatFunc ℚ) W)).compl₁₂
      φA.toLinearMap φB.toLinearMap)
  have hS : ∀ t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I,
      liftTensor A B t = S (TensorProduct.map (LusztigAlgebraB.mk C).toLinearMap
        (LusztigAlgebraB.mk C).toLinearMap t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [liftTensor_tmul, TensorProduct.map_tmul]
      simp only [S, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply,
        LinearMap.mul_apply']
      rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [lift_add_eq_liftTensor_comul C A B hBA, hS, map_mk_comul_eq_zero C hP, map_zero]

end LusztigFree

end QuantumGroup
