/-
The ring of upper triangular `2 × 2` rational matrices and its product with `ℚ`, over their
centres.
-/
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Upper triangular `2 × 2` matrices over their centre

The ring `T` of upper triangular `2 × 2` rational matrices is not an Azumaya algebra over its
centre, the scalar matrices: the map `Ψ : T ⊗ Tᵐᵒᵖ → End(T)`, `Ψ(α ⊗ β)(γ) = α γ β`, misses
`x ↦ x₁₂ e₁₁`, because every `Ψ(t)` preserves the two-sided ideal `ℚ e₁₂`. The same holds for
the product `ℚ × T`, whose centre is `ℚ × ℚ`. In `ℚ × T` the central idempotent `(1, 0)` is not
nilpotent and kills every commutator, so that the localization of `ℚ × T` at its powers is
commutative.

A central element `c` of a ring `R` that kills all commutators makes the localization
`Localization (Submonoid.powers c) ⊗ R` of `R` at the powers of `c` commutative.
-/

open scoped TensorProduct

/-- If a central element `c` of a ring `R` kills `x`, then `a ⊗ x = 0` in the localization of `R`
at the powers of `c`. -/
theorem TensorProduct.localization_powers_tmul_eq_zero {R : Type*} [Ring R]
    (c : Subring.center R) {x : R} (hx : (c : R) * x = 0)
    (a : Localization (Submonoid.powers c)) : a ⊗ₜ[Subring.center R] x = 0 := by
  set u := IsLocalization.mk' (Localization (Submonoid.powers c)) (1 : Subring.center R)
    (⟨c, Submonoid.mem_powers c⟩ : Submonoid.powers c)
  have h1 : c • (u * a) = a := by
    rw [_root_.Algebra.smul_def, ← mul_assoc, mul_comm _ u]
    have h2 := IsLocalization.mk'_spec (Localization (Submonoid.powers c)) (1 : Subring.center R)
      (⟨c, Submonoid.mem_powers c⟩ : Submonoid.powers c)
    rw [h2, map_one, one_mul]
  have h3 : c • x = 0 := hx
  rw [← h1, TensorProduct.smul_tmul, h3, TensorProduct.tmul_zero]

/-- If a central element `c` of a ring `R` kills every commutator, then the localization of `R`
at the powers of `c` is commutative. -/
theorem Algebra.TensorProduct.mul_comm_localization_powers {R : Type*} [Ring R]
    (c : Subring.center R) (hc : ∀ r s : R, (c : R) * (r * s - s * r) = 0)
    (x y : Localization (Submonoid.powers c) ⊗[Subring.center R] R) : x * y = y * x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [zero_mul, mul_zero]
  | tmul a r =>
    induction y using TensorProduct.induction_on with
    | zero => rw [zero_mul, mul_zero]
    | tmul b s =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm b a,
        ← sub_eq_zero, ← TensorProduct.tmul_sub]
      exact TensorProduct.localization_powers_tmul_eq_zero c (hc r s) _
    | add y z hy hz => rw [mul_add, add_mul, hy, hz]
  | add x z hx hz => rw [add_mul, mul_add, hx, hz]

namespace UpperTriangularTwo

/-- The ring of upper triangular `2 × 2` rational matrices. -/
def upperTriangular : Subring (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {M | M 1 0 = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Matrix.mul_apply, Fin.sum_univ_two] at ha hb ⊢
    simp [ha, hb]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Matrix.add_apply] at ha hb ⊢
    simp [ha, hb]
  zero_mem' := by simp
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Matrix.neg_apply] at ha ⊢
    simp [ha]

/-- A rational `2 × 2` matrix lies in the subring `upperTriangular` exactly when its lower left
entry vanishes. -/
theorem mem_upperTriangular {M : Matrix (Fin 2) (Fin 2) ℚ} :
    M ∈ upperTriangular ↔ M 1 0 = 0 := Iff.rfl


/-- The matrix unit `e₁₁`. -/
def e11 : upperTriangular := ⟨!![1, 0; 0, 0], mem_upperTriangular.2 rfl⟩

/-- The matrix unit `e₁₂`. -/
def e12 : upperTriangular := ⟨!![0, 1; 0, 0], mem_upperTriangular.2 rfl⟩

/-- A central upper triangular matrix is scalar. -/
theorem center_entries {z : upperTriangular} (hz : z ∈ Subring.center upperTriangular) :
    z.1 0 1 = 0 ∧ z.1 0 0 = z.1 1 1 := by
  rw [Subring.mem_center_iff] at hz
  have h1 := congrArg (fun x : upperTriangular => x.1 0 1) (hz e11)
  have h2 := congrArg (fun x : upperTriangular => x.1 0 1) (hz e12)
  simp [e11, e12, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
  constructor <;> linarith

/-- The `Z`-linear map `x ↦ x₁₂ e₁₁`, which sends the two-sided ideal `ℚ e₁₂` outside itself. -/
def offDiag : upperTriangular →ₗ[Subring.center upperTriangular] upperTriangular where
  toFun x := ⟨!![x.1 0 1, 0; 0, 0], mem_upperTriangular.2 rfl⟩
  map_add' x y := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' z x := by
    obtain ⟨h01, -⟩ := center_entries z.2
    have h10 : (z : upperTriangular).1 1 0 = 0 := (z : upperTriangular).2
    have hs : ∀ y : upperTriangular, z • y = (z : upperTriangular) * y := fun _ => rfl
    simp only [hs, RingHom.id_apply]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10]

/-- Every `Ψ(t)` sends the ideal `ℚ e₁₂` into matrices with vanishing `(1,1)` entry. -/
theorem mulLeftRight_entry
    (t : upperTriangular ⊗[Subring.center upperTriangular] upperTriangularᵐᵒᵖ)
    (x : upperTriangular) (h0 : x.1 0 0 = 0) (h1 : x.1 1 1 = 0) :
    (AlgHom.mulLeftRight (Subring.center upperTriangular) upperTriangular t x).1 0 0 = 0 := by
  have hx : x.1 1 0 = 0 := x.2
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have hb : b.unop.1 1 0 = 0 := b.unop.2
    simp [AlgHom.mulLeftRight_apply, Matrix.mul_apply, Fin.sum_univ_two, h0, h1, hx, hb]
  | add s t hs ht => simp [hs, ht]


/-- The upper triangular `2 × 2` rational matrices are not an Azumaya algebra over their centre:
`Ψ` misses the linear map `x ↦ x₁₂ e₁₁`. -/
theorem not_isAzumaya_center_upperTriangular :
    ¬ IsAzumaya (Subring.center upperTriangular) upperTriangular := by
  intro h
  obtain ⟨t, ht⟩ := h.bij.2 offDiag
  have h1 := mulLeftRight_entry t e12 rfl rfl
  rw [ht] at h1
  have h2 : (offDiag e12).1 0 0 = 1 := rfl
  rw [h2] at h1
  exact one_ne_zero h1

/-! ### The product with `ℚ` -/

/-- The central idempotent `(1, 0)` of `ℚ × T`. -/
def prodIdem : Subring.center (ℚ × upperTriangular) :=
  ⟨(1, 0), Subring.mem_center_iff.2 fun g => by
    rw [Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, one_mul, mul_zero, zero_mul]⟩

/-- The value of `prodIdem`. -/
theorem coe_prodIdem : (prodIdem : ℚ × upperTriangular) = (1, 0) := rfl

/-- No power of the idempotent `(1, 0)` of `ℚ × T` is zero. -/
theorem zero_notMem_powers_prodIdem :
    (0 : Subring.center (ℚ × upperTriangular)) ∉ Submonoid.powers prodIdem := by
  rintro ⟨k, hk⟩
  have h1 := congrArg (fun z : Subring.center (ℚ × upperTriangular) => (z : ℚ × upperTriangular).1) hk
  simp only [SubmonoidClass.coe_pow, coe_prodIdem, Prod.pow_fst, one_pow] at h1
  exact one_ne_zero h1

/-- The idempotent `(1, 0)` of `ℚ × T` kills every commutator. -/
theorem prodIdem_mul_commutator (r s : ℚ × upperTriangular) :
    (prodIdem : ℚ × upperTriangular) * (r * s - s * r) = 0 := by
  rw [coe_prodIdem]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_mul, Prod.fst_sub, Prod.fst_zero]
    ring
  · simp only [Prod.snd_mul, Prod.snd_zero, zero_mul]

/-- The second component of a central element of `ℚ × T` is central in `T`. -/
theorem snd_mem_center {z : ℚ × upperTriangular} (hz : z ∈ Subring.center (ℚ × upperTriangular)) :
    z.2 ∈ Subring.center upperTriangular := by
  rw [Subring.mem_center_iff] at hz ⊢
  intro g
  exact congrArg Prod.snd (hz (0, g))

/-- The linear map `x ↦ (0, x₁₂ e₁₁)` of `ℚ × T` over its centre. -/
def offDiagProd :
    (ℚ × upperTriangular) →ₗ[Subring.center (ℚ × upperTriangular)] (ℚ × upperTriangular) where
  toFun x := (0, ⟨!![x.2.1 0 1, 0; 0, 0], mem_upperTriangular.2 rfl⟩)
  map_add' x y := by
    refine Prod.ext (by simp) ?_
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' z x := by
    obtain ⟨h01, -⟩ := center_entries (snd_mem_center z.2)
    have h10 : (z : ℚ × upperTriangular).2.1 1 0 = 0 := (z : ℚ × upperTriangular).2.2
    have hs : ∀ y : ℚ × upperTriangular, z • y = (z : ℚ × upperTriangular) * y := fun _ => rfl
    simp only [hs, RingHom.id_apply]
    refine Prod.ext (by simp) ?_
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10]

/-- Every `Ψ(t)` sends `(0, ℚ e₁₂)` into elements whose second component has vanishing `(1,1)`
entry. -/
theorem mulLeftRight_prod_entry
    (t : (ℚ × upperTriangular) ⊗[Subring.center (ℚ × upperTriangular)] (ℚ × upperTriangular)ᵐᵒᵖ)
    (x : ℚ × upperTriangular) (h0 : x.2.1 0 0 = 0) (h1 : x.2.1 1 1 = 0) :
    (AlgHom.mulLeftRight (Subring.center (ℚ × upperTriangular)) (ℚ × upperTriangular) t x).2.1 0 0
      = 0 := by
  have hx : x.2.1 1 0 = 0 := x.2.2
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have hb : b.unop.2.1 1 0 = 0 := b.unop.2.2
    simp [AlgHom.mulLeftRight_apply, Matrix.mul_apply, Fin.sum_univ_two, h0, h1, hx, hb]
  | add s t hs ht => simp [hs, ht]

/-- The product `ℚ × T` is not an Azumaya algebra over its centre. -/
theorem not_isAzumaya_center_prod_upperTriangular :
    ¬ IsAzumaya (Subring.center (ℚ × upperTriangular)) (ℚ × upperTriangular) := by
  intro h
  obtain ⟨t, ht⟩ := h.bij.2 offDiagProd
  have h1 := mulLeftRight_prod_entry t (0, e12) rfl rfl
  rw [ht] at h1
  have h2 : (offDiagProd (0, e12)).2.1 0 0 = 1 := rfl
  rw [h2] at h1
  exact one_ne_zero h1

end UpperTriangularTwo
