/-
The pull-back of the product form of `f ⊗ f` to the idempotented quantum group.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedTensorRep
import Canon.Lemmas.QuantumGroup.IdempotentedTriangular

/-!
# The form of the idempotented quantum group through `f ⊗ f`

For a Cartan datum with simple roots `α i` and simple coroots `h i` such that
`⟨h_i, α_j⟩ = a_ij`, the space `U̇ 1_ζ` acts on the vector `1 ⊗ 1` of `f ⊗ f` through the operators
of `Canon.Lemmas.QuantumGroup.IdempotentedTensorRep`, and the pull-back of the product form of
`f ⊗ f` along `u ↦ u (1 ⊗ 1)` is a family of symmetric bilinear forms on the weight spaces of
`U̇`, which restricts to the form of `f` on the products of the `E_i` and on those of the `F_i`.
It is Lusztig's form of `U̇`, see `Canon.Lemmas.QuantumGroup.IdempotentedFormExists`.

## Main definitions and results

* `QuantumGroup.Udot.TensorRep.toTensor`: the map `U̇ 1_ζ → f ⊗ f`, `u ↦ u (1 ⊗ 1)`.
* `QuantumGroup.Udot.lusztigForm`: the pull-back of the form of `f ⊗ f`.
* `QuantumGroup.Udot.lusztigForm_symm`, `QuantumGroup.Udot.lusztigForm_pos`: it is symmetric, and
  restricts to the form of `f`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Udot

namespace TensorRep

open UdotOver LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The action of the free algebra on the letters `E_i`, `F_i` on `f ⊗ f`, for the weight `ζ`. -/
noncomputable def rep (ζ : X) :
    FreeAlgebra (RatFunc ℚ) (ℤˣ × I) →ₐ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :=
  FreeAlgebra.lift (RatFunc ℚ) fun s => if s.1 = 1 then eOp C h ζ s.2 else fOp C h ζ s.2

theorem rep_ι_one (ζ : X) (i : I) :
    rep C h ζ (FreeAlgebra.ι (RatFunc ℚ) (1, i)) = eOp C h ζ i := by
  rw [rep, FreeAlgebra.lift_ι_apply, if_pos rfl]

theorem rep_ι_neg_one (ζ : X) (i : I) :
    rep C h ζ (FreeAlgebra.ι (RatFunc ℚ) (-1, i)) = fOp C h ζ i := by
  rw [rep, FreeAlgebra.lift_ι_apply, if_neg (by decide : ¬ (-1 : ℤˣ) = 1)]

/-- The vector `1 ⊗ 1` of `f ⊗ f`. -/
noncomputable def vac : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C :=
  (1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] (1 : LusztigAlgebraB C)

theorem tOp_vac (i : I) : tOp C i (vac C) = vac C := by
  rw [vac, tOp_tmul, map_one, map_one]

/-- The vector `w (1 ⊗ 1)` of a word `w` has weight `ζ + wt w`: the operator `T_i` multiplies it
by `q_i^(-⟨h_i, wt w⟩)`. -/
theorem tOp_rep_word (hα : ∀ i j, h i (α j) = C.cartan i j) (ζ : X) (i : I)
    (v : List (ℤˣ × I)) :
    tOp C i (rep C h ζ (word (RatFunc ℚ) v) (vac C)) =
      ((RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * h i (wt α v))) •
        rep C h ζ (word (RatFunc ℚ) v) (vac C) := by
  induction v with
  | nil =>
    have h0 : wt α ([] : List (ℤˣ × I)) = 0 := by simp [wt]
    have h1 : word (RatFunc ℚ) ([] : List (ℤˣ × I)) = 1 := by simp [word]
    rw [h0, h1, map_one, Module.End.one_apply, tOp_vac, map_zero, mul_zero, zpow_zero, one_smul]
  | cons s v ih =>
    obtain ⟨e, j⟩ := s
    rcases Int.units_eq_one_or e with rfl | rfl
    · have hexp : -(C.d i : ℤ) * h i (wt α (((1 : ℤˣ), j) :: v)) =
          -C.pairing i j + -(C.d i : ℤ) * h i (wt α v) := by
        rw [wt_cons, map_add, Units.val_one, one_smul, hα, CartanDatum.pairing]
        ring
      rw [word_cons, map_mul, Module.End.mul_apply, rep_ι_one, ← Module.End.mul_apply,
        tOp_mul_eOp, LinearMap.smul_apply, Module.End.mul_apply, ih, map_smul, smul_smul, hexp,
        zpow_add₀ RatFunc.X_ne_zero]
    · have hexp : -(C.d i : ℤ) * h i (wt α (((-1 : ℤˣ), j) :: v)) =
          C.pairing i j + -(C.d i : ℤ) * h i (wt α v) := by
        rw [wt_cons, map_add, Units.val_neg, Units.val_one, neg_smul, one_smul, map_neg, hα,
          CartanDatum.pairing]
        ring
      rw [word_cons, map_mul, Module.End.mul_apply, rep_ι_neg_one, ← Module.End.mul_apply,
        tOp_mul_fOp, LinearMap.smul_apply, Module.End.mul_apply, ih, map_smul, smul_smul, hexp,
        zpow_add₀ RatFunc.X_ne_zero]

/-- The operator `T_i⁻¹` multiplies the vector `w (1 ⊗ 1)` of a word `w` by
`q_i^(⟨h_i, wt w⟩)`. -/
theorem tInvOp_rep_word (hα : ∀ i j, h i (α j) = C.cartan i j) (ζ : X) (i : I)
    (v : List (ℤˣ × I)) :
    tInvOp C i (rep C h ζ (word (RatFunc ℚ) v) (vac C)) =
      ((RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * h i (wt α v))) •
        rep C h ζ (word (RatFunc ℚ) v) (vac C) := by
  have hX : ((RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * h i (wt α v))) ≠ 0 :=
    zpow_ne_zero _ RatFunc.X_ne_zero
  have h1 := congrArg (tInvOp C i) (tOp_rep_word C α h hα ζ i v)
  rw [← Module.End.mul_apply, tInvOp_mul_tOp, Module.End.one_apply, map_smul] at h1
  have h2 : ((RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * h i (wt α v))) •
      rep C h ζ (word (RatFunc ℚ) v) (vac C) =
      tInvOp C i (rep C h ζ (word (RatFunc ℚ) v) (vac C)) := by
    conv_lhs => rw [h1]
    rw [smul_smul, neg_mul, zpow_neg, mul_inv_cancel₀ hX, one_smul]
  exact h2.symm

/-- The scalar by which the commutator of `E_i` and `F_i` acts on a vector of weight `ζ + ν`
with `⟨h_i, ν⟩ = m` is the quantum integer `[⟨h_i, ζ⟩ + m]` at `q_i`. -/
theorem commutator_scalar (ζ : X) (i : I) (m : ℤ) :
    (RatFunc.X : RatFunc ℚ) ^ (C.pairing i i) *
        (coeffE C h ζ i * (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * m) -
          coeffF C h ζ i * (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * m)) =
      qInt (indeterminate ^ C.d i) (h i ζ + m) := by
  have hne := LusztigFree.one_sub_sq_ne_zero C i
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hq := sub_inv_mul_qInt (indeterminate ^ C.d i) (h i ζ + m)
  have hv : (((indeterminate ^ C.d i : (RatFunc ℚ)ˣ)) : RatFunc ℚ) =
      (RatFunc.X : RatFunc ℚ) ^ C.d i := by
    rw [Units.val_pow_eq_pow_val]
    rfl
  have hvi : (((indeterminate ^ C.d i : (RatFunc ℚ)ˣ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, hv]
  have hz : ∀ a : ℤ, (((indeterminate ^ C.d i) ^ a : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * a) := fun a => val_mk0_X_pow_zpow C i a
  rw [hv, hvi, hz, hz] at hq
  have e1 : (RatFunc.X : RatFunc ℚ) ^ (C.pairing i i) *
      ((RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + h i ζ)) *
        (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * m)) =
      (RatFunc.X : RatFunc ℚ) ^ C.d i * (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * -(h i ζ + m)) := by
    rw [← zpow_natCast, ← zpow_add₀ hX, ← zpow_add₀ hX, ← zpow_add₀ hX, CartanDatum.pairing,
      C.cartan_diag]
    congr 1
    ring
  have e2 : (RatFunc.X : RatFunc ℚ) ^ (C.pairing i i) *
      ((RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 - h i ζ)) *
        (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * m)) =
      (RatFunc.X : RatFunc ℚ) ^ C.d i * (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * (h i ζ + m)) := by
    rw [← zpow_natCast, ← zpow_add₀ hX, ← zpow_add₀ hX, ← zpow_add₀ hX, CartanDatum.pairing,
      C.cartan_diag]
    congr 1
    ring
  have hQ : (RatFunc.X : RatFunc ℚ) ^ C.d i ≠ 0 := pow_ne_zero _ hX
  rw [coeffE, coeffF]
  generalize (RatFunc.X : RatFunc ℚ) ^ (C.pairing i i) = pI at e1 e2 ⊢
  generalize (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + h i ζ)) = pE at e1 ⊢
  generalize (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 - h i ζ)) = pF at e2 ⊢
  generalize (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * m) = a at e1 ⊢
  generalize (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * m) = b at e2 ⊢
  generalize (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * -(h i ζ + m)) = t' at e1 hq
  generalize (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * (h i ζ + m)) = t at e2 hq
  generalize (RatFunc.X : RatFunc ℚ) ^ C.d i = Q at *
  generalize qInt (indeterminate ^ C.d i) (h i ζ + m) = z at *
  field_simp at hq ⊢
  linear_combination e1 - e2 + hq

/-- The defining relations of `U̇ 1_ζ` kill the vector `1 ⊗ 1` of `f ⊗ f`. -/
theorem rep_apply_vac_eq_zero (hα : ∀ i j, h i (α j) = C.cartan i j) (ζ : X)
    {a : FreeAlgebra (RatFunc ℚ) (ℤˣ × I)}
    (ha : a ∈ relIdeal C α h (RatFunc ℚ) indeterminate ζ) : rep C h ζ a (vac C) = 0 := by
  classical
  refine apply_eq_zero_of_mem_span (rep C h ζ) _ (vac C) ?_ ha
  rintro s (((⟨i, v, rfl⟩ | ⟨i, j, v, hij, rfl⟩) | ⟨e, i, j, v, hij, rfl⟩) | hs)
  rotate_right
  · exact absurd hα hs
  · have hc := eOp_mul_fOp_sub C h ζ i i
    rw [if_pos rfl] at hc
    rw [map_mul, Module.End.mul_apply, map_sub, map_sub, map_mul, map_mul, rep_ι_one,
      rep_ι_neg_one, AlgHom.commutes, hc, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      tOp_rep_word C α h hα, tInvOp_rep_word C α h hα, Module.algebraMap_end_apply, smul_smul,
      smul_smul, ← sub_smul, ← mul_smul, map_add, ← commutator_scalar C h ζ i (h i (wt α v)),
      sub_self]
  · have hc := eOp_mul_fOp_sub C h ζ i j
    rw [if_neg hij] at hc
    rw [map_mul, Module.End.mul_apply, map_sub, map_mul, map_mul, rep_ι_one, rep_ι_neg_one, hc,
      LinearMap.zero_apply]
  · rcases Int.units_eq_one_or e with rfl | rfl
    · have h0 : qSerre (RatFunc ℚ) (indeterminate ^ C.d i) (C.serreExp i j) (eOp C h ζ i)
          (eOp C h ζ j) = 0 := qSerre_eOp C h ζ hij
      rw [map_mul, map_qSerre, rep_ι_one, rep_ι_one, h0, zero_mul, LinearMap.zero_apply]
    · have h0 : qSerre (RatFunc ℚ) (indeterminate ^ C.d i) (C.serreExp i j) (fOp C h ζ i)
          (fOp C h ζ j) = 0 := qSerre_fOp C h ζ hij
      rw [map_mul, map_qSerre, rep_ι_neg_one, rep_ι_neg_one, h0, zero_mul, LinearMap.zero_apply]

/-- The map `u ↦ u (1 ⊗ 1)` from the free algebra to `f ⊗ f`. -/
noncomputable def toTensorFree (ζ : X) :
    FreeAlgebra (RatFunc ℚ) (ℤˣ × I) →ₗ[RatFunc ℚ]
      LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C :=
  (LinearMap.applyₗ (vac C)).comp (rep C h ζ).toLinearMap

/-- The map `U̇ 1_ζ → f ⊗ f`, `u ↦ u (1 ⊗ 1)`: the class of an element `a` of the free algebra is
sent to `a (1 ⊗ 1)`. -/
noncomputable def toTensor (hα : ∀ i j, h i (α j) = C.cartan i j) (ζ : X) :
    From C α h (RatFunc ℚ) indeterminate ζ →ₗ[RatFunc ℚ]
      LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C :=
  (Submodule.liftQ ((relIdeal C α h (RatFunc ℚ) indeterminate ζ).restrictScalars (RatFunc ℚ))
      (toTensorFree C h ζ) (fun _ ha => rep_apply_vac_eq_zero C α h hα ζ ha)).comp
    (Submodule.Quotient.restrictScalarsEquiv (RatFunc ℚ)
      (relIdeal C α h (RatFunc ℚ) indeterminate ζ)).symm.toLinearMap

theorem toTensor_mkFrom (hα : ∀ i j, h i (α j) = C.cartan i j) (ζ : X)
    (a : FreeAlgebra (RatFunc ℚ) (ℤˣ × I)) :
    toTensor C α h hα ζ (mkFrom C α h (RatFunc ℚ) indeterminate ζ a) = rep C h ζ a (vac C) :=
  rfl

/-- The map `u ↦ u (1 ⊗ 1)` intertwines the actions of the free algebra. -/
theorem toTensor_smul (hα : ∀ i j, h i (α j) = C.cartan i j) (ζ : X)
    (a : FreeAlgebra (RatFunc ℚ) (ℤˣ × I)) (y : From C α h (RatFunc ℚ) indeterminate ζ) :
    toTensor C α h hα ζ (a • y) = rep C h ζ a (toTensor C α h hα ζ y) := by
  obtain ⟨b, rfl⟩ := mkFrom_surjective C α h (RatFunc ℚ) indeterminate ζ y
  rw [smul_mkFrom, toTensor_mkFrom, toTensor_mkFrom, map_mul, Module.End.mul_apply]

/-- The image of `1_μ U̇ 1_ζ` in `f ⊗ f` has weight `μ`: `T_i` acts on it by
`q_i^(-⟨h_i, μ - ζ⟩)`. -/
theorem tOp_toTensor (hα : ∀ i j, h i (α j) = C.cartan i j) (ζ μ : X) (i : I)
    {y : From C α h (RatFunc ℚ) indeterminate ζ}
    (hy : y ∈ homSubmodule C α h (RatFunc ℚ) indeterminate ζ μ) :
    tOp C i (toTensor C α h hα ζ y) =
      ((RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * h i (μ - ζ))) • toTensor C α h hα ζ y := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    have e : μ - ζ = wt α v := by rw [← hv]; abel
    rw [toTensor_mkFrom, tOp_rep_word C α h hα, e]
  | zero => rw [map_zero, map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, map_smul, hx, smul_comm]

/-- `T_i⁻¹` acts on the image of `1_μ U̇ 1_ζ` in `f ⊗ f` by `q_i^(⟨h_i, μ - ζ⟩)`. -/
theorem tInvOp_toTensor (hα : ∀ i j, h i (α j) = C.cartan i j) (ζ μ : X) (i : I)
    {y : From C α h (RatFunc ℚ) indeterminate ζ}
    (hy : y ∈ homSubmodule C α h (RatFunc ℚ) indeterminate ζ μ) :
    tInvOp C i (toTensor C α h hα ζ y) =
      ((RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * h i (μ - ζ))) • toTensor C α h hα ζ y := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    have e : μ - ζ = wt α v := by rw [← hv]; abel
    rw [toTensor_mkFrom, tInvOp_rep_word C α h hα, e]
  | zero => rw [map_zero, map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, map_smul, hx, smul_comm]

/-- The image of `E_w 1_ζ` in `f ⊗ f`, for a word `w` in the indices, is `θ_w ⊗ 1`. -/
theorem rep_word_pos_vac (ζ : X) (w : List I) :
    rep C h ζ (word (RatFunc ℚ) (w.map fun i => ((1 : ℤˣ), i))) (vac C) =
      LusztigAlgebraB.mk C (LusztigFree.word w) ⊗ₜ[RatFunc ℚ] (1 : LusztigAlgebraB C) := by
  induction w with
  | nil =>
    rw [List.map_nil, word_nil, map_one, Module.End.one_apply, LusztigFree.word_nil, map_one, vac]
  | cons i w ih =>
    rw [List.map_cons, word_cons, map_mul, Module.End.mul_apply, ih, rep_ι_one, eOp_tmul_one,
      LusztigFree.word_cons, map_mul, mk_ι]

/-- The image of `F_w 1_ζ` in `f ⊗ f`, for a word `w` in the indices, is `1 ⊗ θ_w`. -/
theorem rep_word_neg_vac (ζ : X) (w : List I) :
    rep C h ζ (word (RatFunc ℚ) (w.map fun i => ((-1 : ℤˣ), i))) (vac C) =
      (1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] LusztigAlgebraB.mk C (LusztigFree.word w) := by
  induction w with
  | nil =>
    rw [List.map_nil, word_nil, map_one, Module.End.one_apply, LusztigFree.word_nil, map_one, vac]
  | cons i w ih =>
    rw [List.map_cons, word_cons, map_mul, Module.End.mul_apply, ih, rep_ι_neg_one, fOp_one_tmul,
      LusztigFree.word_cons, map_mul, mk_ι]

/-- The image of `x⁺ 1_ζ` in `f ⊗ f`, for an element `x` of the free algebra on the `θ_i`, is
`x ⊗ 1`; here `x⁺` is obtained from `x` by replacing every `θ_i` by `E_i`. -/
theorem rep_lift_pos_vac (ζ : X) (a : FreeAlgebra (RatFunc ℚ) I) :
    rep C h ζ (FreeAlgebra.lift (RatFunc ℚ)
        (fun i => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) a) (vac C) =
      LusztigAlgebraB.mk C a ⊗ₜ[RatFunc ℚ] (1 : LusztigAlgebraB C) := by
  induction a using LusztigFree.induction_word with
  | hw w =>
    have e : FreeAlgebra.lift (RatFunc ℚ) (fun i => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i))
        (LusztigFree.word w) = word (RatFunc ℚ) (w.map fun i => ((1 : ℤˣ), i)) := by
      induction w with
      | nil => rw [LusztigFree.word_nil, map_one, List.map_nil, word_nil]
      | cons i w ih =>
        rw [LusztigFree.word_cons, map_mul, FreeAlgebra.lift_ι_apply, ih, List.map_cons,
          word_cons]
    rw [e, rep_word_pos_vac]
  | hadd x y hx hy =>
    rw [map_add, map_add, LinearMap.add_apply, hx, hy, map_add, TensorProduct.add_tmul]
  | hsmul c x hx =>
    rw [map_smul, map_smul, LinearMap.smul_apply, hx, map_smul, TensorProduct.smul_tmul']

/-- The image of `x⁻ 1_ζ` in `f ⊗ f`, for an element `x` of the free algebra on the `θ_i`, is
`1 ⊗ x`; here `x⁻` is obtained from `x` by replacing every `θ_i` by `F_i`. -/
theorem rep_lift_neg_vac (ζ : X) (a : FreeAlgebra (RatFunc ℚ) I) :
    rep C h ζ (FreeAlgebra.lift (RatFunc ℚ)
        (fun i => FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i)) a) (vac C) =
      (1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] LusztigAlgebraB.mk C a := by
  induction a using LusztigFree.induction_word with
  | hw w =>
    have e : FreeAlgebra.lift (RatFunc ℚ) (fun i => FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i))
        (LusztigFree.word w) = word (RatFunc ℚ) (w.map fun i => ((-1 : ℤˣ), i)) := by
      induction w with
      | nil => rw [LusztigFree.word_nil, map_one, List.map_nil, word_nil]
      | cons i w ih =>
        rw [LusztigFree.word_cons, map_mul, FreeAlgebra.lift_ι_apply, ih, List.map_cons,
          word_cons]
    rw [e, rep_word_neg_vac]
  | hadd x y hx hy =>
    rw [map_add, map_add, LinearMap.add_apply, hx, hy, map_add, TensorProduct.tmul_add]
  | hsmul c x hx =>
    rw [map_smul, map_smul, LinearMap.smul_apply, hx, map_smul, TensorProduct.tmul_smul]

/-- `(_i r τ_i⁻¹) θ_i = q^(i·i)`. -/
theorem derTw_theta (i : I) :
    derTw C i (theta C i) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i i)) • (1 : LusztigAlgebraB C) := by
  classical
  rw [derTw_apply, twistInv_theta, map_smul, der_theta, if_pos rfl]

/-- `(θ_i, θ_i) = 1 / (1 - q_i²)` in `f`. -/
theorem form_theta_theta (i : I) :
    form C (theta C i) (theta C i) = (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ := by
  classical
  have h1 := form_theta_mul C i 1 (theta C i)
  rw [mul_one, der_theta, if_pos rfl, form_one_one, mul_one] at h1
  exact h1

/-- `(θ_i, 1) = 0` in `f`. -/
theorem form_theta_one (i : I) : form C (theta C i) 1 = 0 := by
  have h1 := form_theta_mul C i 1 1
  rw [mul_one, der_one, map_zero, mul_zero] at h1
  exact h1

/-- The image of `E_i F_i 1_ζ` in `f ⊗ f` is `θ_i ⊗ θ_i + a_i q_i² (1 ⊗ 1)`. -/
theorem rep_EF_vac (ζ : X) (i : I) :
    rep C h ζ (word (RatFunc ℚ) [((1 : ℤˣ), i), ((-1 : ℤˣ), i)]) (vac C) =
      theta C i ⊗ₜ[RatFunc ℚ] theta C i +
        (coeffE C h ζ i * (RatFunc.X : RatFunc ℚ) ^ (C.pairing i i)) • vac C := by
  rw [word_cons, word_cons, word_nil, mul_one, map_mul, Module.End.mul_apply, rep_ι_one,
    rep_ι_neg_one, vac, fOp_one_tmul, mul_one, eOp_tmul, mul_one, map_one, derTw_theta,
    TensorProduct.tmul_smul, smul_smul]

/-- The image of `F_i E_i 1_ζ` in `f ⊗ f` is `θ_i ⊗ θ_i + b_i q_i² (1 ⊗ 1)`. -/
theorem rep_FE_vac (ζ : X) (i : I) :
    rep C h ζ (word (RatFunc ℚ) [((-1 : ℤˣ), i), ((1 : ℤˣ), i)]) (vac C) =
      theta C i ⊗ₜ[RatFunc ℚ] theta C i +
        (coeffF C h ζ i * (RatFunc.X : RatFunc ℚ) ^ (C.pairing i i)) • vac C := by
  rw [word_cons, word_cons, word_nil, mul_one, map_mul, Module.End.mul_apply, rep_ι_one,
    rep_ι_neg_one, vac, eOp_tmul_one, mul_one, fOp_tmul, mul_one, map_one, derTw_theta,
    ← TensorProduct.smul_tmul', smul_smul]

/-- The square length of `θ_i ⊗ θ_i + c (1 ⊗ 1)` in `f ⊗ f` is `(1 - q_i²)⁻² + c²`. -/
theorem tensorForm_theta_add (i : I) (c : RatFunc ℚ) :
    tensorForm C (theta C i ⊗ₜ[RatFunc ℚ] theta C i + c • vac C)
        (theta C i ⊗ₜ[RatFunc ℚ] theta C i + c • vac C) =
      ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 + c ^ 2 := by
  have h1 : form C (1 : LusztigAlgebraB C) (theta C i) = 0 := by
    rw [LusztigAlgebraB.form_symm, form_theta_one]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, vac, tensorForm_tmul,
    form_theta_theta, form_theta_one, h1, form_one_one, smul_eq_mul]
  ring

end TensorRep

open TensorRep UdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- Lusztig's form on the idempotented quantum group `U̇` of a Cartan datum with
`⟨h_i, α_j⟩ = a_ij`: the pull-back of the product form of `f ⊗ f` along `u ↦ u (1 ⊗ 1)`. -/
noncomputable def lusztigForm (hα : ∀ i j, h i (α j) = C.cartan i j) (lam mu : X) :
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ :=
  (tensorForm C).compl₁₂
    ((toTensor C α h hα lam).comp
      (homSubmodule C α h (RatFunc ℚ) indeterminate lam mu).subtype)
    ((toTensor C α h hα lam).comp
      (homSubmodule C α h (RatFunc ℚ) indeterminate lam mu).subtype)

/-- The form is symmetric. -/
theorem lusztigForm_symm (hα : ∀ i j, h i (α j) = C.cartan i j) (lam mu : X)
    (x y : Hom C α h lam mu) :
    lusztigForm C α h hα lam mu x y = lusztigForm C α h hα lam mu y x :=
  tensorForm_symm C _ _

/-- The value of the form on two elements of `U̇ 1_lam` given by elements of the free algebra on
the letters `E_i`, `F_i`: the form of `f ⊗ f` on their images. -/
theorem lusztigForm_mkFrom (hα : ∀ i j, h i (α j) = C.cartan i j) (lam mu : X)
    (a b : FreeAlgebra (RatFunc ℚ) (ℤˣ × I))
    (ha : mkFrom C α h (RatFunc ℚ) indeterminate lam a ∈
      homSubmodule C α h (RatFunc ℚ) indeterminate lam mu)
    (hb : mkFrom C α h (RatFunc ℚ) indeterminate lam b ∈
      homSubmodule C α h (RatFunc ℚ) indeterminate lam mu) :
    lusztigForm C α h hα lam mu ⟨_, ha⟩ ⟨_, hb⟩ =
      tensorForm C (rep C h lam a (vac C)) (rep C h lam b (vac C)) :=
  rfl

/-- The form restricts on the positive part to the form of `f`: `(x⁺ 1_lam, y⁺ 1_lam) = (x, y)`
for elements `x`, `y` of the free algebra on the `θ_i`, where `x⁺` replaces every `θ_i` by
`E_i`. -/
theorem lusztigForm_pos (hα : ∀ i j, h i (α j) = C.cartan i j) (lam mu : X)
    (a b : FreeAlgebra (RatFunc ℚ) I)
    (ha : mkFrom C α h (RatFunc ℚ) indeterminate lam (FreeAlgebra.lift (RatFunc ℚ)
        (fun i => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) a) ∈
      homSubmodule C α h (RatFunc ℚ) indeterminate lam mu)
    (hb : mkFrom C α h (RatFunc ℚ) indeterminate lam (FreeAlgebra.lift (RatFunc ℚ)
        (fun i => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) b) ∈
      homSubmodule C α h (RatFunc ℚ) indeterminate lam mu) :
    lusztigForm C α h hα lam mu ⟨_, ha⟩ ⟨_, hb⟩ = LusztigFree.form C a b := by
  rw [lusztigForm_mkFrom, rep_lift_pos_vac, rep_lift_pos_vac, tensorForm_tmul,
    LusztigAlgebraB.form_mk, LusztigAlgebraB.form_one_one, mul_one]

/-- The form on the products of the `E_i`: `(E_w 1_lam, E_{w'} 1_lam) = (θ_w, θ_{w'})` for words
`w`, `w'` in the indices. -/
theorem lusztigForm_word_pos (hα : ∀ i j, h i (α j) = C.cartan i j) (lam mu : X)
    (w w' : List I)
    (ha : mkFrom C α h (RatFunc ℚ) indeterminate lam
        (word (RatFunc ℚ) (w.map fun i => ((1 : ℤˣ), i))) ∈
      homSubmodule C α h (RatFunc ℚ) indeterminate lam mu)
    (hb : mkFrom C α h (RatFunc ℚ) indeterminate lam
        (word (RatFunc ℚ) (w'.map fun i => ((1 : ℤˣ), i))) ∈
      homSubmodule C α h (RatFunc ℚ) indeterminate lam mu) :
    lusztigForm C α h hα lam mu ⟨_, ha⟩ ⟨_, hb⟩ =
      LusztigFree.form C (LusztigFree.word w) (LusztigFree.word w') := by
  rw [lusztigForm_mkFrom, rep_word_pos_vac, rep_word_pos_vac, tensorForm_tmul,
    LusztigAlgebraB.form_mk, LusztigAlgebraB.form_one_one, mul_one]

/-- The form on the products of the `F_i`: `(F_w 1_lam, F_{w'} 1_lam) = (θ_w, θ_{w'})` for words
`w`, `w'` in the indices. -/
theorem lusztigForm_word_neg (hα : ∀ i j, h i (α j) = C.cartan i j) (lam mu : X)
    (w w' : List I)
    (ha : mkFrom C α h (RatFunc ℚ) indeterminate lam
        (word (RatFunc ℚ) (w.map fun i => ((-1 : ℤˣ), i))) ∈
      homSubmodule C α h (RatFunc ℚ) indeterminate lam mu)
    (hb : mkFrom C α h (RatFunc ℚ) indeterminate lam
        (word (RatFunc ℚ) (w'.map fun i => ((-1 : ℤˣ), i))) ∈
      homSubmodule C α h (RatFunc ℚ) indeterminate lam mu) :
    lusztigForm C α h hα lam mu ⟨_, ha⟩ ⟨_, hb⟩ =
      LusztigFree.form C (LusztigFree.word w) (LusztigFree.word w') := by
  rw [lusztigForm_mkFrom, rep_word_neg_vac, rep_word_neg_vac, tensorForm_tmul,
    LusztigAlgebraB.form_mk, LusztigAlgebraB.form_one_one, one_mul]

end Udot

end QuantumGroup
