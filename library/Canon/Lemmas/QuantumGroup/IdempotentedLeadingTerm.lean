/-
Leading terms of the elements of the idempotented quantum group in the tensor square of `f`.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedTensorForm
import Canon.Lemmas.QuantumGroup.WeightGrading
import Canon.Lemmas.Crystal.GlobalBasis
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Leading terms in `f ⊗ f`

The map `u ↦ u (1 ⊗ 1)` from `U̇ 1_ζ` to the tensor square `f ⊗ f` of Lusztig's algebra sends
`x⁺ y⁻ 1_ζ` to `x ⊗ y` plus tensors whose second factor is a combination of monomials shorter
than those of `y`.  Since the form of `f` is orthogonal for monomials of different lengths, this
separates `x⁺ y⁻ 1_ζ` from the products `E_w F_w' 1_ζ` with `w'` shorter than the monomials of
`y`.

## Main results

* `QuantumGroup.LusztigAlgebraB.form_one_mul_form_one_ne_neg_one`: the product of the constant
  terms of two elements of the canonical basis of `f` is not `-1`.

* `QuantumGroup.Udot.TensorRep.toTensor_sub_tmul_mem_lowSpan`: if `z - x⁺ y⁻ 1_ζ` is a
  combination of products `E_w F_w' 1_ζ` with `w'` shorter than the monomials of `y`, then
  `z (1 ⊗ 1) - x ⊗ y` is a combination of tensors `a ⊗ θ_u` with `u` shorter than the monomials
  of `y`.
* `QuantumGroup.Udot.TensorRep.tensorForm_eq_zero_of_mem_lowSpan`: such tensors are orthogonal
  to `a ⊗ y`.
* `QuantumGroup.Udot.TensorRep.neg_one_sub_not_mem_span`: `-1_ζ` is not congruent to
  `x⁺ y⁻ 1_ζ` modulo shorter products when `(x, x) ≠ 0`, `(y, y) ≠ 0` and `(1, x) (1, y) ≠ -1`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace LusztigFree

variable {I : Type*} (C : CartanDatum I)

/-- `τ_i⁻¹` multiplies a monomial by a scalar. -/
theorem twistInv_word_mem_span (i : I) (w : List I) :
    twistInv C i (word w) ∈ Submodule.span (RatFunc ℚ) {word w} := by
  induction w with
  | nil =>
    rw [word_nil, map_one]
    exact Submodule.subset_span rfl
  | cons j w ih =>
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ih
    rw [word_cons, map_mul, twistInv_ι, ← hc, smul_mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- `τ_i⁻¹` preserves the span of the monomials of length less than `n`. -/
theorem twistInv_mem_lengthLT (i : I) {n : ℕ} {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : x ∈ lengthLT I n) : twistInv C i x ∈ lengthLT I n := by
  unfold lengthLT at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (twistInv_word_mem_span C i w)
    rw [← hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hw, rfl⟩)
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ a hx

/-- The total degree of the weight of a word is its length. -/
theorem degree_weight (w : List I) : (weight w).degree = w.length := by
  induction w with
  | nil => rw [weight_nil, map_zero, List.length_nil]
  | cons j w ih =>
    rw [weight_cons, map_add, ih, Finsupp.degree_single, List.length_cons, add_comm]

end LusztigFree

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

open Classical in
/-- The square length of an element of the canonical basis of `f` is not zero: it lies in
`1 + q ℤ[[q]]`. -/
theorem form_self_ne_zero_of_mem_canonicalBasis {b : LusztigAlgebraB C}
    (hb : b ∈ canonicalBasis C) : form C b b ≠ 0 := by
  obtain ⟨p, hp⟩ := (canonicalBasis_subset_signedBasis C hb).2.2.2 b rfl b rfl
  rw [if_pos rfl] at hp
  exact IsOnePlusExpansion.ne_zero ⟨p, hp⟩

/-- The product of the constant terms of two elements of the canonical basis of `f` is not
`-1`. -/
theorem form_one_mul_form_one_ne_neg_one {b b' : LusztigAlgebraB C} (hb : b ∈ canonicalBasis C)
    (hb' : b' ∈ canonicalBasis C) : form C 1 b * form C 1 b' ≠ -1 := by
  rcases form_one_eq_zero_or_one_of_mem_canonicalBasis C hb with e | e <;>
    rcases form_one_eq_zero_or_one_of_mem_canonicalBasis C hb' with e' | e' <;>
    rw [e, e'] <;> norm_num

end LusztigAlgebraB

namespace Udot

namespace TensorRep

open UdotOver LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The span of the tensors `a ⊗ θ_u` of `f ⊗ f` with `u` a word of length less than `m`. -/
noncomputable def lowSpan (m : ℕ) :
    Submodule (RatFunc ℚ) (LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :=
  Submodule.span (RatFunc ℚ) {t | ∃ (a : LusztigAlgebraB C) (u : List I), u.length < m ∧
    t = a ⊗ₜ[RatFunc ℚ] mk C (LusztigFree.word u)}

theorem lowSpan_zero : lowSpan C 0 = ⊥ := by
  rw [lowSpan, Submodule.span_eq_bot]
  rintro _ ⟨a, u, hu, -⟩
  exact absurd hu (Nat.not_lt_zero _)

/-- A tensor whose second factor is a combination of monomials of length less than `m`. -/
theorem tmul_mk_mem_lowSpan (a : LusztigAlgebraB C) {m : ℕ} {y : FreeAlgebra (RatFunc ℚ) I}
    (hy : y ∈ LusztigFree.lengthLT I m) : a ⊗ₜ[RatFunc ℚ] mk C y ∈ lowSpan C m := by
  unfold LusztigFree.lengthLT at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, hu, rfl⟩ := hy
    exact Submodule.subset_span ⟨a, u, hu, rfl⟩
  | zero =>
    rw [map_zero, TensorProduct.tmul_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add, TensorProduct.tmul_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [map_smul, TensorProduct.tmul_smul]
    exact Submodule.smul_mem _ c hx

/-- `_i r τ_i⁻¹` on a class is the class of `_i r τ_i⁻¹`. -/
theorem derTw_mk (i : I) (y : FreeAlgebra (RatFunc ℚ) I) :
    derTw C i (mk C y) = mk C (LusztigFree.der C i (LusztigFree.twistInv C i y)) := by
  rw [derTw_apply, twistInv_mk, der_mk]

/-- The operator `E_i` does not raise the length of the second factor. -/
theorem eOp_mem_lowSpan (ζ : X) (i : I) {m : ℕ}
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C} (ht : t ∈ lowSpan C m) :
    eOp C h ζ i t ∈ lowSpan C m := by
  unfold lowSpan at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a, u, hu, rfl⟩ := ht
    rw [eOp_tmul, derTw_mk]
    refine add_mem (Submodule.subset_span ⟨_, u, hu, rfl⟩) (Submodule.smul_mem _ _ ?_)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have h1 : LusztigFree.word u ∈ LusztigFree.lengthLT I (m' + 1) :=
      Submodule.subset_span ⟨u, hu, rfl⟩
    exact tmul_mk_mem_lowSpan C _ (LusztigFree.lengthLT_mono (Nat.le_succ m')
      (LusztigFree.der_mem_lengthLT C i (LusztigFree.twistInv_mem_lengthLT C i h1)))
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-- The operator of `x⁺`, for `x` in the free algebra on the `θ_i`, does not raise the length
of the second factor. -/
theorem rep_lift_pos_mem_lowSpan (ζ : X) (x : FreeAlgebra (RatFunc ℚ) I) {m : ℕ}
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C} (ht : t ∈ lowSpan C m) :
    rep C h ζ (FreeAlgebra.lift (RatFunc ℚ)
      (fun i => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) x) t ∈ lowSpan C m := by
  induction x using LusztigFree.induction_word with
  | hw w =>
    induction w with
    | nil =>
      rw [LusztigFree.word_nil, map_one, map_one, Module.End.one_apply]
      exact ht
    | cons i w ih =>
      rw [LusztigFree.word_cons, map_mul, FreeAlgebra.lift_ι_apply, map_mul,
        Module.End.mul_apply, rep_ι_one]
      exact eOp_mem_lowSpan C h ζ i ih
  | hadd x y hx hy =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact add_mem hx hy
  | hsmul c x hx =>
    rw [map_smul, map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ c hx

/-- `x⁺ (1 ⊗ y) ≡ x ⊗ y` modulo the tensors whose second factor is shorter than `y`, for `y` a
combination of monomials of length `n`. -/
theorem rep_lift_pos_tmul_sub_mem (ζ : X) (x : FreeAlgebra (RatFunc ℚ) I) {n : ℕ}
    {y : FreeAlgebra (RatFunc ℚ) I}
    (hy : y ∈ Submodule.span (RatFunc ℚ)
      {a | ∃ w : List I, w.length = n ∧ a = LusztigFree.word w}) :
    rep C h ζ (FreeAlgebra.lift (RatFunc ℚ)
        (fun i => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) x)
        ((1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] mk C y) - mk C x ⊗ₜ[RatFunc ℚ] mk C y ∈
      lowSpan C n := by
  have hy' : y ∈ LusztigFree.lengthLT I (n + 1) := by
    unfold LusztigFree.lengthLT
    refine Submodule.span_mono ?_ hy
    rintro _ ⟨w, hw, ha⟩
    exact ⟨w, by omega, ha⟩
  induction x using LusztigFree.induction_word with
  | hw w =>
    induction w with
    | nil =>
      rw [LusztigFree.word_nil, map_one, map_one, Module.End.one_apply, map_one, sub_self]
      exact zero_mem _
    | cons i w ih =>
      rw [LusztigFree.word_cons, map_mul, FreeAlgebra.lift_ι_apply, map_mul,
        Module.End.mul_apply, rep_ι_one, map_mul, mk_ι]
      have h1 := eOp_mem_lowSpan C h ζ i ih
      rw [map_sub, eOp_tmul, derTw_mk] at h1
      have h2 : coeffE C h ζ i • (twist C i (mk C (LusztigFree.word w)) ⊗ₜ[RatFunc ℚ]
          mk C (LusztigFree.der C i (LusztigFree.twistInv C i y))) ∈ lowSpan C n :=
        Submodule.smul_mem _ _ (tmul_mk_mem_lowSpan C _
          (LusztigFree.der_mem_lengthLT C i (LusztigFree.twistInv_mem_lengthLT C i hy')))
      have h3 := add_mem h1 h2
      rwa [sub_add_eq_sub_sub, sub_add_cancel] at h3
  | hadd x x' hx hx' =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, TensorProduct.add_tmul,
      add_sub_add_comm]
    exact add_mem hx hx'
  | hsmul c x hx =>
    rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, ← TensorProduct.smul_tmul',
      ← smul_sub]
    exact Submodule.smul_mem _ c hx

/-- The tensors whose second factor is shorter than `y` are orthogonal to `a ⊗ y`, for `y` a
combination of monomials of length `n`. -/
theorem tensorForm_eq_zero_of_mem_lowSpan (a : LusztigAlgebraB C) {n : ℕ}
    {y : FreeAlgebra (RatFunc ℚ) I}
    (hy : y ∈ Submodule.span (RatFunc ℚ)
      {b | ∃ w : List I, w.length = n ∧ b = LusztigFree.word w})
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C} (ht : t ∈ lowSpan C n) :
    tensorForm C (a ⊗ₜ[RatFunc ℚ] mk C y) t = 0 := by
  unfold lowSpan at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a', u, hu, rfl⟩ := ht
    have h0 : form C (mk C y) (mk C (LusztigFree.word u)) = 0 := by
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨w, hw, rfl⟩ := hy
        refine form_mk_word_eq_zero C w (fun e => ?_) (mk_word_mem_weightSpace C u)
        have e' := congrArg Finsupp.degree e
        rw [LusztigFree.degree_weight, LusztigFree.degree_weight] at e'
        omega
      | zero => rw [map_zero, map_zero, LinearMap.zero_apply]
      | add x y _ _ hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy, add_zero]
      | smul c x _ hx => rw [map_smul, map_smul, LinearMap.smul_apply, hx, smul_zero]
    rw [tensorForm_tmul, h0, mul_zero]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- The leading term of an element of `U̇ 1_ζ` in `f ⊗ f`: if `z - x⁺ y⁻ 1_ζ` is a combination
of products `E_w F_w' 1_ζ` with `w` shorter than `n` and `w'` shorter than `n'`, where `y` is a
combination of monomials of length `n'`, then `z (1 ⊗ 1) - x ⊗ y` is a combination of tensors
`a ⊗ θ_u` with `u` shorter than `n'`. -/
theorem toTensor_sub_tmul_mem_lowSpan (hα : ∀ i j, h i (α j) = C.cartan i j) (ζ : X)
    {n n' : ℕ} {x y : FreeAlgebra (RatFunc ℚ) I}
    (hy : y ∈ Submodule.span (RatFunc ℚ)
      {a | ∃ w : List I, w.length = n' ∧ a = LusztigFree.word w})
    {z : From C α h (RatFunc ℚ) indeterminate ζ}
    (hz : z - mkFrom C α h (RatFunc ℚ) indeterminate ζ
        (FreeAlgebra.lift (RatFunc ℚ) (fun i => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) x *
          FreeAlgebra.lift (RatFunc ℚ) (fun i => FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i)) y) ∈
      Submodule.span (RatFunc ℚ) {z' | ∃ w w' : List I, w.length < n ∧ w'.length < n' ∧
        z' = mkFrom C α h (RatFunc ℚ) indeterminate ζ
          (FreeAlgebra.lift (RatFunc ℚ) (fun i => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i))
              (LusztigFree.word w) *
            FreeAlgebra.lift (RatFunc ℚ) (fun i => FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i))
              (LusztigFree.word w'))}) :
    toTensor C α h hα ζ z - mk C x ⊗ₜ[RatFunc ℚ] mk C y ∈ lowSpan C n' := by
  have key : ∀ x' y' : FreeAlgebra (RatFunc ℚ) I,
      toTensor C α h hα ζ (mkFrom C α h (RatFunc ℚ) indeterminate ζ
        (FreeAlgebra.lift (RatFunc ℚ) (fun i => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) x' *
          FreeAlgebra.lift (RatFunc ℚ) (fun i => FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i)) y')) =
      rep C h ζ (FreeAlgebra.lift (RatFunc ℚ)
        (fun i => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) x')
        ((1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] mk C y') := by
    intro x' y'
    rw [toTensor_mkFrom, map_mul, Module.End.mul_apply, rep_lift_neg_vac]
  have h0 : ∀ d ∈ Submodule.span (RatFunc ℚ) {z' | ∃ w w' : List I, w.length < n ∧
      w'.length < n' ∧ z' = mkFrom C α h (RatFunc ℚ) indeterminate ζ
        (FreeAlgebra.lift (RatFunc ℚ) (fun i => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i))
            (LusztigFree.word w) *
          FreeAlgebra.lift (RatFunc ℚ) (fun i => FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i))
            (LusztigFree.word w'))}, toTensor C α h hα ζ d ∈ lowSpan C n' := by
    intro d hd
    induction hd using Submodule.span_induction with
    | mem z' hz' =>
      obtain ⟨w, w', -, hw', rfl⟩ := hz'
      rw [key]
      exact rep_lift_pos_mem_lowSpan C h ζ _ (Submodule.subset_span ⟨1, w', hw', rfl⟩)
    | zero =>
      rw [map_zero]
      exact zero_mem _
    | add a b _ _ ha hb =>
      rw [map_add]
      exact add_mem ha hb
    | smul c a _ ha =>
      rw [map_smul]
      exact Submodule.smul_mem _ c ha
  have h1 := h0 _ hz
  rw [map_sub, key] at h1
  have h2 := add_mem h1 (rep_lift_pos_tmul_sub_mem C h ζ x hy)
  rwa [sub_add_sub_cancel] at h2

/-- The element `-1_ζ` is not congruent to `x⁺ y⁻ 1_ζ` modulo the products `E_w F_w' 1_ζ` with
`w` shorter than `n` and `w'` shorter than `n'`, when `y` is a combination of monomials of
length `n'`, `(x, x) ≠ 0`, `(y, y) ≠ 0` and `(1, x) (1, y) ≠ -1`: for `n' > 0` the tensor
`x ⊗ y` would be orthogonal to itself, and for `n' = 0` it would be `-(1 ⊗ 1)`. -/
theorem neg_one_sub_not_mem_span (hα : ∀ i j, h i (α j) = C.cartan i j) (ζ : X)
    {n n' : ℕ} {x y : FreeAlgebra (RatFunc ℚ) I}
    (hy : y ∈ Submodule.span (RatFunc ℚ)
      {a | ∃ w : List I, w.length = n' ∧ a = LusztigFree.word w})
    (hx0 : form C (mk C x) (mk C x) ≠ 0) (hy0 : form C (mk C y) (mk C y) ≠ 0)
    (hxy : form C 1 (mk C x) * form C 1 (mk C y) ≠ -1) :
    -mkFrom C α h (RatFunc ℚ) indeterminate ζ 1 - mkFrom C α h (RatFunc ℚ) indeterminate ζ
        (FreeAlgebra.lift (RatFunc ℚ) (fun i => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) x *
          FreeAlgebra.lift (RatFunc ℚ) (fun i => FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i)) y) ∉
      Submodule.span (RatFunc ℚ) {z' | ∃ w w' : List I, w.length < n ∧ w'.length < n' ∧
        z' = mkFrom C α h (RatFunc ℚ) indeterminate ζ
          (FreeAlgebra.lift (RatFunc ℚ) (fun i => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i))
              (LusztigFree.word w) *
            FreeAlgebra.lift (RatFunc ℚ) (fun i => FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i))
              (LusztigFree.word w'))} := by
  intro hspan
  have h1 := toTensor_sub_tmul_mem_lowSpan C α h hα ζ hy hspan
  rw [map_neg, toTensor_mkFrom, map_one, Module.End.one_apply, vac] at h1
  rcases Nat.eq_zero_or_pos n' with rfl | hn'
  · rw [lowSpan_zero, Submodule.mem_bot, sub_eq_zero] at h1
    have h3 := congrArg (tensorForm C ((1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] 1)) h1
    rw [map_neg, tensorForm_tmul, tensorForm_tmul, form_one_one, mul_one] at h3
    exact hxy h3.symm
  · have h3 : (1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] (1 : LusztigAlgebraB C) ∈ lowSpan C n' :=
      Submodule.subset_span ⟨1, [], hn', by rw [LusztigFree.word_nil, map_one]⟩
    have h4 : mk C x ⊗ₜ[RatFunc ℚ] mk C y ∈ lowSpan C n' := by
      have h5 := sub_mem (neg_mem h3) h1
      rwa [sub_sub_cancel] at h5
    have h5 := tensorForm_eq_zero_of_mem_lowSpan C (mk C x) hy h4
    rw [tensorForm_tmul] at h5
    rcases mul_eq_zero.mp h5 with e | e
    · exact hx0 e
    · exact hy0 e

/-- `q⁻¹ 1_ζ ≠ q 1_ζ` in `U̇ 1_ζ`: the two sides act on `1 ⊗ 1` by different scalars. -/
theorem inv_smul_mkFrom_one_ne (hα : ∀ i j, h i (α j) = C.cartan i j) (ζ : X) :
    (RatFunc.X : RatFunc ℚ)⁻¹ • mkFrom C α h (RatFunc ℚ) indeterminate ζ 1 ≠
      (RatFunc.X : RatFunc ℚ) • mkFrom C α h (RatFunc ℚ) indeterminate ζ 1 := by
  intro e
  have h1 := congrArg (fun z => tensorForm C ((1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] 1)
    (toTensor C α h hα ζ z)) e
  simp only [map_smul, toTensor_mkFrom, map_one, Module.End.one_apply, vac, tensorForm_tmul,
    form_one_one, mul_one, smul_eq_mul] at h1
  have h2 : (RatFunc.X : RatFunc ℚ) * RatFunc.X = 1 := by
    nth_rewrite 1 [← h1]
    exact inv_mul_cancel₀ RatFunc.X_ne_zero
  have h3 := congrArg RatFunc.intDegree h2
  rw [RatFunc.intDegree_mul RatFunc.X_ne_zero RatFunc.X_ne_zero, RatFunc.intDegree_X,
    RatFunc.intDegree_one] at h3
  norm_num at h3

end TensorRep

end Udot

end QuantumGroup
