/-
Lusztig's free algebra `'f` and the space of words: a dictionary.
-/
import Canon.Lemmas.QuantumGroup.LusztigForm
import Canon.Lemmas.QuantumGroup.Reducibility.Words
import Canon.Lemmas.QuantumGroup.Reducibility.Commutation

/-!
# Lusztig's free algebra and the space of words

The free algebra `'f` on generators `θ_i` over `ℚ(q)` has the monomials as a basis, so it is the
space `List I →₀ ℚ(q)` of finitely supported functions on words.  Under this identification
Lusztig's maps `_i r`, `r_i` and his form on `'f` (`QuantumGroup.LusztigFree.der`, `derRight`,
`form`, written with `q = v⁻¹`) are the skew derivations `Words.derL`, `Words.derR` and, up to a
power of `q` on each weight space, the form `Words.form`, all taken at the parameter `v = q⁻¹`.
-/

namespace QuantumGroup

open FreeAlgebra

namespace LusztigFree

variable {I : Type*} (C : CartanDatum I)

/-- The coordinates of an element of the free algebra `'f` in the basis of the monomials, as a
finitely supported function on words. -/
noncomputable def toWords :
    FreeAlgebra (RatFunc ℚ) I ≃ₗ[RatFunc ℚ] (List I →₀ RatFunc ℚ) :=
  (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).repr ≪≫ₗ Finsupp.domLCongr FreeMonoid.toList

/-- The coordinates of a monomial. -/
@[simp]
theorem toWords_word (w : List I) : toWords (word w) = Finsupp.single w 1 := by
  have h := basisFreeMonoid_eq_word (FreeMonoid.ofList w)
  rw [FreeMonoid.toList_ofList] at h
  rw [toWords, ← h, LinearEquiv.trans_apply, Module.Basis.repr_self, Finsupp.domLCongr_single,
    FreeMonoid.toList_ofList]

/-- Left multiplication by a generator is left multiplication by a letter. -/
theorem toWords_ι_mul (j : I) (a : FreeAlgebra (RatFunc ℚ) I) :
    toWords (ι (RatFunc ℚ) j * a) = Words.consL j (toWords a) := by
  induction a using induction_word with
  | hw w => rw [← word_cons, toWords_word, toWords_word, Words.consL_single]
  | hadd x y hx hy => rw [mul_add, map_add, hx, hy, map_add, map_add]
  | hsmul c x hx => rw [mul_smul_comm, map_smul, hx, map_smul, map_smul]

/-- Evaluation of words at a family of elements of an algebra is the algebra map of the free
algebra. -/
theorem eval_toWords {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A] (a : I → A)
    (x : FreeAlgebra (RatFunc ℚ) I) :
    Words.eval a (toWords x) = FreeAlgebra.lift (RatFunc ℚ) a x := by
  induction x using induction_word with
  | hw w =>
    rw [toWords_word, Words.eval_single, one_smul, word, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [Function.comp_apply, FreeAlgebra.lift_ι_apply]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | hsmul c x hx => rw [map_smul, map_smul, hx, map_smul]

/-- The parameter `v = q⁻¹` of Lusztig, as a unit of `ℚ(q)`. -/
noncomputable abbrev vParameter : (RatFunc ℚ)ˣ :=
  (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹

/-- Integer powers of `v = q⁻¹`. -/
theorem val_vParameter_zpow (n : ℤ) :
    ((vParameter ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) = (RatFunc.X : RatFunc ℚ) ^ (-n) := by
  rw [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_zpow']

/-- The twist `τ_i` of `'f` is the twist of words at `v = q⁻¹`. -/
theorem toWords_twist (i : I) (a : FreeAlgebra (RatFunc ℚ) I) :
    toWords (twist C i a) = Words.twist vParameter C i (toWords a) := by
  induction a using induction_word with
  | hw w =>
    induction w with
    | nil =>
      rw [word_nil, map_one, ← word_nil, toWords_word, Words.twist_single, Words.pair_nil,
        zpow_zero, Units.val_one, one_smul]
    | cons j w ih =>
      rw [word_cons, map_mul, twist_ι, smul_mul_assoc, map_smul, toWords_ι_mul, ih,
        toWords_ι_mul, Words.twist_consL, val_vParameter_zpow]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | hsmul c x hx => rw [map_smul, map_smul, hx, map_smul, map_smul]

variable [DecidableEq I]

/-- Lusztig's `_i r` on a monomial is the skew derivation `derL i` of words at `v = q⁻¹`. -/
theorem toWords_derWord (i : I) (w : List I) :
    toWords (derWord C i w) = Words.derLWord vParameter C i w := by
  induction w with
  | nil => simp [derWord, Words.derLWord]
  | cons j w ih =>
    rw [derWord, Words.derLWord, map_add, map_smul, toWords_ι_mul, ih, val_vParameter_zpow]
    by_cases h : j = i
    · rw [if_pos h, if_pos h, toWords_word]
    · rw [if_neg h, if_neg h, map_zero]

/-- Lusztig's `_i r` on `'f` is the skew derivation `derL i` of words at `v = q⁻¹`. -/
theorem toWords_der (i : I) (a : FreeAlgebra (RatFunc ℚ) I) :
    toWords (der C i a) = Words.derL vParameter C i (toWords a) := by
  induction a using induction_word with
  | hw w => rw [der_word, toWords_derWord, toWords_word, Words.derL_single, one_smul]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | hsmul c x hx => rw [map_smul, map_smul, hx, map_smul, map_smul]

/-- Lusztig's `r_i` on a monomial is the skew derivation `derR i` of words at `v = q⁻¹`. -/
theorem toWords_derRightWord (i : I) (w : List I) :
    toWords (derRightWord C i w) = Words.derRWord vParameter C i w := by
  induction w with
  | nil => simp [derRightWord, Words.derRWord]
  | cons j w ih =>
    rw [derRightWord, Words.derRWord, map_add, toWords_ι_mul, ih]
    by_cases h : j = i
    · rw [if_pos h, if_pos h, toWords_twist, toWords_word, Words.twist_single]
    · rw [if_neg h, if_neg h, map_zero]

/-- Lusztig's `r_i` on `'f` is the skew derivation `derR i` of words at `v = q⁻¹`. -/
theorem toWords_derRight (i : I) (a : FreeAlgebra (RatFunc ℚ) I) :
    toWords (derRight C i a) = Words.derR vParameter C i (toWords a) := by
  induction a using induction_word with
  | hw w => rw [derRight_word, toWords_derRightWord, toWords_word, Words.derR_single, one_smul]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | hsmul c x hx => rw [map_smul, map_smul, hx, map_smul, map_smul]

/-! ### The forms -/

/-- The scalar `q ^ (-(d_{i₁} + ⋯ + d_{iₙ}))` attached to a word `[i₁, …, iₙ]`: the ratio of
Lusztig's normalisation `(θ_i, θ_i) = (1 - q_i²)⁻¹` to the normalisation
`(θ_i, θ_i) = (v_i - v_i⁻¹)⁻¹`, `v = q⁻¹`, of the form on words. -/
noncomputable def wordScale (w : List I) : RatFunc ℚ :=
  (RatFunc.X : RatFunc ℚ) ^ (-((w.map fun i => (C.d i : ℤ)).sum))

omit [DecidableEq I] in
theorem wordScale_nil : wordScale C ([] : List I) = 1 := by
  rw [wordScale, List.map_nil, List.sum_nil, neg_zero, zpow_zero]

omit [DecidableEq I] in
theorem wordScale_cons (i : I) (w : List I) :
    wordScale C (i :: w) = (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ)) * wordScale C w := by
  rw [wordScale, wordScale, List.map_cons, List.sum_cons, neg_add, zpow_add₀ RatFunc.X_ne_zero]

omit [DecidableEq I] in
theorem wordScale_ne_zero (w : List I) : wordScale C w ≠ 0 :=
  zpow_ne_zero _ RatFunc.X_ne_zero

omit [DecidableEq I] in
/-- The scalar of a word depends only on the multiset of its letters. -/
theorem wordScale_eq_of_coe_eq {w w' : List I} (h : (w : Multiset I) = (w' : Multiset I)) :
    wordScale C w = wordScale C w' := by
  have h1 : ((w.map fun i => (C.d i : ℤ)).sum) = ((w'.map fun i => (C.d i : ℤ)).sum) := by
    rw [← Multiset.sum_coe, ← Multiset.sum_coe, ← Multiset.map_coe, ← Multiset.map_coe, h]
  rw [wordScale, wordScale, h1]

omit [DecidableEq I] in
/-- Lusztig's constant `(1 - q_i²)⁻¹` is `q_i⁻¹` times the constant `(v_i - v_i⁻¹)⁻¹` of the form
on words at `v = q⁻¹`. -/
theorem inv_one_sub_eq_mul_cst (i : I) :
    (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ =
      (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ)) * Words.cst vParameter C i := by
  have hw : (RatFunc.X : RatFunc ℚ) ^ C.d i ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have e1 : ((vParameter ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ := by
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow]
  rw [Words.cst, Units.val_inv_eq_inv_val, e1, inv_inv, zpow_neg, zpow_natCast, ← mul_inv]
  congr 1
  rw [mul_sub, mul_inv_cancel₀ hw, pow_two]

omit [DecidableEq I] in
/-- The constant term of an element of `'f` is its coefficient of the empty word. -/
theorem algebraMapInv_eq_toWords_nil (b : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.algebraMapInv b = toWords b [] := by
  induction b using induction_word with
  | hw w =>
    cases w with
    | nil => rw [word_nil, map_one, ← word_nil, toWords_word, Finsupp.single_eq_same]
    | cons j w =>
      rw [word_cons, algebraMapInv_ι_mul, ← word_cons, toWords_word,
        Finsupp.single_eq_of_ne (by simp)]
  | hadd x y hx hy => rw [map_add, map_add, Finsupp.add_apply, hx, hy]
  | hsmul c x hx => rw [map_smul, map_smul, Finsupp.smul_apply, hx]

/-- Lusztig's form against a monomial is the form on words at `v = q⁻¹` against the same word,
up to the scalar of the word. -/
theorem formWord_eq (w : List I) (b : FreeAlgebra (RatFunc ℚ) I) :
    formWord C w b = wordScale C w * Words.formWord vParameter C w (toWords b) := by
  induction w generalizing b with
  | nil =>
    rw [formWord, Words.formWord, wordScale_nil, one_mul, AlgHom.toLinearMap_apply,
      algebraMapInv_eq_toWords_nil, Finsupp.lapply_apply]
  | cons i w ih =>
    rw [formWord, Words.formWord, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, ih, toWords_der, wordScale_cons,
      inv_one_sub_eq_mul_cst, smul_eq_mul, smul_eq_mul]
    ring

/-- The diagonal scaling of the space of words by the scalars of the words. -/
noncomputable def scaleWords :
    (List I →₀ RatFunc ℚ) →ₗ[RatFunc ℚ] (List I →₀ RatFunc ℚ) :=
  Finsupp.linearCombination (RatFunc ℚ) fun w => Finsupp.single w (wordScale C w)

omit [DecidableEq I] in
@[simp]
theorem scaleWords_single (w : List I) (c : RatFunc ℚ) :
    scaleWords C (Finsupp.single w c) = Finsupp.single w (c * wordScale C w) := by
  rw [scaleWords, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

/-- The inverse of the diagonal scaling. -/
noncomputable def scaleWordsInv :
    (List I →₀ RatFunc ℚ) →ₗ[RatFunc ℚ] (List I →₀ RatFunc ℚ) :=
  Finsupp.linearCombination (RatFunc ℚ) fun w => Finsupp.single w (wordScale C w)⁻¹

omit [DecidableEq I] in
@[simp]
theorem scaleWordsInv_single (w : List I) (c : RatFunc ℚ) :
    scaleWordsInv C (Finsupp.single w c) = Finsupp.single w (c * (wordScale C w)⁻¹) := by
  rw [scaleWordsInv, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

omit [DecidableEq I] in
theorem scaleWords_scaleWordsInv (y : List I →₀ RatFunc ℚ) :
    scaleWords C (scaleWordsInv C y) = y := by
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single w c =>
    rw [scaleWordsInv_single, scaleWords_single, mul_assoc,
      inv_mul_cancel₀ (wordScale_ne_zero C w), mul_one]

/-- Lusztig's form on `'f` is the form on words at `v = q⁻¹`, with the first argument scaled. -/
theorem form_eq (a b : FreeAlgebra (RatFunc ℚ) I) :
    form C a b = Words.form vParameter C (scaleWords C (toWords a)) (toWords b) := by
  induction a using induction_word with
  | hw w =>
    rw [form_word, formWord_eq, toWords_word, scaleWords_single, one_mul, Words.form_single]
  | hadd x y hx hy =>
    rw [map_add, LinearMap.add_apply, hx, hy, map_add, map_add, map_add, LinearMap.add_apply]
  | hsmul c x hx =>
    rw [map_smul, LinearMap.smul_apply, hx, map_smul, map_smul, map_smul, LinearMap.smul_apply]

/-- The diagonal scaling is self-adjoint for the form on words: the form pairs words with the
same letters only. -/
theorem form_scaleWords (x y : List I →₀ RatFunc ℚ) :
    Words.form vParameter C (scaleWords C x) y = Words.form vParameter C x (scaleWords C y) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  | add x x' hx hx' =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hx']
  | single w c =>
    induction y using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add y y' hy hy' => rw [map_add, map_add, map_add, hy, hy']
    | single w' c' =>
      rw [scaleWords_single, scaleWords_single]
      by_cases h : (w : Multiset I) = (w' : Multiset I)
      · have e1 : Finsupp.single w (c * wordScale C w) =
            wordScale C w • Finsupp.single w c := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_comm]
        have e2 : Finsupp.single w' (c' * wordScale C w') =
            wordScale C w • Finsupp.single w' c' := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_comm, wordScale_eq_of_coe_eq C h]
        rw [e1, e2, map_smul, map_smul, LinearMap.smul_apply]
      · rw [Words.form_eq_zero_of_wt_ne vParameter C (Words.single_mem_wt w _)
          (Words.single_mem_wt w' _) h,
          Words.form_eq_zero_of_wt_ne vParameter C (Words.single_mem_wt w _)
            (Words.single_mem_wt w' _) h]

/-- The radical of Lusztig's form on `'f` is the radical of the form on words at `v = q⁻¹`: an
element of `'f` is orthogonal to all of `'f` exactly when its coordinates lie in the radical of
the form on words. -/
theorem forall_form_eq_zero_iff (a : FreeAlgebra (RatFunc ℚ) I) :
    (∀ y, form C a y = 0) ↔ toWords a ∈ Words.radical vParameter C := by
  rw [Words.mem_radical]
  constructor
  · intro h y
    have h1 := h (toWords.symm (scaleWordsInv C y))
    rw [form_eq, form_scaleWords, LinearEquiv.apply_symm_apply, scaleWords_scaleWordsInv] at h1
    exact h1
  · intro h b
    rw [form_eq, form_scaleWords]
    exact h _

end LusztigFree

end QuantumGroup
