/-
Lusztig's form and comultiplication on the monomials of the free algebra.
-/
import Canon.Lemmas.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.LusztigComul
import Canon.Lemmas.QuantumMatrix.Transpose
import Canon.QuantumGroup.LusztigComul

/-!
# Lusztig's form and comultiplication on monomials

Closed formulas for the skew derivation `_i r`, for Lusztig's form and for the comultiplication
`r` on the monomials `θ_{i₁} ⋯ θ_{iₘ}` of the free algebra `'f` of a Cartan datum, and for their
images in Lusztig's algebra `f`.  A word is given by the family `i : Fin m → I` of its letters.

* `QuantumGroup.LusztigFree.der_word_ofFn`: `_i r` of a monomial is the sum over the positions of
  the letter `i` of the monomial without that letter, with the power of `q` of the letters
  before it.
* `QuantumGroup.LusztigFree.form_word_ofFn`: the form of two monomials of the same length is
  `∏ₐ (1 - q_{iₐ}²)⁻¹ ∑_σ q ^ (-∑_{a < b, σ b < σ a} iₐ · i_b)`, the sum over the permutations `σ`
  of the positions with `j (σ a) = i a`; monomials of different lengths are orthogonal
  (`form_word_eq_zero_of_length_ne`).
* `QuantumGroup.LusztigFree.comul_word_ofFn`: `r` of a monomial is
  `∑_s q ^ (-∑_{a < b, a ∉ s, b ∈ s} iₐ · i_b) θ_{i|s} ⊗ θ_{i|sᶜ}`, the sum over the subsets `s` of
  the positions, given by their indicator functions `Fin m → Bool`.
* `QuantumGroup.LusztigAlgebraB.form_mk_word_ofFn`, `comul_mk_word_ofFn`: the same in `f`.
-/

namespace QuantumGroup

namespace LusztigFree

open FreeAlgebra
open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I)

/-! ### The skew derivation on monomials -/

open Classical in
/-- `_i r` of a monomial: the sum, over the positions `k` of the letter `i₀`, of the monomial
with that letter removed, times `q` to minus the pairing of `i₀` with the letters before `k`. -/
theorem der_word_ofFn (i₀ : I) {n : ℕ} (j : Fin (n + 1) → I) :
    der C i₀ (word (List.ofFn j)) = ∑ k : Fin (n + 1), if j k = i₀ then
      ((RatFunc.X : RatFunc ℚ) ^ (-∑ c : Fin (n + 1), if c < k then C.pairing i₀ (j c) else 0)) •
        word (List.ofFn (j ∘ k.succAbove)) else 0 := by
  induction n with
  | zero =>
    rw [List.ofFn_succ, word_cons, der_ι_mul, Fin.sum_univ_one]
    simp [word_nil]
  | succ n ih =>
    rw [List.ofFn_succ, word_cons, der_ι_mul, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · simp [Function.comp_def]
    · rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with h
      · have hexp : -C.pairing i₀ (j 0) +
            -∑ c : Fin (n + 1), (if c < k then C.pairing i₀ (j c.succ) else 0) =
            -∑ c : Fin (n + 2), if c < k.succ then C.pairing i₀ (j c) else 0 := by
          conv_rhs => rw [Fin.sum_univ_succ]
          simp only [Fin.succ_pos, if_true, Fin.succ_lt_succ_iff, neg_add]
        rw [mul_smul_comm, smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, hexp, ← word_cons]
        congr 2
        conv_rhs => rw [List.ofFn_succ]
        simp [Function.comp_def]
      · simp

/-! ### The form on monomials -/

/-- The exponent of a permutation `σ` of the positions of a word `i`: the sum of the pairings
`i_a · i_b` over the inversions `a < b`, `σ b < σ a` of `σ`. -/
def invPairing {m : ℕ} (i : Fin m → I) (σ : Equiv.Perm (Fin m)) : ℤ :=
  ∑ a : Fin m, ∑ b : Fin m, if a < b ∧ σ b < σ a then C.pairing (i a) (i b) else 0

/-- The exponent of the identity permutation is zero. -/
theorem invPairing_one {m : ℕ} (i : Fin m → I) : invPairing C i 1 = 0 := by
  unfold invPairing
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => if_neg ?_
  rintro ⟨h1, h2⟩
  exact lt_asymm h1 h2

/-- The exponent of the permutation `permSucc k σ'`, which sends `0` to `k` and `a + 1` to
`k.succAbove (σ' a)`: the exponent of `σ'` on the tail of the word, plus the pairings of the
first letter with the letters that `σ'` sends below `k`. -/
theorem invPairing_permSucc {n : ℕ} (i : Fin (n + 1) → I) (k : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) :
    invPairing C i (permSucc k σ) =
      (∑ b : Fin n, if (σ b).castSucc < k then C.pairing (i 0) (i b.succ) else 0) +
        invPairing C (i ∘ Fin.succ) σ := by
  unfold invPairing
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp only [lt_self_iff_false, false_and, if_false, zero_add, permSucc_zero,
      permSucc_succ, Fin.succ_pos, true_and, Fin.succAbove_lt_iff_castSucc_lt]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_succ]
    simp only [Fin.not_lt_zero, false_and, if_false, zero_add, permSucc_succ,
      Fin.succ_lt_succ_iff, Fin.succAbove_lt_succAbove_iff, Function.comp_apply]

/-- A sum over the positions before `k` is a sum over the positions that a permutation of the
other positions sends before `k`. -/
theorem sum_lt_eq_sum_castSucc_lt {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (f : Fin (n + 1) → ℤ) :
    (∑ c : Fin (n + 1), if c < k then f c else 0) =
      ∑ b : Fin n, if (σ b).castSucc < k then f (k.succAbove (σ b)) else 0 := by
  rw [Fin.sum_univ_succAbove _ k, if_neg (lt_irrefl k), zero_add, ← Equiv.sum_comp σ]
  simp only [Fin.succAbove_lt_iff_castSucc_lt]

open Classical in
/-- **Lusztig's form on monomials.**  The value of the form on two monomials of the same length
is the sum, over the permutations `σ` of the positions that carry the first word to the second,
of `q` to minus the sum of the pairings `i_a · i_b` over the inversions of `σ`, times the product
of the constants `(1 - q_i²)⁻¹` of the letters. -/
theorem form_word_ofFn {m : ℕ} (i j : Fin m → I) :
    form C (word (List.ofFn i)) (word (List.ofFn j)) =
      (∏ a, (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d (i a)) ^ 2)⁻¹) *
        ∑ σ : Equiv.Perm (Fin m), if ∀ a, j (σ a) = i a then
          (RatFunc.X : RatFunc ℚ) ^ (-invPairing C i σ) else 0 := by
  induction m with
  | zero => simp [word_nil, invPairing]
  | succ n ih =>
    rw [List.ofFn_succ, word_cons, form_ι_mul, der_word_ofFn, map_sum, Fin.prod_univ_succ,
      mul_assoc]
    congr 1
    rw [← (Equiv.ofBijective _ (permSucc_bijective (n := n))).sum_comp, Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Equiv.ofBijective_apply]
    by_cases hk : j k = i 0
    · rw [if_pos hk, map_smul, ih, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hcond : (∀ a, j (permSucc k σ a) = i a) ↔
          ∀ a, (j ∘ k.succAbove) (σ a) = (fun a => i a.succ) a := by
        rw [Fin.forall_fin_succ]
        simp only [permSucc_zero, permSucc_succ, hk, true_and, Function.comp_apply]
      by_cases hσ : ∀ a, (j ∘ k.succAbove) (σ a) = (fun a => i a.succ) a
      · rw [if_pos hσ, if_pos (hcond.mpr hσ), invPairing_permSucc,
          sum_lt_eq_sum_castSucc_lt k σ, neg_add, zpow_add₀ RatFunc.X_ne_zero]
        have : ∀ b, C.pairing (i 0) (j (k.succAbove (σ b))) = C.pairing (i 0) (i b.succ) :=
          fun b => congrArg (C.pairing (i 0)) (hσ b)
        simp only [this]
        rw [show (fun a : Fin n => i a.succ) = i ∘ Fin.succ from rfl]
        ring
      · rw [if_neg hσ, if_neg (fun h => hσ (hcond.mp h))]
        simp
    · rw [if_neg hk, map_zero]
      symm
      rw [mul_eq_zero]
      right
      exact Finset.sum_eq_zero fun σ _ => if_neg fun h => hk (by
        have := h 0
        rwa [permSucc_zero] at this)

/-- Monomials of different lengths are orthogonal for Lusztig's form. -/
theorem form_word_eq_zero_of_length_ne :
    ∀ u v : List I, u.length ≠ v.length → form C (word u) (word v) = 0
  | [], [], h => absurd rfl h
  | [], j :: v, _ => by rw [word_nil, form_one, word_cons, algebraMapInv_ι_mul]
  | i :: u, [], _ => by rw [word_cons, form_ι_mul, word_nil, der_one, map_zero, mul_zero]
  | i :: u, j :: v, h => by
    classical
    have hder := der_word_ofFn C i (n := v.length) (j :: v).get
    rw [List.ofFn_get] at hder
    rw [word_cons, form_ι_mul, hder, map_sum]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
    split_ifs
    · rw [map_smul, form_word_eq_zero_of_length_ne u _ (by
        rw [List.length_ofFn]
        simpa using h), smul_zero]
    · rw [map_zero]

/-! ### The comultiplication on monomials -/

/-- `τ_i` multiplies the monomial of a word by `q` to minus the sum of the pairings of `i` with
the letters of the word. -/
theorem twist_word_eq_smul (i : I) (w : List I) :
    twist C i (word w) =
      ((RatFunc.X : RatFunc ℚ) ^ (-(w.map (C.pairing i)).sum)) • word w := by
  induction w with
  | nil => simp [word_nil]
  | cons j w ih =>
    rw [word_cons, map_mul, ih, twist_ι, smul_mul_smul_comm, ← zpow_add₀ RatFunc.X_ne_zero,
      List.map_cons, List.sum_cons, neg_add]

/-- The subword of the word `i` at the positions where the marking `s` takes the value `b`. -/
def subword {m : ℕ} (i : Fin m → I) (s : Fin m → Bool) (b : Bool) : List I :=
  ((List.finRange m).filter fun a => s a == b).map i

/-- The subword of a word with a first letter marked `b₀`: the first letter is kept exactly when
`b₀ = b`. -/
theorem subword_cons {n : ℕ} (i : Fin (n + 1) → I) (b₀ : Bool) (s : Fin n → Bool) (b : Bool) :
    subword i (Fin.cons b₀ s : Fin (n + 1) → Bool) b =
      (if b₀ = b then [i 0] else []) ++ subword (i ∘ Fin.succ) s b := by
  unfold subword
  rw [List.finRange_succ, List.filter_cons, List.filter_map]
  by_cases h : b₀ = b <;> simp [h, Function.comp_def]

/-- A sum over the letters of a subword is a sum over the marked positions. -/
theorem sum_map_subword {m : ℕ} (i : Fin m → I) (s : Fin m → Bool) (b : Bool) (f : I → ℤ) :
    ((subword i s b).map f).sum = ∑ a, if s a = b then f (i a) else 0 := by
  induction m with
  | zero => simp [subword]
  | succ n ih =>
    obtain ⟨⟨b₀, s'⟩, rfl⟩ := (Fin.consEquiv fun _ => Bool).surjective s
    change ((subword i (Fin.cons b₀ s' : Fin (n + 1) → Bool) b).map f).sum =
      ∑ a, if (Fin.cons b₀ s' : Fin (n + 1) → Bool) a = b then f (i a) else 0
    rw [subword_cons, List.map_append, List.sum_append, ih, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
    congr 1
    split_ifs <;> simp

/-- The exponent of a marking `s` of the positions of a word `i` by booleans: the sum of the
pairings `i_a · i_b` over the pairs of positions `a < b` with `a` marked `false` and `b` marked
`true`. -/
def splitPairing {m : ℕ} (i : Fin m → I) (s : Fin m → Bool) : ℤ :=
  ∑ a : Fin m, ∑ b : Fin m, if a < b ∧ s a = false ∧ s b = true then C.pairing (i a) (i b) else 0

/-- The exponent of a marking whose first position is marked `true`. -/
theorem splitPairing_cons_true {n : ℕ} (i : Fin (n + 1) → I) (s : Fin n → Bool) :
    splitPairing C i (Fin.cons true s : Fin (n + 1) → Bool) =
      splitPairing C (i ∘ Fin.succ) s := by
  unfold splitPairing
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Bool.true_eq_false, false_and, and_false, if_false,
    Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.not_lt_zero, false_and, if_false, zero_add, Fin.succ_lt_succ_iff, Fin.cons_succ,
    Function.comp_apply]

/-- The exponent of a marking whose first position is marked `false`. -/
theorem splitPairing_cons_false {n : ℕ} (i : Fin (n + 1) → I) (s : Fin n → Bool) :
    splitPairing C i (Fin.cons false s : Fin (n + 1) → Bool) =
      (∑ b : Fin n, if s b = true then C.pairing (i 0) (i b.succ) else 0) +
        splitPairing C (i ∘ Fin.succ) s := by
  unfold splitPairing
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp only [lt_self_iff_false, false_and, if_false, zero_add, Fin.succ_pos, Fin.cons_zero,
      Fin.cons_succ, true_and]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_succ]
    simp only [Fin.not_lt_zero, false_and, if_false, zero_add, Fin.succ_lt_succ_iff,
      Fin.cons_succ, Function.comp_apply]

/-- **Lusztig's comultiplication on monomials.**  The value of `r` on a monomial is the sum, over
the markings `s` of its positions by booleans, of the subword marked `true` tensor the subword
marked `false`, times `q` to minus the sum of the pairings `i_a · i_b` over the pairs `a < b`
with `a` marked `false` and `b` marked `true`. -/
theorem comul_word_ofFn {m : ℕ} (i : Fin m → I) :
    comul C (word (List.ofFn i)) = ∑ s : Fin m → Bool,
      ((RatFunc.X : RatFunc ℚ) ^ (-splitPairing C i s)) •
        (word (subword i s true) ⊗ₜ[RatFunc ℚ] word (subword i s false)) := by
  induction m with
  | zero =>
    rw [Fintype.sum_unique]
    simp [word_nil, subword, splitPairing]
  | succ n ih =>
    have hc : ∀ (b₀ : Bool) (s : Fin n → Bool),
        (Fin.consEquiv fun _ => Bool) (b₀, s) = (Fin.cons b₀ s : Fin (n + 1) → Bool) :=
      fun _ _ => rfl
    rw [List.ofFn_succ, word_cons, comul_ι_mul, ih, ← (Fin.consEquiv fun _ => Bool).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, TensorProduct.map_tmul, hc, splitPairing_cons_true,
        subword_cons, subword_cons]
      simp [word_cons, Function.comp_def]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, TensorProduct.map_tmul, hc, splitPairing_cons_false,
        subword_cons, subword_cons, AlgHom.toLinearMap_apply, twist_word_eq_smul,
        sum_map_subword, TensorProduct.smul_tmul', smul_smul, ← zpow_add₀ RatFunc.X_ne_zero]
      simp only [word_cons, Function.comp_def, if_true, List.singleton_append, neg_add,
        add_comm]
      exact (TensorProduct.smul_tmul' _ _ _).symm

end LusztigFree

namespace LusztigAlgebraB

open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I)

open Classical in
/-- **Lusztig's form on monomials of `f`.**  The form of `θ_{i₁} ⋯ θ_{iₘ}` and
`θ_{j₁} ⋯ θ_{jₘ}` is `∏ₐ (1 - q_{iₐ}²)⁻¹` times the sum, over the permutations `σ` of the
positions with `j (σ a) = i a`, of `q` to minus the sum of the pairings `i_a · i_b` over the
inversions of `σ`. -/
theorem form_mk_word_ofFn {m : ℕ} (i j : Fin m → I) :
    form C (mk C (LusztigFree.word (List.ofFn i))) (mk C (LusztigFree.word (List.ofFn j))) =
      (∏ a, (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d (i a)) ^ 2)⁻¹) *
        ∑ σ : Equiv.Perm (Fin m), if ∀ a, j (σ a) = i a then
          (RatFunc.X : RatFunc ℚ) ^ (-LusztigFree.invPairing C i σ) else 0 := by
  rw [form_mk, LusztigFree.form_word_ofFn]

/-- Monomials of different lengths are orthogonal in `f`. -/
theorem form_mk_word_eq_zero_of_length_ne (u v : List I) (h : u.length ≠ v.length) :
    form C (mk C (LusztigFree.word u)) (mk C (LusztigFree.word v)) = 0 := by
  rw [form_mk, LusztigFree.form_word_eq_zero_of_length_ne C u v h]

/-- **Lusztig's comultiplication on monomials of `f`.**  The value of `r` on
`θ_{i₁} ⋯ θ_{iₘ}` is the sum, over the markings `s` of the positions by booleans, of the
submonomial marked `true` tensor the submonomial marked `false`, times `q` to minus the sum of
the pairings `i_a · i_b` over the pairs `a < b` with `a` marked `false` and `b` marked `true`. -/
theorem comul_mk_word_ofFn {m : ℕ} (i : Fin m → I) :
    comul C (mk C (LusztigFree.word (List.ofFn i))) = ∑ s : Fin m → Bool,
      ((RatFunc.X : RatFunc ℚ) ^ (-LusztigFree.splitPairing C i s)) •
        (mk C (LusztigFree.word (LusztigFree.subword i s true)) ⊗ₜ[RatFunc ℚ]
          mk C (LusztigFree.word (LusztigFree.subword i s false))) := by
  have h : comul C (mk C (LusztigFree.word (List.ofFn i))) =
      TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap
        (LusztigFree.comul C (LusztigFree.word (List.ofFn i))) := rfl
  rw [h, LusztigFree.comul_word_ofFn, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply]

end LusztigAlgebraB

end QuantumGroup
