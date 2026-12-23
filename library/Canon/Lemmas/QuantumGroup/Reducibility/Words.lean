/-
Words in the simple roots: skew derivations and the symmetric form, over any field.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.List.Permutation
import Mathlib.Data.Multiset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Canon.QuantumGroup.CartanDatum

/-!
# Words, skew derivations and the symmetric form

Let `C` be a Cartan datum on `I`, `k` a field and `q` a unit of `k`.  The free associative
algebra on letters `θ_i`, `i : I`, has the words in `I` as a basis; in this file it appears as the
space `List I →₀ k` of finitely supported functions on words, with the operators of left and
right multiplication by a letter.  Multiplication of two arbitrary elements is never needed.

We define, for every field and every unit `q` (no genericity is assumed):

* `Words.derL q C i` and `Words.derR q C i`: the two skew derivations attached to the letter `i`
  (Lusztig's `_i r` and `r_i`), with
  `derL i (θ_j x) = δ_ij x + q^(i·j) θ_j derL i x` and
  `derR i (θ_j x) = δ_ij q^(i·|x|) x + θ_j derR i x`;
* `Words.form q C`: the symmetric bilinear form with `(θ_i x, y) = c_i (x, derL i y)`, where
  `c_i = (q_i - q_i⁻¹)⁻¹` and `q_i = q^(d i)`;
* `Words.radical q C`: its radical, stable under the skew derivations;
* `Words.wt ν`: the span of the words whose letters form the multiset `ν`.

The main results are the symmetry of the form, the adjunction of left (right) multiplication by
`θ_i` with `derL i` (`derR i`), the orthogonality of different weights, and the existence of dual
families modulo the radical in each weight (`Words.exists_dual_families`).
-/

namespace QuantumGroup

namespace Words

open Finsupp

section defs

variable {I : Type*} {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

/-- The pairing `(α_i | ν)` of a simple root with the weight of a word `w`: the sum of the
`i · j` over the letters `j` of `w`. -/
def pair (i : I) (w : List I) : ℤ :=
  (w.map (C.pairing i)).sum

/-- The pairing `(α_i | ν)` of a simple root with a multiset `ν` of simple roots. -/
def pairM (i : I) (ν : Multiset I) : ℤ :=
  (ν.map (C.pairing i)).sum

/-- The normalising constant `c_i = (q_i - q_i⁻¹)⁻¹` with `q_i = q ^ (d i)`; it is the
coefficient of `K_i - K_i⁻¹` in the commutator of `E_i` and `F_i`. -/
noncomputable def cst (i : I) : k :=
  (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹

/-- Left multiplication by the letter `j`, as a linear map on the span of all words. -/
noncomputable def consL (j : I) : (List I →₀ k) →ₗ[k] (List I →₀ k) :=
  lmapDomain k k (fun w => j :: w)

/-- Right multiplication by the letter `j`, as a linear map on the span of all words. -/
noncomputable def snocR (j : I) : (List I →₀ k) →ₗ[k] (List I →₀ k) :=
  lmapDomain k k (fun w => w ++ [j])

/-- The twist `τ_i`: it multiplies a word of weight `ν` by `q ^ (α_i | ν)`. -/
noncomputable def twist (i : I) : (List I →₀ k) →ₗ[k] (List I →₀ k) :=
  Finsupp.linearCombination k fun w => ((q ^ pair C i w : kˣ) : k) • single w (1 : k)

/-- The weight space of a multiset `ν` of letters: the span of the words whose letters, with
multiplicities, are those of `ν`. -/
noncomputable def wt (k : Type*) [Field k] (ν : Multiset I) : Submodule k (List I →₀ k) :=
  Submodule.span k ((fun w => single w (1 : k)) '' {w : List I | (w : Multiset I) = ν})

variable [DecidableEq I]

/-- The values on words of the skew derivation `derL i`. -/
noncomputable def derLWord (i : I) : List I → (List I →₀ k)
  | [] => 0
  | j :: w => (if j = i then single w (1 : k) else 0) +
      ((q ^ C.pairing i j : kˣ) : k) • consL j (derLWord i w)

/-- The skew derivation `derL i` (Lusztig's `_i r`): the linear map with `derL i 1 = 0` and
`derL i (θ_j x) = δ_ij x + q ^ (i · j) θ_j (derL i x)`. -/
noncomputable def derL (i : I) : (List I →₀ k) →ₗ[k] (List I →₀ k) :=
  Finsupp.linearCombination k (derLWord q C i)

/-- The values on words of the skew derivation `derR i`. -/
noncomputable def derRWord (i : I) : List I → (List I →₀ k)
  | [] => 0
  | j :: w => (if j = i then ((q ^ pair C i w : kˣ) : k) • single w (1 : k) else 0) +
      consL j (derRWord i w)

/-- The skew derivation `derR i` (Lusztig's `r_i`): the linear map with `derR i 1 = 0` and
`derR i (θ_j x) = δ_ij τ_i x + θ_j (derR i x)`. -/
noncomputable def derR (i : I) : (List I →₀ k) →ₗ[k] (List I →₀ k) :=
  Finsupp.linearCombination k (derRWord q C i)

/-- The functional `y ↦ (w, y)` attached to a word `w`: the coefficient of the empty word for
`w = []`, and `(θ_i x, y) = c_i (x, derL i y)`. -/
noncomputable def formWord : List I → ((List I →₀ k) →ₗ[k] k)
  | [] => lapply []
  | i :: w => cst q C i • (formWord w).comp (derL q C i)

/-- The bilinear form on the span of all words with `(1, 1) = 1` and
`(θ_i x, y) = c_i (x, derL i y)`.  It is symmetric, see `form_symm`. -/
noncomputable def form : (List I →₀ k) →ₗ[k] (List I →₀ k) →ₗ[k] k :=
  Finsupp.linearCombination k (formWord q C)

/-- The radical of the form: the elements `x` with `(x, y) = 0` for all `y`. -/
noncomputable def radical : Submodule k (List I →₀ k) :=
  LinearMap.ker (form q C)


end defs

section basic

variable {I : Type*} {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

variable {q C}

/-- Left multiplication by a letter on a word. -/
@[simp]
theorem consL_single (j : I) (w : List I) (c : k) :
    consL j (single w c) = single (j :: w) c := by
  simp [consL]

/-- Right multiplication by a letter on a word. -/
@[simp]
theorem snocR_single (j : I) (w : List I) (c : k) :
    snocR j (single w c) = single (w ++ [j]) c := by
  simp [snocR]

/-- Left and right multiplication by letters commute. -/
theorem consL_snocR (i j : I) (x : List I →₀ k) :
    consL i (snocR j x) = snocR j (consL i x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c => simp

variable (q C)

/-- The pairing of a simple root with the empty word vanishes. -/
@[simp]
theorem pair_nil (i : I) : pair C i [] = 0 := by
  simp [pair]

/-- The pairing of a simple root with a word is additive in the letters. -/
@[simp]
theorem pair_cons (i j : I) (w : List I) : pair C i (j :: w) = C.pairing i j + pair C i w := by
  simp [pair]

/-- The pairing of a simple root with a word only depends on the multiset of its letters. -/
theorem pair_eq_pairM (i : I) (w : List I) : pair C i w = pairM C i (w : Multiset I) := by
  simp [pair, pairM]

/-- The pairing `i · j` of a Cartan datum is symmetric. -/
theorem pairing_comm (i j : I) : C.pairing i j = C.pairing j i := by
  unfold CartanDatum.pairing
  exact C.symm i j

/-- The twist multiplies a word by a power of `q`. -/
@[simp]
theorem twist_single (i : I) (w : List I) (c : k) :
    twist q C i (single w c) = ((q ^ pair C i w : kˣ) : k) • single w c := by
  simp [twist, mul_comm]

/-- The twist of a left multiple: `τ_i (θ_j x) = q ^ (i · j) θ_j τ_i x`. -/
theorem twist_consL (i j : I) (x : List I →₀ k) :
    twist q C i (consL j x) = ((q ^ C.pairing i j : kˣ) : k) • consL j (twist q C i x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c => simp [zpow_add, mul_assoc]

variable [DecidableEq I]

/-- The skew derivation `derL i` on a word. -/
@[simp]
theorem derL_single (i : I) (w : List I) (c : k) :
    derL q C i (single w c) = c • derLWord q C i w := by
  simp [derL]

/-- The skew derivation `derR i` on a word. -/
@[simp]
theorem derR_single (i : I) (w : List I) (c : k) :
    derR q C i (single w c) = c • derRWord q C i w := by
  simp [derR]

/-- The rule `derL i (θ_j x) = δ_ij x + q ^ (i · j) θ_j (derL i x)`. -/
theorem derL_consL (i j : I) (x : List I →₀ k) :
    derL q C i (consL j x) =
      (if j = i then x else 0) + ((q ^ C.pairing i j : kˣ) : k) • consL j (derL q C i x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]
    split_ifs <;> abel
  | single w c =>
    rw [consL_single, derL_single, derL_single, derLWord]
    split_ifs <;> simp [smul_comm c]

/-- The rule `derR i (θ_j x) = δ_ij τ_i x + θ_j (derR i x)`. -/
theorem derR_consL (i j : I) (x : List I →₀ k) :
    derR q C i (consL j x) = (if j = i then twist q C i x else 0) + consL j (derR q C i x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, map_add, map_add]
    split_ifs <;> abel
  | single w c =>
    rw [consL_single, derR_single, derR_single, derRWord]
    split_ifs <;> simp [mul_comm]

/-- The skew derivation `derL i` commutes with the twist `τ_j` up to the factor `q ^ (j · i)`. -/
theorem derL_twist (i j : I) (x : List I →₀ k) :
    derL q C i (twist q C j x) = ((q ^ C.pairing j i : kˣ) : k) • twist q C j (derL q C i x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c =>
    induction w generalizing c with
    | nil => simp [derLWord]
    | cons l w ih =>
      rw [← consL_single, twist_consL, map_smul, derL_consL, derL_consL, ih]
      by_cases h : l = i
      · subst h
        simp only [if_true, map_add, map_smul, twist_consL, smul_add, smul_smul]
      · simp only [if_neg h, zero_add, map_smul, twist_consL, smul_smul]
        congr 1
        ring

/-- The skew derivations `derL i` and `derR j` commute. -/
theorem derL_derR_comm (i j : I) (x : List I →₀ k) :
    derL q C i (derR q C j x) = derR q C j (derL q C i x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c =>
    induction w generalizing c with
    | nil => simp [derLWord, derRWord]
    | cons l w ih =>
      rw [← consL_single, derR_consL, derL_consL, map_add, derL_consL, ih, map_add, map_smul,
        derR_consL]
      by_cases hj : l = j
      · subst hj
        by_cases hi : l = i
        · subst hi
          simp only [if_true, derL_twist, smul_add]
          abel
        · simp only [if_true, if_neg hi, derL_twist, smul_add, zero_add, map_zero,
            pairing_comm C l i]
      · by_cases hi : l = i
        · subst hi
          simp only [if_true, if_neg hj, zero_add, map_zero]
        · simp only [if_neg hj, if_neg hi, zero_add, map_zero]

end basic


section form

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

omit [DecidableEq I] in
/-- The coefficient of the empty word in a left multiple of a letter vanishes. -/
@[simp]
theorem consL_apply_nil (j : I) (x : List I →₀ k) : consL j x [] = 0 := by
  unfold consL
  rw [lmapDomain_apply]
  exact mapDomain_of_notMem_range _ _ (by simp)

omit [DecidableEq I] in
/-- The twist does not change the coefficient of the empty word. -/
@[simp]
theorem twist_apply_nil (i : I) (x : List I →₀ k) : twist q C i x [] = x [] := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c =>
    cases w with
    | nil => simp
    | cons l w => simp

/-- The skew derivations `derL j` and `derR j` have the same coefficient of the empty word. -/
theorem derL_apply_nil (j : I) (y : List I →₀ k) : derL q C j y [] = derR q C j y [] := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c =>
    cases w with
    | nil => simp [derLWord, derRWord]
    | cons l w =>
      rw [← consL_single, derL_consL, derR_consL]
      split_ifs
      · simp only [Finsupp.add_apply, Finsupp.smul_apply, consL_apply_nil, twist_apply_nil,
          smul_zero, add_zero]
      · simp

/-- The form against a word in the first variable. -/
theorem form_single (w : List I) (c : k) (y : List I →₀ k) :
    form q C (single w c) y = c * formWord q C w y := by
  simp [form]

/-- `(1, y)` is the coefficient of the empty word of `y`. -/
theorem form_nil (c : k) (y : List I →₀ k) : form q C (single [] c) y = c * y [] := by
  simp [form_single, formWord]

/-- The defining rule of the form: `(θ_i x, y) = c_i (x, derL i y)`. -/
theorem form_consL (i : I) (x y : List I →₀ k) :
    form q C (consL i x) y = cst q C i * form q C x (derL q C i y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [map_add, hx, hx', mul_add]
  | single w c =>
    rw [consL_single, form_single, form_single, formWord]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    ring

/-- The form against right multiples: `(x θ_j, y) = c_j (x, derR j y)`. -/
theorem form_snocR (j : I) (x y : List I →₀ k) :
    form q C (snocR j x) y = cst q C j * form q C x (derR q C j y) := by
  induction x using Finsupp.induction_linear generalizing y with
  | zero => simp
  | add x x' hx hx' => simp [map_add, hx, hx', mul_add]
  | single w c =>
    induction w generalizing y c with
    | nil =>
      have h : snocR j (single ([] : List I) c) = consL j (single [] c) := by simp
      rw [h, form_consL, form_nil, form_nil, derL_apply_nil]
    | cons l w ih =>
      rw [← consL_single, ← consL_snocR, form_consL, ih, form_consL, derL_derR_comm]
      ring

/-- The form against left multiples in the second variable: `(y, θ_i x) = c_i (derL i y, x)`. -/
theorem form_apply_consL (i : I) (x y : List I →₀ k) :
    form q C y (consL i x) = cst q C i * form q C (derL q C i y) x := by
  induction y using Finsupp.induction_linear generalizing x with
  | zero => simp
  | add y y' hy hy' => simp [map_add, hy, hy', mul_add]
  | single w c =>
    induction w generalizing x c with
    | nil => simp [form_nil, derLWord]
    | cons l w ih =>
      rw [← consL_single, form_consL, derL_consL, derL_consL, map_add, map_smul, ih, map_add,
        LinearMap.add_apply, map_smul, LinearMap.smul_apply, form_consL]
      by_cases hi : i = l
      · subst hi
        simp only [if_true, smul_eq_mul]
      · have hi' : ¬ l = i := fun h => hi h.symm
        simp only [if_neg hi, if_neg hi', map_zero, LinearMap.zero_apply, zero_add, smul_eq_mul,
          pairing_comm C l i]
        ring

/-- `(y, 1)` is the coefficient of the empty word of `y`. -/
theorem form_apply_nil (c : k) (y : List I →₀ k) : form q C y (single [] c) = c * y [] := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y y' hy hy' => simp [map_add, hy, hy', mul_add]
  | single w d =>
    cases w with
    | nil => simp [form_nil, mul_comm]
    | cons l w =>
      rw [← consL_single, form_consL]
      simp [derLWord]

/-- The form is symmetric. -/
theorem form_symm (x y : List I →₀ k) : form q C x y = form q C y x := by
  induction x using Finsupp.induction_linear generalizing y with
  | zero => simp
  | add x x' hx hx' => simp [map_add, hx, hx']
  | single w c =>
    induction w generalizing y c with
    | nil => rw [form_nil, form_apply_nil]
    | cons l w ih => rw [← consL_single, form_consL, ih, form_apply_consL]

/-- The form against right multiples in the second variable: `(y, x θ_j) = c_j (derR j y, x)`. -/
theorem form_apply_snocR (j : I) (x y : List I →₀ k) :
    form q C y (snocR j x) = cst q C j * form q C (derR q C j y) x := by
  rw [form_symm, form_snocR, form_symm]

/-- Membership in the radical of the form. -/
theorem mem_radical {x : List I →₀ k} : x ∈ radical q C ↔ ∀ y, form q C x y = 0 := by
  simp [radical, LinearMap.ext_iff]

/-- The radical is stable under `derL i`, if `c_i ≠ 0`. -/
theorem derL_mem_radical {i : I} (hc : cst q C i ≠ 0) {x : List I →₀ k} (hx : x ∈ radical q C) :
    derL q C i x ∈ radical q C := by
  rw [mem_radical] at hx ⊢
  intro y
  have h := form_apply_consL q C i y x
  rw [hx] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hc

/-- The radical is stable under `derR i`, if `c_i ≠ 0`. -/
theorem derR_mem_radical {i : I} (hc : cst q C i ≠ 0) {x : List I →₀ k} (hx : x ∈ radical q C) :
    derR q C i x ∈ radical q C := by
  rw [mem_radical] at hx ⊢
  intro y
  have h := form_apply_snocR q C i y x
  rw [hx] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hc

end form


section weight

variable {I : Type*} {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

/-- A word lies in the weight space of the multiset of its letters. -/
theorem single_mem_wt (w : List I) (c : k) : single w c ∈ wt k (w : Multiset I) := by
  have h : single w c = c • single w (1 : k) := by simp
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl, rfl⟩)

/-- To prove that a weight space is mapped into a submodule by a linear map, it suffices to
check it on words. -/
theorem wt_le_comap {M : Type*} [AddCommGroup M] [Module k M] (f : (List I →₀ k) →ₗ[k] M)
    (N : Submodule k M) (ν : Multiset I)
    (h : ∀ w : List I, (w : Multiset I) = ν → f (single w 1) ∈ N) : wt k ν ≤ N.comap f := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, hw, rfl⟩
  exact h w hw

/-- Left multiplication by a letter raises the weight by that letter. -/
theorem consL_mem_wt {ν : Multiset I} {x : List I →₀ k} (hx : x ∈ wt k ν) (j : I) :
    consL j x ∈ wt k (j ::ₘ ν) := by
  refine (wt_le_comap (consL j) (wt k (j ::ₘ ν)) ν fun w hw => ?_) hx
  rw [consL_single, ← hw]
  exact single_mem_wt (j :: w) 1

/-- Right multiplication by a letter raises the weight by that letter. -/
theorem snocR_mem_wt {ν : Multiset I} {x : List I →₀ k} (hx : x ∈ wt k ν) (j : I) :
    snocR j x ∈ wt k (j ::ₘ ν) := by
  refine (wt_le_comap (snocR j) (wt k (j ::ₘ ν)) ν fun w hw => ?_) hx
  rw [snocR_single]
  have h : ((w ++ [j] : List I) : Multiset I) = j ::ₘ ν := by
    rw [← hw, ← Multiset.coe_add, Multiset.coe_singleton, add_comm, Multiset.singleton_add]
  rw [← h]
  exact single_mem_wt _ 1

/-- An element of a nonzero weight has no constant term. -/
theorem apply_nil_of_mem_wt {ν : Multiset I} {x : List I →₀ k} (hx : x ∈ wt k ν) (hν : ν ≠ 0) :
    x [] = 0 := by
  have h : wt k ν ≤ LinearMap.ker (lapply ([] : List I) : (List I →₀ k) →ₗ[k] k) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw' : w ≠ [] := by
      rintro rfl
      exact hν (by simpa using hw.symm)
    simp [hw']
  simpa using h hx

variable [DecidableEq I]

/-- `derL i` kills the words without the letter `i`. -/
theorem derLWord_eq_zero {i : I} {w : List I} (h : i ∉ w) : derLWord q C i w = 0 := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    have hj : j ≠ i := fun hji => h (by simp [hji])
    have hw : i ∉ w := fun hw => h (by simp [hw])
    simp [derLWord, hj, ih hw]

/-- `derR i` kills the words without the letter `i`. -/
theorem derRWord_eq_zero {i : I} {w : List I} (h : i ∉ w) : derRWord q C i w = 0 := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    have hj : j ≠ i := fun hji => h (by simp [hji])
    have hw : i ∉ w := fun hw => h (by simp [hw])
    simp [derRWord, hj, ih hw]

/-- `derL i` removes one letter `i` from the weight of a word. -/
theorem derLWord_mem_wt (i : I) (w : List I) (ν : Multiset I) (h : (w : Multiset I) = i ::ₘ ν) :
    derLWord q C i w ∈ wt k ν := by
  induction w generalizing ν with
  | nil => exact absurd h (by simp)
  | cons j w ih =>
    rw [derLWord]
    rw [← Multiset.cons_coe] at h
    by_cases hj : j = i
    · subst hj
      have hν : (w : Multiset I) = ν := (Multiset.cons_inj_right j).mp h
      refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
      · rw [if_pos rfl, ← hν]
        exact single_mem_wt w 1
      · by_cases hw : j ∈ w
        · obtain ⟨ν', hν'⟩ := Multiset.exists_cons_of_mem (Multiset.mem_coe.mpr hw)
          rw [← hν, hν']
          exact consL_mem_wt (ih ν' hν') j
        · rw [derLWord_eq_zero q C hw, map_zero]
          exact Submodule.zero_mem _
    · rw [if_neg hj, zero_add]
      have hi : i ∈ (w : Multiset I) := by
        have : i ∈ j ::ₘ (w : Multiset I) := by rw [h]; exact Multiset.mem_cons_self i ν
        exact (Multiset.mem_cons.mp this).resolve_left (fun hij => hj hij.symm)
      have hν : ν = j ::ₘ (w : Multiset I).erase i := by
        have := congrArg (fun s => s.erase i) h
        simp only [Multiset.erase_cons_head] at this
        rw [← this, Multiset.erase_cons_tail _ hj]
      rw [hν]
      exact Submodule.smul_mem _ _ (consL_mem_wt (ih _ (Multiset.cons_erase hi).symm) j)

/-- `derR i` removes one letter `i` from the weight of a word. -/
theorem derRWord_mem_wt (i : I) (w : List I) (ν : Multiset I) (h : (w : Multiset I) = i ::ₘ ν) :
    derRWord q C i w ∈ wt k ν := by
  induction w generalizing ν with
  | nil => exact absurd h (by simp)
  | cons j w ih =>
    rw [derRWord]
    rw [← Multiset.cons_coe] at h
    by_cases hj : j = i
    · subst hj
      have hν : (w : Multiset I) = ν := (Multiset.cons_inj_right j).mp h
      refine Submodule.add_mem _ ?_ ?_
      · rw [if_pos rfl, ← hν]
        exact Submodule.smul_mem _ _ (single_mem_wt w 1)
      · by_cases hw : j ∈ w
        · obtain ⟨ν', hν'⟩ := Multiset.exists_cons_of_mem (Multiset.mem_coe.mpr hw)
          rw [← hν, hν']
          exact consL_mem_wt (ih ν' hν') j
        · rw [derRWord_eq_zero q C hw, map_zero]
          exact Submodule.zero_mem _
    · rw [if_neg hj, zero_add]
      have hi : i ∈ (w : Multiset I) := by
        have : i ∈ j ::ₘ (w : Multiset I) := by rw [h]; exact Multiset.mem_cons_self i ν
        exact (Multiset.mem_cons.mp this).resolve_left (fun hij => hj hij.symm)
      have hν : ν = j ::ₘ (w : Multiset I).erase i := by
        have := congrArg (fun s => s.erase i) h
        simp only [Multiset.erase_cons_head] at this
        rw [← this, Multiset.erase_cons_tail _ hj]
      rw [hν]
      exact consL_mem_wt (ih _ (Multiset.cons_erase hi).symm) j

/-- `derL i` lowers the weight by the letter `i`. -/
theorem derL_mem_wt {i : I} {ν : Multiset I} {x : List I →₀ k} (hx : x ∈ wt k (i ::ₘ ν)) :
    derL q C i x ∈ wt k ν := by
  refine (wt_le_comap (derL q C i) (wt k ν) _ fun w hw => ?_) hx
  rw [derL_single, one_smul]
  exact derLWord_mem_wt q C i w ν hw

/-- `derR i` lowers the weight by the letter `i`. -/
theorem derR_mem_wt {i : I} {ν : Multiset I} {x : List I →₀ k} (hx : x ∈ wt k (i ::ₘ ν)) :
    derR q C i x ∈ wt k ν := by
  refine (wt_le_comap (derR q C i) (wt k ν) _ fun w hw => ?_) hx
  rw [derR_single, one_smul]
  exact derRWord_mem_wt q C i w ν hw

/-- `derL i` kills the weights that do not contain the letter `i`. -/
theorem derL_eq_zero_of_notMem {i : I} {ν : Multiset I} {x : List I →₀ k} (hx : x ∈ wt k ν)
    (hi : i ∉ ν) : derL q C i x = 0 := by
  have h : wt k ν ≤ (⊥ : Submodule k (List I →₀ k)).comap (derL q C i) := by
    refine wt_le_comap (derL q C i) _ _ (fun w hw => ?_)
    rw [derL_single, one_smul, derLWord_eq_zero q C (fun hw' => hi (by rw [← hw]; exact hw'))]
    exact Submodule.zero_mem _
  simpa using h hx

/-- `derR i` kills the weights that do not contain the letter `i`. -/
theorem derR_eq_zero_of_notMem {i : I} {ν : Multiset I} {x : List I →₀ k} (hx : x ∈ wt k ν)
    (hi : i ∉ ν) : derR q C i x = 0 := by
  have h : wt k ν ≤ (⊥ : Submodule k (List I →₀ k)).comap (derR q C i) := by
    refine wt_le_comap (derR q C i) _ _ (fun w hw => ?_)
    rw [derR_single, one_smul, derRWord_eq_zero q C (fun hw' => hi (by rw [← hw]; exact hw'))]
    exact Submodule.zero_mem _
  simpa using h hx

/-- Different weight spaces are orthogonal for the form. -/
theorem form_eq_zero_of_wt_ne {ν μ : Multiset I} {x y : List I →₀ k} (hx : x ∈ wt k ν)
    (hy : y ∈ wt k μ) (h : ν ≠ μ) : form q C x y = 0 := by
  have key : ∀ (w : List I) (μ : Multiset I) (y : List I →₀ k), y ∈ wt k μ →
      (w : Multiset I) ≠ μ → form q C (single w 1) y = 0 := by
    intro w
    induction w with
    | nil =>
      intro μ y hy hμ
      rw [form_nil, one_mul]
      exact apply_nil_of_mem_wt hy (fun h0 => hμ (by simp [h0]))
    | cons i w ih =>
      intro μ y hy hμ
      rw [← consL_single, form_consL]
      by_cases hi : i ∈ μ
      · obtain ⟨μ', rfl⟩ := Multiset.exists_cons_of_mem hi
        rw [ih μ' _ (derL_mem_wt q C hy) (fun hw => hμ (by rw [← Multiset.cons_coe, hw])),
          mul_zero]
      · rw [derL_eq_zero_of_notMem q C hy hi, map_zero, mul_zero]
  have h' : wt k ν ≤ LinearMap.ker ((form q C).flip y) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    simpa using key w μ y hy (by rw [hw]; exact h)
  simpa using h' hx

end weight


section dual

variable {I : Type*} {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

/-- There are finitely many words with a given multiset of letters. -/
theorem finite_words (ν : Multiset I) : {w : List I | (w : Multiset I) = ν}.Finite := by
  induction ν using Quotient.inductionOn with
  | _ l =>
    refine (List.finite_toSet l.permutations).subset ?_
    intro w hw
    exact List.mem_permutations.mpr (Multiset.coe_eq_coe.mp hw)

/-- The weight spaces are finite-dimensional. -/
theorem finiteDimensional_wt (ν : Multiset I) : FiniteDimensional k (wt k ν) :=
  FiniteDimensional.span_of_finite k ((finite_words ν).image _)

/-- The weight spaces span everything. -/
theorem iSup_wt : ⨆ ν : Multiset I, wt k ν = ⊤ := by
  have h : ∀ x : List I →₀ k, x ∈ ⨆ ν : Multiset I, wt k ν := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | single w c => exact Submodule.mem_iSup_of_mem _ (single_mem_wt w c)
  exact eq_top_iff.mpr fun x _ => h x

variable [DecidableEq I]

/-- An element of a weight space that is orthogonal to that weight space lies in the radical. -/
theorem mem_radical_of_forall_wt {ν : Multiset I} {x : List I →₀ k} (hx : x ∈ wt k ν)
    (h : ∀ y ∈ wt k ν, form q C x y = 0) : x ∈ radical q C := by
  rw [mem_radical]
  intro y
  have hy : y ∈ ⨆ μ : Multiset I, wt k μ := by rw [iSup_wt]; trivial
  refine Submodule.iSup_induction (p := wt k) (motive := fun y => form q C x y = 0) hy ?_ ?_ ?_
  · intro μ y hy
    by_cases hμ : ν = μ
    · subst hμ
      exact h y hy
    · exact form_eq_zero_of_wt_ne q C hx hy hμ
  · simp
  · intro a b ha hb
    simp [map_add, ha, hb]

set_option maxSynthPendingDepth 3 in
/-- Dual families modulo the radical: in every weight `ν` there are finite families `b`, `b'`
of elements of weight `ν` such that every `x` of weight `ν` is congruent modulo the radical both
to `∑ s, (x, b' s) b s` and to `∑ s, (b s, x) b' s`. -/
theorem exists_dual_families (ν : Multiset I) :
    ∃ (n : ℕ) (b b' : Fin n → (List I →₀ k)), (∀ s, b s ∈ wt k ν) ∧ (∀ s, b' s ∈ wt k ν) ∧
      (∀ x ∈ wt k ν, x - ∑ s, form q C x (b' s) • b s ∈ radical q C) ∧
      (∀ x ∈ wt k ν, x - ∑ s, form q C (b s) x • b' s ∈ radical q C) := by
  classical
  have hfd := finiteDimensional_wt (k := k) ν
  -- a complement of the radical inside the weight space
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (radical q C ⊓ wt k ν)
  let W' : Submodule k (List I →₀ k) := Q ⊓ wt k ν
  have hW'le : W' ≤ wt k ν := inf_le_right
  have : FiniteDimensional k W' := Submodule.finiteDimensional_of_le hW'le
  -- the restricted form
  let B : LinearMap.BilinForm k W' := (form q C).compl₁₂ W'.subtype W'.subtype
  have hBapp : ∀ u v : W', B u v = form q C (u : List I →₀ k) (v : List I →₀ k) := fun u v => rfl
  have hBsymm : B.IsSymm := ⟨fun u v => by simp only [hBapp]; exact form_symm q C _ _⟩
  -- decomposition of an element of the weight space
  have hdec : ∀ x ∈ wt k ν, ∃ (r : List I →₀ k) (v : W'), r ∈ radical q C ∧ x = r + v := by
    intro x hx
    have hx' : x ∈ (radical q C ⊓ wt k ν) ⊔ Q := by rw [hQ.sup_eq_top]; trivial
    obtain ⟨r, hr, v, hv, hrv⟩ := Submodule.mem_sup.mp hx'
    have hvwt : v ∈ wt k ν := by
      have : v = x - r := by rw [← hrv]; abel
      rw [this]
      exact Submodule.sub_mem _ hx hr.2
    exact ⟨r, ⟨v, hv, hvwt⟩, hr.1, hrv.symm⟩
  have hsep : ∀ u : W', (∀ v : W', B u v = 0) → u = 0 := by
    intro u hu
    have hrad : (u : List I →₀ k) ∈ radical q C := by
      refine mem_radical_of_forall_wt q C (hW'le u.2) fun y hy => ?_
      obtain ⟨r, v, hr, rfl⟩ := hdec y hy
      rw [map_add, form_symm q C _ r, (mem_radical q C).mp hr, zero_add]
      exact hu v
    have hmem : (u : List I →₀ k) ∈ (radical q C ⊓ wt k ν) ⊓ Q := ⟨⟨hrad, hW'le u.2⟩, u.2.1⟩
    rw [hQ.inf_eq_bot] at hmem
    exact Subtype.ext ((Submodule.mem_bot k).mp hmem)
  have hB : B.Nondegenerate :=
    ⟨hsep, fun u hu => hsep u fun v => by rw [hBsymm.eq]; exact hu v⟩
  -- bases
  let bas : Module.Basis (Fin (Module.finrank k W')) k W' := Module.finBasis k W'
  let bas' : Module.Basis (Fin (Module.finrank k W')) k W' := B.dualBasis hB bas
  have hbas : B.dualBasis hB bas' = bas := LinearMap.BilinForm.dualBasis_dualBasis hB hBsymm bas
  refine ⟨Module.finrank k W', fun s => (bas s : List I →₀ k), fun s => (bas' s : List I →₀ k),
    fun s => hW'le (bas s).2, fun s => hW'le (bas' s).2, ?_, ?_⟩
  · intro x hx
    obtain ⟨r, v, hr, rfl⟩ := hdec x hx
    have hv : v = ∑ s, form q C (r + v) (bas' s : List I →₀ k) • bas s := by
      conv_lhs => rw [← (B.dualBasis hB bas').sum_repr v]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [LinearMap.BilinForm.dualBasis_repr_apply, hbas, hBapp, map_add, LinearMap.add_apply,
        (mem_radical q C).mp hr, zero_add]
    have hv' : (v : List I →₀ k) =
        ∑ s, form q C (r + v) (bas' s : List I →₀ k) • (bas s : List I →₀ k) := by
      conv_lhs => rw [hv]
      simp
    rw [← hv', add_sub_cancel_right]
    exact hr
  · intro x hx
    obtain ⟨r, v, hr, rfl⟩ := hdec x hx
    have hv : v = ∑ s, form q C (bas s : List I →₀ k) (r + v) • bas' s := by
      conv_lhs => rw [← (B.dualBasis hB bas).sum_repr v]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [LinearMap.BilinForm.dualBasis_repr_apply, hBapp, map_add, form_symm q C _ r,
        (mem_radical q C).mp hr, zero_add, form_symm]
    have hv' : (v : List I →₀ k) =
        ∑ s, form q C (bas s : List I →₀ k) (r + v) • (bas' s : List I →₀ k) := by
      conv_lhs => rw [hv]
      simp
    rw [← hv', add_sub_cancel_right]
    exact hr

end dual

end Words

end QuantumGroup
