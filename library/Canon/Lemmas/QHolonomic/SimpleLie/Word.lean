/-
Words in the divided powers of the generators of a quantum group, and their weights.
-/
import Canon.Lemmas.QuantumInvariant.WeightProj
import Canon.Lemmas.QHolonomic.Proper

/-!
# Words in simple divided powers

A letter is a divided power `E_i^(a)` or `F_i^(a)` of a generator of the quantum group
`Uq K (s ^ D) (RootDatum.rootLattice C)`; a word is a list of letters and stands for their
product.  The exponents are integers, and a letter with a negative exponent stands for `0`, so
that a word whose exponents are affine functions of parameters is defined for all values of the
parameters.

## Main definitions

* `QuantumGroup.Letter I`: a letter, `(true, i, a)` for `E_i^(a)` and `(false, i, a)` for
  `F_i^(a)`.
* `QuantumGroup.wordElt C s w`: the product of the letters of the word `w`.
* `QuantumGroup.wordWeight C w`: the weight by which the word `w` shifts weight vectors.
* `QuantumGroup.PWord I V`: a word whose exponents are functions of parameters `V → ℤ`.

## Main results

* `QuantumGroup.wordElt_mulVec_mem_weightVectors`: the word `w` maps vectors of weight `μ` to
  vectors of weight `μ + wordWeight C w`.
-/

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)

/-- A letter: `(true, i, a)` stands for the divided power `E_i^(a)` and `(false, i, a)` for
`F_i^(a)`. -/
abbrev Letter (I : Type*) := Bool × I × ℤ

/-- The element of the quantum group that a letter stands for: the divided power `E_i^(a)` or
`F_i^(a)` at `v_i = v ^ d i`, and `0` when the exponent `a` is negative. -/
noncomputable def letterElt (l : Letter I) : Uq K (s ^ C.index) (RootDatum.rootLattice C) :=
  if 0 ≤ l.2.2 then
    dividedPowerB ((s ^ C.index) ^ C.d l.2.1)
      (if l.1 then Uq.E K (s ^ C.index) (RootDatum.rootLattice C) l.2.1
        else Uq.F K (s ^ C.index) (RootDatum.rootLattice C) l.2.1) l.2.2.toNat
  else 0

/-- The element of the quantum group that a word stands for: the product of its letters, the
first letter of the list on the left. -/
noncomputable def wordElt (w : List (Letter I)) : Uq K (s ^ C.index) (RootDatum.rootLattice C) :=
  (w.map (letterElt C s)).prod

/-- The weight of a letter: `a α_i` for `E_i^(a)` and `-a α_i` for `F_i^(a)`. -/
def letterWeight (l : Letter I) : I → ℤ :=
  (if l.1 then l.2.2 else -l.2.2) • C.simpleRoot l.2.1

/-- The weight of a word: the sum of the weights of its letters. -/
def wordWeight (w : List (Letter I)) : I → ℤ :=
  (w.map (letterWeight C)).sum

/-- The empty word stands for `1`. -/
@[simp]
theorem wordElt_nil : wordElt C s ([] : List (Letter I)) = 1 := by
  simp [wordElt]

/-- The first letter of a word is the left factor of its product. -/
@[simp]
theorem wordElt_cons (l : Letter I) (w : List (Letter I)) :
    wordElt C s (l :: w) = letterElt C s l * wordElt C s w := by
  simp [wordElt]

/-- The product of two words is the word of the concatenation. -/
theorem wordElt_append (w w' : List (Letter I)) :
    wordElt C s (w ++ w') = wordElt C s w * wordElt C s w' := by
  simp [wordElt]

omit [Fintype I] [DecidableEq I] in
/-- The empty word has weight zero. -/
@[simp]
theorem wordWeight_nil : wordWeight C ([] : List (Letter I)) = 0 := by
  simp [wordWeight]

omit [Fintype I] [DecidableEq I] in
/-- The weight of a word is the weight of its first letter plus that of the rest. -/
@[simp]
theorem wordWeight_cons (l : Letter I) (w : List (Letter I)) :
    wordWeight C (l :: w) = letterWeight C l + wordWeight C w := by
  simp [wordWeight]

/-- A letter with a negative exponent stands for `0`. -/
theorem letterElt_of_neg {l : Letter I} (h : l.2.2 < 0) : letterElt C s l = 0 := by
  simp [letterElt, not_le.2 h]

/-- A word that has a letter with a negative exponent stands for `0`. -/
theorem wordElt_eq_zero_of_neg {w : List (Letter I)} {l : Letter I} (hl : l ∈ w)
    (h : l.2.2 < 0) : wordElt C s w = 0 := by
  unfold wordElt
  exact List.prod_eq_zero (List.mem_map.2 ⟨l, hl, letterElt_of_neg C s h⟩)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- A letter maps the vectors of weight `μ` to vectors of weight `μ` plus the weight of the
letter. -/
theorem letterElt_mulVec_mem_weightVectors {μ : I → ℤ} {x : ι → K}
    (hx : x ∈ weightVectors C s ρ μ) (l : Letter I) :
    (ρ (letterElt C s l)).mulVec x ∈ weightVectors C s ρ (μ + letterWeight C l) := by
  obtain ⟨b, i, a⟩ := l
  by_cases ha : 0 ≤ a
  · have hcast : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha
    cases b
    · have h := dividedPower_F_mulVec_mem_weightVectors (C := C) (s := s) (ρ := ρ) hx i a.toNat
      simp only [letterElt, letterWeight, if_pos ha, Bool.false_eq_true, if_false]
      rw [hcast] at h
      rwa [neg_smul, ← sub_eq_add_neg]
    · have h := dividedPower_E_mulVec_mem_weightVectors (C := C) (s := s) (ρ := ρ) hx i a.toNat
      simp only [letterElt, letterWeight, if_pos ha, if_true]
      rwa [hcast] at h
  · simp only [letterElt, if_neg ha, map_zero, Matrix.zero_mulVec]
    exact Submodule.zero_mem _

/-- A word maps the vectors of weight `μ` to vectors of weight `μ` plus the weight of the
word. -/
theorem wordElt_mulVec_mem_weightVectors {μ : I → ℤ} {x : ι → K}
    (hx : x ∈ weightVectors C s ρ μ) (w : List (Letter I)) :
    (ρ (wordElt C s w)).mulVec x ∈ weightVectors C s ρ (μ + wordWeight C w) := by
  induction w with
  | nil => simpa [wordElt_nil, wordWeight_nil, map_one, Matrix.one_mulVec] using hx
  | cons l w ih =>
    rw [wordElt_cons, map_mul, ← Matrix.mulVec_mulVec, wordWeight_cons]
    have h := letterElt_mulVec_mem_weightVectors C s ρ ih l
    have e : μ + wordWeight C w + letterWeight C l = μ + (letterWeight C l + wordWeight C w) := by
      abel
    rwa [e] at h

/-- A word whose exponents are functions of parameters `κ : V → ℤ`: a list of triples
`(b, i, e)`, standing for the letter `(b, i, e κ)`. -/
abbrev PWord (I V : Type*) := List (Bool × I × ((V → ℤ) → ℤ))

/-- The word obtained from a parametrised word at the value `κ` of the parameters. -/
def PWord.eval {V : Type*} (w : PWord I V) (κ : V → ℤ) : List (Letter I) :=
  w.map fun l => (l.1, l.2.1, l.2.2 κ)

/-- All exponents of the parametrised word are affine forms in the parameters. -/
def PWord.IsAff {V : Type*} (w : PWord I V) : Prop :=
  ∀ l ∈ w, QHolonomic.IsAff l.2.2

/-- The parametrised word with its parameters read through a map of parameter lattices. -/
def PWord.comap {V V' : Type*} (w : PWord I V) (φ : (V' → ℤ) → V → ℤ) : PWord I V' :=
  w.map fun l => (l.1, l.2.1, fun κ => l.2.2 (φ κ))

omit [Fintype I] [DecidableEq I] in
/-- Evaluation commutes with concatenation. -/
theorem PWord.eval_append {V : Type*} (w w' : PWord I V) (κ : V → ℤ) :
    (w ++ w').eval κ = w.eval κ ++ w'.eval κ := by
  simp [PWord.eval]

omit [Fintype I] [DecidableEq I] in
/-- Evaluation of a parametrised word read through a map of parameters. -/
theorem PWord.eval_comap {V V' : Type*} (w : PWord I V) (φ : (V' → ℤ) → V → ℤ) (κ : V' → ℤ) :
    (w.comap φ).eval κ = w.eval (φ κ) := by
  simp [PWord.eval, PWord.comap]

end QuantumGroup
