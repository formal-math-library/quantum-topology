/-
Lemmas on simple reflections, word products and reduced words of a Cartan datum.
-/
import Canon.RootSystem.ReducedWord
import Mathlib.Data.Finsupp.SMul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemmas on reduced words of a Cartan datum

Computation rules for the simple reflections of the root lattice, the involutivity of the
reflections, the behaviour of word products under concatenation, and the closure properties of
reduced words that the examples and tests use.

## Words in rank two, in coordinates

For a Cartan datum on `Fin 2` the product of a word acts on the coordinates `(a, b)` of
`a α_0 + b α_1` by an explicit integer recursion, `RankTwo.evalWord`.  Two words have the same
product exactly when they move the two simple roots alike, which is decidable; this gives
criteria for reduced words and for longest words that are checked by enumeration of the words
of bounded length.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The coroot pairing of a multiple of a simple root: `⟨n α_j, α_i^∨⟩ = n * a i j`. -/
@[simp]
theorem simpleCoroot_single (i j : I) (n : ℤ) :
    C.simpleCoroot i (Finsupp.single j n) = n * C.cartan i j := by
  simp [simpleCoroot]

/-- The defining formula of the simple reflection: `s_i μ = μ - ⟨μ, α_i^∨⟩ α_i`. -/
theorem rootLatticeReflection_apply (i : I) (μ : I →₀ ℤ) :
    C.rootLatticeReflection i μ = μ - Finsupp.single i (C.simpleCoroot i μ) := by
  simp [rootLatticeReflection]

/-- The simple reflection on a multiple of a simple root: `s_i (n α_j) = n α_j - n a i j α_i`. -/
theorem rootLatticeReflection_single (i j : I) (n : ℤ) :
    C.rootLatticeReflection i (Finsupp.single j n) =
      Finsupp.single j n - Finsupp.single i (n * C.cartan i j) := by
  rw [rootLatticeReflection_apply, simpleCoroot_single]

/-- A simple reflection negates its own simple root. -/
theorem rootLatticeReflection_single_self (i : I) (n : ℤ) :
    C.rootLatticeReflection i (Finsupp.single i n) = Finsupp.single i (-n) := by
  rw [rootLatticeReflection_single, C.cartan_diag, ← Finsupp.single_sub]
  congr 1
  ring

/-- The coroot pairing changes sign under its own reflection: `⟨s_i μ, α_i^∨⟩ = -⟨μ, α_i^∨⟩`. -/
theorem simpleCoroot_rootLatticeReflection_self (i : I) (μ : I →₀ ℤ) :
    C.simpleCoroot i (C.rootLatticeReflection i μ) = -C.simpleCoroot i μ := by
  rw [rootLatticeReflection_apply, map_sub, simpleCoroot_single, C.cartan_diag]
  ring

/-- Simple reflections are involutions. -/
theorem rootLatticeReflection_rootLatticeReflection (i : I) (μ : I →₀ ℤ) :
    C.rootLatticeReflection i (C.rootLatticeReflection i μ) = μ := by
  rw [rootLatticeReflection_apply, simpleCoroot_rootLatticeReflection_self, rootLatticeReflection_apply,
    Finsupp.single_neg]
  abel

/-- Simple reflections are involutions, as a composite of additive maps. -/
theorem rootLatticeReflection_comp_self (i : I) :
    (C.rootLatticeReflection i).comp (C.rootLatticeReflection i) = AddMonoidHom.id (I →₀ ℤ) :=
  AddMonoidHom.ext fun μ => C.rootLatticeReflection_rootLatticeReflection i μ

/-- The product of the empty word is the identity. -/
@[simp]
theorem wordProd_nil : C.wordProd [] = AddMonoidHom.id (I →₀ ℤ) :=
  rfl

/-- The product of a word starts with the reflection of its first letter. -/
@[simp]
theorem wordProd_cons (i : I) (w : List I) :
    C.wordProd (i :: w) = (C.rootLatticeReflection i).comp (C.wordProd w) :=
  rfl

/-- The product of a concatenation is the composite of the products. -/
theorem wordProd_append (u w : List I) :
    C.wordProd (u ++ w) = (C.wordProd u).comp (C.wordProd w) := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.cons_append, wordProd_cons, ih, wordProd_cons, AddMonoidHom.comp_assoc]

/-- A word with a repeated letter in front has the product of the rest. -/
theorem wordProd_cons_cons_self (i : I) (w : List I) :
    C.wordProd (i :: i :: w) = C.wordProd w := by
  rw [wordProd_cons, wordProd_cons, ← AddMonoidHom.comp_assoc, rootLatticeReflection_comp_self,
    AddMonoidHom.id_comp]

/-- The empty word is reduced. -/
theorem isReducedWord_nil : C.IsReducedWord [] := fun _ _ => Nat.zero_le _

/-- A one-letter word is reduced: a simple reflection is not the identity. -/
theorem isReducedWord_singleton (i : I) : C.IsReducedWord [i] := by
  intro w' h
  rcases w' with _ | ⟨j, w'⟩
  · exfalso
    have h1 := DFunLike.congr_fun h (Finsupp.single i 1)
    simp only [wordProd_nil, AddMonoidHom.id_apply, wordProd_cons, AddMonoidHom.comp_apply,
      rootLatticeReflection_single_self] at h1
    have h2 := DFunLike.congr_fun h1 i
    simp at h2
  · simp

/-- A word with two equal adjacent letters is not reduced. -/
theorem not_isReducedWord_of_adjacent (u : List I) (i : I) (w : List I) :
    ¬ C.IsReducedWord (u ++ i :: i :: w) := by
  intro h
  have key : C.wordProd (u ++ w) = C.wordProd (u ++ i :: i :: w) := by
    rw [wordProd_append, wordProd_append, wordProd_cons_cons_self]
  have := h (u ++ w) key
  simp only [List.length_append, List.length_cons] at this
  omega

/-- Every initial segment of a reduced word is reduced. -/
theorem IsReducedWord.of_append_left {u w : List I} (h : C.IsReducedWord (u ++ w)) :
    C.IsReducedWord u := by
  intro u' hu'
  have key : C.wordProd (u' ++ w) = C.wordProd (u ++ w) := by
    rw [wordProd_append, wordProd_append, hu']
  have := h (u' ++ w) key
  simp only [List.length_append] at this
  omega

/-- Every final segment of a reduced word is reduced. -/
theorem IsReducedWord.of_append_right {u w : List I} (h : C.IsReducedWord (u ++ w)) :
    C.IsReducedWord w := by
  intro w' hw'
  have key : C.wordProd (u ++ w') = C.wordProd (u ++ w) := by
    rw [wordProd_append, wordProd_append, hw']
  have := h (u ++ w') key
  simp only [List.length_append] at this
  omega

/-- A reduced word is a longest reduced word as soon as every word has the same product as some
word that is not longer than it. -/
theorem IsReducedWord.isLongestWord {w : List I} (h : C.IsReducedWord w)
    (hcover : ∀ u : List I, ∃ u' : List I, u'.length ≤ w.length ∧ C.wordProd u' = C.wordProd u) :
    C.IsLongestWord w := by
  refine ⟨h, fun w' hw' => ?_⟩
  obtain ⟨u', hlen, hprod⟩ := hcover w'
  exact (hw' u' hprod).trans hlen

/-- The root attached to the first letter of a word is the simple root of that letter. -/
theorem wordRoot_zero (i : I) (w : List I) :
    C.wordRoot (i :: w) ⟨0, Nat.succ_pos _⟩ = Finsupp.single i 1 := by
  simp [wordRoot]

/-! ### Words in rank two, in coordinates -/

namespace RankTwo

open Finsupp

/-- The action of a word on the coordinates `(a, b)` of `a α_0 + b α_1` in rank two. -/
def evalWord (C : CartanDatum (Fin 2)) (w : List (Fin 2)) (p : ℤ × ℤ) : ℤ × ℤ :=
  w.foldr (fun i p => if i = 0 then (-p.1 - p.2 * C.cartan 0 1, p.2)
    else (p.1, -p.2 - p.1 * C.cartan 1 0)) p

/-- In rank two, `s_0 (a α_0 + b α_1) = (-a - b a_{01}) α_0 + b α_1`. -/
theorem rootLatticeReflection_zero (C : CartanDatum (Fin 2)) (a b : ℤ) :
    C.rootLatticeReflection 0 (single 0 a + single 1 b) =
      single 0 (-a - b * C.cartan 0 1) + single 1 b := by
  rw [map_add, C.rootLatticeReflection_single_self, C.rootLatticeReflection_single]
  ext j
  fin_cases j <;> simp
  ring

/-- In rank two, `s_1 (a α_0 + b α_1) = a α_0 + (-b - a a_{10}) α_1`. -/
theorem rootLatticeReflection_one (C : CartanDatum (Fin 2)) (a b : ℤ) :
    C.rootLatticeReflection 1 (single 0 a + single 1 b) =
      single 0 a + single 1 (-b - a * C.cartan 1 0) := by
  rw [map_add, C.rootLatticeReflection_single_self, C.rootLatticeReflection_single]
  ext j
  fin_cases j <;> simp
  ring

/-- The product of a word, in coordinates. -/
theorem wordProd_eval (C : CartanDatum (Fin 2)) (w : List (Fin 2)) (p : ℤ × ℤ) :
    C.wordProd w (single 0 p.1 + single 1 p.2) =
      single 0 (evalWord C w p).1 + single 1 (evalWord C w p).2 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [wordProd_cons, AddMonoidHom.comp_apply, ih]
    fin_cases i
    · exact rootLatticeReflection_zero C _ _
    · exact rootLatticeReflection_one C _ _

/-- A combination of the two simple roots determines its coefficients. -/
theorem single_add_single_inj (p p' : ℤ × ℤ) :
    (single (0 : Fin 2) p.1 + single 1 p.2 = single 0 p'.1 + single 1 p'.2) ↔ p = p' := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp at h0 h1
    exact Prod.ext h0 h1
  · rintro rfl
    rfl

/-- Words with the same product have the same action on coordinates. -/
theorem evalWord_eq_of_wordProd_eq (C : CartanDatum (Fin 2)) {w w' : List (Fin 2)}
    (h : C.wordProd w' = C.wordProd w) (p : ℤ × ℤ) : evalWord C w' p = evalWord C w p := by
  have := DFunLike.congr_fun h (single 0 p.1 + single 1 p.2)
  rwa [wordProd_eval, wordProd_eval, single_add_single_inj] at this

/-- Words with the same action on the coordinates of the two simple roots have the same
product. -/
theorem wordProd_eq_of_evalWord_eq (C : CartanDatum (Fin 2)) {w w' : List (Fin 2)}
    (h0 : evalWord C w' (1, 0) = evalWord C w (1, 0))
    (h1 : evalWord C w' (0, 1) = evalWord C w (0, 1)) : C.wordProd w' = C.wordProd w := by
  apply Finsupp.addHom_ext
  intro j n
  have e0 := wordProd_eval C w (1, 0)
  have e0' := wordProd_eval C w' (1, 0)
  have e1 := wordProd_eval C w (0, 1)
  have e1' := wordProd_eval C w' (0, 1)
  simp only [single_zero, add_zero, zero_add] at e0 e0' e1 e1'
  have key : ∀ j : Fin 2, C.wordProd w' (single j 1) = C.wordProd w (single j 1) := by
    intro j
    fin_cases j
    · exact e0'.trans (by rw [h0]; exact e0.symm)
    · exact e1'.trans (by rw [h1]; exact e1.symm)
  have hn : single j n = n • single j (1 : ℤ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hn, map_zsmul, map_zsmul, key]

/-- The value of a word product on a simple root, read off from the coordinates. -/
theorem wordProd_single_zero (C : CartanDatum (Fin 2)) (w : List (Fin 2)) :
    C.wordProd w (single 0 1) =
      single 0 (evalWord C w (1, 0)).1 + single 1 (evalWord C w (1, 0)).2 := by
  simpa using wordProd_eval C w (1, 0)

/-- The value of a word product on the second simple root, read off from the coordinates. -/
theorem wordProd_single_one (C : CartanDatum (Fin 2)) (w : List (Fin 2)) :
    C.wordProd w (single 1 1) =
      single 0 (evalWord C w (0, 1)).1 + single 1 (evalWord C w (0, 1)).2 := by
  simpa using wordProd_eval C w (0, 1)

/-- The words of a given length in two letters. -/
def wordsOfLength : ℕ → List (List (Fin 2))
  | 0 => [[]]
  | n + 1 => (wordsOfLength n).flatMap fun w => [0 :: w, 1 :: w]

/-- Every word in two letters is listed under its length. -/
theorem mem_wordsOfLength (w : List (Fin 2)) : w ∈ wordsOfLength w.length := by
  induction w with
  | nil => simp [wordsOfLength]
  | cons i w ih =>
    simp only [List.length_cons, wordsOfLength, List.mem_flatMap]
    refine ⟨w, ih, ?_⟩
    fin_cases i <;> simp

/-- The listed words of length `m` have length `m`. -/
theorem length_of_mem_wordsOfLength :
    ∀ (m : ℕ) (w : List (Fin 2)), w ∈ wordsOfLength m → w.length = m := by
  intro m
  induction m with
  | zero =>
    intro w hw
    simp [wordsOfLength] at hw
    simp [hw]
  | succ m ih =>
    intro w hw
    simp only [wordsOfLength, List.mem_flatMap] at hw
    obtain ⟨u, hu, hw⟩ := hw
    have := ih u hu
    simp at hw
    rcases hw with rfl | rfl <;> simp [this]

/-- The words of length at most `n` in two letters. -/
def wordsUpTo (n : ℕ) : List (List (Fin 2)) :=
  (List.range (n + 1)).flatMap wordsOfLength

/-- Every word of length at most `n` is listed. -/
theorem mem_wordsUpTo {w : List (Fin 2)} {n : ℕ} (h : w.length ≤ n) : w ∈ wordsUpTo n := by
  simp only [wordsUpTo, List.mem_flatMap, List.mem_range]
  exact ⟨w.length, by omega, mem_wordsOfLength w⟩

/-- The listed words have length at most `n`. -/
theorem length_le_of_mem_wordsUpTo {w : List (Fin 2)} {n : ℕ} (h : w ∈ wordsUpTo n) :
    w.length ≤ n := by
  simp only [wordsUpTo, List.mem_flatMap, List.mem_range] at h
  obtain ⟨m, hm, hw⟩ := h
  have := length_of_mem_wordsOfLength m w hw
  omega

/-- A criterion for reduced words in rank two, by inspection of the shorter words. -/
theorem isReducedWord_of_forall (C : CartanDatum (Fin 2)) (w : List (Fin 2))
    (h : ∀ w' ∈ wordsUpTo (w.length - 1), w.length ≠ 0 →
      ¬ (evalWord C w' (1, 0) = evalWord C w (1, 0) ∧
        evalWord C w' (0, 1) = evalWord C w (0, 1))) : C.IsReducedWord w := by
  intro w' hw'
  by_contra hlt
  rw [not_le] at hlt
  refine h w' (mem_wordsUpTo (by omega)) (by omega) ⟨?_, ?_⟩
  · exact evalWord_eq_of_wordProd_eq C hw' _
  · exact evalWord_eq_of_wordProd_eq C hw' _

/-- A criterion for longest words in rank two: every word of length at most that of `w`, with
one more letter in front, has the product of a word of length at most that of `w`. -/
theorem isLongestWord_of_forall (C : CartanDatum (Fin 2)) (w : List (Fin 2))
    (hw : C.IsReducedWord w)
    (h : ∀ u ∈ wordsUpTo w.length, ∀ i : Fin 2, ∃ u' ∈ wordsUpTo w.length,
      evalWord C u' (1, 0) = evalWord C (i :: u) (1, 0) ∧
        evalWord C u' (0, 1) = evalWord C (i :: u) (0, 1)) : C.IsLongestWord w := by
  refine hw.isLongestWord C fun u => ?_
  induction u with
  | nil => exact ⟨[], Nat.zero_le _, rfl⟩
  | cons i u ih =>
    obtain ⟨u', hlen, hprod⟩ := ih
    obtain ⟨u'', hmem, h0, h1⟩ := h u' (mem_wordsUpTo hlen) i
    refine ⟨u'', length_le_of_mem_wordsUpTo hmem, ?_⟩
    rw [wordProd_eq_of_evalWord_eq C h0 h1, wordProd_cons, wordProd_cons, hprod]

/-- The alternating word of length `n` in two letters whose last letter is `1`. -/
def alternating : ℕ → List (Fin 2)
  | 0 => []
  | n + 1 => (if n % 2 = 0 then 1 else 0) :: alternating n

/-- The alternating word of length `n` has length `n`. -/
theorem length_alternating (n : ℕ) : (alternating n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [alternating, ih]

end RankTwo

end CartanDatum

end QuantumGroup
