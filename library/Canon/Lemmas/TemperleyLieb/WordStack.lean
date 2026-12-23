import Canon.Lemmas.TemperleyLieb.TLBasic
import Canon.Lemmas.TemperleyLieb.CupCap

/-!
# Words in the generators of the Temperley–Lieb algebra

A word `i₁, …, i_r` in the indices of the generators of the Temperley–Lieb algebra on `N` strands
stands for the product `e_{i₁} ⋯ e_{i_r}`, the first generator on top. The product is a power of
the loop value times a basis diagram: stacking the diagrams of the generators gives one diagram
and closes a number of loops.

## Main definitions

* `TemperleyLiebB.Diagram.cupCapOrId N i`: the diagram of the generator `e_i`, or the identity
  diagram if `i` is not the index of a generator.
* `TemperleyLiebB.wordStack N T`: the diagram of the word `T` and the number of loops closed in
  stacking its generators.
* `TemperleyLiebB.TL.genOrOne k δ N i`: the generator `e_i`, or `1`.
* `TemperleyLiebB.wordMatrix C N T`: the product of the colouring matrices of the generators.

## Main statements

* `TemperleyLiebB.TL.prod_genOrOne`: the product of the generators of a word is
  `δ ^ (wordStack N T).2` times the basis vector of the diagram `(wordStack N T).1`.
* `TemperleyLiebB.wordMatrix_eq`: the product of the colouring matrices of the generators of a
  word is the colouring matrix of its diagram, times the number of colours to the number of loops.
-/

namespace TemperleyLiebB

/-- The diagram of the generator `e_i` on `N` strands, with an arc joining the bottom points `i`
and `i + 1` and an arc joining the top points `i` and `i + 1`; the identity diagram if `i + 1` is
not the position of a strand. -/
def Diagram.cupCapOrId (N i : ℕ) : Diagram N N :=
  if h : i + 1 < N then Diagram.cupCap i h else Diagram.id N

/-- For the index of a generator, `cupCapOrId` is the diagram of the generator. -/
theorem Diagram.cupCapOrId_of_lt {N i : ℕ} (h : i + 1 < N) :
    Diagram.cupCapOrId N i = Diagram.cupCap i h :=
  dif_pos h

/-- For an index that is not the index of a generator, `cupCapOrId` is the identity diagram. -/
theorem Diagram.cupCapOrId_of_not_lt {N i : ℕ} (h : ¬ i + 1 < N) :
    Diagram.cupCapOrId N i = Diagram.id N :=
  dif_neg h

/-- The diagram of a word in the generators on `N` strands, the first letter on top, together
with the number of closed loops that appear when the diagrams of its letters are stacked. The
empty word gives the identity diagram and no loop. -/
def wordStack (N : ℕ) : List ℕ → Diagram N N × ℕ
  | [] => (Diagram.id N, 0)
  | i :: T => ((wordStack N T).1.comp (Diagram.cupCapOrId N i),
      (wordStack N T).2 + (wordStack N T).1.loops (Diagram.cupCapOrId N i))

/-- The empty word gives the identity diagram and no loop. -/
theorem wordStack_nil (N : ℕ) : wordStack N [] = (Diagram.id N, 0) :=
  rfl

/-- Putting a letter on top of a word stacks its diagram on the diagram of the word and adds
the loops that this closes. -/
theorem wordStack_cons (N i : ℕ) (T : List ℕ) :
    wordStack N (i :: T) = ((wordStack N T).1.comp (Diagram.cupCapOrId N i),
      (wordStack N T).2 + (wordStack N T).1.loops (Diagram.cupCapOrId N i)) :=
  rfl

section matrix

variable (C : Type*) [Fintype C] [DecidableEq C]

/-- The product of the colouring matrices of the generators of a word, the matrix of the last
letter first: its entry at a colouring of the bottom points and a colouring of the top points
counts the ways to colour the points between the generators so that every arc has one colour. -/
noncomputable def wordMatrix (N : ℕ) (T : List ℕ) : Matrix (Fin N → C) (Fin N → C) ℕ :=
  (T.reverse.map fun i => colMatrix C (Diagram.cupCapOrId N i).1).prod

/-- The matrix of the empty word is the identity matrix. -/
theorem wordMatrix_nil (N : ℕ) : wordMatrix C N [] = 1 := by
  simp [wordMatrix]

/-- Putting a letter on top of a word multiplies the matrix of the word by the colouring matrix
of the letter on the right. -/
theorem wordMatrix_cons (N i : ℕ) (T : List ℕ) :
    wordMatrix C N (i :: T) = wordMatrix C N T * colMatrix C (Diagram.cupCapOrId N i).1 := by
  simp [wordMatrix]

/-- The matrix of a word `S` placed on top of a word `T` is the matrix of `T` times the matrix
of `S`. -/
theorem wordMatrix_append (N : ℕ) (S T : List ℕ) :
    wordMatrix C N (S ++ T) = wordMatrix C N T * wordMatrix C N S := by
  simp [wordMatrix]

/-- The product of the colouring matrices of the generators of a word is the colouring matrix of
the diagram of the word, multiplied by the number of colours once for each closed loop. -/
theorem wordMatrix_eq [Nonempty C] (N : ℕ) (T : List ℕ) :
    wordMatrix C N T = Fintype.card C ^ (wordStack N T).2 • colMatrix C (wordStack N T).1.1 := by
  induction T with
  | nil =>
    rw [wordMatrix_nil, wordStack_nil, pow_zero, one_smul]
    exact (colMatrix_idPartner C N).symm
  | cons i T ih =>
    rw [wordMatrix_cons, ih, wordStack_cons, Matrix.smul_mul,
      colMatrix_mul (wordStack N T).1.isPairing (Diagram.cupCapOrId N i).isPairing, smul_smul,
      ← pow_add]
    rfl

end matrix

namespace TL

universe u

variable (k : Type u) [CommRing k] (δ : k)

/-- The generator `e_i` of the Temperley–Lieb algebra on `N` strands; the unit if `i + 1` is not
the position of a strand. -/
noncomputable def genOrOne (N i : ℕ) : TL k δ N :=
  if h : i + 1 < N then gen k δ i h else 1

variable {k δ}

/-- For the index of a generator, `genOrOne` is the generator. -/
theorem genOrOne_of_lt {N i : ℕ} (h : i + 1 < N) : genOrOne k δ N i = gen k δ i h :=
  dif_pos h

/-- For an index that is not the index of a generator, `genOrOne` is the unit. -/
theorem genOrOne_of_not_lt {N i : ℕ} (h : ¬ i + 1 < N) : genOrOne k δ N i = 1 :=
  dif_neg h

/-- The generator `e_i`, or the unit, is the basis vector of its diagram. -/
theorem genOrOne_eq_basis (N i : ℕ) :
    genOrOne k δ N i = basis k δ N (Diagram.cupCapOrId N i) := by
  by_cases h : i + 1 < N
  · rw [genOrOne_of_lt h, Diagram.cupCapOrId_of_lt h, gen_eq]
  · rw [genOrOne_of_not_lt h, Diagram.cupCapOrId_of_not_lt h, basis_id]

/-- The product of the generators of a word, the first on top, is the basis vector of the
diagram of the word, multiplied by the loop value once for each closed loop. -/
theorem prod_genOrOne (N : ℕ) (T : List ℕ) :
    (T.map (genOrOne k δ N)).prod = δ ^ (wordStack N T).2 • basis k δ N (wordStack N T).1 := by
  induction T with
  | nil =>
    rw [List.map_nil, List.prod_nil, wordStack_nil, pow_zero, one_smul, basis_id]
  | cons i T ih =>
    rw [List.map_cons, List.prod_cons, ih, wordStack_cons, genOrOne_eq_basis, mul_smul_comm,
      basis_mul_basis, smul_smul, ← pow_add]

end TL

end TemperleyLiebB
