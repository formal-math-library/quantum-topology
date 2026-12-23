/-
Moving a braid word by one strand is a conjugation by a run of consecutive generators.
-/
import Canon.Lemmas.Soergel.Symmetrizer.Words

/-!
# A braid word moved by one strand

On `N + 1` strands, a braid word `u` in the generators `σ_0, …, σ_{N-2}` of the first `N`
strands, moved by one strand to the right (`Garside.shiftWord 1 u`, the word in
`σ_1, …, σ_{N-1}`), is conjugate to `u`:

`sh(u) = (σ_0 ⋯ σ_{N-1}) u (σ_0 ⋯ σ_{N-1})⁻¹ = (σ_{N-1} ⋯ σ_0)⁻¹ u (σ_{N-1} ⋯ σ_0)`.

The first strand of `sh(u)` is free; conjugation by the run carries it across the other strands.
The computations of Elias and Hogancamp and of Hogancamp and Mellit use this to add a strand on
the side of the symmetrizer.

## Main results

* `Garside.mul_evalWord_of_forall`: an element that carries every letter of a word from one
  family to another carries the value of the word.
* `Soergel.Symmetrizer.evalWord_shiftWord_one_eq_asc`,
  `Soergel.Symmetrizer.evalWord_shiftWord_one_eq_desc`: the two conjugations, for the values of
  the words in the braid group.
* `Soergel.Symmetrizer.mk_word_shiftWord_one`: the first conjugation, as an equality of braids of
  words; `Soergel.Symmetrizer.mk_word_shiftWord_one_split`: the same with the run cut in two at a
  strand `l`.
-/

namespace Garside

variable {G : Type*} [Group G]

/-- If `c * s i = s' i * c` for every letter `i` of a word, then `c` times the value of the word
in the family `s` is its value in the family `s'` times `c`. -/
theorem mul_evalWord_of_forall {s s' : ℕ → G} {c : G} {w : List (ℕ × Bool)}
    (h : ∀ x ∈ w, c * s x.1 = s' x.1 * c) : c * evalWord s w = evalWord s' w * c := by
  induction w with
  | nil => simp [evalWord_nil]
  | cons x w ih =>
    obtain ⟨i, e⟩ := x
    have hi : c * s i = s' i * c := h (i, e) List.mem_cons_self
    have hl : c * evalLetter s (i, e) = evalLetter s' (i, e) * c := by
      cases e
      · rw [evalLetter_false, evalLetter_false, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hi,
          mul_inv_cancel_right]
      · exact hi
    rw [evalWord_cons, evalWord_cons, ← mul_assoc, hl, mul_assoc,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy), mul_assoc]

end Garside

namespace Soergel

namespace Symmetrizer

open Garside Braid

/-- A run of consecutive letters, cut in two. -/
theorem risingNat_add (a j k : ℕ) (e : Bool) :
    risingNat a (j + k) e = risingNat a j e ++ risingNat (a + j) k e := by
  simp [risingNat, List.range_add, add_assoc]

/-- A descending run of consecutive letters, cut in two. -/
theorem fallingNat_add (a j k : ℕ) (e : Bool) :
    fallingNat a (j + k) e = fallingNat (a + j) k e ++ fallingNat a j e := by
  rw [fallingNat, risingNat_add, List.reverse_append]
  rfl

/-- On `N + 1` strands, the value of a word on the first `N` strands moved by one strand is its
conjugate by `σ_0 ⋯ σ_{N-1}`. -/
theorem evalWord_shiftWord_one_eq_asc (N : ℕ) {u : List (ℕ × Bool)}
    (hu : ∀ x ∈ u, x.1 + 1 < N) :
    evalWord (BraidGroup.σNat (N + 1)) (shiftWord 1 u) =
      ascRun (BraidGroup.σNat (N + 1)) 0 N * evalWord (BraidGroup.σNat (N + 1)) u *
        (ascRun (BraidGroup.σNat (N + 1)) 0 N)⁻¹ := by
  rw [evalWord_shiftWord, eq_mul_inv_iff_mul_eq]
  refine (mul_evalWord_of_forall fun x hx => ?_).symm
  exact (artinFamily_σNat (N + 1)).ascRun_mul (Nat.zero_le _) (by have := hu x hx; omega)
    (by omega)

/-- On `N + 1` strands, the value of a word on the first `N` strands moved by one strand is its
conjugate by the inverse of `σ_{N-1} ⋯ σ_0`. -/
theorem evalWord_shiftWord_one_eq_desc (N : ℕ) {u : List (ℕ × Bool)}
    (hu : ∀ x ∈ u, x.1 + 1 < N) :
    evalWord (BraidGroup.σNat (N + 1)) (shiftWord 1 u) =
      (descRun (BraidGroup.σNat (N + 1)) 0 N)⁻¹ * evalWord (BraidGroup.σNat (N + 1)) u *
        descRun (BraidGroup.σNat (N + 1)) 0 N := by
  rw [evalWord_shiftWord, mul_assoc, eq_inv_mul_iff_mul_eq]
  exact mul_evalWord_of_forall fun x hx =>
    ((artinFamily_σNat (N + 1)).mul_descRun (Nat.zero_le _) (by have := hu x hx; omega)
      (by omega)).symm

/-- **A word moved by one strand**, as a conjugate by the ascending run: on `N + 1` strands,
`sh(u) = (σ_0 ⋯ σ_{N-1}) u (σ_0 ⋯ σ_{N-1})⁻¹` for a word `u` on the first `N` strands. -/
theorem mk_word_shiftWord_one (N : ℕ) {u : List (ℕ × Bool)} (hu : ∀ x ∈ u, x.1 + 1 < N) :
    BraidGroup.mk (N + 1) (FreeGroup.mk (word (N + 1) (shiftWord 1 u))) =
      BraidGroup.mk (N + 1) (FreeGroup.mk (word (N + 1)
        (risingNat 0 N true ++ u ++ fallingNat 0 N false))) := by
  refine mk_word_eq_of_evalWord_eq ?_
  rw [evalWord_shiftWord_one_eq_asc N hu]
  simp only [evalWord_append, evalWord_risingNat_true, evalWord_fallingNat_false]

/-- **A word moved by one strand**, with the run cut at the strand `l ≤ N`: on `N + 1` strands,
`sh(u) = g (c u c⁻¹) g⁻¹` with `g = σ_0 ⋯ σ_{l-1}` and `c = σ_l ⋯ σ_{N-1}`. -/
theorem mk_word_shiftWord_one_split {l N : ℕ} (hl : l ≤ N) {u : List (ℕ × Bool)}
    (hu : ∀ x ∈ u, x.1 + 1 < N) :
    BraidGroup.mk (N + 1) (FreeGroup.mk (word (N + 1) (shiftWord 1 u))) =
      BraidGroup.mk (N + 1) (FreeGroup.mk (word (N + 1)
        (risingNat 0 l true ++ (risingNat l (N - l) true ++ u ++ fallingNat l (N - l) false) ++
          Symmetrizer.inv (risingNat 0 l true)))) := by
  rw [mk_word_shiftWord_one N hu]
  have h1 : risingNat 0 N true = risingNat 0 l true ++ risingNat l (N - l) true := by
    have h := risingNat_add 0 l (N - l) true
    rwa [Nat.add_sub_cancel' hl, Nat.zero_add] at h
  have h2 : fallingNat 0 N false = fallingNat l (N - l) false ++ fallingNat 0 l false := by
    have h := fallingNat_add 0 l (N - l) false
    rwa [Nat.add_sub_cancel' hl, Nat.zero_add] at h
  have h3 : Symmetrizer.inv (risingNat 0 l true) = fallingNat 0 l false := by
    simp [Symmetrizer.inv, Garside.invWord, risingNat, fallingNat, Function.comp_def]
  rw [h1, h2, h3]
  simp only [List.append_assoc]

end Symmetrizer

end Soergel
