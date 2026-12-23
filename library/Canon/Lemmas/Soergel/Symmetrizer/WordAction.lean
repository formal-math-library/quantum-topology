import Canon.Lemmas.Soergel.Symmetrizer.Invertible
import Canon.Lemmas.Soergel.Invariance
import Canon.Lemmas.Soergel.Normalisation

/-!
# The action of braid words on complexes of graded bimodules

For a braid word `w = x₁ ⋯ x_r` and a complex `W` of graded bimodules, `Soergel.wordTensor w W`
is the tensor product `F(x₁) ⊗ (F(x₂) ⊗ (⋯ ⊗ (F(x_r) ⊗ W)))` of `W` with the complexes of the
letters of `w`, in the normalisation of Elias and Hogancamp; for `W = R` it is the Rouquier
complex of `w`.  This file contains the calculus of this action up to homotopy:

* it is the tensor product with the Rouquier complex (`htpyEquiv_wordTensor`), it respects
  homotopy equivalences (`HtpyEquiv.wordTensor`) and internal and homological shifts
  (`htpyEquiv_wordTensor_shift`), and it depends only on the braid of the word
  (`htpyEquiv_wordTensor_of_mk_eq`);
* the inverse word acts by the inverse (`htpyEquiv_wordTensor_invRev_right`), so that the action
  does not change the vanishing of chain maps up to homotopy (`nullHom_wordTensor_iff`) and a
  word can be moved from one side of a group of chain maps to the other
  (`nullHom_wordTensor_left_iff`, `nullHom_wordTensor_right_iff`);
* absorption: a word all of whose letters `σ_i^{±1}` have `B_i ⊗ W` contractible acts on `W` by
  the shift by its exponent sum (`htpyEquiv_wordTensor_of_contractible`).
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The complex of a letter of a braid word, in the normalisation of Elias and Hogancamp:
`B_i → R(1)` for the generator `σ_i` and `R(-1) → B_i` for its inverse. -/
def letterEH (k : Type) [CommRing k] (n : ℕ) (x : Fin (n - 1) × Bool) : BimoduleComplex k n :=
  if x.2 then positiveEH k n x.1 else negativeEH k n x.1

/-- The complex of a letter of a braid word is invertible up to homotopy. -/
theorem isInvertible_letterEH (x : Fin (n - 1) × Bool) : IsInvertible (letterEH k n x) := by
  obtain ⟨i, b⟩ := x
  cases b
  · exact isInvertible_negativeEH k n i
  · exact isInvertible_positiveEH k n i

/-- The tensor product of a complex `W` with the complexes of the letters of a braid word,
bracketed to the right: `F(x₁) ⊗ (F(x₂) ⊗ (⋯ ⊗ (F(x_r) ⊗ W)))`. -/
def wordTensor (w : List (Fin (n - 1) × Bool)) (W : BimoduleComplex k n) : BimoduleComplex k n :=
  w.foldr (fun x M => (letterEH k n x).tensor M) W

section Basic

variable (W : BimoduleComplex k n)

theorem wordTensor_append (u v : List (Fin (n - 1) × Bool)) :
    wordTensor (u ++ v) W = wordTensor u (wordTensor v W) :=
  List.foldr_append

end Basic

section Equivalences

variable {W W' : BimoduleComplex k n}

/-- The action of a braid word respects homotopy equivalences. -/
theorem HtpyEquiv.wordTensor (w : List (Fin (n - 1) × Bool)) (h : HtpyEquiv W W') :
    HtpyEquiv (wordTensor w W) (wordTensor w W') := by
  induction w with
  | nil => exact h
  | cons x w ih => exact (HtpyEquiv.refl _).tensor ih

variable (W)

/-- The action of a braid word is the tensor product with its Rouquier complex. -/
theorem htpyEquiv_wordTensor (w : List (Fin (n - 1) × Bool)) :
    HtpyEquiv (wordTensor w W) ((rouquierEH k n w).tensor W) := by
  induction w with
  | nil => exact (HtpyEquiv.leftUnit W).symm
  | cons x w ih => exact ((HtpyEquiv.refl _).tensor ih).trans (HtpyEquiv.assoc _ _ _).symm

/-- The action of a braid word depends only on the braid of the word, up to homotopy
equivalence. -/
theorem htpyEquiv_wordTensor_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    HtpyEquiv (wordTensor w W) (wordTensor w' W) :=
  ((htpyEquiv_wordTensor W w).trans
    ((rouquierEH_htpyEquiv_of_mk_eq k n w w' h).tensor (HtpyEquiv.refl W))).trans
    (htpyEquiv_wordTensor W w').symm

/-- A braid word undoes the action of its inverse word. -/
theorem htpyEquiv_wordTensor_invRev_right (w : List (Fin (n - 1) × Bool)) :
    HtpyEquiv (wordTensor w (wordTensor (FreeGroup.invRev w) W)) W := by
  rw [← wordTensor_append]
  refine htpyEquiv_wordTensor_of_mk_eq W (w' := []) ?_
  rw [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_cancel]
  rfl

/-- The action of a braid word commutes with shifts of the two gradings. -/
theorem htpyEquiv_wordTensor_shift (w : List (Fin (n - 1) × Bool)) (a b : ℤ) :
    HtpyEquiv (wordTensor w (W.shift a b)) ((wordTensor w W).shift a b) := by
  induction w with
  | nil => exact HtpyEquiv.refl _
  | cons x w ih =>
    exact ((HtpyEquiv.refl _).tensor ih).trans (HtpyEquiv.tensorShift _ _ a b)

end Equivalences

section NullHom

variable {A B : BimoduleComplex k n}

/-- The action of a braid word does not change the vanishing of the chain maps of a given
bidegree up to homotopy. -/
theorem nullHom_wordTensor_iff (w : List (Fin (n - 1) × Bool)) {a b : ℤ} :
    NullHom (wordTensor w A) (wordTensor w B) a b ↔ NullHom A B a b := by
  induction w with
  | nil => exact Iff.rfl
  | cons x w ih => exact (isInvertible_letterEH x).nullHom_tensorLeft_iff.trans ih

/-- A braid word acting on the source of chain maps can be moved to the target as the inverse
word: the chain maps `w · A → B` of a given bidegree are all null-homotopic exactly when the
chain maps `A → w⁻¹ · B` are. -/
theorem nullHom_wordTensor_left_iff (w : List (Fin (n - 1) × Bool)) {a b : ℤ} :
    NullHom (wordTensor w A) B a b ↔ NullHom A (wordTensor (FreeGroup.invRev w) B) a b := by
  rw [← nullHom_wordTensor_iff w (A := A),
    NullHom.htpyEquiv_right_iff (htpyEquiv_wordTensor_invRev_right B w)]

/-- A braid word acting on the target of chain maps can be moved to the source as the inverse
word: the chain maps `A → w · B` of a given bidegree are all null-homotopic exactly when the
chain maps `w⁻¹ · A → B` are. -/
theorem nullHom_wordTensor_right_iff (w : List (Fin (n - 1) × Bool)) {a b : ℤ} :
    NullHom A (wordTensor w B) a b ↔ NullHom (wordTensor (FreeGroup.invRev w) A) B a b := by
  rw [← nullHom_wordTensor_iff w (B := B),
    NullHom.htpyEquiv_left_iff (htpyEquiv_wordTensor_invRev_right A w)]

end NullHom

section Absorption

/-- The exponent sum of a braid word: the number of its positive letters minus the number of
its negative letters. -/
def wordExp (w : List (Fin (n - 1) × Bool)) : ℤ :=
  (w.map fun x => if x.2 then (1 : ℤ) else -1).sum

theorem wordExp_nil : wordExp ([] : List (Fin (n - 1) × Bool)) = 0 := rfl

theorem wordExp_cons (x : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    wordExp (x :: w) = (if x.2 then 1 else -1) + wordExp w := by
  simp [wordExp]

theorem wordExp_append (u v : List (Fin (n - 1) × Bool)) :
    wordExp (u ++ v) = wordExp u + wordExp v := by
  simp [wordExp]

theorem wordExp_invRev (w : List (Fin (n - 1) × Bool)) :
    wordExp (FreeGroup.invRev w) = -wordExp w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    have h : FreeGroup.invRev ((i, b) :: w) = FreeGroup.invRev w ++ [(i, !b)] := by
      simp [FreeGroup.invRev]
    rw [h, wordExp_append, ih, wordExp_cons, wordExp_cons, wordExp_nil]
    cases b <;> simp

variable {W : BimoduleComplex k n}

/-- Absorption of a braid word: if `B_i ⊗ W` is contractible for every letter `σ_i^{±1}` of the
word, the word acts on `W` by the shift by its exponent sum `e`: `w · W ≃ W(e)[-e]`. -/
theorem htpyEquiv_wordTensor_of_contractible {w : List (Fin (n - 1) × Bool)}
    (hW : ∀ x ∈ w, Contractible ((soergel k n x.1).tensor W)) :
    HtpyEquiv (wordTensor w W) (W.shift (-wordExp w) (wordExp w)) := by
  induction w with
  | nil => exact (HtpyEquiv.shift_zero W).symm
  | cons x w ih =>
    have ih' := ih fun y hy => hW y (List.mem_cons_of_mem x hy)
    have hx := hW x List.mem_cons_self
    obtain ⟨i, b⟩ := x
    have h1 : HtpyEquiv (wordTensor ((i, b) :: w) W)
        (((letterEH k n (i, b)).tensor W).shift (-wordExp w) (wordExp w)) :=
      ((HtpyEquiv.refl _).tensor ih').trans (HtpyEquiv.tensorShift _ _ _ _)
    cases b
    · refine h1.trans (((htpyEquiv_negativeEH_tensor_of_contractible i hx).shift _ _).trans
        (HtpyEquiv.shift_shift W _ _ _ _ ?_ ?_))
      · rw [wordExp_cons]; simp; ring
      · rw [wordExp_cons]; simp
    · refine h1.trans (((htpyEquiv_positiveEH_tensor_of_contractible i hx).shift _ _).trans
        (HtpyEquiv.shift_shift W _ _ _ _ ?_ ?_))
      · rw [wordExp_cons]; simp; ring
      · rw [wordExp_cons]; simp

end Absorption

end Soergel
