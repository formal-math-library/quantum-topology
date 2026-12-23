import Canon.Lemmas.Soergel.Symmetrizer.TorusComplex
import Canon.Lemmas.Soergel.Symmetrizer.ExtendTwist
import Canon.Lemmas.Soergel.Symmetrizer.GrowthRule
import Canon.Lemmas.Soergel.Symmetrizer.Words
import Canon.Lemmas.Soergel.Symmetrizer.WordAction
import Canon.Lemmas.Soergel.ExtendTensor

/-!
# The growth triangle for the blocks of a family of symmetrizers

For a family of symmetrizers `fam`, the block `fam.block l N` is the normalised symmetrizer on the
first `l` of `N` strands. This file carries the two properties of the family that the growth step
of the induction of Elias and Hogancamp uses from the symmetrizers themselves to the blocks, and
proves the growth step.

## Main results

* `Soergel.KFamily.htpyEquiv_rouquierEH_word_tensor_block`: a block absorbs, on the left, the
  complex of every braid word in the generators of its own strands, with the shift by the
  exponent sum of the word.
* `Soergel.KFamily.isCone_block_succ`: the block on `l + 1` strands is the mapping cone of a
  chain map `Q^(2-l) T^l (Y ⊗ E) → Q^(-l) T^l (X ⊗ E)`, with `E` the block on `l` strands, `X` the
  complex of `σ_0 ⋯ σ_{l-1}` and `Y` that of the inverse letters.
* `Soergel.KFamily.isCone_rouquierEH_word_tensor_block_succ`: **the growth step.** For every
  braid word `u`, the complex `F(u) ⊗ E'`, with `E'` the block on `l + 1` strands, is the mapping
  cone of a chain map `Q² (F(u) ⊗ E) → F(u σ_{l-1} ⋯ σ_0 σ_0 ⋯ σ_{l-1}) ⊗ E`.
* `Soergel.KFamily.isFreeOfParity_rouquierEH_word_wrap_tensor_block`: the growth step for the
  ranks of the triply graded homology, when the homology of the two ends is free and concentrated
  in the homological degrees of one parity.
-/

noncomputable section

namespace Soergel

open BimoduleComplex Symmetrizer

variable {k : Type} [CommRing k]

namespace BimoduleComplex

variable {n : ℕ}

/-- Two shifts commute. -/
theorem HtpyEquiv.shift_comm (M : BimoduleComplex k n) (a b c d : ℤ) :
    HtpyEquiv ((M.shift a b).shift c d) ((M.shift c d).shift a b) :=
  (HtpyEquiv.shift_shift M a b c d rfl rfl).trans
    (HtpyEquiv.shift_shift M c d a b (add_comm c a) (add_comm d b)).symm

/-- A shift of the right factor of a tensor product, followed by a shift of the product. -/
theorem HtpyEquiv.tensorShift_shift (M X : BimoduleComplex k n) (a b c d : ℤ) {e f : ℤ}
    (he : a + c = e) (hf : b + d = f) :
    HtpyEquiv ((M.tensor (X.shift a b)).shift c d) ((M.tensor X).shift e f) :=
  ((HtpyEquiv.tensorShift M X a b).shift c d).trans
    (HtpyEquiv.shift_shift (M.tensor X) a b c d he hf)

/-- Adding a variable to a shifted tensor product. -/
theorem HtpyEquiv.extend_tensor_shift (M X : BimoduleComplex k n) (a b : ℤ) :
    HtpyEquiv ((M.tensor X).shift a b).extend ((M.extend.tensor X.extend).shift a b) :=
  (HtpyEquiv.extend_shift (M.tensor X) a b).trans ((HtpyEquiv.extend_tensor M X).shift a b)

end BimoduleComplex

theorem wordExp_cons_true {n : ℕ} (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    wordExp ((i, true) :: w) = 1 + wordExp w := by
  rw [wordExp_cons]
  rfl

theorem wordExp_cons_false {n : ℕ} (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    wordExp ((i, false) :: w) = -1 + wordExp w := by
  rw [wordExp_cons]
  rfl

/-- The exponent sum of a word of generators is its length. -/
theorem wordExp_eq_length {n : ℕ} {w : List (Fin (n - 1) × Bool)} (h : ∀ x ∈ w, x.2 = true) :
    wordExp w = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    obtain rfl : b = true := h (i, b) List.mem_cons_self
    rw [wordExp_cons_true, ih fun y hy => h y (List.mem_cons_of_mem _ hy), List.length_cons]
    push_cast
    ring

namespace Symmetrizer

theorem fst_lt_of_mem_risingNat {a l : ℕ} {e : Bool} {x : ℕ × Bool} (hx : x ∈ risingNat a l e) :
    x.1 < a + l := by
  simp only [risingNat, List.mem_map, List.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  exact Nat.add_lt_add_left hj a

theorem fst_lt_of_mem_fallingNat {a l : ℕ} {e : Bool} {x : ℕ × Bool}
    (hx : x ∈ fallingNat a l e) : x.1 < a + l :=
  fst_lt_of_mem_risingNat (List.mem_reverse.1 hx)

/-- The exponent sum of the word `σ_{l-1} ⋯ σ_0` on more than `l` strands is `l`. -/
theorem wordExp_word_fallingNat_true {N l : ℕ} (hN : l + 1 ≤ N) :
    wordExp (word N (fallingNat 0 l true)) = l := by
  rw [word_fallingNat, wordExp_eq_length, falling, List.length_reverse,
    length_rising true (by omega)]
  intro x hx
  exact (mem_rising (List.mem_reverse.1 hx)).1

end Symmetrizer

namespace KFamily

variable (fam : KFamily k)

/-- A symmetrizer absorbs, on the left, the complex of every braid word on its strands, with the
shift by the exponent sum of the word. -/
theorem htpyEquiv_rouquierEH_tensor_K (l : ℕ) (w : List (Fin (l - 1) × Bool)) :
    HtpyEquiv ((rouquierEH k l w).tensor (fam.K l))
      ((fam.K l).shift (-wordExp w) (wordExp w)) := by
  induction w with
  | nil =>
    rw [wordExp_nil, neg_zero]
    exact (HtpyEquiv.leftUnit _).trans (HtpyEquiv.shift_zero _).symm
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    cases b
    · have h1 : HtpyEquiv ((rouquierEH k l ((i, false) :: w)).tensor (fam.K l))
          (((negativeEH k l i).tensor (fam.K l)).shift (-wordExp w) (wordExp w)) :=
        (HtpyEquiv.assoc (negativeEH k l i) (rouquierEH k l w) (fam.K l)).trans
          (((HtpyEquiv.refl _).tensor ih).trans (HtpyEquiv.tensorShift _ _ _ _))
      refine h1.trans (((fam.absorbL_neg l i).shift _ _).trans
        (HtpyEquiv.shift_shift _ _ _ _ _ ?_ ?_))
      · rw [wordExp_cons_false]; ring
      · rw [wordExp_cons_false]
    · have h1 : HtpyEquiv ((rouquierEH k l ((i, true) :: w)).tensor (fam.K l))
          (((positiveEH k l i).tensor (fam.K l)).shift (-wordExp w) (wordExp w)) :=
        (HtpyEquiv.assoc (positiveEH k l i) (rouquierEH k l w) (fam.K l)).trans
          (((HtpyEquiv.refl _).tensor ih).trans (HtpyEquiv.tensorShift _ _ _ _))
      refine h1.trans (((fam.absorbL_pos l i).shift _ _).trans
        (HtpyEquiv.shift_shift _ _ _ _ _ ?_ ?_))
      · rw [wordExp_cons_true]; ring
      · rw [wordExp_cons_true]

/-- **Absorption by a block.** The normalised symmetrizer on the first `l` of `N` strands
absorbs, on the left, the complex of every braid word in the generators `σ_i` of its own strands
(`i + 1 < l`), with the shift by the exponent sum of the word. -/
theorem htpyEquiv_rouquierEH_word_tensor_block {l N : ℕ} (hN : l ≤ N) (u : List (ℕ × Bool))
    (hu : ∀ x ∈ u, x.1 + 1 < l) :
    HtpyEquiv ((rouquierEH k N (word N u)).tensor (fam.block l N))
      ((fam.block l N).shift (-wordExp (word l u)) (wordExp (word l u))) := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [block_self]
    exact ((HtpyEquiv.tensorShift (rouquierEH k l (word l u)) (fam.K l) _ _).trans
      ((fam.htpyEquiv_rouquierEH_tensor_K l (word l u)).shift _ _)).trans
      (HtpyEquiv.shift_comm _ _ _ _ _)
  | succ N hN ih =>
    rw [fam.block_succ hN]
    have hu' : ∀ x ∈ u, x.1 + 1 < N := fun x hx => lt_of_lt_of_le (hu x hx) hN
    exact (((htpyEquiv_rouquierEH_word_extend N u hu').tensor (HtpyEquiv.refl _)).trans
      (HtpyEquiv.extend_tensor _ _).symm).trans (ih.extend.trans (HtpyEquiv.extend_shift _ _ _))

/-- **The triangle of the blocks.** For `1 ≤ l < N`, the normalised symmetrizer on the first
`l + 1` of `N` strands is the mapping cone of a chain map
`Q^(2-l) T^l (Y ⊗ E) → Q^(-l) T^l (X ⊗ E)`, where `E` is the normalised symmetrizer on the first
`l` strands, `X` is the complex of the word `σ_0 ⋯ σ_{l-1}` and `Y` that of the inverse
letters. -/
theorem isCone_block_succ {l N : ℕ} (hl : 1 ≤ l) (hN : l + 1 ≤ N) :
    IsCone (fam.block (l + 1) N)
      (((rouquierEH k N (word N (risingNat 0 l false))).tensor (fam.block l N)).shift
        (2 - (l : ℤ)) l)
      (((rouquierEH k N (word N (risingNat 0 l true))).tensor (fam.block l N)).shift
        (-(l : ℤ)) l) := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [block_self, fam.block_succ (le_refl l), block_self, word_risingNat, word_risingNat]
    have hs : (((l + 1).choose 2 : ℕ) : ℤ) = l + ((l.choose 2 : ℕ) : ℤ) := by
      rw [Nat.choose_succ_succ' l 1, Nat.choose_one_right]
      push_cast
      ring
    refine ((fam.grow l hl).shift (-((l + 1).choose 2 : ℤ)) ((l + 1).choose 2 : ℤ)).congr ?_ ?_
    · exact (HtpyEquiv.shift_shift _ 2 0 _ _ rfl rfl).trans
        ((((HtpyEquiv.refl _).tensor (HtpyEquiv.extend_shift (fam.K l) _ _)).shift _ _).trans
          (HtpyEquiv.tensorShift_shift _ _ _ _ _ _ (by rw [hs]; ring) (by rw [hs]; ring))).symm
    · exact ((((HtpyEquiv.refl _).tensor (HtpyEquiv.extend_shift (fam.K l) _ _)).shift _ _).trans
          (HtpyEquiv.tensorShift_shift _ _ _ _ _ _ (by rw [hs]; ring) (by rw [hs]; ring))).symm
  | succ N hN ih =>
    rw [fam.block_succ hN, fam.block_succ (by omega : l ≤ N)]
    have hu : ∀ e : Bool, ∀ x ∈ risingNat 0 l e, x.1 + 1 < N := fun e x hx => by
      have := fst_lt_of_mem_risingNat hx
      omega
    exact ih.extend.congr
      ((HtpyEquiv.extend_tensor_shift _ _ _ _).trans
        (((htpyEquiv_rouquierEH_word_extend N _ (hu false)).symm.tensor (HtpyEquiv.refl _)).shift
          _ _))
      ((HtpyEquiv.extend_tensor_shift _ _ _ _).trans
        (((htpyEquiv_rouquierEH_word_extend N _ (hu true)).symm.tensor (HtpyEquiv.refl _)).shift
          _ _))

/-- **The growth step.** For `1 ≤ l < N` and every braid word `u`, the complex `F(u) ⊗ E'`, with
`E'` the normalised symmetrizer on the first `l + 1` of `N` strands, is the mapping cone of a
chain map `Q² (F(u) ⊗ E) → F(u σ_{l-1} ⋯ σ_0 σ_0 ⋯ σ_{l-1}) ⊗ E`, with `E` the normalised
symmetrizer on the first `l` strands: in the second complex the strand `l + 1` wraps once around
the first `l` strands. -/
theorem isCone_rouquierEH_word_tensor_block_succ {l N : ℕ} (hl : 1 ≤ l) (hN : l + 1 ≤ N)
    (u : List (ℕ × Bool)) :
    IsCone ((rouquierEH k N (word N u)).tensor (fam.block (l + 1) N))
      (((rouquierEH k N (word N u)).tensor (fam.block l N)).shift 2 0)
      ((rouquierEH k N (word N (u ++ fallingNat 0 l true ++ risingNat 0 l true))).tensor
        (fam.block l N)) := by
  have hinv : HtpyEquiv ((rouquierEH k N (word N (fallingNat 0 l true))).tensor
      (rouquierEH k N (word N (risingNat 0 l false)))) (regular k N) := by
    have h : risingNat 0 l false = Symmetrizer.inv (fallingNat 0 l true) := by
      rw [risingNat_false, fallingNat_true]
    rw [h]
    exact (htpyEquiv_rouquierEH_word_append N _ _).symm.trans (htpyEquiv_rouquierEH_word_inv N _)
  have habs : HtpyEquiv ((rouquierEH k N (word N (fallingNat 0 l true))).tensor
      (fam.block (l + 1) N)) ((fam.block (l + 1) N).shift (-(l : ℤ)) l) := by
    have h := fam.htpyEquiv_rouquierEH_word_tensor_block hN (fallingNat 0 l true)
      fun x hx => by
        have := fst_lt_of_mem_fallingNat hx
        omega
    rwa [wordExp_word_fallingNat_true (le_refl (l + 1))] at h
  refine ((fam.isCone_block_succ hl hN).tensor_of_absorb (sub_eq_add_neg 2 (l : ℤ)) hinv habs
    (rouquierEH k N (word N u))).congr (HtpyEquiv.refl _) ?_
  exact ((((htpyEquiv_rouquierEH_word_append N (u ++ fallingNat 0 l true)
    (risingNat 0 l true)).trans ((htpyEquiv_rouquierEH_word_append N u
      (fallingNat 0 l true)).tensor (HtpyEquiv.refl _))).tensor (HtpyEquiv.refl _)).trans
    ((HtpyEquiv.assoc _ _ _).trans (HtpyEquiv.assoc _ _ _))).symm

/-- **The growth step, for the ranks.** For `1 ≤ l < N` and a braid word `u`, let `E` and `E'` be
the normalised symmetrizers on the first `l` and on the first `l + 1` of `N` strands. If the
triply graded homologies of `F(u) ⊗ E` and of `F(u) ⊗ E'` are free and concentrated in the
homological degrees of the parity of `p`, then so is that of
`F(u σ_{l-1} ⋯ σ_0 σ_0 ⋯ σ_{l-1}) ⊗ E`, and its rank in the internal degree `a` is the rank of
that of `F(u) ⊗ E` in the internal degree `a - 2` plus the rank of that of `F(u) ⊗ E'` in the
internal degree `a`. -/
theorem isFreeOfParity_rouquierEH_word_wrap_tensor_block [Nontrivial k] {l N : ℕ} (hl : 1 ≤ l)
    (hN : l + 1 ≤ N) (u : List (ℕ × Bool)) {p : ℤ}
    (h₁ : HHH.IsFreeOfParity ((rouquierEH k N (word N u)).tensor (fam.block l N)) p)
    (h₂ : HHH.IsFreeOfParity ((rouquierEH k N (word N u)).tensor (fam.block (l + 1) N)) p) :
    HHH.IsFreeOfParity ((rouquierEH k N
        (word N (u ++ fallingNat 0 l true ++ risingNat 0 l true))).tensor (fam.block l N)) p ∧
      ∀ a j b : ℤ, Module.finrank k (HHH ((rouquierEH k N
          (word N (u ++ fallingNat 0 l true ++ risingNat 0 l true))).tensor (fam.block l N))
            a j b) =
        Module.finrank k (HHH ((rouquierEH k N (word N u)).tensor (fam.block l N)) (a - 2) j b) +
          Module.finrank k
            (HHH ((rouquierEH k N (word N u)).tensor (fam.block (l + 1) N)) a j b) := by
  have eM : ∀ a j b : ℤ, Nonempty
      (HHH (((rouquierEH k N (word N u)).tensor (fam.block l N)).shift 2 0) a j b ≃ₗ[k]
        HHH ((rouquierEH k N (word N u)).tensor (fam.block l N)) (a + -2) j (b + 0)) :=
    fun a j b => HHH.nonempty_linearEquiv_shift _ 2 0 a j b _ _ (by ring) (by ring)
  have hM := h₁.of_linearEquiv (-2) 0 eM
  rw [add_zero] at hM
  obtain ⟨hfree, hrank⟩ :=
    (fam.isCone_rouquierEH_word_tensor_block_succ hl hN u).isFreeOfParity_target hM h₂
  refine ⟨hfree, fun a j b => ?_⟩
  obtain ⟨e⟩ := eM a j b
  rw [hrank a j b, e.finrank_eq, add_zero, ← sub_eq_add_neg]

end KFamily

end Soergel
