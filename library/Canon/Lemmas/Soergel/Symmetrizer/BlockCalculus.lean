import Canon.Lemmas.Soergel.Symmetrizer.BlockGrowth
import Canon.Lemmas.Soergel.Symmetrizer.Interchange

/-!
# The calculus of the blocks of a family of symmetrizers

For a family of symmetrizers `fam`, the block `fam.block l N` is the normalised symmetrizer on the
first `l` of `N` strands. This file carries the properties of the symmetrizers to the blocks.

## Main results

* `Soergel.KFamily.rightFreeUpToHtpy_block`: a block has a model that is free on the right.
* `Soergel.KFamily.htpyEquiv_block_tensor_rouquierEH_word`: a block absorbs, on the right, the
  complex of every braid word in the generators of its own strands, with the shift by the
  exponent sum of the word (on the left: `Soergel.KFamily.htpyEquiv_rouquierEH_word_tensor_block`).
* `Soergel.KFamily.htpyEquiv_positiveEH_tensor_block`,
  `Soergel.KFamily.htpyEquiv_block_tensor_positiveEH`: a block absorbs the positive crossings of
  its own strands, on both sides.
* `Soergel.KFamily.htpyEquiv_positiveEH_tensor_block_comm`: every positive crossing other than
  the one between the last strand of the block and the first added strand commutes with the
  block.
-/

noncomputable section

namespace Soergel

open BimoduleComplex Symmetrizer

variable {k : Type} [CommRing k]

namespace BimoduleComplex

/-- A complex that is free on the right stays free on the right when it is extended to more
variables. -/
theorem RightFree.extendTo {l : ℕ} {M : BimoduleComplex k l} (h : M.RightFree) {N : ℕ}
    (hN : l ≤ N) : (M.extendTo N).RightFree := by
  induction N, hN using Nat.le_induction with
  | base => rwa [extendTo_self]
  | succ N hN ih =>
    rw [extendTo_succ M hN]
    exact ih.extend

end BimoduleComplex

namespace KFamily

variable (fam : KFamily k)

/-- The normalised symmetrizer on the first `l` of `N` strands is homotopy equivalent to a
complex that is free as a right module. -/
theorem rightFreeUpToHtpy_block {l N : ℕ} (h : l ≤ N) : (fam.block l N).RightFreeUpToHtpy := by
  obtain ⟨X, hX, e⟩ := fam.rightFree l
  exact ⟨(X.shift _ _).extendTo N, (hX.shift _ _).extendTo h, (e.shift _ _).extendTo h⟩

/-! ### Absorption on the right -/

/-- A symmetrizer absorbs, on the right, the complex of every braid word on its strands, with
the shift by the exponent sum of the word. -/
theorem htpyEquiv_K_tensor_rouquierEH (l : ℕ) (w : List (Fin (l - 1) × Bool)) :
    HtpyEquiv ((fam.K l).tensor (rouquierEH k l w))
      ((fam.K l).shift (-wordExp w) (wordExp w)) := by
  induction w with
  | nil =>
    rw [wordExp_nil, neg_zero]
    exact (HtpyEquiv.rightUnit _).trans (HtpyEquiv.shift_zero _).symm
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    cases b
    · have h1 : HtpyEquiv ((fam.K l).tensor (rouquierEH k l ((i, false) :: w)))
          (((fam.K l).tensor (rouquierEH k l w)).shift 1 (-1)) :=
        (HtpyEquiv.assoc (fam.K l) (negativeEH k l i) (rouquierEH k l w)).symm.trans
          (((fam.absorbR_neg l i).tensor (HtpyEquiv.refl _)).trans
            ⟨HtpyData.shiftTensor _ _ _ _⟩)
      refine h1.trans ((ih.shift _ _).trans (HtpyEquiv.shift_shift _ _ _ _ _ ?_ ?_))
      · rw [wordExp_cons_false]; ring
      · rw [wordExp_cons_false]; ring
    · have h1 : HtpyEquiv ((fam.K l).tensor (rouquierEH k l ((i, true) :: w)))
          (((fam.K l).tensor (rouquierEH k l w)).shift (-1) 1) :=
        (HtpyEquiv.assoc (fam.K l) (positiveEH k l i) (rouquierEH k l w)).symm.trans
          (((fam.absorbR_pos l i).tensor (HtpyEquiv.refl _)).trans
            ⟨HtpyData.shiftTensor _ _ _ _⟩)
      refine h1.trans ((ih.shift _ _).trans (HtpyEquiv.shift_shift _ _ _ _ _ ?_ ?_))
      · rw [wordExp_cons_true]; ring
      · rw [wordExp_cons_true]; ring

/-- **Absorption by a block, on the right.** The normalised symmetrizer on the first `l` of `N`
strands absorbs, on the right, the complex of every braid word in the generators `σ_i` of its own
strands (`i + 1 < l`), with the shift by the exponent sum of the word. -/
theorem htpyEquiv_block_tensor_rouquierEH_word {l N : ℕ} (hN : l ≤ N) (u : List (ℕ × Bool))
    (hu : ∀ x ∈ u, x.1 + 1 < l) :
    HtpyEquiv ((fam.block l N).tensor (rouquierEH k N (word N u)))
      ((fam.block l N).shift (-wordExp (word l u)) (wordExp (word l u))) := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [block_self]
    exact ((HtpyEquiv.trans ⟨HtpyData.shiftTensor (fam.K l) (rouquierEH k l (word l u)) _ _⟩
      ((fam.htpyEquiv_K_tensor_rouquierEH l (word l u)).shift _ _))).trans
      (HtpyEquiv.shift_comm _ _ _ _ _)
  | succ N hN ih =>
    rw [fam.block_succ hN]
    have hu' : ∀ x ∈ u, x.1 + 1 < N := fun x hx => lt_of_lt_of_le (hu x hx) hN
    exact (((HtpyEquiv.refl _).tensor (htpyEquiv_rouquierEH_word_extend N u hu')).trans
      (HtpyEquiv.extend_tensor _ _).symm).trans (ih.extend.trans (HtpyEquiv.extend_shift _ _ _))

/-! ### Single crossings -/

section Crossing

variable {l N : ℕ} (h : l ≤ N) (i : Fin (N - 1)) (hi : i.val + 1 < l)

include h hi

/-- A positive crossing of the strands of a block is absorbed on the left. -/
theorem htpyEquiv_positiveEH_tensor_block :
    HtpyEquiv ((positiveEH k N i).tensor (fam.block l N)) ((fam.block l N).shift (-1) 1) := by
  have h1 := fam.htpyEquiv_rouquierEH_word_tensor_block h [(i.val, true)]
    (fun x hx => by rw [List.mem_singleton.1 hx]; exact hi)
  rw [word_cons_of_lt N i.val true [] i.isLt, word_cons_of_lt l i.val true [] (by omega),
    word_nil, word_nil] at h1
  have h2 : wordExp [((⟨i.val, by omega⟩ : Fin (l - 1)), true)] = 1 := by
    rw [wordExp_cons_true, wordExp_nil, add_zero]
  rw [h2] at h1
  exact ((HtpyEquiv.rightUnit (positiveEH k N i)).symm.tensor (HtpyEquiv.refl _)).trans h1

/-- A positive crossing of the strands of a block is absorbed on the right. -/
theorem htpyEquiv_block_tensor_positiveEH :
    HtpyEquiv ((fam.block l N).tensor (positiveEH k N i)) ((fam.block l N).shift (-1) 1) := by
  have h1 := fam.htpyEquiv_block_tensor_rouquierEH_word h [(i.val, true)]
    (fun x hx => by rw [List.mem_singleton.1 hx]; exact hi)
  rw [word_cons_of_lt N i.val true [] i.isLt, word_cons_of_lt l i.val true [] (by omega),
    word_nil, word_nil] at h1
  have h2 : wordExp [((⟨i.val, by omega⟩ : Fin (l - 1)), true)] = 1 := by
    rw [wordExp_cons_true, wordExp_nil, add_zero]
  rw [h2] at h1
  exact ((HtpyEquiv.refl _).tensor (HtpyEquiv.rightUnit (positiveEH k N i)).symm).trans h1

/-- A positive crossing of the strands of a block commutes with the block. -/
theorem htpyEquiv_positiveEH_tensor_block_comm_of_lt :
    HtpyEquiv ((positiveEH k N i).tensor (fam.block l N))
      ((fam.block l N).tensor (positiveEH k N i)) :=
  (fam.htpyEquiv_positiveEH_tensor_block h i hi).trans
    (fam.htpyEquiv_block_tensor_positiveEH h i hi).symm

end Crossing

/-- **Commutation with a block.** Every positive crossing other than the one between the last
strand of the block and the first added strand commutes with the block: the crossings of the
block are absorbed on both sides, and the crossings of the added strands pass through. -/
theorem htpyEquiv_positiveEH_tensor_block_comm {l N : ℕ} (h : l ≤ N) (i : Fin (N - 1))
    (hi : i.val + 1 ≠ l) :
    HtpyEquiv ((positiveEH k N i).tensor (fam.block l N))
      ((fam.block l N).tensor (positiveEH k N i)) := by
  rcases Nat.lt_or_ge (i.val + 1) l with h' | h'
  · exact fam.htpyEquiv_positiveEH_tensor_block_comm_of_lt h i h'
  · exact htpyEquiv_positiveEH_tensor_extendTo (fam.KE l) h i (by omega)

end KFamily

end Soergel
