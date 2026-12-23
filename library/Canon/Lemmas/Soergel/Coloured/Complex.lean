import Canon.Lemmas.Braid.Cable.Relations
import Canon.Lemmas.QuantumInvariant.TypeACabling.BundleBraid
import Canon.Lemmas.Soergel.Coloured.DimSeries
import Canon.Lemmas.Soergel.Coloured.Finite

/-!
# The complex of a coloured braid word

A braid word on `n` strands whose slots carry the numbers `s` of parallel strands has a cabled
braid, and its coloured complex is the Rouquier complex of this braid tensored with the block
bimodule `R ⊗_{R^P} R` of the blocks at its end (`Soergel.colouredComplex`).  The dimensions of
its triply graded homology form the series `Soergel.colouredSeries`, which depend on the word
only through its braid.  Splitting a word shows how the blocks move along it.

## Main results

* `Braid.cableExchange_eq_relabel`, `Braid.cableBraid_eq_relabel`: cables counted from later
  slots.
* `Soergel.colouredSeries_eq_of_mk_eq`: the series depend only on the braid.
* `Soergel.colouredSeries_coeff`: the coefficients of the series are the dimensions.
-/

noncomputable section

namespace Braid

variable {n : ℕ} (s : Fin n → ℕ) {N : ℕ} (hN : ∑ a, s a = N)

/-- The sum of the sizes of the cables, counted by slots. -/
theorem sum_cableSizes_symm {n : ℕ} (s : Fin n → ℕ) {N : ℕ} (hN : ∑ a, s a = N)
    (e₀ : Fin n ≃ Fin n) : ∑ a, (s ∘ e₀.symm) a = N :=
  (Equiv.sum_comp e₀.symm s).trans hN

/-- Numbering the cables by the slots they stand in at a later moment does not move a strand. -/
theorem cableSlot_relabel (e₀ e : Fin n ≃ Fin n) (a : Fin n) (j : Fin (s a)) :
    cableSlot (s ∘ e₀.symm) (sum_cableSizes_symm s hN e₀) (e₀.symm.trans e)
        ⟨e₀ a, ⟨j.val, by simp⟩⟩ = cableSlot s hN e ⟨a, j⟩ := by
  refine Fin.ext ?_
  rw [QuantumInvariant.val_cableSlot (fun x : ℕ => x) (s ∘ e₀.symm),
    QuantumInvariant.val_cableSlot (fun x : ℕ => x) s]
  have hκ : (s ∘ e₀.symm) ∘ (e₀.symm.trans e).symm = s ∘ e.symm := funext fun x => by simp
  rw [hκ]
  simp

/-- An exchange of slots does not change when the cables are counted from other slots. -/
theorem cableExchange_eq_relabel (e₀ e e' : Fin n ≃ Fin n) :
    cableExchange s hN e e' = cableExchange (s ∘ e₀.symm) (sum_cableSizes_symm s hN e₀)
      (e₀.symm.trans e) (e₀.symm.trans e') := by
  refine Equiv.ext fun x => ?_
  obtain ⟨⟨a, j⟩, rfl⟩ := (cableSlot s hN e').surjective x
  conv_rhs => rw [← cableSlot_relabel s hN e₀ e' a j]
  simp only [cableExchange, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact (cableSlot_relabel s hN e₀ e a j).symm

/-- The cabled braid of a word does not change when the cables are counted from other slots. -/
theorem cableBraid_eq_relabel (w : List (Fin (n - 1) × Bool)) (e₀ e : Fin n ≃ Fin n) :
    cableBraid s hN w e =
      cableBraid (s ∘ e₀.symm) (sum_cableSizes_symm s hN e₀) w (e₀.symm.trans e) := by
  induction w generalizing e with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    rw [cableBraid, cableBraid, ih (e.trans (slotSwap i))]
    refine congrArg₂ (· * ·) ?_ rfl
    cases b
    · rw [cableStep_eq_false, cableStep_eq_false, cableExchange_eq_relabel s hN e₀]
      rfl
    · rw [cableStep_eq_true, cableStep_eq_true, cableExchange_eq_relabel s hN e₀]
      rfl

/-- The block, counted by slots, of a strand of cables of sizes `s` in their first slots. -/
def cableBlock (x : Fin N) : Fin n := ((cableSlot s hN (Equiv.refl _)).symm x).1

/-- The blocks at the end of a word: the cables counted by their slots there. -/
def cableEndBlock (w : List (Fin (n - 1) × Bool)) (x : Fin N) : Fin n :=
  cableBlock (s ∘ (slotsAfter w (Equiv.refl _)).symm)
    (sum_cableSizes_symm s hN (slotsAfter w (Equiv.refl _))) x

end Braid

namespace Soergel

open Braid BimoduleComplex

variable (k : Type) [CommRing k] {n : ℕ} (s : Fin n → ℕ) {N : ℕ} (hN : ∑ a, s a = N)

/-- The complex of a coloured word: the Rouquier complex of its cable, tensored with the bimodule
of the blocks at its end. -/
def colouredComplex (w : List (Fin (n - 1) × Bool)) : BimoduleComplex k N :=
  (rouquierBraid k N (cableBraid s hN w (Equiv.refl _))).tensor
    (blockBimodule k (cableEndBlock s hN w))

variable (K : Type) [Field K]

/-- The dimensions of the triply graded homology of a coloured word in Hochschild degree `j` and
homological degree `b`. -/
def colouredSeries (w : List (Fin (n - 1) × Bool)) (j b : ℤ) : LaurentSeries ℤ :=
  hhhSeries (colouredComplex K s rfl w) j b

/-- The number of strands of the cable may be given in any form. -/
theorem colouredSeries_eq (w : List (Fin (n - 1) × Bool)) (j b : ℤ) :
    colouredSeries s K w j b = hhhSeries (colouredComplex K s hN w) j b := by
  subst hN
  rfl

/-- **The series of a coloured word depend only on its braid.** -/
theorem colouredSeries_eq_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) (j b : ℤ) :
    colouredSeries s K w j b = colouredSeries s K w' j b := by
  unfold colouredSeries colouredComplex cableEndBlock
  obtain ⟨h₁, h₂⟩ := slotsAfter_cableBraid_eq_of_mk_eq s rfl h (Equiv.refl (Fin n))
  simp only [h₁, h₂]

/-- The homology of a coloured word is finite in each degree and bounded below. -/
theorem finite_colouredComplex (w : List (Fin (n - 1) × Bool)) (j b : ℤ) :
    (∀ a, Module.Finite K (HHH (colouredComplex K s hN w) a j b)) ∧
      BddBelow (Function.support fun a : ℤ =>
        Module.finrank K (HHH (colouredComplex K s hN w) a j b)) := by
  obtain ⟨X, d, e, hX⟩ := exists_pieceBound_rouquierBraid_tensor_blockBimodule (K := K)
    (cableBraid s hN w (Equiv.refl _)) (cableEndBlock s hN w)
  exact finite_HHH_of_htpyEquiv e hX j b

/-- The coefficients of the series are the dimensions. -/
theorem colouredSeries_coeff (w : List (Fin (n - 1) × Bool)) (a j b : ℤ) :
    (colouredSeries s K w j b).coeff a =
      Module.finrank K (HHH (colouredComplex K s hN w) a j b) := by
  rw [colouredSeries_eq s hN K]
  exact hhhSeries_coeff (finite_colouredComplex s hN K w j b).2 a

end Soergel
