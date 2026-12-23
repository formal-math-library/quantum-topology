import Canon.Lemmas.Braid.Cable.InnerLetters
import Canon.Lemmas.Soergel.BlockBimodule.Commutation
import Canon.Lemmas.Soergel.Coloured.Free
import Canon.Lemmas.Soergel.Coloured.Markov

/-!
# Block bimodules slide through cables

The Rouquier complex of a cabled braid carries the block bimodule of the cables at its end to the
one of the cables at its start, since the braid carries every letter inside a cable to the letter
between the same strands.

## Main results

* `Soergel.htpyEquiv_blockBimodule_tensor_cableBraid`.
-/

noncomputable section

namespace Braid

variable {n : ℕ} (s : Fin n → ℕ) {N : ℕ} (hN : ∑ a, s a = N)

/-- The blocks at the end of a word, read by the cables. -/
theorem cableEndBlock_eq (w : List (Fin (n - 1) × Bool)) (x : Fin N) :
    cableEndBlock s hN w x = slotsAfter w (Equiv.refl _)
      ((cableSlot s hN (slotsAfter w (Equiv.refl _))).symm x).1 := by
  set e := slotsAfter w (Equiv.refl (Fin n))
  obtain ⟨⟨a, j⟩, rfl⟩ := (cableSlot s hN e).surjective x
  rw [Equiv.symm_apply_apply]
  have h := cableSlot_relabel s hN e e a j
  rw [Equiv.symm_trans_self] at h
  unfold cableEndBlock cableBlock
  rw [← h, Equiv.symm_apply_apply]

end Braid

namespace Soergel

open Braid BimoduleComplex

variable (k : Type) [Field k] {n : ℕ}

/-- **Block bimodules slide through cables.** -/
theorem htpyEquiv_blockBimodule_tensor_cableBraid (s : Fin n → ℕ)
    (w : List (Fin (n - 1) × Bool)) :
    HtpyEquiv ((blockBimodule k (cableBlock s (rfl : ∑ a, s a = _))).tensor
        (rouquierBraid k _ (cableBraid s rfl w (Equiv.refl _))))
      ((rouquierBraid k _ (cableBraid s rfl w (Equiv.refl _))).tensor
        (blockBimodule k (cableEndBlock s rfl w))) := by
  refine (htpyEquiv_rouquierBraid_tensor_blockBimodule (k := k) (c := cableEndBlock s rfl w)
    (hasIntervalFibres_cableBlock _ _) (hasIntervalFibres_cableBlock s rfl) ?_ ?_).symm
  · intro i hi
    rw [cableEndBlock_eq, cableEndBlock_eq] at hi
    obtain ⟨a, j, hj, rfl⟩ := exists_innerLetter_eq s rfl _ i
      ((slotsAfter w (Equiv.refl _)).injective hi)
    obtain ⟨hlo, hhi⟩ := innerLetter_fst s rfl (Equiv.refl _) a hj
    exact ⟨innerLetter s rfl (Equiv.refl _) a hj, hlo.trans hhi.symm,
      σ_innerLetter_mul_cableBraid s rfl w (Equiv.refl _) a hj⟩
  · intro i hi
    obtain ⟨a, j, hj, rfl⟩ := exists_innerLetter_eq s rfl _ i hi
    obtain ⟨hlo, hhi⟩ := innerLetter_fst s rfl (slotsAfter w (Equiv.refl _)) a hj
    refine ⟨innerLetter s rfl (slotsAfter w (Equiv.refl _)) a hj, ?_,
      σ_innerLetter_mul_cableBraid s rfl w (Equiv.refl _) a hj⟩
    rw [cableEndBlock_eq, cableEndBlock_eq]
    exact congrArg _ (hlo.trans hhi.symm)

end Soergel
