import Canon.Lemmas.JonesDichotomy.CodeRealise
import Canon.Published3.Quantum.SwapGate

/-!
# The exchange of two neighbouring bits

The matrix `JonesRep.Generic.swapMatrix` that exchanges the bits `c` and `c + 1` of a row of `B`
bits is the swap gate `Published3.swapGate` on these two qubits. If `c + 1` is not a place of the
row, nothing is exchanged and the matrix is the identity.

## Main results

* `Published3.Links.SwapGate.swapMatrix_eq_swapGate`
* `Published3.Links.SwapGate.swapMatrix_eq_one`
-/

namespace Published3.Links.SwapGate

open JonesRep.Generic

variable {B c : ℕ}

/-- The exchange of two neighbouring bits is the map of bit strings given by their transposition. -/
theorem swapBits_eq_arrowCongr (hc : c + 1 < B) (s : Fin B → Bool) :
    swapBits c s =
      (Equiv.swap (⟨c, by omega⟩ : Fin B) ⟨c + 1, hc⟩).arrowCongr (Equiv.refl Bool) s := by
  funext j
  rw [swapBits_apply hc s j.isLt]
  refine congrArg s (Fin.ext ?_)
  change Equiv.swap c (c + 1) (j : ℕ) = (Equiv.swap (⟨c, by omega⟩ : Fin B) ⟨c + 1, hc⟩ j : ℕ)
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs <;> rfl

/-- **The swap gate.** The matrix that exchanges the bits `c` and `c + 1` is the swap gate. -/
theorem swapMatrix_eq_swapGate (hc : c + 1 < B) :
    swapMatrix B c = swapGate ℂ (⟨c, by omega⟩ : Fin B) ⟨c + 1, hc⟩ := by
  ext s' s
  change (if s' = swapBits c s then (1 : ℂ) else 0) = PEquiv.toMatrix _ s' s
  rw [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, ← swapBits_eq_arrowCongr hc s']
  refine if_congr (Iff.trans ⟨?_, ?_⟩ Option.mem_some_iff.symm) rfl rfl
  · rintro rfl
    exact swapBits_swapBits c s
  · rintro rfl
    exact (swapBits_swapBits c s').symm

/-- If `c + 1` is not a place of the row, no bits are exchanged. -/
theorem swapMatrix_eq_one (hc : B ≤ c + 1) : swapMatrix B c = 1 := by
  have h (s : Fin B → Bool) : swapBits c s = s := by
    funext j
    by_cases hj : (j : ℕ) = c
    · rw [swapBits, dif_neg]
      rw [hj, Equiv.swap_apply_left]
      omega
    · exact swapBits_apply_of_ne s j hj (by omega)
  ext s' s
  rw [swapMatrix, h, Matrix.one_apply]

end Published3.Links.SwapGate
