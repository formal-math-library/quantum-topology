import Canon.Lemmas.Soergel.KoszulChain
import Canon.Lemmas.Soergel.Trace

/-!
# The trace property for the Rouquier complexes of braid words

The triply graded homology of the Rouquier complex of a product of two braid words does not
depend on the order of the two factors (`Soergel.tripleHomology_rouquierEH_append_comm`). The
Rouquier complex of a concatenation is the tensor product of the Rouquier complexes
(`htpyEquiv_rouquierEH_append`), every Rouquier complex is homotopy equivalent to a complex that
is free as a right module (`exists_rightFree_htpyEquiv_rouquierEH`), triply graded homology is
invariant under homotopy equivalence, and for complexes that are free as right modules it does
not depend on the order of the factors of a tensor product
(`BimoduleComplex.tripleHomology_tensor_comm`).
-/

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- **The trace property for braid words.** The triply graded homology of the Rouquier complex
of a concatenation of two braid words does not depend on the order of the two words: the
Rouquier complexes of `w₁ w₂` and `w₂ w₁` have isomorphic triply graded homology in every
tridegree. -/
theorem tripleHomology_rouquierEH_append_comm (w₁ w₂ : List (Fin (n - 1) × Bool)) (i p b : ℤ) :
    Nonempty (tripleHomology (rouquierEH k n (w₁ ++ w₂)) i p b ≃ₗ[k]
      tripleHomology (rouquierEH k n (w₂ ++ w₁)) i p b) := by
  obtain ⟨X₁, hX₁, h₁⟩ := exists_rightFree_htpyEquiv_rouquierEH (k := k) w₁
  obtain ⟨X₂, hX₂, h₂⟩ := exists_rightFree_htpyEquiv_rouquierEH (k := k) w₂
  obtain ⟨e₁⟩ := tripleHomology_equiv_of_homotopyEquivalent
    ((htpyEquiv_rouquierEH_append w₁ w₂).trans (h₁.tensor h₂)).homotopyEquivalent i p b
  obtain ⟨e₂⟩ := tripleHomology_tensor_comm X₁ X₂ hX₁ hX₂ i p b
  obtain ⟨e₃⟩ := tripleHomology_equiv_of_homotopyEquivalent
    ((htpyEquiv_rouquierEH_append w₂ w₁).trans (h₂.tensor h₁)).homotopyEquivalent i p b
  exact ⟨e₁.trans (e₂.trans e₃.symm)⟩

end Soergel
