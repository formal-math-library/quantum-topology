import Canon.Lemmas.Soergel.TwoStrandUnknot
import Canon.Lemmas.Soergel.TwoStrandTorus

/-!
# The triply graded homology of the trefoil in the normalisation of Elias and Hogancamp

The ranks of the triply graded homology of the braid word `σ_1³` on two strands are known in
the normalisation of Hogancamp and Mellit (`Soergel.TwoStrand.finrank_HHH_rouquierHM_trefoil`).
Here they are moved to the Rouquier complex `Soergel.rouquierEH` of the word, which differs by
the shift by the number of letters.

## Main results

* `Soergel.TwoStrand.finrank_HHH_rouquierEH_trefoil`: the rank in every tridegree.
* `Soergel.TwoStrand.finite_HHH_rouquierEH_trefoil`: the homology is finitely generated in
  every tridegree.
-/

namespace Soergel

namespace TwoStrand

open Crossing

/-- **The trefoil.** The triply graded homology of the Rouquier complex of the braid word `σ_1³`
on two strands, in the normalisation of Elias and Hogancamp, has in the tridegree `(c, h, b)` the
rank of three shifted copies of the homology of the unknot: the copy `Q⁻³ T³`, with classes in
homological degree `3`, Hochschild degrees `0` and `1` and even internal degrees `c + 3 ≥ -2 h`,
and the copies `Q T` and `A Q⁻³ T`. -/
theorem finrank_HHH_rouquierEH_trefoil (k : Type) [CommRing k] [Nontrivial k] (c h b : ℤ) :
    Module.finrank k (HHH (rouquierEH k 2 [(0, true), (0, true), (0, true)]) c h b) =
      (if b - 3 = 0 ∧ (h = 0 ∨ h = 1) ∧ 0 ≤ c + 3 + 2 * h ∧ Even (c + 3) then 1 else 0) +
        (if b - 1 = 0 ∧ (h = 0 ∨ h = 1) ∧ 0 ≤ c - 1 + 2 * h ∧ Even (c - 1) then 1 else 0) +
        (if b - 1 = 0 ∧ (h - 1 = 0 ∨ h - 1 = 1) ∧ 0 ≤ c + 3 + 2 * (h - 1) ∧ Even (c + 3)
          then 1 else 0) := by
  obtain ⟨e⟩ := HHH_rouquierEH_nonempty_linearEquiv k 2 [(0, true), (0, true), (0, true)] c h b
  have hs : (([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)).map
      fun x => if x.2 then (1 : ℤ) else -1).sum = 3 := by decide
  rw [hs] at e
  rw [e.finrank_eq, finrank_HHH_rouquierHM_trefoil, finrank_HHH_regular_one_eq,
    finrank_HHH_regular_one_eq, finrank_HHH_regular_one_eq]
  have e1 : c + 3 - 4 = c - 1 := by ring
  have e2 : b - 3 + 2 = b - 1 := by ring
  rw [e1, e2]

/-- The triply graded homology of the Rouquier complex of the braid word `σ_1³` on two strands,
in the normalisation of Elias and Hogancamp, is finitely generated in every tridegree. -/
theorem finite_HHH_rouquierEH_trefoil (k : Type) [CommRing k] (c h b : ℤ) :
    Module.Finite k (HHH (rouquierEH k 2 [(0, true), (0, true), (0, true)]) c h b) := by
  obtain ⟨e⟩ := HHH_rouquierEH_nonempty_linearEquiv k 2 [(0, true), (0, true), (0, true)] c h b
  have : Module.Finite k (HHH (rouquierHM k 2 [(0, true), (0, true), (0, true)])
      (c + (([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)).map
        fun x => if x.2 then (1 : ℤ) else -1).sum) h
      (b - (([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)).map
        fun x => if x.2 then (1 : ℤ) else -1).sum)) :=
    finite_HHH_rouquierHM_replicate k 3 _ h _
  exact Module.Finite.equiv e.symm

end TwoStrand

end Soergel
