import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.Resolution
import Canon.Other.Proofs.Lemmas.Knot.Slots
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Koszul
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Polynomials
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# A closed resolution has potential zero

Each edge leaves one crossing and enters one, so the powers at its mark cancel; hence the
differential of the factorization of every resolution squares to zero.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

variable (D : LinkDiagram) (n : ℕ) (s : Finset (Fin D.numCrossings))

lemma markAt_edge (x : Fin D.numCrossings × Fin 4) : markAt D (D.edge x) = markAt D x := by
  unfold markAt
  by_cases h : D.isOutgoing x = true
  · rw [dif_neg (by simp [D.isOutgoing_edge, h]), dif_pos h]
    exact congrArg Sum.inl (Subtype.ext (D.edge_edge x))
  · rw [dif_pos (by simp [D.isOutgoing_edge, h]), dif_neg h]

/-- The power at the mark of a slot, counted `+` where the edge leaves and `-` where it enters. -/
def slotPower (x : Fin D.numCrossings × Fin 4) : MarkRing D :=
  if D.isOutgoing x = true then MvPolynomial.X (markAt D x) ^ (n + 1)
  else -(MvPolynomial.X (markAt D x) ^ (n + 1))

lemma sum_slotPower : ∑ x, slotPower D n x = 0 := by
  refine Finset.sum_involution (fun x _ => D.edge x) (fun x _ => ?_) (fun x _ _ => D.edge_ne x)
    (fun x _ => Finset.mem_univ _) fun x _ => D.edge_edge x
  unfold slotPower
  rw [markAt_edge, D.isOutgoing_edge]
  cases D.isOutgoing x <;> simp

lemma cornerPower (c : Fin D.numCrossings) :
    cornerVariable D c 0 ^ (n + 1) + cornerVariable D c 1 ^ (n + 1) -
        cornerVariable D c 2 ^ (n + 1) - cornerVariable D c 3 ^ (n + 1) =
      ∑ k, slotPower D n (c, k) := by
  rw [Fin.sum_univ_four]
  simp only [slotPower, cornerVariable, cornerSlot, LinkDiagram.isOutgoing]
  by_cases h : D.isPositive c = true <;> simp [h] <;> ring

lemma resolution_potential :
    ∑ r, resolutionFirst D n s r * resolutionSecond D s r = 0 := by
  rw [Fin.sum_univ_add, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [resolutionFirst, resolutionSecond, Fin.append_left, Fin.append_right,
    Equiv.symm_apply_apply, mul_zero, Finset.sum_const_zero, add_zero, Fin.sum_univ_two]
  refine (Finset.sum_congr rfl fun c _ => ?_).trans
    ((Fintype.sum_prod_type (slotPower D n)).symm.trans (sum_slotPower D n))
  rw [← cornerPower]
  by_cases hc : c ∈ s
  · simpa [hc] using wideEdge_potential n (cornerVariable D c 0) (cornerVariable D c 1)
      (cornerVariable D c 2) (cornerVariable D c 3)
  · simpa [hc] using arcPolynomial_potential n (cornerVariable D c 0) (cornerVariable D c 1)
      (cornerVariable D c 2) (cornerVariable D c 3)

theorem resolutionDifferential_sq (f : ResolutionChain D) :
    resolutionDifferential D n s (resolutionDifferential D n s f) = 0 := by
  show koszulDifferential _ _ (koszulDifferential _ _ f) = 0
  rw [koszulDifferential_sq, resolution_potential]
  exact zero_smul _ f

end Canon.LinkHomology.KhovanovRozansky
