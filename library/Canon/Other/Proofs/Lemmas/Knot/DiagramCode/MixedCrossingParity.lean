import Canon.Other.Proofs.Knot.LinkingNumber.Diagram
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumberDiagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# Crossings between two components of a projection

Two components of the projection of a link cross an even number of times, since the signed
count either way round is their linking number. So a sum over the crossings of a product of
weights of the two strands is, modulo two, a sum over the self-crossings.
-/

noncomputable section

namespace Canon.LinkDiagram

variable {D : LinkDiagram} {L : Link}

/-- As often modulo two one component passes over another as the other over it. -/
theorem IsProjectionOf.card_over_eq (hD : D.IsProjectionOf L) (x y : D.Component) :
    (((Finset.univ.filter fun c => D.componentAt (c, true) = x ∧
        D.componentAt (c, false) = y).card : ℕ) : ZMod 2) =
      ((Finset.univ.filter fun c => D.componentAt (c, true) = y ∧
        D.componentAt (c, false) = x).card : ℕ) := by
  obtain ⟨hg, strand, hV⟩ := hD
  let V : D.Visits L := ⟨hg, strand, hV.1, hV.2.1, fun c => (hV.2.2.1 c).1,
    fun c => (hV.2.2.1 c).2.1, fun c => (hV.2.2.1 c).2.2, hV.2.2.2.1, hV.2.2.2.2⟩
  have hat : ∀ v w, D.componentAt v = D.componentAt w ↔ (strand v).1 = (strand w).1 :=
    fun v w => V.componentAt_eq_iff
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  by_cases hx : ∃ v, D.componentAt v = x
  swap
  · rw [not_exists] at hx
    simp [hx]
  by_cases hy : ∃ v, D.componentAt v = y
  swap
  · rw [not_exists] at hy
    simp [hy]
  obtain ⟨v, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  have hij : (strand v).1 ≠ (strand w).1 := fun h => hxy ((hat v w).2 h)
  have count : ∀ v w : Fin D.numCrossings × Bool, ∀ h : (strand v).1 ≠ (strand w).1,
      ((L.linkingNumber h : ℤ) : ZMod 2) =
        ((Finset.univ.filter fun c => D.componentAt (c, true) = D.componentAt v ∧
          D.componentAt (c, false) = D.componentAt w).card : ℕ) := fun v w h => by
    have hsign : ∀ c, ((D.sign c : ℤ) : ZMod 2) = 1 := fun c => by
      rcases Bool.eq_false_or_eq_true (D.isPositive c) with hc | hc <;> simp [sign, hc]
    rw [V.linkingNumber_eq_sum_sign h, Int.cast_sum]
    simp only [apply_ite (fun n : ℤ => (n : ZMod 2)), hsign, Int.cast_zero, hat]
    exact Finset.sum_boole _ _
  rw [← count v w hij, ← count w v hij.symm,
    show L.linkingNumber hij.symm = L.linkingNumber hij from
      linkingNumber_comm (L.areDisjointLoops hij)]

/-- Modulo two, a product of weights of the two strands summed over the crossings is the sum of
the squared weights over the self-crossings. -/
theorem IsProjectionOf.sum_mul_componentAt (hD : D.IsProjectionOf L) (f : D.Component → ZMod 2) :
    ∑ c, f (D.componentAt (c, false)) * f (D.componentAt (c, true)) =
      ∑ i, f i * (D.selfWrithe i : ZMod 2) := by
  classical
  let N : D.Component → D.Component → ZMod 2 := fun x y =>
    ((Finset.univ.filter fun c => D.componentAt (c, false) = x ∧
      D.componentAt (c, true) = y).card : ℕ)
  have hN : ∀ x y, N x y = N y x := fun x y => by
    have key := hD.card_over_eq y x
    simp only [N, and_comm] at key ⊢
    exact key
  have hsum : ∑ c, f (D.componentAt (c, false)) * f (D.componentAt (c, true)) =
      ∑ q : D.Component × D.Component, f q.1 * f q.2 * N q.1 q.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun c => (D.componentAt (c, false), D.componentAt (c, true)))
      (fun c _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun q _ => ?_
    have e : (Finset.univ.filter fun c => (D.componentAt (c, false), D.componentAt (c, true)) = q) =
        Finset.univ.filter fun c => D.componentAt (c, false) = q.1 ∧
          D.componentAt (c, true) = q.2 := by
      ext c
      simp [Prod.ext_iff]
    rw [e, Finset.sum_congr rfl fun c hc => ?_, Finset.sum_const, nsmul_eq_mul, mul_comm]
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hc
    rw [h1, h2]
  have hdiag : ∀ x, (D.selfWrithe x : ZMod 2) = N x x := fun x => by
    have hsign : ∀ c, ((D.sign c : ℤ) : ZMod 2) = 1 := fun c => by
      rcases Bool.eq_false_or_eq_true (D.isPositive c) with hc | hc <;> simp [sign, hc]
    simp only [selfWrithe, Int.cast_sum, hsign, Finset.sum_const, nsmul_eq_mul, mul_one, N]
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun q : D.Component × D.Component => q.1 = q.2)]
  rw [show ∑ q ∈ Finset.univ.filter (fun q : D.Component × D.Component => ¬ q.1 = q.2),
      f q.1 * f q.2 * N q.1 q.2 = 0 from
    Finset.sum_involution (fun q _ => (q.2, q.1))
      (fun q _ => by rw [hN q.2, mul_comm (f q.2), CharTwo.add_self_eq_zero])
      (fun q hq _ h => by simp [Prod.ext_iff] at h hq; exact hq h.2)
      (fun q hq => by simpa [eq_comm] using hq) (fun _ _ => rfl), add_zero]
  refine Finset.sum_bij' (fun q _ => q.1) (fun x _ => (x, x)) (by simp) (by simp)
    (fun q hq => by simp at hq; exact Prod.ext rfl hq) (by simp) fun q hq => ?_
  obtain ⟨-, hq⟩ := Finset.mem_filter.1 hq
  rw [← hq, hdiag, show f q.1 * f q.1 = f q.1 by
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (f q.1) with h | h <;> simp [h]]

end Canon.LinkDiagram
