import Canon.Other.Proofs.Lemmas.Knot.BlackboardWrithe
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.SmoothedCode

/-!
# Blackboard framing numbers after the smoothing of a crossing

When a crossing of two components is smoothed along their directions, the two become one
component. Its blackboard framing number is the sum of those of the two and twice their linking
number, less the sign of the crossing; the other components keep theirs.

## Main results

* `Canon.LinkDiagram.IsVisitList.framingNumber_blackboard_smooth`
* `Canon.LinkDiagram.IsVisitList.framingNumber_blackboard_smooth_of_ne`
-/

noncomputable section

open Set Function

namespace Canon

namespace LinkDiagram

variable {D : LinkDiagram} {L L' : Link}
  {P : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}

/-- The visits of a list, those of the upper strands named `true`. -/
private def IsVisitList.visits (hg : L.IsGeneric) (hP : D.IsVisitList L P) : D.Visits L :=
  let h := hP.isProjectionVia
  ⟨hg, _, h.1, h.2.1, fun c => (h.2.2.1 c).1, fun c => (h.2.2.1 c).2.1, fun c => (h.2.2.1 c).2.2,
    h.2.2.2.1, h.2.2.2.2⟩

/-- The blackboard framing number of a component is the sum of the signs of the crossings with
both visits on it. -/
theorem IsVisitList.framingNumber_blackboard (hg : L.IsGeneric) (hP : D.IsVisitList L P)
    (k : Fin L.numComponents) :
    (L.blackboard hg.immersed).framingNumber k =
      ∑ d, if (P (d, false)).1 = k ∧ (P (d, true)).1 = k then D.sign d else 0 := by
  refine ((hP.visits hg).framingNumber_blackboard k).trans (Finset.sum_congr rfl fun d _ => ?_)
  cases h : D.isPositive d <;> simp [IsVisitList.visits, h, and_comm]

/-- Twice the linking number of two components is the sum of the signs of the crossings with a
visit on each. -/
theorem IsVisitList.two_mul_linkingNumber (hg : L.IsGeneric) (hP : D.IsVisitList L P)
    {k l : Fin L.numComponents} (hkl : k ≠ l) :
    2 * L.linkingNumber hkl =
      ∑ d, if (P (d, false)).1 = k ∧ (P (d, true)).1 = l ∨ (P (d, false)).1 = l ∧ (P (d, true)).1 = k
        then D.sign d else 0 := by
  have h : L.linkingNumber hkl.symm = L.linkingNumber hkl := by
    rw [Link.linkingNumber, Link.linkingNumber, linkingNumber_comm (L.areDisjointLoops hkl)]
  rw [two_mul]
  nth_rewrite 2 [← h]
  rw [(hP.visits hg).linkingNumber_eq_sum_sign hkl,
    (hP.visits hg).linkingNumber_eq_sum_sign hkl.symm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  cases h : D.isPositive d <;> simp only [IsVisitList.visits, h, Bool.xor_false, Bool.xor_true,
    Bool.not_true, Bool.not_false] <;>
    by_cases h₁ : (P (d, false)).1 = k <;> by_cases h₂ : (P (d, false)).1 = l <;>
    by_cases h₃ : (P (d, true)).1 = k <;> by_cases h₄ : (P (d, true)).1 = l <;>
    simp_all [hkl.symm]

variable {c : Fin D.numCrossings} {M : Fin D.numCrossings × Bool → Fin L'.numComponents × ℝ}
  {χ : Fin L.numComponents → Fin L'.numComponents} {a b : Fin L.numComponents}

/-- The framing number of a component of the smoothed link is summed over the crossings of the
link other than the smoothed one. -/
private lemma IsVisitList.framingNumber_blackboard_unskip (hg' : L'.IsGeneric)
    (hM : (D.smooth c).IsVisitList L' (M ∘ Prod.map (D.unskip c) id))
    (hχ : ∀ w : Fin D.numCrossings × Bool, w.1 ≠ c → (M w).1 = χ (P w).1)
    (i : Fin L'.numComponents) :
    (L'.blackboard hg'.immersed).framingNumber i =
      ∑ d ∈ Finset.univ.erase c,
        if χ (P (d, false)).1 = i ∧ χ (P (d, true)).1 = i then D.sign d else 0 := by
  refine (hM.framingNumber_blackboard hg' i).trans ?_
  refine Finset.sum_bij (fun j _ => D.unskip c j)
    (fun j _ => Finset.mem_erase.2 ⟨(D.mem_range_unskip c).1 ⟨j, rfl⟩, Finset.mem_univ _⟩)
    (fun j _ j' _ h => D.unskip_injective c h)
    (fun d hd => ?_) fun j _ => ?_
  · obtain ⟨j, hj⟩ := (D.mem_range_unskip c).2 (Finset.ne_of_mem_erase hd)
    exact ⟨j, Finset.mem_univ _, hj⟩
  · have hne := (D.mem_range_unskip c).1 ⟨j, rfl⟩
    simp only [Function.comp_apply, Prod.map, id, hχ _ (show (D.unskip c j, false).1 ≠ c from hne),
      hχ _ (show (D.unskip c j, true).1 ≠ c from hne)]
    rfl

/-- Smoothing a crossing of two components joins them to one, framed by the blackboard with the
sum of their framing numbers and twice their linking number, less the sign of the crossing. -/
theorem IsVisitList.framingNumber_blackboard_smooth (hg : L.IsGeneric) (hP : D.IsVisitList L P)
    (hg' : L'.IsGeneric) (hM : (D.smooth c).IsVisitList L' (M ∘ Prod.map (D.unskip c) id))
    (hχ : ∀ w : Fin D.numCrossings × Bool, w.1 ≠ c → (M w).1 = χ (P w).1)
    (hfib : ∀ k l, χ k = χ l → k = l ∨ k = a ∧ l = b ∨ k = b ∧ l = a) (hjoin : χ a = χ b)
    (ha : (P (c, false)).1 = a) (hb : (P (c, true)).1 = b) (hab : a ≠ b) :
    (L'.blackboard hg'.immersed).framingNumber (χ a) =
      (L.blackboard hg.immersed).framingNumber a + (L.blackboard hg.immersed).framingNumber b +
        2 * (L.blackboard hg.immersed).linkingMatrix a b - D.sign c := by
  have hiff : ∀ k, χ k = χ a ↔ k = a ∨ k = b := fun k => by
    refine ⟨fun h => ?_, ?_⟩
    · rcases hfib k a h with h | h | h <;> tauto
    · rintro (rfl | rfl)
      exacts [rfl, hjoin.symm]
  have hlk : (L.blackboard hg.immersed).linkingMatrix a b = L.linkingNumber hab := dif_neg hab
  rw [hM.framingNumber_blackboard_unskip hg' hχ, Finset.sum_erase_eq_sub (Finset.mem_univ c),
    if_pos ⟨congrArg χ ha, (congrArg χ hb).trans hjoin.symm⟩, hlk, hP.two_mul_linkingNumber hg hab,
    hP.framingNumber_blackboard hg a, hP.framingNumber_blackboard hg b, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine congrArg (· - D.sign c) (Finset.sum_congr rfl fun d _ => ?_)
  simp only [hiff]
  by_cases h₁ : (P (d, false)).1 = a <;> by_cases h₂ : (P (d, false)).1 = b <;>
    by_cases h₃ : (P (d, true)).1 = a <;> by_cases h₄ : (P (d, true)).1 = b <;>
    simp_all [hab.symm]

/-- Smoothing a crossing of two components leaves the blackboard framing numbers of the others. -/
theorem IsVisitList.framingNumber_blackboard_smooth_of_ne (hg : L.IsGeneric)
    (hP : D.IsVisitList L P) (hg' : L'.IsGeneric)
    (hM : (D.smooth c).IsVisitList L' (M ∘ Prod.map (D.unskip c) id))
    (hχ : ∀ w : Fin D.numCrossings × Bool, w.1 ≠ c → (M w).1 = χ (P w).1)
    (hfib : ∀ k l, χ k = χ l → k = l ∨ k = a ∧ l = b ∨ k = b ∧ l = a)
    (ha : (P (c, false)).1 = a) {k : Fin L.numComponents} (hka : k ≠ a) (hkb : k ≠ b) :
    (L'.blackboard hg'.immersed).framingNumber (χ k) =
      (L.blackboard hg.immersed).framingNumber k := by
  have hiff : ∀ l, χ l = χ k ↔ l = k := fun l => by
    refine ⟨fun h => ?_, congrArg χ⟩
    rcases hfib l k h with h | h | h <;> tauto
  simp only [hM.framingNumber_blackboard_unskip hg' hχ, hP.framingNumber_blackboard hg k, hiff]
  refine Finset.sum_erase _ (if_neg fun h => hka ?_)
  exact h.1.symm.trans ha

end LinkDiagram

end Canon
