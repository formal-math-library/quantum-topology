import Canon.Lemmas.Virtual.Arrow.CycleSums

/-!
# Comparing two states that differ at a few crossings

A state of a link diagram joins the ends of strands in pairs, by the arcs of the diagram and by the
splices at the crossings. An arc between two ends near the changed crossings can be contracted: the
two splices at its ends become one splice, with the sum of their weights. If two states agree away
from a few crossings and become equal there once some arcs are contracted, they have the same loops
up to the circles cut off on the way. Everything that has to be computed lives on the few ends near
the changed crossings.
-/

open Equiv Virtual.Arrow

namespace SharedLemmas.ArrowPolynomial

variable {L H : Type*} [DecidableEq L]

/-- The number of circles cut off so far, the splices and their weights, after the arc from `a.1` to
`a.2` is contracted. An arc whose ends are spliced to each other is a circle and is counted. -/
def contractArc (D : ℕ × (L → L) × (L → ℤ)) (a : L × L) : ℕ × (L → L) × (L → ℤ) :=
  if D.2.1 a.1 = a.2 then (D.1 + 1, D.2) else
    (D.1, fun z => swap (D.2.1 a.1) a.2 (D.2.1 (swap (D.2.1 a.1) a.2 z)), fun z =>
      if z = a.1 ∨ z = a.2 then 0 else if z = D.2.1 a.1 then D.2.2 z + D.2.2 a.2 else
        if z = D.2.1 a.2 then D.2.2 z + D.2.2 a.1 else D.2.2 z)

variable [DecidableEq H] [Fintype H] {α : Perm H} {e : L ↪ H} {l : List (L × L)}

/-- The contraction of arcs near a few crossings changes the splices and weights there alone, and
the loops keep their sums, up to circles of sum zero. -/
theorem exists_contracted (hα : Function.Involutive α) (hα' : ∀ z, α z ≠ z)
    (hl : ∀ a ∈ l, α (e a.1) = e a.2) (D : ℕ × (L → L) × (L → ℤ)) (δ : Perm H) (w : H → ℤ)
    (hδ : Function.Involutive δ) (hδ' : ∀ z, δ z ≠ z)
    (h : ∀ x, δ (e x) = e (D.2.1 x) ∧ w (e x) = D.2.2 x) :
    ∃ (δ₁ : Perm H) (w₁ : H → ℤ),
      (∀ x, δ₁ (e x) = e ((l.foldl contractArc D).2.1 x) ∧
        w₁ (e x) = (l.foldl contractArc D).2.2 x) ∧
      (∀ z, z ∉ Set.range e → δ₁ z = δ z ∧ w₁ z = w z) ∧
      loopSums α δ₁ w₁ + Multiset.replicate (2 * (l.foldl contractArc D).1) 0 =
        loopSums α δ w + Multiset.replicate (2 * (D.1 + l.length)) 0 := by
  induction l generalizing D δ w with
  | nil => exact ⟨δ, w, h, fun _ _ => ⟨rfl, rfl⟩, rfl⟩
  | cons a l ih =>
    have ha : α (e a.1) = e a.2 := hl a List.mem_cons_self
    have hl' : ∀ b ∈ l, α (e b.1) = e b.2 := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    rw [List.foldl_cons, List.length_cons]
    by_cases hc : D.2.1 a.1 = a.2
    · rw [contractArc, if_pos hc]
      obtain ⟨δ₁, w₁, h₁, h₂, h₃⟩ := ih hl' (D.1 + 1, D.2) δ w hδ hδ' h
      exact ⟨δ₁, w₁, h₁, h₂, by rw [h₃]; congr 3; ring⟩
    · have hne : δ (e a.1) ≠ α (e a.1) := by
        rw [(h a.1).1, ha]
        exact fun he => hc (e.injective he)
      have hinv : Function.Involutive (contractPerm α δ (e a.1)) := fun z => by
        simp [contractPerm, hδ _]
      have hfix : ∀ z, contractPerm α δ (e a.1) z ≠ z := fun z hz =>
        hδ' (swap (δ (e a.1)) (α (e a.1)) z)
          ((swap (δ (e a.1)) (α (e a.1))).injective (by rw [swap_apply_self]; exact hz))
      obtain ⟨δ₁, w₁, h₁, h₂, h₃⟩ := ih hl' (contractArc D a) _ (contractWeight α δ w (e a.1))
        hinv hfix fun x => by
          rw [contractArc, if_neg hc]
          refine ⟨?_, ?_⟩
          · simp only [contractPerm, Perm.mul_apply, ha, (h _).1, ← e.injective.map_swap]
          · simp only [contractWeight, ha, (h _).1, (h _).2, e.injective.eq_iff]
      refine ⟨δ₁, w₁, h₁, fun z hz => ?_, ?_⟩
      · have hz' : ∀ x, z ≠ e x := fun x hx => hz ⟨x, hx.symm⟩
        have hδz : ∀ x, δ z ≠ e x := fun x hx =>
          hz' (D.2.1 x) (by rw [← (h x).1, ← hx, hδ z])
        rw [(h₂ z hz).1, (h₂ z hz).2]
        constructor
        · rw [contractPerm, Perm.mul_apply, Perm.mul_apply, ha, (h a.1).1,
            swap_apply_of_ne_of_ne (hz' _) (hz' _), swap_apply_of_ne_of_ne (hδz _) (hδz _)]
        · rw [contractWeight, ha, (h a.1).1, (h a.2).1, if_neg (not_or.2 ⟨hz' _, hz' _⟩),
            if_neg (hz' _), if_neg (hz' _)]
      · rw [h₃, loopSums_contract hα hδ hδ' w (hα' _) hne, contractArc, if_neg hc]
        rw [show 2 * (D.1 + (l.length + 1)) = 2 * (D.1 + l.length) + 1 + 1 by ring,
          Multiset.replicate_succ, Multiset.replicate_succ, Multiset.cons_add, Multiset.cons_add,
          Multiset.add_cons, Multiset.add_cons]

/-- Two states that agree away from a few crossings, and there after the contraction of some arcs,
have the same loops, up to the `m` more circles that the first of them cuts off on the way. -/
theorem loopSums_eq_add_replicate (hα : Function.Involutive α) (hα' : ∀ z, α z ≠ z)
    (hl : ∀ a ∈ l, α (e a.1) = e a.2) {D D' : (L → L) × (L → ℤ)} {δ δ' : Perm H} {w w' : H → ℤ}
    (hδ : Function.Involutive δ) (hfix : ∀ z, δ z ≠ z) (hδ' : Function.Involutive δ')
    (hfix' : ∀ z, δ' z ≠ z) (h : ∀ x, δ (e x) = e (D.1 x) ∧ w (e x) = D.2 x)
    (h' : ∀ x, δ' (e x) = e (D'.1 x) ∧ w' (e x) = D'.2 x)
    (hout : ∀ z, z ∉ Set.range e → δ z = δ' z ∧ w z = w' z) {m : ℕ}
    (heq : l.foldl contractArc (0, D) =
      ((l.foldl contractArc (0, D')).1 + m, (l.foldl contractArc (0, D')).2)) :
    loopSums α δ w = loopSums α δ' w' + Multiset.replicate (2 * m) 0 := by
  obtain ⟨δ₁, w₁, h₁, h₂, h₃⟩ := exists_contracted hα hα' hl (0, D) δ w hδ hfix h
  obtain ⟨δ₂, w₂, h₁', h₂', h₃'⟩ := exists_contracted hα hα' hl (0, D') δ' w' hδ' hfix' h'
  have key : ∀ z, δ₁ z = δ₂ z ∧ w₁ z = w₂ z := fun z => by
    by_cases hz : z ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hz
      rw [(h₁ x).1, (h₁ x).2, (h₁' x).1, (h₁' x).2, heq]
      exact ⟨rfl, rfl⟩
    · rw [(h₂ z hz).1, (h₂ z hz).2, (h₂' z hz).1, (h₂' z hz).2]
      exact hout z hz
  obtain rfl : δ₁ = δ₂ := Equiv.ext fun z => (key z).1
  obtain rfl : w₁ = w₂ := funext fun z => (key z).2
  refine add_right_cancel (b := Multiset.replicate (2 * (0 + l.length)) 0) ?_
  rw [← h₃, heq, mul_add, Multiset.replicate_add, ← add_assoc, h₃', add_right_comm]

end SharedLemmas.ArrowPolynomial
