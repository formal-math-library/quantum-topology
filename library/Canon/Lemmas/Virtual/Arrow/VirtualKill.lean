/-
Removing the virtual crossings from the Gauss code of a picture.
-/
import Canon.Lemmas.Reidemeister.GaussMoves
import Mathlib.GroupTheory.Perm.Basic

/-!
# Removing the virtual crossings

The Gauss code of a virtual link diagram is the Gauss code of its picture with the passages of
the virtual crossings taken out.  This file says what the moves of the picture become after that.

* `Reidemeister.GaussCode.killList_append`, `Reidemeister.GaussCode.Embeds.killList`: removals
  compose and are carried along embeddings.
* `Reidemeister.skipList_apply_of_notMem`: neighbours that stay are neighbours.
* `Reidemeister.skipList_swap_conj`: exchanging two neighbouring passages, one of which is
  removed, is invisible.
* `Reidemeister.GaussCode.killList_eq_of_three_swaps`: a triangle each of whose sides has a
  removed passage is invisible.
-/

namespace Reidemeister

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Removing the points of two lists one after the other. -/
theorem skipList_append (σ : Equiv.Perm α) (l₁ l₂ : List α) :
    skipList σ (l₁ ++ l₂) = skipList (skipList σ l₂) l₁ := by
  induction l₁ with
  | nil => rfl
  | cons q l ih => exact congrArg (skipPoint · q) ih

/-- The fixed points met when the points of two lists are removed one after the other. -/
theorem skipCount_append (σ : Equiv.Perm α) (l₁ l₂ : List α) :
    skipCount σ (l₁ ++ l₂) = skipCount σ l₂ + skipCount (skipList σ l₂) l₁ := by
  induction l₁ with
  | nil => rfl
  | cons q l ih =>
    simp only [List.cons_append, skipCount, ih, skipList_append]
    ring

/-- Removing points commutes with an injective renaming. -/
theorem skipList_map {ψ : α → β} (hψ : Function.Injective ψ) {σ₀ : Equiv.Perm α}
    {σ : Equiv.Perm β} (h : ∀ x, σ (ψ x) = ψ (σ₀ x)) (l : List α) :
    (∀ x, skipList σ (l.map ψ) (ψ x) = ψ (skipList σ₀ l x)) ∧
      skipCount σ (l.map ψ) = skipCount σ₀ l := by
  induction l with
  | nil => exact ⟨h, rfl⟩
  | cons q l ih =>
    refine ⟨fun x => ?_, ?_⟩
    · show skipPoint (skipList σ (l.map ψ)) (ψ q) (ψ x) = ψ (skipPoint (skipList σ₀ l) q x)
      simp only [skipPoint, Equiv.Perm.mul_apply, ih.1, hψ.swap_apply]
    · show skipCount σ (l.map ψ) + _ = skipCount σ₀ l + _
      rw [ih.1 q, ih.2]
      simp only [hψ.eq_iff]

/-- Two neighbours that are not removed stay neighbours. -/
theorem skipList_apply_of_notMem {σ : Equiv.Perm α} {l : List α} {p q : α} (h : σ p = q)
    (hp : p ∉ l) (hq : q ∉ l) : skipList σ l p = q := by
  induction l with
  | nil => exact h
  | cons z l ih =>
    simp only [List.mem_cons, not_or] at hp hq
    have h' := ih hp.2 hq.2
    show skipPoint (skipList σ l) z p = q
    rw [skipPoint_apply_of_ne _ (by rw [h']; exact hq.1) hp.1, h']

/-- Removing one of two neighbours gives the same cycles whether or not they have changed
places. -/
theorem skipPoint_swap_conj {σ : Equiv.Perm α} {p q : α} (h : σ p = q) (hne : p ≠ q) :
    skipPoint (Equiv.swap p q * σ * Equiv.swap p q) q = skipPoint σ q ∧
      skipPoint (Equiv.swap p q * σ * Equiv.swap p q) p = skipPoint σ p := by
  have hqq : σ q ≠ q := fun h' => hne (σ.injective (h.trans h'.symm))
  have hpp : σ p ≠ p := by rw [h]; exact hne.symm
  set σ' := Equiv.swap p q * σ * Equiv.swap p q with hσ'
  have hev : ∀ x, σ' x = Equiv.swap p q (σ (Equiv.swap p q x)) := fun x => rfl
  have hp' : σ' p = Equiv.swap p q (σ q) := by rw [hev, Equiv.swap_apply_left]
  have hq' : σ' q = p := by rw [hev, Equiv.swap_apply_right, h, Equiv.swap_apply_right]
  have hrest : ∀ x, x ≠ p → x ≠ q → σ' x = if σ x = p then q else σ x := by
    intro x hxp hxq
    have h1 : σ x ≠ q := fun h' => hxp (σ.injective (h'.trans h.symm))
    rw [hev, Equiv.swap_apply_of_ne_of_ne hxp hxq]
    split_ifs with h3
    · rw [h3, Equiv.swap_apply_left]
    · rw [Equiv.swap_apply_of_ne_of_ne h3 h1]
  refine ⟨Equiv.ext fun x => ?_, Equiv.ext fun x => ?_⟩
  · by_cases hxq : x = q
    · rw [hxq, skipPoint_self, skipPoint_self]
    by_cases hxp : x = p
    · rw [hxp, skipPoint_apply_of_eq σ h]
      by_cases hqp : σ q = p
      · rw [skipPoint_apply_of_eq σ' (by rw [hp', hqp, Equiv.swap_apply_left]), hq', hqp]
      · rw [skipPoint_apply_of_ne σ' (by rw [hp', Equiv.swap_apply_of_ne_of_ne hqp hqq]; exact hqq)
          hne, hp', Equiv.swap_apply_of_ne_of_ne hqp hqq]
    have h1 : σ x ≠ q := fun h' => hxp (σ.injective (h'.trans h.symm))
    rw [skipPoint_apply_of_ne σ h1 hxq]
    by_cases h3 : σ x = p
    · rw [skipPoint_apply_of_eq σ' (by rw [hrest x hxp hxq, if_pos h3]), hq', h3]
    · rw [skipPoint_apply_of_ne σ' (by rw [hrest x hxp hxq, if_neg h3]; exact h1) hxq,
        hrest x hxp hxq, if_neg h3]
  · by_cases hxp : x = p
    · rw [hxp, skipPoint_self, skipPoint_self]
    by_cases hxq : x = q
    · rw [hxq, skipPoint_apply_of_eq σ' hq', hp']
      by_cases hqp : σ q = p
      · rw [skipPoint_apply_of_eq σ hqp, h, hqp, Equiv.swap_apply_left]
      · rw [skipPoint_apply_of_ne σ hqp hne.symm, Equiv.swap_apply_of_ne_of_ne hqp hqq]
    by_cases h3 : σ x = p
    · rw [skipPoint_apply_of_eq σ h3, h, skipPoint_apply_of_ne σ'
        (by rw [hrest x hxp hxq, if_pos h3]; exact hne.symm) hxp, hrest x hxp hxq, if_pos h3]
    · rw [skipPoint_apply_of_ne σ h3 hxp, skipPoint_apply_of_ne σ'
        (by rw [hrest x hxp hxq, if_neg h3]; exact h3) hxp, hrest x hxp hxq, if_neg h3]

/-- Exchanging two neighbouring points, one of which is removed, changes neither the permutation
with the points removed nor the number of fixed points met on the way. -/
theorem skipList_swap_conj {σ : Equiv.Perm α} {l : List α} (hl : l.Nodup) {p q : α}
    (h : σ p = q ∨ σ q = p) (hne : p ≠ q) (hmem : p ∈ l ∨ q ∈ l) :
    skipList (Equiv.swap p q * σ * Equiv.swap p q) l = skipList σ l ∧
      skipCount (Equiv.swap p q * σ * Equiv.swap p q) l = skipCount σ l := by
  wlog hpq : σ p = q generalizing p q
  · have := this h.symm hne.symm hmem.symm (h.resolve_left hpq)
    rwa [Equiv.swap_comm q p] at this
  obtain ⟨z, hz, hzl⟩ : ∃ z, (z = p ∨ z = q) ∧ z ∈ l := by
    rcases hmem with h' | h'
    · exact ⟨p, Or.inl rfl, h'⟩
    · exact ⟨q, Or.inr rfl, h'⟩
  have hperm : l.Perm (l.erase z ++ [z]) :=
    (List.perm_cons_erase hzl).trans (List.perm_append_singleton z _).symm
  set σ' := Equiv.swap p q * σ * Equiv.swap p q with hσ'
  have h1 : skipPoint σ' z = skipPoint σ z := by
    rcases hz with rfl | rfl
    · exact (skipPoint_swap_conj hpq hne).2
    · exact (skipPoint_swap_conj hpq hne).1
  have hfix : σ' z ≠ z ∧ σ z ≠ z := by
    have hqq : σ q ≠ q := fun h' => hne (σ.injective (hpq.trans h'.symm))
    have hpp : σ p ≠ p := by rw [hpq]; exact hne.symm
    rcases hz with rfl | rfl
    · refine ⟨fun h' => hqq ?_, hpp⟩
      have := congrArg (Equiv.swap z q) h'
      simpa [hσ'] using this
    · refine ⟨fun h' => hpp ?_, hqq⟩
      have := congrArg (Equiv.swap p z) h'
      simpa [hσ'] using this
  obtain ⟨e1, e2⟩ := skipList_perm σ' hperm hl
  obtain ⟨e3, e4⟩ := skipList_perm σ hperm hl
  rw [e1, e2, e3, e4, skipList_append, skipCount_append, skipList_append, skipCount_append]
  show skipList (skipPoint σ' z) _ = skipList (skipPoint σ z) _ ∧
    0 + (if σ' z = z then 1 else 0) + skipCount (skipPoint σ' z) _ =
      0 + (if σ z = z then 1 else 0) + skipCount (skipPoint σ z) _
  rw [h1, if_neg hfix.1, if_neg hfix.2]
  exact ⟨rfl, rfl⟩

/-- An exchange of two points keeps the neighbourhood of two other points. -/
theorem adjacent_swap_conj {σ : Equiv.Perm α} {p q p' q' : α} (h : σ p' = q' ∨ σ q' = p')
    (hp : p' ≠ p ∧ p' ≠ q) (hq : q' ≠ p ∧ q' ≠ q) :
    (Equiv.swap p q * σ * Equiv.swap p q) p' = q' ∨
      (Equiv.swap p q * σ * Equiv.swap p q) q' = p' := by
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp.1 hp.2,
    Equiv.swap_apply_of_ne_of_ne hq.1 hq.2]
  rcases h with h | h
  · exact Or.inl (by rw [h, Equiv.swap_apply_of_ne_of_ne hq.1 hq.2])
  · exact Or.inr (by rw [h, Equiv.swap_apply_of_ne_of_ne hp.1 hp.2])

namespace GaussCode

variable {C C₀ : Type*} [DecidableEq C] [DecidableEq C₀]

omit [DecidableEq C] in
/-- The passages of a crossing are removed exactly if the crossing is. -/
theorem mem_passagesOf {cs : List C} {p : C × Bool} : p ∈ passagesOf cs ↔ p.1 ∈ cs := by
  obtain ⟨c, b⟩ := p
  cases b <;> simp [passagesOf]

omit [DecidableEq C] in
/-- The passages of different crossings are different. -/
theorem nodup_passagesOf {cs : List C} (hnd : cs.Nodup) : (passagesOf cs).Nodup := by
  unfold passagesOf
  rw [List.nodup_flatMap]
  refine ⟨fun c _ => by simp, hnd.imp fun {a b} hab => ?_⟩
  simp [Function.onFun, Ne.symm hab]

/-- Removing the crossings of two lists one after the other. -/
theorem killList_append (G : GaussCode C) (a b : List C) :
    G.killList (a ++ b) = (G.killList b).killList a := by
  induction a with
  | nil => rfl
  | cons c a ih => exact congrArg (GaussCode.kill · c) ih

/-- Removing crossings is carried along an embedding of codes. -/
theorem Embeds.killList {G₀ : GaussCode C₀} {G : GaussCode C} {f : C₀ → C}
    (h : G₀.Embeds G f) (cs : List C₀) :
    (G₀.killList cs).Embeds (G.killList (cs.map f)) f := by
  have hψ : Function.Injective (Prod.map f id : C₀ × Bool → C × Bool) :=
    h.1.prodMap Function.injective_id
  have hmap : passagesOf (cs.map f) = (passagesOf cs).map (Prod.map f id) := by
    simp [passagesOf, List.flatMap_map, List.map_flatMap]
  obtain ⟨h1, h2⟩ := skipList_map hψ (σ₀ := G₀.nxt) (σ := G.nxt) h.2.1 (passagesOf cs)
  refine ⟨h.1, fun p => ?_, fun c => ?_, ?_⟩
  · rw [killList_nxt, killList_nxt, hmap]
    exact h1 p
  · rw [killList_sgn, killList_sgn]
    exact h.2.2.1 c
  · rw [killList_loops, killList_loops, hmap, h2, h.2.2.2]

/-- Two passages that follow each other and stay still follow each other. -/
theorem killList_nxt_of_notMem {G : GaussCode C} {cs : List C} {p q : C × Bool}
    (h : G.nxt p = q) (hp : p.1 ∉ cs) (hq : q.1 ∉ cs) : (G.killList cs).nxt p = q := by
  rw [killList_nxt]
  exact skipList_apply_of_notMem h (fun h' => hp (mem_passagesOf.1 h'))
    fun h' => hq (mem_passagesOf.1 h')

/-- If two codes differ by exchanging, on each of three disjoint pairs of neighbouring passages,
the two passages, and each pair has a passage of a removed crossing, then the codes with these
crossings removed are the same.  So a triangle with two or three virtual crossings is invisible. -/
theorem killList_eq_of_three_swaps {G G' : GaussCode C} {cs : List C} (hcs : cs.Nodup)
    {p₁ q₁ p₂ q₂ p₃ q₃ : C × Bool} (hnd : [p₁, q₁, p₂, q₂, p₃, q₃].Nodup)
    (h₁ : G.nxt p₁ = q₁ ∨ G.nxt q₁ = p₁) (h₂ : G.nxt p₂ = q₂ ∨ G.nxt q₂ = p₂)
    (h₃ : G.nxt p₃ = q₃ ∨ G.nxt q₃ = p₃) (m₁ : p₁.1 ∈ cs ∨ q₁.1 ∈ cs)
    (m₂ : p₂.1 ∈ cs ∨ q₂.1 ∈ cs) (m₃ : p₃.1 ∈ cs ∨ q₃.1 ∈ cs) (hs : G'.sgn = G.sgn)
    (hl : G'.loops = G.loops)
    (hn : G'.nxt = Equiv.swap p₁ q₁ * Equiv.swap p₂ q₂ * Equiv.swap p₃ q₃ * G.nxt *
      (Equiv.swap p₁ q₁ * Equiv.swap p₂ q₂ * Equiv.swap p₃ q₃)⁻¹) :
    G'.killList cs = G.killList cs := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩,
    n56, -⟩ := hnd
  have hR := nodup_passagesOf hcs
  have m₁' := m₁.imp (mem_passagesOf (p := p₁)).2 (mem_passagesOf (p := q₁)).2
  have m₂' := m₂.imp (mem_passagesOf (p := p₂)).2 (mem_passagesOf (p := q₂)).2
  have m₃' := m₃.imp (mem_passagesOf (p := p₃)).2 (mem_passagesOf (p := q₃)).2
  obtain ⟨a1, a2⟩ := skipList_swap_conj hR h₃ n56 m₃'
  have h₂' := adjacent_swap_conj (p := p₃) (q := q₃) h₂ ⟨n35, n36⟩ ⟨n45, n46⟩
  obtain ⟨b1, b2⟩ := skipList_swap_conj hR h₂' n34 m₂'
  have h₁' := adjacent_swap_conj (p := p₂) (q := q₂)
    (adjacent_swap_conj (p := p₃) (q := q₃) h₁ ⟨n15, n16⟩ ⟨n25, n26⟩) ⟨n13, n14⟩ ⟨n23, n24⟩
  obtain ⟨c1, c2⟩ := skipList_swap_conj hR h₁' n12 m₁'
  have hn' : G'.nxt = Equiv.swap p₁ q₁ * (Equiv.swap p₂ q₂ *
      (Equiv.swap p₃ q₃ * G.nxt * Equiv.swap p₃ q₃) * Equiv.swap p₂ q₂) * Equiv.swap p₁ q₁ := by
    rw [hn]
    simp only [mul_inv_rev, Equiv.swap_inv, mul_assoc]
  refine GaussCode.ext ?_ ?_ ?_
  · rw [killList_nxt, killList_nxt, hn', c1, b1, a1]
  · rw [killList_sgn, killList_sgn, hs]
  · rw [killList_loops, killList_loops, hn', c2, b2, a2, hl]

end GaussCode

end Reidemeister
