/-
Values on the steps of lines.
-/
import Canon.Lemmas.NormalSurfaces.Haken.EdgeForest
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Relation

/-!
# Lines

A symmetric relation under which every point has at most two neighbours and every class with a
step is infinite has lines for classes: no walk closes up.  So values on the steps that invert
with them are the differences of a function of the points.

## Main results

* `NormalSurfaces.Haken.exists_stepPotential`.
-/

open Relation

namespace NormalSurfaces.Haken

/-- When every point has two neighbours at most and every class with a step is infinite, no walk
closes up with different edges also at its base. -/
private theorem false_of_cyclic_walk {V E : Type*} {ends : E → Bool → V} {R : V → V → Prop}
    (hsymm : ∀ p q, R p q → R q p)
    (hdeg : ∀ p a b c, R p a → R p b → R p c → a = b ∨ a = c ∨ b = c)
    (hinf : ∀ p q, R p q → {r | EqvGen R p r}.Infinite) (hR : ∀ e b, R (ends e b) (ends e (!b)))
    (hinj : ∀ e e' b b', ends e b = ends e' b' → ends e (!b) = ends e' (!b') → e = e')
    {x : V} {h : E × Bool} {l : List (E × Bool)} (hl : IsEdgeWalk ends x (h :: l) x)
    (hr : IsReducedWalk (h :: l))
    (hcyc : ((h :: l).getLast (List.cons_ne_nil h l)).1 ≠ h.1) : False := by
  classical
  set L := h :: l with hL
  let S : Set V := {v | ∃ s ∈ L, ends s.1 s.2 = v}
  have hfin : S.Finite := (L.finite_toSet.image fun s => ends s.1 s.2).subset
    fun v ⟨s, hs, hv⟩ => ⟨s, hs, hv⟩
  have hnext : ∀ s ∈ L, ∃ t ∈ L, t.1 ≠ s.1 ∧ ends t.1 (!t.2) = ends s.1 s.2 := by
    intro s hs
    obtain ⟨l₁, l₂, he⟩ := List.append_of_mem hs
    obtain ⟨z, -, h₂⟩ := IsEdgeWalk.append_iff.1 (he ▸ hl)
    cases l₂ with
    | nil =>
      have hlast : L.getLast (List.cons_ne_nil h l) = s := by simp [he]
      refine ⟨h, List.mem_cons_self, fun e => hcyc (hlast ▸ e.symm), ?_⟩
      exact hl.1.trans h₂.2.symm
    | cons t l₂ =>
      refine ⟨t, by simp [he], ?_, h₂.2.1⟩
      have hc : List.IsChain (· ≠ ·) (L.map Prod.fst) := hr
      rw [he, List.map_append, List.map_cons, List.map_cons] at hc
      exact (List.isChain_cons_cons.1 hc.right_of_append).1.symm
  have hstart : ∀ (L' : List _) (p q : V), IsEdgeWalk ends p L' q → ∀ t ∈ L',
      ends t.1 (!t.2) = p ∨ ∃ u ∈ L', ends u.1 u.2 = ends t.1 (!t.2) := by
    intro L'
    induction L' with
    | nil => simp
    | cons u L' ih =>
      intro p q hp t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact Or.inl hp.1
      · rcases ih _ _ hp.2 t ht with h | ⟨v, hv, h⟩
        · exact Or.inr ⟨u, List.mem_cons_self, h.symm⟩
        · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, h⟩
  have hx : x ∈ S := by
    obtain ⟨s, hs⟩ : ∃ s, L.getLast (List.cons_ne_nil h l) = s := ⟨_, rfl⟩
    have hsplit : L.dropLast ++ [s] = L :=
      hs ▸ List.dropLast_append_getLast (List.cons_ne_nil h l)
    obtain ⟨z, -, h₂⟩ := IsEdgeWalk.append_iff.1 (hsplit.symm ▸ hl)
    exact ⟨s, hs ▸ List.getLast_mem _, h₂.2⟩
  have hends : ∀ t ∈ L, ∀ b, ends t.1 b ∈ S := by
    intro t ht b
    by_cases hb : b = t.2
    · exact ⟨t, ht, by rw [hb]⟩
    · obtain rfl : b = !t.2 := Bool.eq_not_of_ne hb
      rcases hstart L x x hl t ht with h | h
      · exact h ▸ hx
      · exact h
  have hclosed : ∀ v r, R v r → v ∈ S → r ∈ S := by
    rintro v r hvr ⟨s, hs, rfl⟩
    obtain ⟨t, ht, hts, he⟩ := hnext s hs
    rcases hdeg _ r _ _ hvr (hR s.1 s.2) (he ▸ Bool.not_not t.2 ▸ hR t.1 (!t.2)) with h | h | h
    · exact h ▸ hends s hs _
    · exact h ▸ hends t ht _
    · exact absurd (hinj _ _ _ _ he (by simpa using h.symm)) hts
  have hall : ∀ r, EqvGen R (ends h.1 h.2) r → r ∈ S := by
    suffices H : ∀ v r, EqvGen R v r → (v ∈ S ↔ r ∈ S) from
      fun r hr => (H _ _ hr).1 (hends h List.mem_cons_self _)
    intro v r hvr
    induction hvr with
    | rel v r hvr => exact ⟨hclosed v r hvr, hclosed r v (hsymm v r hvr)⟩
    | refl v => exact Iff.rfl
    | symm v r _ ih => exact ih.symm
    | trans v r o _ _ ih ih' => exact ih.trans ih'
  exact hinf _ _ (hR h.1 h.2) (hfin.subset hall)

/-- **Values on the steps of lines are differences.** -/
theorem exists_stepPotential {V : Type*} {H : Type*} [Group H] (R : V → V → Prop)
    (hsymm : ∀ p q, R p q → R q p) (hirr : ∀ p, ¬ R p p)
    (hdeg : ∀ p a b c, R p a → R p b → R p c → a = b ∨ a = c ∨ b = c)
    (hinf : ∀ p q, R p q → {r | EqvGen R p r}.Infinite) (w : V → V → H)
    (hw : ∀ p q, R p q → w q p = (w p q)⁻¹) :
    ∃ μ : V → H, ∀ p q, R p q → μ q = μ p * w p q := by
  classical
  let ends : {s : Sym2 V // ∀ p q, s = s(p, q) → R p q} → Bool → V :=
    fun s b => if b then s.1.out.2 else s.1.out.1
  have hsym2 : ∀ e, e.1 = s(ends e false, ends e true) := fun e => (Quot.out_eq e.1).symm
  have hR : ∀ e b, R (ends e b) (ends e (!b)) := fun e b => by
    cases b
    · exact e.2 _ _ (hsym2 e)
    · exact hsymm _ _ (e.2 _ _ (hsym2 e))
  have hedge : ∀ e b, e.1 = s(ends e b, ends e (!b)) := fun e b => by
    cases b
    · exact hsym2 e
    · exact (hsym2 e).trans Sym2.eq_swap
  have hne : ∀ e b b', ends e b = ends e b' → b = b' := fun e b b' h => by
    by_contra hb
    obtain rfl : b' = !b := by
      cases b <;> cases b' <;> first | rfl | exact absurd rfl hb
    exact hirr _ (h ▸ hR e b)
  have hinj : ∀ e e' b b', ends e b = ends e' b' → ends e (!b) = ends e' (!b') → e = e' :=
    fun e e' b b' h h' => Subtype.ext (by rw [hedge e b, hedge e' b', h, h'])
  obtain ⟨F, hF⟩ := exists_edgeForest ends fun x l hl hr => by
    induction hn : l.length using Nat.strong_induction_on generalizing x l with
    | _ n ih =>
      cases l with
      | nil => rfl
      | cons h l =>
        exfalso
        cases l using List.reverseRecOn with
        | nil => exact Bool.not_ne_self h.2 (hne h.1 _ _ (hl.1.trans hl.2.symm))
        | append_singleton m t _ =>
          by_cases ht : t.1 = h.1
          · obtain ⟨z, h₁, h₂⟩ := IsEdgeWalk.append_iff.1 hl.2
            have hb : t.2 = !h.2 :=
              hne h.1 _ _ (by rw [← ht]; exact h₂.2.trans (ht ▸ hl.1.symm))
            have hz : z = ends h.1 h.2 := by rw [← h₂.1, hb, ht, Bool.not_not]
            have hr' : IsReducedWalk m := by
              have := List.IsChain.tail (show List.IsChain _ _ from hr)
              simp only [List.map_cons, List.tail_cons, List.map_append] at this
              exact this.left_of_append
            have hm := ih m.length (by rw [← hn]; simp; omega) _ m (hz ▸ h₁) hr' rfl
            subst hm
            simp [IsReducedWalk, List.isChain_cons_cons, ht] at hr
          · exact false_of_cyclic_walk hsymm hdeg hinf hR hinj hl hr (by simpa using ht)
  obtain ⟨μ, hμ⟩ := F.exists_potential fun e => w (ends e false) (ends e true)
  rw [hF] at hμ
  refine ⟨μ, fun p q hpq => ?_⟩
  let e : {s : Sym2 V // ∀ p q, s = s(p, q) → R p q} := ⟨s(p, q), fun a b h => by
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hpq, hsymm _ _ hpq]⟩
  have h := hμ e
  rcases Sym2.eq_iff.1 (hsym2 e) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rwa [← h₁, ← h₂] at h
  · rw [← h₁, ← h₂] at h
    rw [h, hw p q hpq, inv_mul_cancel_right]

end NormalSurfaces.Haken
