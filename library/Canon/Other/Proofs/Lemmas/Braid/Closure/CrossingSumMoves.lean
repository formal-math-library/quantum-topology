import Canon.Other.Proofs.Lemmas.Braid.Artin.Combing
import Canon.Other.Proofs.Lemmas.Braid.Word.InclusionPure
import Canon.Other.Proofs.Lemmas.Braid.Word.Invariance

/-!
# Sums over crossings of composite words

The sum over the crossings of a composite word, of a word on more strands, and the way a symmetric
sum changes under conjugation and stabilisation.

## Main results

* `Canon.BraidWord.crossingLabelSum_append`
* `Canon.BraidWord.exists_crossingLabelSum_conj`
* `Canon.BraidWord.exists_crossingLabelSum_stab`
-/

noncomputable section

namespace Canon.BraidWord

open BraidGroup

variable {m n : ℕ} {κ M : Type*} [AddCommGroup M] (G : κ → κ → M)

theorem toPerm_ofWord_singleton (l : Fin (n - 1) × Bool) :
    toPerm (ofWord [l]) = Equiv.swap (left l.1) (right l.1) := by
  obtain ⟨i, b⟩ := l
  cases b <;> simp [Equiv.Perm.inv_def]

/-- The lower word of a composite sees the labels carried through the upper one. -/
theorem crossingLabelSum_append : ∀ (u v : BraidWord n) (f : Fin n → κ),
    crossingLabelSum G (u ++ v) f =
      crossingLabelSum G u f + crossingLabelSum G v (f ∘ toPerm (ofWord u))
  | [], v, f => by simp [crossingLabelSum]
  | l :: u, v, f => by
    have h : labelBelow l f ∘ toPerm (ofWord u) = f ∘ toPerm (ofWord (l :: u)) := by
      rw [show l :: u = [l] ++ u from rfl, ofWord_append, map_mul, toPerm_ofWord_singleton]
      rfl
    rw [List.cons_append, crossingLabelSum, crossingLabelSum, crossingLabelSum_append u v, h,
      add_assoc]

/-- The generator positions of fewer strands among those of more. -/
abbrev widenLetter (h : m ≤ n) (i : Fin (m - 1)) : Fin (n - 1) :=
  Fin.castLE (Nat.sub_le_sub_right h 1) i

theorem crossingLabelSum_map (h : m ≤ n) : ∀ (u : BraidWord m) (f : Fin n → κ),
    crossingLabelSum G (u.map fun l => (widenLetter h l.1, l.2) : BraidWord n) f =
      crossingLabelSum G u (f ∘ Fin.castLE h)
  | [], f => rfl
  | l :: u, f => by
    have hb : labelBelow (widenLetter h l.1, l.2) f ∘ Fin.castLE h =
        labelBelow l (f ∘ Fin.castLE h) := funext fun p => by
      simp only [labelBelow, Function.comp_apply]
      refine congrArg f ?_
      exact (Fin.castLE_injective h).swap_apply (left l.1) (right l.1) p
    rw [List.map_cons, crossingLabelSum, crossingLabelSum, crossingLabelSum_map h u, hb]
    rfl

variable {G} [IsAddTorsionFree M] (hG : ∀ a b, G a b = G b a)

include hG in
/-- Conjugation, with the labels carried along, keeps the sum of a closed word. -/
theorem exists_crossingLabelSum_conj (w : BraidWord n) (γ : BraidGroup n) (f : Fin n → κ)
    (hf : ∀ p, f (toPerm (ofWord w) p) = f p) :
    ∃ v : BraidWord n, ofWord v = γ⁻¹ * ofWord w * γ ∧
      crossingLabelSum G v (f ∘ toPerm γ) = crossingLabelSum G w f := by
  obtain ⟨u, rfl⟩ := ofWord_surjective γ
  obtain ⟨u', hu'⟩ := ofWord_surjective (ofWord u)⁻¹
  refine ⟨u' ++ (w ++ u), by simp [hu', mul_assoc], ?_⟩
  have hf' : f ∘ toPerm (ofWord w) = f := funext hf
  have h₀ : crossingLabelSum G u' (f ∘ toPerm (ofWord u)) + crossingLabelSum G u f = 0 := by
    have h := crossingLabelSum_append G u' u (f ∘ toPerm (ofWord u))
    rw [crossingLabelSum_eq_of_ofWord_eq hG (show ofWord (u' ++ u) = ofWord ([] : BraidWord n) by
      simp [hu']), crossingLabelSum, hu', map_inv, Function.comp_assoc] at h
    rw [show (⇑(toPerm (ofWord u)) ∘ ⇑(toPerm (ofWord u))⁻¹) = id from funext fun p => by simp,
      Function.comp_id] at h
    exact h.symm
  rw [crossingLabelSum_append, hu', map_inv, Function.comp_assoc,
    show (⇑(toPerm (ofWord u)) ∘ ⇑(toPerm (ofWord u))⁻¹) = id from funext fun p => by simp,
    Function.comp_id, crossingLabelSum_append, hf', add_left_comm, h₀, add_zero]

include hG in
/-- A stabilisation adds the value at the label it doubles, with the sign of the new crossing. -/
theorem exists_crossingLabelSum_stab {α β : BraidGroup (n + 1)} (w : BraidWord (n + 1))
    (hw : ofWord w = α * β) (o : Bool) (f : Fin (n + 1) → κ) (f' : Fin (n + 2) → κ)
    (hf' : ∀ p : Fin (n + 1), f' p.castSucc = f p)
    (hlast : f' (Fin.last (n + 1)) = f (toPerm α (Fin.last n))) :
    ∃ v : BraidWord (n + 2),
      ofWord v = inclusion (n + 1).le_succ α * cond o (σ (Fin.last n)) (σ (Fin.last n))⁻¹ *
        inclusion (n + 1).le_succ β ∧
      crossingLabelSum G v f' = crossingLabelSum G w f + (if o then (1 : ℤ) else -1) •
        G (f (toPerm α (Fin.last n))) (f (toPerm α (Fin.last n))) := by
  obtain ⟨a, rfl⟩ := ofWord_surjective α
  obtain ⟨b, rfl⟩ := ofWord_surjective β
  let widen : BraidWord (n + 1) → BraidWord (n + 2) :=
    List.map fun l => (widenLetter (n + 1).le_succ l.1, l.2)
  have hwiden : ∀ u, ofWord (widen u) = inclusion (n + 1).le_succ (ofWord u) := fun u =>
    ofWord_map_inclusion _ u (widenLetter (n + 1).le_succ) fun _ => rfl
  let L : BraidWord (n + 2) := [(Fin.last n, o)]
  have hL : ofWord L = cond o (σ (Fin.last n)) (σ (Fin.last n))⁻¹ := by
    cases o
    · exact (ofWord_cons _ _).trans (mul_one _)
    · exact (ofWord_cons _ _).trans (mul_one _)
  refine ⟨widen a ++ (L ++ widen b), by simp [hwiden, hL, mul_assoc], ?_⟩
  have hp : ∀ p : Fin (n + 1), toPerm (inclusion (n + 1).le_succ (ofWord a)) p.castSucc =
      (toPerm (ofWord a) p).castSucc := toPerm_inclusion_castSucc (n + 1) _
  have hq : toPerm (inclusion (n + 1).le_succ (ofWord a)) (Fin.last (n + 1)) = Fin.last (n + 1) :=
    toPerm_inclusion_last (n + 1) _
  have hl : left (n := n + 2) (Fin.last n) = (Fin.last n).castSucc := rfl
  have hr : right (n := n + 2) (Fin.last n) = Fin.last (n + 1) := rfl
  set j := f (toPerm (ofWord a) (Fin.last n))
  have hcomp : (f' ∘ toPerm (ofWord (widen a))) ∘ toPerm (ofWord L) ∘ Fin.castLE (n + 1).le_succ =
      f ∘ toPerm (ofWord a) := by
    funext p
    show f' (toPerm (ofWord (widen a)) (toPerm (ofWord L) p.castSucc)) = f (toPerm (ofWord a) p)
    simp only [L, toPerm_ofWord_singleton, hwiden, hl, hr]
    rcases eq_or_ne p (Fin.last n) with rfl | hne
    · rw [Equiv.swap_apply_left, hq, hlast]
    · rw [Equiv.swap_apply_of_ne_of_ne (fun e => hne (Fin.castSucc_injective _ e))
        (Fin.castSucc_ne_last p), hp, hf']
  have hL' : crossingLabelSum G L (f' ∘ toPerm (ofWord (widen a))) =
      (if o then (1 : ℤ) else -1) • G j j := by
    simp only [L, crossingLabelSum, add_zero, Function.comp_apply, hwiden, hl, hr, hp, hq, hlast,
      hf']
    rfl
  rw [crossingLabelSum_append, crossingLabelSum_append, hL', crossingLabelSum_map G,
    crossingLabelSum_map G, show f' ∘ Fin.castLE (n + 1).le_succ = f from funext hf',
    Function.comp_assoc, hcomp,
    crossingLabelSum_eq_of_ofWord_eq hG (show ofWord w = ofWord (a ++ b) by simp [hw]),
    crossingLabelSum_append]
  abel

end Canon.BraidWord
