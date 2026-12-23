/-
Stacked pairings as the components of the glued strands.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.PairingJoin
import Canon.Lemmas.TemperleyLieb.StackMatrix
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Stacked pairings as the components of the glued strands

When two strips with strands are put on top of each other, the strands are glued at the middle
points to arcs between outer points and to circles.

* `TemperleyLiebB.stack_eq_components`: the pairing of the stacked strips joins the two ends of each
  of these arcs, and the number that comes with it is the number of the circles.
-/

namespace TemperleyLiebB

/-- The number of circles that a list of joins closes up. -/
theorem foldl_joinStep_snd_eq_card {W : Type*} [DecidableEq W] (L : List (W × W)) (σ : W → W)
    (k : ℕ) :
    (L.foldl joinStep (σ, k)).2 = k + Nat.card {i : Fin L.length //
      ((L.take i.1).foldl joinStep (σ, k)).1 L[i].1 = L[i].2} := by
  have key : ∀ n ≤ L.length, ((L.take n).foldl joinStep (σ, k)).2 =
      k + (Finset.univ.filter fun i : Fin L.length => i.1 < n ∧
        ((L.take i.1).foldl joinStep (σ, k)).1 L[i].1 = L[i].2).card := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [count_take_succ σ k L hn, ih (by omega), add_assoc]
      congr 1
      split_ifs with h
      · rw [← Finset.card_insert_of_notMem (a := (⟨n, hn⟩ : Fin L.length)) (by simp)]
        congr 1
        ext i
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
        constructor
        · rintro (hi | ⟨hi, h'⟩)
          · obtain rfl : i = ⟨n, hn⟩ := Fin.ext hi
            exact ⟨Nat.lt_succ_self _, h⟩
          · exact ⟨by omega, h'⟩
        · rintro ⟨hi, h'⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
          · exact .inr ⟨hi, h'⟩
          · exact .inl hi
      · rw [add_zero]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_left fun h' => ⟨fun hi => by omega, fun hi => ?_⟩
        refine lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) fun e => h ?_
        obtain rfl : i = ⟨n, hn⟩ := Fin.ext e
        exact h'
  have := key L.length le_rfl
  rw [List.take_length] at this
  rw [this, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

variable {l m p : ℕ}

/-- **Stacking glues the strands.** Glue the strands of two strips at the middle points, and let `s`
be the relation of lying on one curve. The stacked pairing joins two different outer points exactly
when they lie on one curve, and the number of loops is the number of the curves without outer
points. -/
theorem stack_eq_components {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m}
    {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p} (hσ : ∀ x, σ (σ x) = x ∧ σ x ≠ x)
    (hτ : ∀ x, τ (τ x) = x ∧ τ x ≠ x) {s : Setoid ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p))}
    (hs : s = Relation.EqvGen.setoid fun x y =>
      Sum.map σ τ x = y ∨ ∃ j, x = .inl (.inr j) ∧ y = .inr (.inl j)) :
    (∀ x y : Fin l ⊕ Fin p, (stack σ τ).1 x = y ↔
      x ≠ y ∧ s (x.map .inl .inr) (y.map .inl .inr)) ∧
    (stack σ τ).2 = Nat.card {c : Quotient s //
      ∀ x : Fin l ⊕ Fin p, c ≠ Quotient.mk s (x.map .inl .inr)} := by
  have hσ' : IsPairing σ ∅ := ⟨fun x => (hσ x).1, fun x => by simp [(hσ x).2]⟩
  have hτ' : IsPairing τ ∅ := ⟨fun x => (hτ x).1, fun x => by simp [(hτ x).2]⟩
  set L := (List.finRange m).map (midPair l m p) with hL
  have hP := isPairing_sumMap hσ' hτ'
  have hj : Joinable ∅ L :=
    joinable_map_finRange m _ _ (fun j => by simp) (fun i j => by simp [midPair])
      (fun i j e => by simpa [midPair] using e) (fun i j e => by simpa [midPair] using e)
  have hR : ∀ a b : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p), False →
      a ∉ pairPoints L ∧ b ∉ pairPoints L := fun _ _ => False.elim
  have hrel : ∀ a b, s a b ↔ JoinRel (Sum.map σ τ) (fun _ _ => False) L a b := by
    intro a b
    subst hs
    have : (fun x y : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) =>
        Sum.map σ τ x = y ∨ ∃ j, x = .inl (.inr j) ∧ y = .inr (.inl j)) =
          JoinStepRel (Sum.map σ τ) (fun _ _ => False) L := by
      funext x y
      simp [JoinStepRel, hL, midPair, Prod.ext_iff, eq_comm]
    exact iff_of_eq (congrArg (fun r => Relation.EqvGen r a b) this)
  have hout : ∀ x : Fin l ⊕ Fin p, x.map .inl .inr ∉ pairPoints L := by
    intro x
    rw [hL, mem_pairPoints_map_finRange]
    rcases x with x | x <;> simp [midPair]
  have hinj : Function.Injective
      (Sum.map Sum.inl Sum.inr : Fin l ⊕ Fin p → (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) :=
    Sum.inl_injective.sumMap Sum.inr_injective
  obtain ⟨hinv, hfix⟩ := isPairing_stackAll hσ' hτ'
  have hne : ∀ x, (stack σ τ).1 x ≠ x := fun x e => by
    have h := stackAll_outer hσ' hτ' x
    rw [e, hfix] at h
    obtain ⟨j, h | h⟩ := h <;> rcases x with x | x <;> simp at h
  constructor
  · intro x y
    rw [hrel, joinRel_iff L (Sum.map σ τ) 0 ∅ hP hj hR (hout x) (hout y)]
    have key : ∀ a b, JoinRel (stackAll σ τ).1 (fun _ _ => False) [] a b ↔
        a = b ∨ (stackAll σ τ).1 a = b := by
      intro a b
      constructor
      · intro h
        induction h with
        | rel a b h => simpa [JoinStepRel] using Or.inr h
        | refl a => exact .inl rfl
        | symm a b _ ih =>
          rcases ih with rfl | rfl
          · exact .inl rfl
          · exact .inr (hinv a)
        | trans a b c _ _ ih₁ ih₂ =>
          rcases ih₁ with rfl | rfl
          · exact ih₂
          · rcases ih₂ with rfl | rfl
            · exact .inr rfl
            · exact .inl (hinv a).symm
      · rintro (rfl | h)
        · exact .refl _
        · exact .rel _ _ (.inl h)
    change _ ↔ x ≠ y ∧ JoinRel (stackAll σ τ).1 (fun _ _ => False) [] _ _
    rw [key, hinj.eq_iff, stackAll_outer hσ' hτ', hinj.eq_iff]
    exact ⟨fun h => ⟨fun e => hne x (h.trans e.symm), .inr h⟩, fun h => h.2.resolve_left h.1⟩
  · rw [stack_snd, stackAll, ← hL, foldl_joinStep_snd_eq_card, zero_add]
    refine Nat.card_eq_of_bijective
      (fun i => ⟨Quotient.mk s L[i.1].1, fun x h => ?_⟩) ⟨fun i i' h => ?_, fun c => ?_⟩
    · exact not_joinRel_closes L _ 0 ∅ hP hj hR i.1 _ _ ⟨i.1.2, i.2, rfl⟩ (hout x)
        ((hrel _ _).1 (Quotient.exact h))
    · exact Subtype.ext (Fin.ext (eq_of_joinRel_closes L _ 0 ∅ hP hj hR _ _ _ _ ⟨i.1.2, i.2, rfl⟩
        ⟨i'.1.2, i'.2, rfl⟩ ((hrel _ _).1 (Quotient.exact (congrArg Subtype.val h)))))
    · obtain ⟨c, hc⟩ := c
      induction c using Quotient.inductionOn with
      | h w =>
        rcases exists_joinRel_outside L _ 0 ∅ hP hj hR w (Set.notMem_empty _) with
          ⟨a, -, ha, h⟩ | ⟨i, z, ⟨hi, h', rfl⟩, h⟩
        · exfalso
          rw [hL, mem_pairPoints_map_finRange] at ha
          push Not at ha
          rcases a with (a | j) | (j | a)
          · exact hc (.inl a) (Quotient.sound ((hrel _ _).2 h))
          · exact (ha j).1 rfl
          · exact (ha j).2 rfl
          · exact hc (.inr a) (Quotient.sound ((hrel _ _).2 h))
        · exact ⟨⟨⟨i, hi⟩, h'⟩, Subtype.ext (Quotient.sound ((hrel _ _).2 (h.symm _ _)))⟩

end TemperleyLiebB
