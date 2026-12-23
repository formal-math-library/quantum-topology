/-
Saddles from one page to another.
-/
import Canon.Lemmas.StateCircles.ThreeTransitions
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Basic
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Page
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Tactic.Linarith

/-!
# Refining the step between two pages

If two pages pair the same points and differ, an innermost chord of the second that is absent from
the first is made by one saddle, and then the two pages have one more circle.  So they are joined
by as many saddles as the circles that they lack.

## Main results

* `LowDimensionalTopology.Movie.IsPage.exists_saddles`

This file contains auxiliary lemmas only.
-/

open Set Function StateCircles

namespace LowDimensionalTopology.Movie

section Order

variable {α : Type*} [LinearOrder α] {f : α → α}

/-- The points strictly between two others in either order. -/
theorem mem_uIoo_iff {p q x : α} : x ∈ uIoo p q ↔ p < x ∧ x < q ∨ q < x ∧ x < p := by
  simp [uIoo_eq_union]

/-- If one pair of four distinct points does not separate the other, neither does that. -/
theorem mem_uIoo_swap {u v x y : α} (h₁ : x ≠ u) (h₂ : x ≠ v) (h₃ : y ≠ u) (h₄ : y ≠ v)
    (h : x ∈ uIoo u v ↔ y ∈ uIoo u v) : u ∈ uIoo x y ↔ v ∈ uIoo x y := by
  simp only [mem_uIoo_iff] at h ⊢
  rcases h₁.lt_or_gt with a | a <;> rcases h₂.lt_or_gt with b | b <;>
    rcases h₃.lt_or_gt with c | c <;> rcases h₄.lt_or_gt with d | d <;>
    simp [a, b, c, d, a.not_gt, b.not_gt, c.not_gt, d.not_gt] at h ⊢

/-- Of any other point, the partner is on the same side of a chord. -/
theorem IsPage.mem_uIoo_iff_apply (hf : IsPage f) (p q : α) :
    q ∈ uIoo p (f p) ↔ f q ∈ uIoo p (f p) := by
  have key : ∀ q, q ∈ uIoo p (f p) → f q ∈ uIoo p (f p) := fun q hq => by
    rcases mem_uIoo_iff.1 hq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact mem_uIoo_iff.2 (.inl (hf.between h₁ h₂))
    · exact mem_uIoo_iff.2 (.inr (by
        simpa [hf.involutive p] using hf.between h₁ (by rwa [hf.involutive p])))
  exact ⟨key q, fun h => hf.involutive q ▸ key _ h⟩

/-- Pairings whose chords do not separate other chords are pages. -/
theorem IsPage.of_mem_uIoo (hf : Involutive f)
    (h : ∀ p q, q ∈ uIoo p (f p) → f q ∈ uIoo p (f p)) : IsPage f where
  involutive := hf
  noncrossing x y h₁ h₂ h₃ := by
    rcases mem_uIoo_iff.1 (h x y (mem_uIoo_iff.2 (.inl ⟨h₁, h₂⟩))) with ⟨-, e⟩ | ⟨e, e'⟩
    · exact h₃.not_gt e
    · exact (e.trans e').not_gt (h₁.trans h₂)

end Order

variable {M : ℕ} {f g : Fin M → Fin M}

/-- The partner of a moving point moves. -/
theorem IsPage.apply_ne {p : Fin M} (hf : IsPage f) (h : f p ≠ p) : f (f p) ≠ f p := by
  rw [hf.involutive]; exact h.symm

/-- A page of points in a row is noncrossing. -/
theorem IsPage.isNoncrossing (hf : IsPage f) : IsNoncrossing f := fun _ _ => hf.between

/-- An innermost absent chord is made by one saddle. -/
theorem IsPage.exists_saddle_step (hf : IsPage f) (hg : IsPage g)
    (hfix : ∀ p, f p = p ↔ g p = p) (hne : f ≠ g) :
    ∃ f', IsPage f' ∧ IsSaddle f f' ∧ (∀ p, f' p = p ↔ g p = p) ∧
      numCircles f' g = numCircles f g + 1 ∧
      (Finset.univ.filter fun p => f' p ≠ g p).card <
        (Finset.univ.filter fun p => f p ≠ g p).card := by
  classical
  -- an innermost chord of `g` that `f` lacks
  have hne' : (Finset.univ.filter fun p => f p ≠ g p).Nonempty := by
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hne
    exact ⟨p, by simp [hp]⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _
    (fun p => (Finset.univ.filter fun x => x ∈ uIoo p (g p)).card) hne'
  replace ha : f a ≠ g a := (Finset.mem_filter.1 ha).2
  set b := g a with hb
  have hga : g a ≠ a := fun h => ha (by rw [hb, h]; exact (hfix a).2 h)
  have hgb : g b = a := hg.involutive a
  have hfa : f a ≠ a := fun h => hga ((hfix a).1 h)
  have hfb : f b ≠ b := fun h => hga (((hfix b).1 h).symm.trans hgb)
  have hab : a ≠ b := fun h => hga h.symm
  have hfab : f b ≠ a := fun h => ha (by rw [← h, hf.involutive])
  -- inside it the pages agree
  have hins : ∀ x, x ∈ uIoo a b → f x = g x := by
    intro x hx
    by_contra h
    have hxa : x ≠ a := by rintro rfl; exact left_notMem_uIoo hx
    have hxb : x ≠ b := by rintro rfl; exact right_notMem_uIoo hx
    have hgx : (g x) ∈ uIoo a b := (hg.mem_uIoo_iff_apply a x).1 hx
    refine absurd (hmin x (by simp [h])) (not_le.2 (Finset.card_lt_card ?_))
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x, by simp [hx], fun hm => ?_⟩
      exact left_notMem_uIoo (Finset.mem_filter.1 hm).2
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      simp only [mem_uIoo_iff] at hy hx hgx ⊢
      rcases hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hgx with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;>
        rcases hy with ⟨h₅, h₆⟩ | ⟨h₅, h₆⟩ <;>
        first
          | exact Or.inl ⟨h₁.trans h₅, h₆.trans h₄⟩
          | exact Or.inl ⟨h₃.trans h₅, h₆.trans h₂⟩
          | exact Or.inr ⟨h₁.trans h₅, h₆.trans h₄⟩
          | exact Or.inr ⟨h₃.trans h₅, h₆.trans h₂⟩
          | exact absurd (h₁.trans h₂) (h₃.trans h₄).not_gt
  have hfins : ∀ x, (f x) ∈ uIoo a b ↔ x ∈ uIoo a b := by
    have key : ∀ x, x ∈ uIoo a b → (f x) ∈ uIoo a b := fun x hx => by
      have hxa : x ≠ a := by rintro rfl; exact left_notMem_uIoo hx
      have hxb : x ≠ b := by rintro rfl; exact right_notMem_uIoo hx
      rw [hins x hx]
      exact (hg.mem_uIoo_iff_apply a x).1 hx
    exact fun x => ⟨fun h => by simpa [hf.involutive x] using key _ h, key x⟩
  have hout : ¬ (f a) ∈ uIoo a b ∧ ¬ (f b) ∈ uIoo a b := by
    constructor <;> rw [hfins] <;> simp
  -- chords away from the four ends have all of them on one side
  have hside : ∀ p, p ≠ a → p ≠ b → p ≠ f a → p ≠ f b →
      (a ∈ uIoo p (f p) ↔ b ∈ uIoo p (f p)) ∧ (a ∈ uIoo p (f p) ↔ (f a) ∈ uIoo p (f p)) ∧
        (b ∈ uIoo p (f p) ↔ (f b) ∈ uIoo p (f p)) := by
    intro p h₁ h₂ h₃ h₄
    have e₁ : f p ≠ a := fun h => h₃ (by rw [← h, hf.involutive])
    have e₂ : f p ≠ b := fun h => h₄ (by rw [← h, hf.involutive])
    exact ⟨mem_uIoo_swap h₁ h₂ e₁ e₂ (hfins p).symm,
      hf.mem_uIoo_iff_apply p a, hf.mem_uIoo_iff_apply p b⟩
  let f' : Fin M → Fin M := fun x => if x = a then b else if x = b then a else if x = f a then f b
    else if x = f b then f a else f x
  have fa : f' a = b := by simp [f']
  have fb : f' b = a := by simp [f', hab.symm]
  have ffa : f' (f a) = f b := by simp [f', hfa, ha]
  have ffb : f' (f b) = f a := by
    simp [f', hfab, hfb, hf.involutive.injective.ne hab.symm]
  have fo : ∀ x, x ≠ a → x ≠ b → x ≠ f a → x ≠ f b → f' x = f x := fun x h₁ h₂ h₃ h₄ => by
    simp [f', h₁, h₂, h₃, h₄]
  have four : ∀ x, x = a ∨ x = b ∨ x = f a ∨ x = f b ∨
      (x ≠ a ∧ x ≠ b ∧ x ≠ f a ∧ x ≠ f b ∧ f x ≠ a ∧ f x ≠ b ∧ f x ≠ f a ∧ f x ≠ f b) := by
    intro x
    by_cases h₁ : x = a; · simp [h₁]
    by_cases h₂ : x = b; · simp [h₂]
    by_cases h₃ : x = f a; · simp [h₃]
    by_cases h₄ : x = f b; · simp [h₄]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, h₂, h₃, h₄,
      fun h => h₃ (by rw [← h, hf.involutive]), fun h => h₄ (by rw [← h, hf.involutive]),
      fun h => h₁ (hf.involutive.injective h), fun h => h₂ (hf.involutive.injective h)⟩)))
  have hfix' : ∀ p, f' p = p ↔ g p = p := fun p => by
    rcases four p with rfl | rfl | rfl | rfl | ⟨h₁, h₂, h₃, h₄, -⟩
    · rw [fa]
    · rw [fb, hgb]
    · rw [ffa]
      exact iff_of_false (hf.involutive.injective.ne hab.symm)
        fun h => hf.apply_ne hfa ((hfix _).2 h)
    · rw [ffb]
      exact iff_of_false (hf.involutive.injective.ne hab) fun h => hf.apply_ne hfb ((hfix _).2 h)
    · rw [fo p h₁ h₂ h₃ h₄, hfix p]
  have hpage : IsPage f' := by
    refine .of_mem_uIoo (fun x => ?_) fun p q hq => ?_
    · rcases four x with rfl | rfl | rfl | rfl | ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
      · rw [fa, fb]
      · rw [fb, fa]
      · rw [ffa, ffb]
      · rw [ffb, ffa]
      · rw [fo x h₁ h₂ h₃ h₄, fo _ h₅ h₆ h₇ h₈, hf.involutive]
    -- the chord `a b`
    have hA : ∀ q, q ≠ a → q ≠ b → (q ∈ uIoo a b ↔ (f' q) ∈ uIoo a b) := fun q h₁ h₂ => by
      rcases four q with rfl | rfl | rfl | rfl | ⟨-, -, h₃, h₄, -⟩
      · exact absurd rfl h₁
      · exact absurd rfl h₂
      · rw [ffa]; exact iff_of_false hout.1 hout.2
      · rw [ffb]; exact iff_of_false hout.2 hout.1
      · rw [fo q h₁ h₂ h₃ h₄]; exact (hfins q).symm
    -- the chord between the other ends
    have hB : ∀ q, q ≠ f a → q ≠ f b →
        (q ∈ uIoo (f a) (f b) ↔ (f' q) ∈ uIoo (f a) (f b)) := fun q h₃ h₄ => by
      have hswap : a ∈ uIoo (f a) (f b) ↔ b ∈ uIoo (f a) (f b) :=
        mem_uIoo_swap hfa (fun h => ha (by rw [h])) hfab hfb (iff_of_false hout.1 hout.2)
      rcases four q with rfl | rfl | rfl | rfl | ⟨h₁, h₂, -, -, h₅, h₆, h₇, h₈⟩
      · rw [fa]; exact hswap
      · rw [fb]; exact hswap.symm
      · exact absurd rfl h₃
      · exact absurd rfl h₄
      · rw [fo q h₁ h₂ h₃ h₄]
        obtain ⟨e₀, e₁, e₂⟩ := hside q h₁ h₂ h₃ h₄
        exact mem_uIoo_swap h₃.symm h₇.symm h₄.symm h₈.symm (e₁.symm.trans (e₀.trans e₂))
    have hqp : q ≠ p := fun e => left_notMem_uIoo (e ▸ hq)
    have hqm : q ≠ f' p := fun e => right_notMem_uIoo (e ▸ hq)
    suffices h : q ∈ uIoo p (f' p) ↔ f' q ∈ uIoo p (f' p) from h.1 hq
    clear hq
    rcases four p with rfl | rfl | rfl | rfl | ⟨h₁, h₂, h₃, h₄, -⟩
    · rw [fa] at hqm ⊢
      exact hA q hqp hqm
    · rw [fb] at hqm ⊢
      simpa only [uIoo_comm b] using hA q hqm hqp
    · rw [ffa] at hqm ⊢
      exact hB q hqp hqm
    · rw [ffb] at hqm ⊢
      simpa only [uIoo_comm (f b)] using hB q hqm hqp
    · rw [fo p h₁ h₂ h₃ h₄] at hqm ⊢
      obtain ⟨e₀, e₁, e₂⟩ := hside p h₁ h₂ h₃ h₄
      rcases four q with rfl | rfl | rfl | rfl | ⟨k₁, k₂, k₃, k₄, -⟩
      · rw [fa]; exact e₀
      · rw [fb]; exact e₀.symm
      · rw [ffa]; exact e₁.symm.trans (e₀.trans e₂)
      · rw [ffb]; exact e₂.symm.trans (e₀.symm.trans e₁)
      · rw [fo q k₁ k₂ k₃ k₄]; exact hf.mem_uIoo_iff_apply p q
  have hsad : IsSaddle f f' := by
    have hc : changed f f' = {a, b, f a, f b} := by
      ext x
      simp only [mem_changed, Finset.mem_insert, Finset.mem_singleton]
      rcases four x with rfl | rfl | rfl | rfl | ⟨h₁, h₂, h₃, h₄, -⟩
      · simpa [fa] using ha
      · simpa [fb] using hfab
      · simpa [ffa, hf.involutive a] using hfab.symm
      · simpa [ffb, hf.involutive b] using Ne.symm ha
      · simp [fo x h₁ h₂ h₃ h₄, h₁, h₂, h₃, h₄]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [hc]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;>
        simp [hab, hfa.symm, hfb.symm, hfab.symm, Ne.symm ha, hf.involutive.injective.ne hab]
    · have hx' := (hfix' x).trans (hfix x).symm
      have hfx : f x ≠ x := fun e => mem_changed.1 hx (e.trans (hx'.2 e).symm)
      exact ⟨hfx, fun e => hfx (hx'.1 e)⟩
  refine ⟨f', hpage, hsad, hfix', ?_, ?_⟩
  · -- the chord `a b` is a new circle of its own
    set C := circleSetoid f g
    set C' := circleSetoid f' g
    have hg' : ∀ x, (g x = a ∨ g x = b) ↔ (x = a ∨ x = b) := fun x => by
      constructor <;> rintro (h | h)
      · exact Or.inr (hg.involutive.injective (h.trans hgb.symm))
      · exact Or.inl (hg.involutive.injective (h.trans hb))
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, hgb])
    have hC : C' ≤ C := by
      refine circleSetoid_le (fun x => ?_) fun x => circleSetoid_apply_right f g x
      have hab' : C a b := circleSetoid_apply_right f g a
      have hAB : C (f a) (f b) := Setoid.trans' _ (Setoid.symm' _ (circleSetoid_apply_left f g a))
        (Setoid.trans' _ hab' (circleSetoid_apply_left f g b))
      rcases four x with rfl | rfl | rfl | rfl | ⟨h₁, h₂, h₃, h₄, -⟩
      · rw [fa]; exact hab'
      · rw [fb]; exact Setoid.symm' _ hab'
      · rw [ffa]; exact hAB
      · rw [ffb]; exact Setoid.symm' _ hAB
      · rw [fo x h₁ h₂ h₃ h₄]; exact circleSetoid_apply_left f g x
    have hclass : ∀ x y, C' x y → (x = a ∨ x = b ↔ y = a ∨ y = b) := by
      refine fun x y h => ?_
      have : C' ≤ Setoid.ker fun x => (x = a ∨ x = b) := by
        refine circleSetoid_le (fun x => propext ?_) fun x => propext (hg' x).symm
        show _ ↔ (f' x = a ∨ f' x = b)
        rcases four x with rfl | rfl | rfl | rfl | ⟨h₁, h₂, h₃, h₄, h₅, h₆, -⟩
        · simp [fa]
        · simp [fb]
        · rw [ffa]; exact iff_of_false (by simp [hfa, ha]) (by simp [hfab, hfb])
        · rw [ffb]; exact iff_of_false (by simp [hfab, hfb]) (by simp [hfa, ha])
        · rw [fo x h₁ h₂ h₃ h₄]; exact iff_of_false (by simp [h₁, h₂]) (by simp [h₅, h₆])
      exact iff_of_eq (this h)
    have hback : C ≤ Setoid.ker fun x : Fin M =>
        if x = a ∨ x = b then (⟦f a⟧ : Quotient C') else ⟦x⟧ := by
      refine circleSetoid_le (fun x => ?_) fun x => ?_
      · show (if x = a ∨ x = b then _ else _) = (if f x = a ∨ f x = b then _ else _)
        rcases four x with rfl | rfl | rfl | rfl | ⟨h₁, h₂, h₃, h₄, h₅, h₆, -⟩
        · rw [if_pos (Or.inl rfl), if_neg (by simp [hfa, ha])]
        · rw [if_pos (Or.inr rfl), if_neg (by simp [hfab, hfb])]
          exact Quotient.sound (ffa ▸ circleSetoid_apply_left f' g (f a))
        · rw [if_neg (by simp [hfa, ha]), if_pos (Or.inl (hf.involutive a))]
        · rw [if_neg (by simp [hfab, hfb]), if_pos (Or.inr (hf.involutive b))]
          exact (Quotient.sound (ffa ▸ circleSetoid_apply_left f' g (f a))).symm
        · rw [if_neg (by simp [h₁, h₂]), if_neg (by simp [h₅, h₆])]
          exact Quotient.sound (fo x h₁ h₂ h₃ h₄ ▸ circleSetoid_apply_left f' g x)
      · show (if x = a ∨ x = b then _ else _) = (if g x = a ∨ g x = b then _ else _)
        rw [if_congr (hg' x) rfl rfl]
        split_ifs
        · rfl
        · exact Quotient.sound (circleSetoid_apply_right f' g x)
    classical
    have e : Quotient C' ≃ Option (Quotient C) :=
      { toFun := Quotient.lift
          (fun x => if x = a ∨ x = b then none else some (⟦x⟧ : Quotient C)) fun x y h => by
            by_cases hx : x = a ∨ x = b
            · simp [hx, (hclass x y h).1 hx]
            · simp [hx, mt (hclass x y h).2 hx, Quotient.sound (hC h)]
        invFun := fun o => o.elim (⟦a⟧ : Quotient C')
          (Quotient.lift (fun x => if x = a ∨ x = b then (⟦f a⟧ : Quotient C') else ⟦x⟧)
            fun x y h => hback h)
        left_inv := Quotient.ind fun x => by
          by_cases hx : x = a ∨ x = b
          · rcases hx with hx | hx <;> subst hx
            · simp
            · simpa using Quotient.sound (fa ▸ circleSetoid_apply_left f' g a)
          · simp [hx]
        right_inv := fun o => by
          rcases o with _ | q
          · simp
          induction q using Quotient.ind with | _ x => ?_
          by_cases hx : x = a ∨ x = b
          · have : C x (f a) := by
              rcases hx with hx | hx <;> rw [hx]
              · exact circleSetoid_apply_left f g a
              · exact Setoid.trans' _ (Setoid.symm' _ (circleSetoid_apply_right f g a))
                  (circleSetoid_apply_left f g a)
            simp [hfa, ha, Quotient.sound this]
          · simp [hx] }
    have := Finite.of_fintype (Quotient C)
    rw [numCircles, Nat.card_congr e, Finite.card_option]
    rfl
  · refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => ?_).2
      ⟨a, by simpa using ha, by simp [fa, b]⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases four x with rfl | rfl | rfl | rfl | ⟨h₁, h₂, h₃, h₄, -⟩
    · exact ha
    · intro h; exact hfab (h.trans hgb)
    · intro h
      rw [hf.involutive] at h
      exact ha (by simpa [hg.involutive (f a), eq_comm] using congrArg g h)
    · intro h
      rw [hf.involutive] at h
      exact hfab (by simpa [hg.involutive (f b), hgb] using (congrArg g h).symm)
    · rwa [fo x h₁ h₂ h₃ h₄] at hx

/-- **Two pages on the same points are joined by saddles**, as many as the circles they lack. -/
theorem IsPage.exists_saddles (hf : IsPage f) (hg : IsPage g)
    (hfix : ∀ p, f p = p ↔ g p = p) :
    ∃ (S : ℕ) (h : ℕ → Fin M → Fin M), h 0 = f ∧ h S = g ∧ (∀ i ≤ S, IsPage (h i)) ∧
      (∀ i ≤ S, ∀ p, h i p = p ↔ g p = p) ∧ (∀ i < S, IsSaddle (h i) (h (i + 1))) ∧
      numCircles f g + S = numCircles g g := by
  classical
  induction hd : (Finset.univ.filter fun p => f p ≠ g p).card using Nat.strong_induction_on
    generalizing f with
  | _ d ih =>
    by_cases hne : f = g
    · subst hne
      exact ⟨0, fun _ => f, rfl, rfl, fun _ _ => hf, fun _ _ _ => Iff.rfl, by simp, by simp⟩
    obtain ⟨f', hf', hs, hfix', hnum, hlt⟩ := hf.exists_saddle_step hg hfix hne
    obtain ⟨S, h, h0, hS, hp, hq, hsad, hcount⟩ := ih _ (hd ▸ hlt) hf' hfix' rfl
    refine ⟨S + 1, fun i => if i = 0 then f else h (i - 1), rfl, by simp [hS], fun i hi => ?_,
      fun i hi p => ?_, fun i hi => ?_, by omega⟩
    · dsimp only
      split_ifs
      · exact hf
      · exact hp _ (by omega)
    · dsimp only
      split_ifs
      · exact hfix p
      · exact hq _ (by omega) p
    · rcases i with _ | i
      · simpa [h0] using hs
      · simpa using hsad i (by omega)

end LowDimensionalTopology.Movie
