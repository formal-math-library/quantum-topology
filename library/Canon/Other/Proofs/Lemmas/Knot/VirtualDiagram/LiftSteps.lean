import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Ends
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.ExchangeTriangle
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Kink
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Lift

/-!
# Lifting steps to sheets

A function of the points keeps the crossings whose two visits it sends to one value. If it is
constant along the short edges of a step, then what it keeps on the two sides is joined by steps
that do not raise the complexity: by the step itself, by none, or by two slides when it keeps one
crossing of a triangle.
-/

noncomputable section

open Function Relation
open Equiv (swap)

namespace Canon.PairedPoints

variable {P Ω : Type*} {G G' : PairedPoints P} {τ : Equiv.Perm P}

open Classical in
/-- The mates that are kept. -/
lemma liftKeep_mate (w : P → Ω) (p : P) :
    (G.liftKeep w).mate p = if w (G.mate p) = w p then G.mate p else p := by
  split_ifs with h
  exacts [G.liftKeep_mate_of_eq h, G.liftKeep_mate_of_ne h]

/-- The levels are kept. -/
lemma liftKeep_over (w : P → Ω) : (G.liftKeep w).over = G.over := rfl

/-- The signs are kept. -/
lemma liftKeep_positive (w : P → Ω) : (G.liftKeep w).positive = G.positive := rfl

section Move

variable [DecidableEq P]

/-- A crossing moved to a neighbouring point on no crossing is one slide, in one of the two
directions. -/
lemma adjacent_of_swap {A B : PairedPoints P} {a b : P} (ha : A.mate a ≠ a) (hb : A.mate b = b)
    (hm : A.MovedBy B (swap a b)) (hord : τ a = b ∨ τ b = a) : A.Adjacent B τ := by
  rcases hord with e | e
  · subst e
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, hb, hm⟩))))
  · subst e
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, ?_, ?_, ?_⟩))))
    · have := hm.mate_apply (τ b)
      rw [Equiv.swap_apply_left] at this
      rw [this]
      intro e
      exact ha ((Equiv.injective _) (e.trans (Equiv.swap_apply_left (τ b) b).symm))
    · have := hm.mate_apply b
      rwa [Equiv.swap_apply_right, hb, Equiv.swap_apply_right] at this
    · have := hm.symm
      rwa [Equiv.swap_comm] at this

/-- A crossing moved to a neighbouring point on no crossing keeps the complexity. -/
lemma complexity_eq_of_swap [Finite P] {A B : PairedPoints P} {a b : P} (ha : A.mate a ≠ a)
    (hb : A.mate b = b) (hm : A.MovedBy B (swap a b)) (hord : τ a = b ∨ τ b = a) :
    B.complexity τ = A.complexity τ := by
  rcases hord with e | e
  · subst e
    exact SlideData.complexity_eq ⟨ha, hb, hm⟩
  · subst e
    refine (SlideData.complexity_eq (G := B) (G' := A) (q := b) ⟨?_, ?_, ?_⟩).symm
    · have := hm.mate_apply (τ b)
      rw [Equiv.swap_apply_left] at this
      rw [this]
      intro e
      exact ha ((Equiv.injective _) (e.trans (Equiv.swap_apply_left (τ b) b).symm))
    · have := hm.mate_apply b
      rwa [Equiv.swap_apply_right, hb, Equiv.swap_apply_right] at this
    · have := hm.symm
      rwa [Equiv.swap_comm] at this

/-- Disjoint transpositions commute. -/
lemma swap_apply_comm {a b c d : P} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (p : P) : swap a b (swap c d p) = swap c d (swap a b p) := by
  by_cases pa : p = a
  · subst pa; simp [Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_of_ne_of_ne hbc hbd]
  by_cases pb : p = b
  · subst pb; simp [Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_of_ne_of_ne hbc hbd]
  by_cases pc : p = c
  · subst pc
    simp [Equiv.swap_apply_of_ne_of_ne pa pb, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
  by_cases pd : p = d
  · subst pd
    simp [Equiv.swap_apply_of_ne_of_ne pa pb, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  simp [Equiv.swap_apply_of_ne_of_ne pa pb, Equiv.swap_apply_of_ne_of_ne pc pd]

/-- Two slides of one crossing, one at each of its visits, onto the two visits of the crossing
of another diagram: the intermediate diagram has the same complexity as the first. -/
lemma exists_path_of_swaps [Finite P] {A B : PairedPoints P} {a b c d : P} (ha : A.mate a = c)
    (hac : a ≠ c) (hb : A.mate b = b) (hd : A.mate d = d)
    (hne : a ≠ b ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hab : τ a = b ∨ τ b = a) (hcd : τ c = d ∨ τ d = c)
    (hB : A.MovedBy B (swap a b * swap c d : Equiv.Perm P)) :
    ReflTransGen (fun C D : PairedPoints P => C.Adjacent D τ ∧
      C.complexity τ ≤ A.complexity τ ∧ D.complexity τ ≤ A.complexity τ) A B := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hne
  set M := A.moved (swap a b) (Equiv.swap_apply_self a b)
  have hM : A.MovedBy M (swap a b) := A.movedBy_moved _
  have haA : A.mate a ≠ a := by rw [ha]; exact hac.symm
  have hcM : M.mate c ≠ c := by
    have := hM.mate_apply c
    rw [Equiv.swap_apply_of_ne_of_ne hac.symm h₃.symm, ← ha, A.mate_mate, Equiv.swap_apply_left,
      ha] at this
    rw [this]
    exact h₃
  have hdM : M.mate d = d := by
    have := hM.mate_apply d
    rwa [Equiv.swap_apply_of_ne_of_ne h₂.symm h₄.symm, hd,
      Equiv.swap_apply_of_ne_of_ne h₂.symm h₄.symm] at this
  have hcomm : ∀ q, swap a b (swap c d q) = swap c d (swap a b q) :=
    swap_apply_comm hac h₂ h₃ h₄
  have hMB : M.MovedBy B (swap c d) :=
    ⟨Equiv.swap_apply_self c d, fun q => by
      rw [hB.mate_eq, hM.mate_eq]
      simp [Equiv.Perm.mul_apply, hcomm], fun q => by
      rw [hB.over_eq, hM.over_eq]; simp [Equiv.Perm.mul_apply],
      fun q => by rw [hB.positive_eq, hM.positive_eq]; simp [Equiv.Perm.mul_apply]⟩
  have e₁ := complexity_eq_of_swap haA hb hM hab
  have e₂ := complexity_eq_of_swap hcM hdM hMB hcd
  exact (ReflTransGen.single ⟨adjacent_of_swap haA hb hM hab, le_rfl, e₁.le⟩).tail
    ⟨adjacent_of_swap hcM hdM hMB hcd, e₁.le, (e₂.trans e₁).le⟩

end Move

variable [DecidableEq P] {w : P → Ω}

/-- Steps that do not exceed the larger end. -/
private lemma path_of_step {A B : PairedPoints P} (h : A.Adjacent B τ) :
    ReflTransGen (fun C D : PairedPoints P => C.Adjacent D τ ∧
      C.complexity τ ≤ max (A.complexity τ) (B.complexity τ) ∧
      D.complexity τ ≤ max (A.complexity τ) (B.complexity τ)) A B :=
  ReflTransGen.single ⟨h, le_max_left _ _, le_max_right _ _⟩

/-- The same crossings lift to the same crossings. -/
theorem SameCrossings.liftKeep_path (h : G.SameCrossings G') :
    ReflTransGen (fun C D : PairedPoints P => C.Adjacent D τ ∧
      C.complexity τ ≤ max ((G.liftKeep w).complexity τ) ((G'.liftKeep w).complexity τ) ∧
      D.complexity τ ≤ max ((G.liftKeep w).complexity τ) ((G'.liftKeep w).complexity τ))
      (G.liftKeep w) (G'.liftKeep w) := by
  refine path_of_step (Or.inl (Or.inl ⟨?_, fun q hq => ?_, fun q hq => ?_⟩))
  · funext q
    rw [liftKeep_mate, liftKeep_mate, h.mate_eq]
  · refine h.over_eq q fun e => hq ?_
    simp [liftKeep_mate, e]
  · refine h.positive_eq q fun e => hq ?_
    simp [liftKeep_mate, e]

/-- A kink lifts to a kink. -/
theorem KinkData.liftKeep_path {t : P} (h : G.KinkData G' τ t) (hw : w (τ t) = w t) :
    ReflTransGen (fun C D : PairedPoints P => C.Adjacent D τ ∧
      C.complexity τ ≤ max ((G.liftKeep w).complexity τ) ((G'.liftKeep w).complexity τ) ∧
      D.complexity τ ≤ max ((G.liftKeep w).complexity τ) ((G'.liftKeep w).complexity τ))
      (G.liftKeep w) (G'.liftKeep w) := by
  have ht : w (G.mate t) = w t := by rw [h.mate_eq, hw]
  refine path_of_step (Or.inl (Or.inr (Or.inl ⟨t, h.next_ne, ?_, fun q => ?_, fun q => ?_,
    by simp [liftKeep_over, h.erases.over_eq], by simp [liftKeep_positive, h.erases.positive_eq]⟩)))
  · rw [liftKeep_mate, if_pos ht, h.mate_eq]
  · rw [liftKeep_mate]
    split
    · exact h.erases.mate_mem q
    · exact Iff.rfl
  · rw [liftKeep_mate, liftKeep_mate, h.erases.mate_eq]
    by_cases hq : q ∈ ({t, τ t} : Finset P)
    · rw [if_pos hq, if_pos hq]; simp
    · rw [if_neg hq, if_neg hq]

/-- A second move lifts to a second move or to none. -/
theorem BigonData.liftKeep_path {t m : P} (h : G.BigonData G' τ t) (hwt : w (τ t) = w t)
    (hm : m = G.mate t ∧ τ m = G.mate (τ t) ∨ m = G.mate (τ t) ∧ τ m = G.mate t)
    (hwm : w (τ m) = w m) :
    ReflTransGen (fun C D : PairedPoints P => C.Adjacent D τ ∧
      C.complexity τ ≤ max ((G.liftKeep w).complexity τ) ((G'.liftKeep w).complexity τ) ∧
      D.complexity τ ≤ max ((G.liftKeep w).complexity τ) ((G'.liftKeep w).complexity τ))
      (G.liftKeep w) (G'.liftKeep w) := by
  have hwv : w (G.mate (τ t)) = w (G.mate t) := by
    rcases hm with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · rwa [e] at hwm
    · rw [e] at hwm; exact hwm.symm
  by_cases hk : w (G.mate t) = w t
  · have hk' : w (G.mate (τ t)) = w (τ t) := by rw [hwv, hk, hwt]
    refine path_of_step (Or.inl (Or.inr (Or.inr (Or.inl ⟨t, ?_, ?_, h.over_eq, h.over_next,
      h.positive_ne, ?_, fun q => ?_, fun q => ?_, by simp [liftKeep_over, h.erases.over_eq],
      by simp [liftKeep_positive, h.erases.positive_eq]⟩))))
    · rw [liftKeep_mate, if_pos hk]; exact h.mate_ne
    · rw [liftKeep_mate, if_pos hk']; exact h.mate_next_ne
    · rw [liftKeep_mate, if_pos hk, liftKeep_mate, if_pos hk']; exact h.lower
    · rw [liftKeep_mate, liftKeep_mate, liftKeep_mate, if_pos hk, if_pos hk']
      split
      · exact h.erases.mate_mem q
      · exact Iff.rfl
    · rw [liftKeep_mate, liftKeep_mate, liftKeep_mate, liftKeep_mate, if_pos hk, if_pos hk',
        h.erases.mate_eq]
      by_cases hq : q ∈ ({t, τ t, G.mate t, G.mate (τ t)} : Finset P)
      · rw [if_pos hq, if_pos hq]; simp
      · rw [if_neg hq, if_neg hq]
  · have : G.liftKeep w = G'.liftKeep w := by
      ext q : 2
      · by_cases hq : q ∈ ({t, τ t, G.mate t, G.mate (τ t)} : Finset P)
        · have hne : w (G.mate q) ≠ w q := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl
            · exact hk
            · rw [hwv, hwt]; exact hk
            · rw [G.mate_mate]; exact Ne.symm hk
            · rw [G.mate_mate, hwv, hwt]; exact Ne.symm hk
          rw [liftKeep_mate, liftKeep_mate, if_neg hne, h.erases.mate_eq, if_pos hq]
          simp
        · rw [liftKeep_mate, liftKeep_mate, h.erases.mate_eq, if_neg hq]
      · rw [liftKeep_over, liftKeep_over, h.erases.over_eq]
      · rw [liftKeep_positive, liftKeep_positive, h.erases.positive_eq]
    rw [this]

/-- A slide lifts to a slide or to the same crossings. -/
theorem SlideData.liftKeep_path {q : P} (h : G.SlideData G' τ q) (hw : w (τ q) = w q) :
    ReflTransGen (fun C D : PairedPoints P => C.Adjacent D τ ∧
      C.complexity τ ≤ max ((G.liftKeep w).complexity τ) ((G'.liftKeep w).complexity τ) ∧
      D.complexity τ ≤ max ((G.liftKeep w).complexity τ) ((G'.liftKeep w).complexity τ))
      (G.liftKeep w) (G'.liftKeep w) := by
  have hs : ∀ p, w (swap q (τ q) p) = w p := fun p => by
    rw [Equiv.swap_apply_def]
    split_ifs with e₁ e₂
    · rw [e₁, hw]
    · rw [e₂, hw]
    · rfl
  have hmate : ∀ p, (G'.liftKeep w).mate p =
      swap q (τ q) ((G.liftKeep w).mate (swap q (τ q) p)) := fun p => by
    rw [liftKeep_mate, liftKeep_mate, h.moved.mate_eq, hs, hs]
    split <;> simp
  refine path_of_step ?_
  by_cases hk : w (G.mate q) = w q
  · refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, ?_, ?_, h.moved.involutive, hmate,
      h.moved.over_eq, h.moved.positive_eq⟩))))
    · rw [liftKeep_mate, if_pos hk]; exact h.mate_ne
    · simp [liftKeep_mate, h.mate_next]
  · refine Or.inl (Or.inl ⟨funext fun p => ?_, fun p hp => ?_, fun p hp => ?_⟩)
    · have h₁ : (G.liftKeep w).mate q = q := by simp [liftKeep_mate, hk]
      have h₂ : (G.liftKeep w).mate (τ q) = τ q := by simp [liftKeep_mate, h.mate_next]
      rw [hmate]
      by_cases hpq : p = q
      · subst hpq; rw [Equiv.swap_apply_left, h₂, Equiv.swap_apply_right, h₁]
      by_cases hpr : p = τ q
      · subst hpr; rw [Equiv.swap_apply_right, h₁, Equiv.swap_apply_left, h₂]
      rw [Equiv.swap_apply_of_ne_of_ne hpq hpr]
      refine Equiv.swap_apply_of_ne_of_ne (fun e => hpq ?_) fun e => hpr ?_
      · rw [← (G.liftKeep w).mate_mate p, e, h₁]
      · rw [← (G.liftKeep w).mate_mate p, e, h₂]
    all_goals
      have hpq : p ≠ q := fun e => hp (by subst e; simp [liftKeep_mate, hk])
      have hpr : p ≠ τ q := fun e => hp (by subst e; simp [liftKeep_mate, h.mate_next])
    · rw [liftKeep_over, liftKeep_over, h.moved.over_eq, Equiv.swap_apply_of_ne_of_ne hpq hpr]
    · rw [liftKeep_positive, liftKeep_positive, h.moved.positive_eq,
        Equiv.swap_apply_of_ne_of_ne hpq hpr]

variable [Finite P]

/-- Two slides of one crossing, up to what is recorded at two further points on no crossing. -/
private lemma exists_path_of_three_swaps {A B : PairedPoints P} {a b c d e f : P}
    (ha : A.mate a = c) (hac : a ≠ c) (hplain : A.mate b = b ∧ A.mate d = d ∧ A.mate e = e ∧ A.mate f = f)
    (hne : a ≠ b ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hef : (e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d) ∧ f ≠ a ∧ f ≠ b ∧ f ≠ c ∧ f ≠ d)
    (hab : τ a = b ∨ τ b = a) (hcd : τ c = d ∨ τ d = c) {s : P → P}
    (hs : ∀ p, s p = swap a b (swap c d (swap e f p))) (hB : A.MovedBy B s) :
    ReflTransGen (fun C D : PairedPoints P => C.Adjacent D τ ∧
      C.complexity τ ≤ max (A.complexity τ) (B.complexity τ) ∧
      D.complexity τ ≤ max (A.complexity τ) (B.complexity τ)) A B := by
  obtain ⟨hb, hd, he, hf⟩ := hplain
  obtain ⟨⟨he₁, he₂, he₃, he₄⟩, hf₁, hf₂, hf₃, hf₄⟩ := hef
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := id hne
  set σ : Equiv.Perm P := swap a b * swap c d with hσ
  have hσσ : Involutive σ := fun p => by
    simp only [hσ, Equiv.Perm.mul_apply]
    rw [← swap_apply_comm hac h₂ h₃ h₄ (swap c d p), Equiv.swap_apply_self, Equiv.swap_apply_self]
  set C := A.moved σ hσσ
  have hC : A.MovedBy C σ := A.movedBy_moved _
  have hσe : σ e = e ∧ σ f = f := by
    simp [hσ, Equiv.swap_apply_of_ne_of_ne, he₁, he₂, he₃, he₄, hf₁, hf₂, hf₃, hf₄]
  have hse : ∀ p, p ≠ e → p ≠ f → s p = σ p := fun p p₁ p₂ => by
    rw [hs, Equiv.swap_apply_of_ne_of_ne p₁ p₂]; rfl
  have hnot : ∀ p, p ≠ e → p ≠ f → σ p ≠ e ∧ σ p ≠ f := fun p p₁ p₂ =>
    ⟨fun x => p₁ (σ.injective (x.trans hσe.1.symm)), fun x => p₂ (σ.injective (x.trans hσe.2.symm))⟩
  have hsame : C.SameCrossings B := by
    have hCe : ∀ p, p = e ∨ p = f → C.mate p = p := fun p hp => by
      rw [hC.mate_eq]
      rcases hp with rfl | rfl
      · rw [hσe.1, he, hσe.1]
      · rw [hσe.2, hf, hσe.2]
    refine ⟨funext fun p => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hB.mate_eq]
      by_cases hp : p = e ∨ p = f
      · have : A.mate (s p) = s p := by
          have hσ' : ∀ r, swap a b (swap c d r) = σ r := fun r => rfl
          rw [hs]
          rcases hp with rfl | rfl
          · rw [Equiv.swap_apply_left, hσ', hσe.2, hf]
          · rw [Equiv.swap_apply_right, hσ', hσe.1, he]
        rw [this, hB.involutive, hCe p hp]
      · obtain ⟨p₁, p₂⟩ := not_or.1 hp
        obtain ⟨q₁, q₂⟩ := hnot p p₁ p₂
        rw [hse p p₁ p₂, hC.mate_eq]
        refine hse _ (fun x => q₁ ?_) fun x => q₂ ?_
        · rw [← A.mate_mate (σ p), x, he]
        · rw [← A.mate_mate (σ p), x, hf]
    all_goals have hp' : ¬(p = e ∨ p = f) := fun h' => hp (hCe p h')
    all_goals obtain ⟨p₁, p₂⟩ := not_or.1 hp'
    · rw [hB.over_eq, hC.over_eq, hse p p₁ p₂]
    · rw [hB.positive_eq, hC.positive_eq, hse p p₁ p₂]
  have hpath := exists_path_of_swaps ha hac hb hd hne hab hcd hC
  refine ReflTransGen.tail ?_ ⟨Or.inl (Or.inl hsame),
    hsame.complexity_eq.ge.trans (le_max_right _ _), le_max_right _ _⟩
  refine hpath.lift id fun X Y h => ?_
  exact ⟨h.1, h.2.1.trans (le_max_left _ _), h.2.2.trans (le_max_left _ _)⟩

/-- A triangle slide lifts to a triangle slide, to two slides or to the same crossings. -/
theorem TriangleData.liftKeep_path {x y z : P} {oT oM oB : Bool}
    (h : G.TriangleData G' τ x y z oT oM oB)
    (hw : ∀ m ∈ G.triangleMids x y z oT oM oB, w (τ m) = w m) :
    ReflTransGen (fun C D : PairedPoints P => C.Adjacent D τ ∧
      C.complexity τ ≤ max ((G.liftKeep w).complexity τ) ((G'.liftKeep w).complexity τ) ∧
      D.complexity τ ≤ max ((G.liftKeep w).complexity τ) ((G'.liftKeep w).complexity τ))
      (G.liftKeep w) (G'.liftKeep w) := by
  have hside : ∀ {o : Bool} {u v : P}, InOrder τ o u v →
      (if o then u else v) ∈ G.triangleMids x y z oT oM oB →
      w v = w u ∧ (τ u = v ∨ τ v = u) := by
    intro o u v hord hm
    have := hw _ hm
    cases o <;> simp only [InOrder, Bool.false_eq_true, if_false, if_true] at hord hm this ⊢
    · rw [hord] at this; exact ⟨this.symm, Or.inr hord⟩
    · rw [hord] at this; exact ⟨this, Or.inl hord⟩
  obtain ⟨wT, aT⟩ := hside h.top (by simp [triangleMids])
  obtain ⟨wM, aM⟩ := hside h.middle (by simp [triangleMids])
  obtain ⟨wB, aB⟩ := hside h.bottom (by simp [triangleMids])
  have ox := G.over_mate x h.mate_x
  have oy := G.over_mate y h.mate_y
  have oz := G.over_mate z h.mate_z
  rw [h.over_x] at ox; rw [h.over_y] at oy; rw [h.over_z] at oz
  -- the six visits are different
  have ne₁ : ∀ u ∈ [x, y, z], ∀ v ∈ [G.mate x, G.mate y, G.mate z], u ≠ v := by
    intro u hu v hv e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp [← e, h.over_x, h.over_y, h.over_z] at ox oy oz
  have xX := ne₁ x (by simp) (G.mate x) (by simp)
  have xY := ne₁ x (by simp) (G.mate y) (by simp)
  have xZ := ne₁ x (by simp) (G.mate z) (by simp)
  have yX := ne₁ y (by simp) (G.mate x) (by simp)
  have yY := ne₁ y (by simp) (G.mate y) (by simp)
  have yZ := ne₁ y (by simp) (G.mate z) (by simp)
  have zX := ne₁ z (by simp) (G.mate x) (by simp)
  have zY := ne₁ z (by simp) (G.mate y) (by simp)
  have zZ := ne₁ z (by simp) (G.mate z) (by simp)
  have hxy := h.ne_xy
  have hxz := h.ne_xz
  have hyz := h.ne_yz
  have hXY : G.mate x ≠ G.mate y := fun e => hxy (by simpa [G.mate_mate] using congrArg G.mate e)
  have hXZ : G.mate x ≠ G.mate z := fun e => hxz (by simpa [G.mate_mate] using congrArg G.mate e)
  have hYZ : G.mate y ≠ G.mate z := fun e => hyz (by simpa [G.mate_mate] using congrArg G.mate e)
  set s : Equiv.Perm P := swap x y * swap (G.mate x) z * swap (G.mate y) (G.mate z) with hs
  have hws : ∀ p, w (s p) = w p := by
    have hws' : ∀ {u v : P}, w v = w u → ∀ p, w (swap u v p) = w p := fun {u v} e p => by
      rw [Equiv.swap_apply_def]; split_ifs with e₁ e₂
      · rw [e, e₁]
      · rw [← e, e₂]
      · rfl
    intro p
    simp only [hs, Equiv.Perm.mul_apply, hws' wT, hws' wM, hws' wB]
  have hmoved : (G.liftKeep w).MovedBy (G'.liftKeep w) s := by
    refine ⟨h.moved.involutive, fun p => ?_, h.moved.over_eq, h.moved.positive_eq⟩
    rw [liftKeep_mate, liftKeep_mate, h.moved.mate_eq, hws, hws]
    split
    · rfl
    · exact (h.moved.involutive p).symm
  have mate_pos : ∀ {p}, w (G.mate p) = w p → (G.liftKeep w).mate p = G.mate p := fun {p} hp => by
    rw [liftKeep_mate, if_pos hp]
  have plain : ∀ {p}, w (G.mate p) ≠ w p →
      (G.liftKeep w).mate p = p ∧ (G.liftKeep w).mate (G.mate p) = G.mate p := fun {p} hp => by
    rw [liftKeep_mate, liftKeep_mate, G.mate_mate, if_neg hp, if_neg (Ne.symm hp)]
    exact ⟨rfl, rfl⟩
  by_cases kx : w (G.mate x) = w x <;> by_cases ky : w (G.mate y) = w y <;>
    by_cases kz : w (G.mate z) = w z
  · refine path_of_step (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨x, y, z, oT, oM, oB, h.over_x, h.over_y, h.over_z, ?_, ?_, ?_, hxy, hxz, hyz, h.top, ?_, ?_,
        h.sign_top, h.sign_middle, ?_⟩)))))
    all_goals simp only [mate_pos kx, mate_pos ky, mate_pos kz]
    exacts [h.mate_x, h.mate_y, h.mate_z, h.middle, h.bottom, hmoved]
  · exact absurd (by rw [wB, ky, wT, ← kx, wM]) kz
  · exact absurd (by rw [← wB, kz, wM, kx, ← wT]) ky
  · obtain ⟨py, pY⟩ := plain ky
    obtain ⟨pz, pZ⟩ := plain kz
    exact exists_path_of_three_swaps (mate_pos kx) xX ⟨py, pz, pY, pZ⟩
      ⟨hxy, hxz, yX, hyz, zX.symm⟩ ⟨⟨xY.symm, yY.symm, hXY.symm, zY.symm⟩, xZ.symm, yZ.symm, hXZ.symm, zZ.symm⟩
      aT aM (fun p => rfl) hmoved
  · exact absurd (by rw [← wM, ← kz, wB, ky, wT]) kx
  · obtain ⟨px, pX⟩ := plain kx
    obtain ⟨pz, pZ⟩ := plain kz
    refine exists_path_of_three_swaps (b := x) (d := G.mate z) (e := G.mate x) (f := z)
      (mate_pos ky) yY ⟨px, pZ, pX, pz⟩ ⟨hxy.symm, yZ, xY, xZ, hYZ⟩
      ⟨⟨yX.symm, xX.symm, hXY, hXZ⟩, hyz.symm, hxz.symm, zY, zZ⟩ aT.symm aB (fun p => ?_) hmoved
    simp only [hs, Equiv.Perm.mul_apply]
    rw [swap_apply_comm hXY hXZ zY zZ, Equiv.swap_comm y x]
  · obtain ⟨px, pX⟩ := plain kx
    obtain ⟨py, pY⟩ := plain ky
    refine exists_path_of_three_swaps (b := G.mate x) (d := G.mate y) (e := x) (f := y)
      (mate_pos kz) zZ ⟨pX, pY, px, py⟩ ⟨zX, zY, hXZ, hXY, hYZ.symm⟩
      ⟨⟨hxz, xX, xZ, xY⟩, hyz, yX, yZ, yY⟩ aM.symm aB.symm (fun p => ?_) hmoved
    simp only [hs, Equiv.Perm.mul_apply]
    rw [swap_apply_comm hXY hXZ zY zZ, Equiv.swap_comm z (G.mate x),
      Equiv.swap_comm (G.mate z) (G.mate y), swap_apply_comm xY xZ yY yZ,
      swap_apply_comm xX hxz yX hyz, swap_apply_comm hXY hXZ zY zZ]
  · obtain ⟨px, pX⟩ := plain kx
    obtain ⟨py, pY⟩ := plain ky
    obtain ⟨pz, pZ⟩ := plain kz
    refine path_of_step (Or.inl (Or.inl ⟨funext fun p => ?_, fun p hp => ?_, fun p hp => ?_⟩))
    · have hfix : ∀ q, (G.liftKeep w).mate q ≠ q → s q = q := fun q hq => by
        simp only [hs, Equiv.Perm.mul_apply]
        have : q ≠ x ∧ q ≠ y ∧ q ≠ z ∧ q ≠ G.mate x ∧ q ≠ G.mate y ∧ q ≠ G.mate z := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
          exacts [hq px, hq py, hq pz, hq pX, hq pY, hq pZ]
        simp [Equiv.swap_apply_of_ne_of_ne, this]
      rw [hmoved.mate_eq]
      by_cases hp : (G.liftKeep w).mate p = p
      · have hsp : (G.liftKeep w).mate (s p) = s p := by
          by_contra hne
          have := hfix _ hne
          rw [h.moved.involutive p] at this
          exact hne (this ▸ hp)
        rw [hsp, h.moved.involutive, hp]
      · rw [hfix p hp]
        exact hfix _ ((G.liftKeep w).mate_ne_iff.2 hp)
    all_goals
      have hfix : s p = p := by
        simp only [hs, Equiv.Perm.mul_apply]
        have : p ≠ x ∧ p ≠ y ∧ p ≠ z ∧ p ≠ G.mate x ∧ p ≠ G.mate y ∧ p ≠ G.mate z := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
          exacts [hp px, hp py, hp pz, hp pX, hp pY, hp pZ]
        simp [Equiv.swap_apply_of_ne_of_ne, this]
    · rw [hmoved.over_eq, hfix]
    · rw [hmoved.positive_eq, hfix]

end Canon.PairedPoints
