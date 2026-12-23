/-
Through strands and innermost arcs of Temperley–Lieb pairings.
-/
import Canon.TemperleyLieb.Diagram
import Canon.Lemmas.TemperleyLieb.Pairing
import Canon.Lemmas.TemperleyLieb.Ops
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Fin.Basic
import Mathlib.Order.WellFounded
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Ring

/-!
# Arcs that survive stacking, through strands and innermost arcs

Facts about the raw pairings of `Canon.TemperleyLieb.Diagram` that control the number of through
strands:

* `stack_inl_of_inl`, `stack_inr_of_inr`: an arc between two bottom points of the lower strip,
  or two top points of the upper strip, is still there after stacking;
* `exists_inl_inl_of_lt`, `exists_inr_inr_of_lt`: a pairing between unequal numbers of points has
  an arc on the longer side;
* `IsDiagram.eq_idPartner`: a crossingless pairing of `t` bottom and `t` top points without an arc
  between bottom points is the identity;
* `IsDiagram.exists_inr_succ`, `IsDiagram.exists_inl_succ`: an arc between two top (bottom) points
  forces an arc between two neighbouring top (bottom) points.
-/

namespace TemperleyLiebB

section fold

variable {W : Type*} [DecidableEq W]

/-- An arc between two points that are not joined survives a run of splices. -/
theorem foldl_joinStep_apply_of_not_mem (L : List (W × W)) :
    ∀ (σ : W → W) (n : ℕ) (w w' : W), σ w = w' → w ∉ pairPoints L → w' ∉ pairPoints L →
      (L.foldl joinStep (σ, n)).1 w = w' := by
  induction L with
  | nil => intro σ n w w' h _ _; exact h
  | cons y L ih =>
    intro σ n w w' h hw hw'
    have h1 : w ≠ y.1 ∧ w ≠ y.2 ∧ w ∉ pairPoints L := by
      refine ⟨fun e => hw ⟨y, List.mem_cons_self, Or.inl e⟩,
        fun e => hw ⟨y, List.mem_cons_self, Or.inr e⟩, ?_⟩
      rintro ⟨z, hz, hz'⟩
      exact hw ⟨z, List.mem_cons_of_mem _ hz, hz'⟩
    have h2 : w' ≠ y.1 ∧ w' ≠ y.2 ∧ w' ∉ pairPoints L := by
      refine ⟨fun e => hw' ⟨y, List.mem_cons_self, Or.inl e⟩,
        fun e => hw' ⟨y, List.mem_cons_self, Or.inr e⟩, ?_⟩
      rintro ⟨z, hz, hz'⟩
      exact hw' ⟨z, List.mem_cons_of_mem _ hz, hz'⟩
    rw [List.foldl_cons]
    apply ih _ _ w w' _ h1.2.2 h2.2.2
    change splice σ y.1 y.2 w = w'
    rw [splice_of_ne h1.1 h1.2.1 (h ▸ h2.1) (h ▸ h2.2.1), h]

end fold

variable {l m p : ℕ}

/-- The points joined when two strips are stacked are the top points of the lower strip and the
bottom points of the upper one. -/
theorem mem_pairPoints_stack_iff (w : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) :
    w ∈ pairPoints ((List.finRange m).map fun j =>
      ((Sum.inl (Sum.inr j) : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)), Sum.inr (Sum.inl j))) ↔
      (∃ j, w = Sum.inl (Sum.inr j)) ∨ ∃ j, w = Sum.inr (Sum.inl j) := by
  simp only [pairPoints, List.mem_map, List.mem_finRange, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨j, rfl⟩, h | h⟩
    · exact Or.inl ⟨j, h⟩
    · exact Or.inr ⟨j, h⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨_, ⟨j, rfl⟩, Or.inl rfl⟩
    · exact ⟨_, ⟨j, rfl⟩, Or.inr rfl⟩

/-- An arc between two bottom points of the lower strip survives stacking. -/
theorem stack_inl_of_inl (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m) (τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p)
    {a a' : Fin l} (h : σ (Sum.inl a) = Sum.inl a') : (stack σ τ).1 (Sum.inl a) = Sum.inl a' := by
  have key := foldl_joinStep_apply_of_not_mem
    ((List.finRange m).map fun j =>
      ((Sum.inl (Sum.inr j) : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)), Sum.inr (Sum.inl j)))
    (Sum.map σ τ) 0 (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl a')) (by simp [h])
    (by rw [mem_pairPoints_stack_iff]; simp) (by rw [mem_pairPoints_stack_iff]; simp)
  simp only [stack, Sum.map_inl]
  rw [key]
  rfl

/-- An arc between two top points of the upper strip survives stacking. -/
theorem stack_inr_of_inr (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m) (τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p)
    {c c' : Fin p} (h : τ (Sum.inr c) = Sum.inr c') : (stack σ τ).1 (Sum.inr c) = Sum.inr c' := by
  have key := foldl_joinStep_apply_of_not_mem
    ((List.finRange m).map fun j =>
      ((Sum.inl (Sum.inr j) : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)), Sum.inr (Sum.inl j)))
    (Sum.map σ τ) 0 (Sum.inr (Sum.inr c)) (Sum.inr (Sum.inr c')) (by simp [h])
    (by rw [mem_pairPoints_stack_iff]; simp) (by rw [mem_pairPoints_stack_iff]; simp)
  simp only [stack, Sum.map_inr]
  rw [key]
  rfl

/-! ### Counting through strands -/

/-- With more bottom points than top points, some arc joins two bottom points. -/
theorem exists_inl_inl_of_lt {t j : ℕ} {f : Fin t ⊕ Fin j → Fin t ⊕ Fin j}
    (hf : ∀ x, f (f x) = x) (h : j < t) : ∃ a a', f (Sum.inl a) = Sum.inl a' := by
  by_contra hcon
  have h1 : ∀ a : Fin t, ∃ b : Fin j, f (Sum.inl a) = Sum.inr b := by
    intro a
    rcases hfa : f (Sum.inl a) with a' | b
    · exact (hcon ⟨a, a', hfa⟩).elim
    · exact ⟨b, rfl⟩
  choose g hg using h1
  have hinj : Function.Injective g := by
    intro a a' e
    have : f (Sum.inl a) = f (Sum.inl a') := by rw [hg, hg, e]
    have := congrArg f this
    rw [hf, hf] at this
    exact Sum.inl_injective this
  have := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fin] at this
  exact h.not_ge this

/-- With more top points than bottom points, some arc joins two top points. -/
theorem exists_inr_inr_of_lt {t j : ℕ} {f : Fin t ⊕ Fin j → Fin t ⊕ Fin j}
    (hf : ∀ x, f (f x) = x) (h : t < j) : ∃ b b', f (Sum.inr b) = Sum.inr b' := by
  by_contra hcon
  have h1 : ∀ b : Fin j, ∃ a : Fin t, f (Sum.inr b) = Sum.inl a := by
    intro b
    rcases hfb : f (Sum.inr b) with a | b'
    · exact ⟨a, rfl⟩
    · exact (hcon ⟨b, b', hfb⟩).elim
  choose g hg using h1
  have hinj : Function.Injective g := by
    intro b b' e
    have : f (Sum.inr b) = f (Sum.inr b') := by rw [hg, hg, e]
    have := congrArg f this
    rw [hf, hf] at this
    exact Sum.inr_injective this
  have := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fin] at this
  exact h.not_ge this

/-- A crossingless pairing on `t` bottom and `t` top points in which no arc joins two bottom
points is the identity pairing. -/
theorem IsDiagram.eq_idPartner {t : ℕ} {f : Fin t ⊕ Fin t → Fin t ⊕ Fin t} (hf : IsDiagram f)
    (h : ∀ a a', f (Sum.inl a) ≠ Sum.inl a') : f = idPartner t := by
  obtain ⟨f1, f2, f3⟩ := hf
  have h1 : ∀ a : Fin t, ∃ b : Fin t, f (Sum.inl a) = Sum.inr b := by
    intro a
    rcases hfa : f (Sum.inl a) with a' | b
    · exact (h a a' hfa).elim
    · exact ⟨b, rfl⟩
  choose g hg using h1
  have hinj : Function.Injective g := by
    intro a a' e
    have : f (Sum.inl a) = f (Sum.inl a') := by rw [hg, hg, e]
    have := congrArg f this
    rw [f1, f1] at this
    exact Sum.inl_injective this
  have hmono : StrictMono g := by
    intro a a' haa'
    by_contra hcon
    have hne : g a ≠ g a' := fun e => (ne_of_lt haa') (hinj e)
    have hlt : g a' < g a := lt_of_le_of_ne (not_lt.mp hcon) (Ne.symm hne)
    apply f3 (Sum.inl a) (Sum.inl a')
    · simpa [boundaryPos] using haa'
    · rw [hg]
      simp only [boundaryPos]
      exact Nat.lt_add_right _ a'.2
    · rw [hg, hg]
      simp only [boundaryPos]
      have := Fin.lt_def.mp hlt
      omega
  have hid : ∀ a, g a = a := fun a =>
    le_antisymm (StrictMono.apply_le hmono) (StrictMono.le_apply hmono)
  funext x
  rcases x with a | b
  · rw [hg, hid]; rfl
  · have := hg b
    rw [hid] at this
    have := congrArg f this
    rw [f1] at this
    rw [← this]; rfl

/-! ### Innermost arcs -/

/-- If some arc of a crossingless pairing joins two top points, then some arc joins two
neighbouring top points. -/
theorem IsDiagram.exists_inr_succ {m n : ℕ} {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsDiagram f)
    {b b' : Fin n} (h : f (Sum.inr b) = Sum.inr b') :
    ∃ (i : ℕ) (hi : i + 1 < n), f (Sum.inr ⟨i, by omega⟩) = Sum.inr ⟨i + 1, hi⟩ := by
  obtain ⟨f1, f2, f3⟩ := hf
  -- strong induction on the distance between the two ends
  suffices H : ∀ (d : ℕ) (b b' : Fin n), (b : ℕ) < b' → (b' : ℕ) - b ≤ d →
      f (Sum.inr b) = Sum.inr b' →
      ∃ (i : ℕ) (hi : i + 1 < n), f (Sum.inr ⟨i, Nat.lt_of_succ_le hi.le⟩) = Sum.inr ⟨i + 1, hi⟩ by
    rcases lt_trichotomy (b : ℕ) b' with hlt | heq | hgt
    · exact H _ b b' hlt le_rfl h
    · exact (f2 (Sum.inr b) (by rw [h, Fin.ext heq])).elim
    · refine H _ b' b hgt le_rfl ?_
      rw [← h, f1]
  intro d
  induction d with
  | zero => intro b b' hlt hd _; omega
  | succ d ih =>
    intro b b' hlt hd hb
    by_cases hadj : (b : ℕ) + 1 = b'
    · refine ⟨b, hadj.trans_lt b'.2, ?_⟩
      have e1 : (⟨(b : ℕ), b.2⟩ : Fin n) = b := Fin.ext rfl
      have e2 : (⟨(b : ℕ) + 1, hadj.trans_lt b'.2⟩ : Fin n) = b' := Fin.ext hadj
      rw [e1, e2, hb]
    · -- a point strictly between
      have hc : (b : ℕ) + 1 < n := (Nat.succ_le_of_lt hlt).trans_lt b'.2
      set c : Fin n := ⟨(b : ℕ) + 1, hc⟩ with hcdef
      have hbb' : f (Sum.inr b') = Sum.inr b := by rw [← hb, f1]
      rcases hfc : f (Sum.inr c) with a | c'
      · -- partner at the bottom: crossing
        exfalso
        apply f3 (Sum.inl a) (Sum.inr b')
        · simp only [boundaryPos]; exact Nat.lt_add_right _ a.2
        · have : f (Sum.inl a) = Sum.inr c := by rw [← hfc, f1]
          rw [this]
          simp only [boundaryPos, hcdef]
          omega
        · have : f (Sum.inl a) = Sum.inr c := by rw [← hfc, f1]
          rw [this, hbb']
          simp only [boundaryPos, hcdef]
          omega
      · have hcc' : (c' : ℕ) ≠ c := by
          intro e
          exact f2 (Sum.inr c) (by rw [hfc, Fin.ext e])
        have hc'b : (c' : ℕ) ≠ b := by
          intro e
          have : f (Sum.inr c) = Sum.inr b := by rw [hfc, Fin.ext e]
          have := congrArg f this
          rw [f1, hb] at this
          have := congrArg Fin.val (Sum.inr_injective this)
          simp only [hcdef] at this
          omega
        have hc'b' : (c' : ℕ) ≠ b' := by
          intro e
          have : f (Sum.inr c) = Sum.inr b' := by rw [hfc, Fin.ext e]
          have := congrArg f this
          rw [f1, hbb'] at this
          have := congrArg Fin.val (Sum.inr_injective this)
          simp only [hcdef] at this
          omega
        have hcval : (c : ℕ) = b + 1 := rfl
        -- `c'` lies strictly between `b` and `b'`
        have hlow : (b : ℕ) < c' := by
          by_contra hcon
          apply f3 (Sum.inr b') (Sum.inr c)
          · simp only [boundaryPos]; omega
          · rw [hbb']; simp only [boundaryPos]; omega
          · rw [hbb', hfc]; simp only [boundaryPos]; omega
        have hhigh : (c' : ℕ) < b' := by
          by_contra hcon
          apply f3 (Sum.inr c') (Sum.inr b')
          · simp only [boundaryPos]; omega
          · have : f (Sum.inr c') = Sum.inr c := by rw [← hfc, f1]
            rw [this]; simp only [boundaryPos]; omega
          · have : f (Sum.inr c') = Sum.inr c := by rw [← hfc, f1]
            rw [this, hbb']; simp only [boundaryPos]; omega
        exact ih c c' (lt_of_le_of_ne (Nat.succ_le_of_lt hlow) hcc'.symm) (by omega) hfc

/-- If some arc of a crossingless pairing joins two bottom points, then some arc joins two
neighbouring bottom points. -/
theorem IsDiagram.exists_inl_succ {m n : ℕ} {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsDiagram f)
    {a a' : Fin m} (h : f (Sum.inl a) = Sum.inl a') :
    ∃ (i : ℕ) (hi : i + 1 < m), f (Sum.inl ⟨i, by omega⟩) = Sum.inl ⟨i + 1, hi⟩ := by
  have h' : TemperleyLiebB.flipPartner f (Sum.inr a) = Sum.inr a' := by
    simp [TemperleyLiebB.flipPartner, h]
  obtain ⟨i, hi, hfi⟩ := hf.flipPartner.exists_inr_succ h'
  refine ⟨i, hi, ?_⟩
  have := congrArg Sum.swap hfi
  simpa [TemperleyLiebB.flipPartner] using this

end TemperleyLiebB
