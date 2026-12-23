/-
Paths along the cycles of a permutation and alternating signs on them.
-/
import Canon.Lemmas.Reidemeister.GaussMoves
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.List.Nodup

/-!
# Paths along a permutation

A path of a permutation `σ` from `s` to `e` lists the points met strictly between them when `σ`
is applied again and again (`Reidemeister.IsPath`).  Such a path is unique when `e` is not on it,
it survives the removal of points from the cycles of `σ`, and the alternating signs along it
(`Reidemeister.altSign`) do not change on the points left when two neighbours are removed.
-/

namespace Reidemeister

variable {α β : Type*}

/-- The list `l` is met, in its order, between `s` and `e` along the cycle of `σ`. -/
def IsPath (σ : Equiv.Perm α) : α → α → List α → Prop
  | s, e, [] => σ s = e
  | s, e, p :: l => σ s = p ∧ IsPath σ p e l

/-- The alternating signs along a list: `1` at its head, `-1` at the next entry and so on, and
`0` off the list. -/
def altSign [DecidableEq α] : List α → α → ℤ
  | [], _ => 0
  | a :: l, p => if p = a then 1 else -altSign l p

/-- Off the list the alternating sign is zero. -/
theorem altSign_of_notMem [DecidableEq α] {l : List α} {p : α} (h : p ∉ l) : altSign l p = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at h
    simp [altSign, h.1, ih h.2]

namespace IsPath

variable {σ : Equiv.Perm α} {s e : α} {l l' : List α}

/-- A path from `s` to `e` that does not pass `e` is determined by its ends. -/
theorem unique (h : IsPath σ s e l) (hl : e ∉ l) (h' : IsPath σ s e l') (hl' : e ∉ l') :
    l = l' := by
  induction l generalizing s l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons p l' => exact absurd (h.symm.trans h'.1) fun e' => hl' (e' ▸ List.mem_cons_self)
  | cons p l ih =>
    cases l' with
    | nil => exact absurd (h'.symm.trans h.1) fun e' => hl (e' ▸ List.mem_cons_self)
    | cons p' l' =>
      obtain rfl : p = p' := h.1.symm.trans h'.1
      rw [ih h.2 (fun m => hl (List.mem_cons_of_mem _ m)) h'.2
        (fun m => hl' (List.mem_cons_of_mem _ m))]

/-- The part of a path after one of its points is a path. -/
theorem suffix {p : α} {l₁ l₂ : List α} (h : IsPath σ s e (l₁ ++ p :: l₂)) : IsPath σ p e l₂ := by
  induction l₁ generalizing s with
  | nil => exact h.2
  | cons a l₁ ih => exact ih h.2

/-- A path that does not pass its end does not pass its start. -/
theorem start_notMem (h : IsPath σ s e l) (hl : e ∉ l) : s ∉ l := by
  intro hs
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hs
  have h2 := congrArg List.length (h.unique hl h.suffix fun m => hl (by simp [m]))
  simp at h2
  omega

/-- A path that does not pass its end passes no point twice. -/
theorem nodup (h : IsPath σ s e l) (hl : e ∉ l) : l.Nodup := by
  induction l generalizing s with
  | nil => exact List.nodup_nil
  | cons p l ih =>
    have hl' : e ∉ l := fun m => hl (List.mem_cons_of_mem _ m)
    exact List.nodup_cons.2 ⟨h.2.start_notMem hl', ih h.2 hl'⟩

/-- A renaming of the points carries paths along. -/
theorem conj (h : IsPath σ s e l) (ρ : Equiv.Perm α) :
    IsPath (ρ * σ * ρ⁻¹) (ρ s) (ρ e) (l.map ρ) := by
  induction l generalizing s with
  | nil => simp only [List.map_nil, IsPath]; simp [show σ s = e from h]
  | cons p l ih => exact ⟨by simp [h.1], ih h.2⟩

/-- An injection that carries one permutation to another carries paths along, and a path of the
second between points in its range comes from the first. -/
theorem exists_map {σ₀ : Equiv.Perm β} {g : β → α} (hg : ∀ p, σ (g p) = g (σ₀ p))
    (hinj : Function.Injective g) {s₀ e₀ : β} (h : IsPath σ (g s₀) (g e₀) l) :
    ∃ l₀, l = l₀.map g ∧ IsPath σ₀ s₀ e₀ l₀ := by
  induction l generalizing s₀ with
  | nil => exact ⟨[], rfl, hinj ((hg s₀).symm.trans h)⟩
  | cons p l ih =>
    obtain rfl : g (σ₀ s₀) = p := (hg s₀).symm.trans h.1
    obtain ⟨l₀, rfl, h₀⟩ := ih h.2
    exact ⟨σ₀ s₀ :: l₀, rfl, rfl, h₀⟩

/-- An injection that carries one permutation to another carries paths along. -/
theorem map {σ₀ : Equiv.Perm β} {g : β → α} (hg : ∀ p, σ (g p) = g (σ₀ p)) {s₀ e₀ : β}
    {l₀ : List β} (h : IsPath σ₀ s₀ e₀ l₀) : IsPath σ (g s₀) (g e₀) (l₀.map g) := by
  induction l₀ generalizing s₀ with
  | nil => exact (hg s₀).trans (congrArg g h)
  | cons p l ih => exact ⟨(hg s₀).trans (congrArg g h.1), ih h.2⟩

variable [DecidableEq α]

/-- Taking a point off the path out of the cycles keeps the path. -/
theorem skip_of_notMem (h : IsPath σ s e l) {q : α} (hq : q ∉ l) (hs : s ≠ q) (he : e ≠ q) :
    IsPath (skipPoint σ q) s e l := by
  induction l generalizing s with
  | nil => exact (skipPoint_apply_of_ne σ ((show σ s = e from h).symm ▸ he) hs).trans h
  | cons p l ih =>
    have hp : p ≠ q := fun e' => hq (e' ▸ List.mem_cons_self)
    exact ⟨(skipPoint_apply_of_ne σ (by rw [h.1]; exact hp) hs).trans h.1,
      ih h.2 (fun m => hq (List.mem_cons_of_mem _ m)) hp⟩

/-- Taking a point other than the ends out of the cycles takes it out of the path. -/
theorem skip (h : IsPath σ s e l) (hl : e ∉ l) {q : α} (hs : s ≠ q) (he : e ≠ q) :
    IsPath (skipPoint σ q) s e (l.filter fun p => p ≠ q) := by
  induction l generalizing s with
  | nil => exact h.skip_of_notMem (by simp) hs he
  | cons p l ih =>
    have hl' : e ∉ l := fun m => hl (List.mem_cons_of_mem _ m)
    by_cases hp : p = q
    · subst hp
      rw [List.filter_cons_of_neg (by simp)]
      have hpl : p ∉ l := (List.nodup_cons.1 (h.nodup hl)).1
      rw [List.filter_eq_self.2 fun r hr => by simpa using fun e' : r = p => hpl (e' ▸ hr)]
      cases l with
      | nil => exact (skipPoint_apply_of_eq σ h.1).trans h.2
      | cons r l =>
        exact ⟨(skipPoint_apply_of_eq σ h.1).trans h.2.1,
          h.2.2.skip_of_notMem (fun m => hpl (List.mem_cons_of_mem _ m))
            (fun e' => hpl (e' ▸ List.mem_cons_self)) he⟩
    · rw [List.filter_cons_of_pos (by simpa using hp)]
      exact ⟨(skipPoint_apply_of_ne σ (by rw [h.1]; exact hp) hs).trans h.1, ih h.2 hl' hp⟩

/-- A path after a point has been taken out of the cycles comes from a path before. -/
theorem exists_of_skip {q : α} (h : IsPath (skipPoint σ q) s e l) (hs : s ≠ q) (he : e ≠ q)
    (hl : e ∉ l) : ∃ l', IsPath σ s e l' ∧ e ∉ l' := by
  induction l generalizing s with
  | nil =>
    have h' : skipPoint σ q s = e := h
    by_cases hσ : σ s = q
    · rw [skipPoint_apply_of_eq σ hσ] at h'
      exact ⟨[q], ⟨hσ, h'⟩, by simpa using he⟩
    · rw [skipPoint_apply_of_ne σ hσ hs] at h'
      exact ⟨[], h', by simp⟩
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := h
    have hp : p ≠ q := fun e' => by
      rw [e'] at h1
      exact hs ((skipPoint σ q).injective (h1.trans (skipPoint_self σ q).symm))
    obtain ⟨l', hl', hel⟩ := ih h2 hp fun m => hl (List.mem_cons_of_mem _ m)
    have hep : e ≠ p := fun e' => hl (e' ▸ List.mem_cons_self)
    by_cases hσ : σ s = q
    · rw [skipPoint_apply_of_eq σ hσ] at h1
      exact ⟨q :: p :: l', ⟨hσ, h1, hl'⟩, by simp [hep, he, hel]⟩
    · rw [skipPoint_apply_of_ne σ hσ hs] at h1
      exact ⟨p :: l', ⟨h1, hl'⟩, by simp [hep, hel]⟩

/-- Taking the points of a list, none of them an end, out of the cycles takes them out of the
path. -/
theorem skipList (h : IsPath σ s e l) (hl : e ∉ l) {qs : List α} (hs : s ∉ qs) (he : e ∉ qs) :
    IsPath (Reidemeister.skipList σ qs) s e (l.filter fun p => p ∉ qs) := by
  induction qs with
  | nil =>
    rw [List.filter_eq_self.2 (fun _ _ => by simp)]
    exact h
  | cons q qs ih =>
    simp only [List.mem_cons, not_or] at hs he
    have h' := (ih hs.2 he.2).skip (fun m => hl (List.mem_of_mem_filter m)) hs.1 he.1
    rw [List.filter_filter] at h'
    have e' : (l.filter fun p => p ∉ q :: qs) =
        l.filter fun p => decide (p ≠ q) && decide (p ∉ qs) :=
      List.filter_congr fun p _ => by simp [not_or]
    rw [e']
    exact h'

/-- A path after the points of a list have been taken out of the cycles comes from a path
before. -/
theorem exists_of_skipList {qs : List α} (h : IsPath (Reidemeister.skipList σ qs) s e l)
    (hl : e ∉ l) (hs : s ∉ qs) (he : e ∉ qs) : ∃ l', IsPath σ s e l' ∧ e ∉ l' := by
  induction qs generalizing l with
  | nil => exact ⟨l, h, hl⟩
  | cons q qs ih =>
    simp only [List.mem_cons, not_or] at hs he
    obtain ⟨l', h', hl'⟩ := h.exists_of_skip hs.1 he.1 hl
    exact ih h' hl' hs.2 he.2

/-- Successive points of a path have opposite signs. -/
theorem altSign_apply (h : IsPath σ s e l) (hl : e ∉ l) {p : α} (hp : p ∈ l) (hpe : σ p ≠ e) :
    σ p ∈ l ∧ altSign l (σ p) = -altSign l p := by
  induction l generalizing s with
  | nil => exact absurd hp (by simp)
  | cons a l ih =>
    have hl' : e ∉ l := fun m => hl (List.mem_cons_of_mem _ m)
    have hal : a ∉ l := (List.nodup_cons.1 (h.nodup hl)).1
    rcases List.mem_cons.1 hp with rfl | hp'
    · cases l with
      | nil => exact absurd h.2 hpe
      | cons r l =>
        have hr : σ p = r := h.2.1
        have hne : r ≠ p := fun e' => hal (e' ▸ List.mem_cons_self)
        exact ⟨hr ▸ List.mem_cons_of_mem _ List.mem_cons_self, by simp [altSign, hr, hne]⟩
    · obtain ⟨h1, h2⟩ := ih h.2 hl' hp'
      have e1 : σ p ≠ a := fun e' => hal (e' ▸ h1)
      have e2 : p ≠ a := fun e' => hal (e' ▸ hp')
      exact ⟨List.mem_cons_of_mem _ h1, by simp [altSign, e1, e2, h2]⟩

/-- A predecessor of a point of the path other than the start is on the path. -/
theorem mem_of_apply_mem (h : IsPath σ s e l) {p : α} (hp : σ p ∈ l) (hps : p ≠ s) : p ∈ l := by
  induction l generalizing s with
  | nil => exact absurd hp (by simp)
  | cons a l ih =>
    rcases List.mem_cons.1 hp with e' | hp'
    · exact absurd (σ.injective (e'.trans h.1.symm)) hps
    · by_cases hpa : p = a
      · exact hpa ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h.2 hp' hpa)

/-- The alternating signs of two neighbours on a path, neither an end, are opposite. -/
theorem altSign_add_apply (h : IsPath σ s e l) (hl : e ∉ l) {p : α} (hps : p ≠ s)
    (hpe : σ p ≠ e) : altSign l p + altSign l (σ p) = 0 := by
  by_cases hp : p ∈ l
  · rw [(h.altSign_apply hl hp hpe).2, add_neg_cancel]
  · rw [altSign_of_notMem hp, altSign_of_notMem fun m => hp (h.mem_of_apply_mem m hps), add_zero]

/-- Taking two neighbours, neither an end, out of a path keeps the signs of the other points. -/
theorem altSign_filter_pair (h : IsPath σ s e l) (hl : e ∉ l) {a b : α} (hab : σ a = b)
    (has : a ≠ s) (hbe : b ≠ e) {p : α} (hpa : p ≠ a) (hpb : p ≠ b) :
    altSign (l.filter fun r => decide (r ≠ a) && decide (r ≠ b)) p = altSign l p := by
  induction l generalizing s with
  | nil => rfl
  | cons c l ih =>
    have hl' : e ∉ l := fun m => hl (List.mem_cons_of_mem _ m)
    have hnd := List.nodup_cons.1 (h.nodup hl)
    by_cases hc : c = a
    · subst hc
      cases l with
      | nil => exact absurd (hab.symm.trans h.2) hbe
      | cons r l =>
        obtain rfl : b = r := hab.symm.trans h.2.1
        have hl₂ : (l.filter fun r => decide (r ≠ c) && decide (r ≠ b)) = l :=
          List.filter_eq_self.2 fun r hr => by
            have h1 : r ≠ c := fun e' => hnd.1 (e' ▸ List.mem_cons_of_mem _ hr)
            have h2 : r ≠ b := fun e' => (List.nodup_cons.1 hnd.2).1 (e' ▸ hr)
            simp [h1, h2]
        rw [List.filter_cons_of_neg (by simp), List.filter_cons_of_neg (by simp), hl₂]
        simp [altSign, hpa, hpb]
    · have hcb : c ≠ b := fun e' => has (σ.injective (hab.trans (e'.symm.trans h.1.symm)))
      rw [List.filter_cons_of_pos (by simp [hc, hcb])]
      simp only [altSign]
      rw [ih h.2 hl' (Ne.symm hc)]

end IsPath

variable [DecidableEq α]

/-- The alternating signs are carried along by injections. -/
theorem altSign_map [DecidableEq β] {g : α → β} (hg : Function.Injective g) (l : List α) (p : α) :
    altSign (l.map g) (g p) = altSign l p := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [altSign, ih, hg.eq_iff]

end Reidemeister
