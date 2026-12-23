import Canon.Other.Proofs.Lemmas.Braid.Closure.Components
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.ClosedBraid.State
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Value
import Mathlib.Data.Fintype.Sum

/-!
# The diagram of a closed braid and its state with markers

The state of the closed-up diagram of a word is the first return of the state with markers to
the crossings, the positions without crossings giving the free circles. In particular it is
flat, and every skein function computes the skein value of the diagram from the state with
markers, whatever the labels of the letters.
-/

noncomputable section

namespace Canon

namespace SkeinState

variable {X X' : Type*} {ι : X' → X} {σ : Equiv.Perm (X × Bool)} {σ' : Equiv.Perm (X' × Bool)}

end SkeinState

namespace BraidWord

open BraidGroup SkeinState

variable {n : ℕ} (w : BraidWord n)

/-- The letters of a word, labelled by their places, without signs. -/
def letters : List (Fin w.length × Fin (n - 1)) :=
  (List.finRange w.length).map fun c => (c, (w.get c).1)

/-- The labels of the letters are their places, in order. -/
lemma map_fst_letters : w.letters.map Prod.fst = List.finRange w.length := by
  simp [letters, Function.comp_def]

/-- The letters have distinct labels. -/
lemma nodup_letters : (w.letters.map Prod.fst).Nodup :=
  w.map_fst_letters ▸ List.nodup_finRange _

/-- The letters from a place on begin with the letter at that place. -/
lemma drop_letters (c : Fin w.length) :
    w.letters.drop c = (c, (w.get c).1) :: w.letters.drop (c + 1) := by
  rw [List.drop_eq_getElem_cons (by simp [letters])]
  simp [letters]

/-- A place does not occur among the letters after it. -/
lemma notMem_drop_letters {c : Fin w.length} {k : ℕ} (h : (c : ℕ) < k) :
    c ∉ (w.letters.drop k).map Prod.fst := by
  rw [List.map_drop, map_fst_letters]
  intro hc
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hc
  simp [Fin.ext_iff] at he
  omega

/-- The position in which the strand of a visit leaves the crossing. -/
def exitPos (u : Fin w.length × Bool) : Fin n :=
  if u.2 then right (w.get u.1).1 else left (w.get u.1).1

/-- The position in which a strand leaves a crossing is touched by it. -/
lemma touches_exitPos (u : Fin w.length × Bool) : w.Touches u.1 (w.exitPos u) := by
  unfold exitPos Touches
  split <;> simp

/-- In the stack from a height on, a visit is followed as in the stack below it, at its exit
position. -/
lemma closedPerm_drop_visit (u : Fin w.length × Bool) {k : ℕ} (hk : k ≤ u.1) :
    closedPerm (w.letters.drop k) (.inl u.1, u.2) =
      closedPerm (w.letters.drop (u.1 + 1)) (.inr (w.exitPos u), true) := by
  induction hd : (u.1 : ℕ) - k generalizing k with
  | zero =>
    obtain rfl : k = u.1 := by omega
    rw [drop_letters, closedPerm_cons_visit]
    rfl
  | succ d ih =>
    have hkL : k < w.length := by omega
    rw [show w.letters.drop k = _ from w.drop_letters ⟨k, hkL⟩,
      closedPerm_cons_of_ne _ _ (by simp [Fin.ext_iff]; omega) (by simp) (by simp)]
    exact ih (k := k + 1) (by omega) (by omega)

/-- Below the height `k`, a position without crossings leads back to the marker. -/
lemma closedPerm_drop_top_of_untouched {p : Fin n} {k : ℕ}
    (h : ∀ j : Fin w.length, k ≤ j → ¬ w.Touches j p) :
    closedPerm (w.letters.drop k) (.inr p, true) = (.inr p, false) := by
  induction hd : w.length - k generalizing k with
  | zero =>
    rw [List.drop_eq_nil_of_le (by simp [letters]; omega)]
    rfl
  | succ d ih =>
    have hkL : k < w.length := by omega
    have ht := h ⟨k, hkL⟩ le_rfl
    simp only [Touches, not_or] at ht
    rw [show w.letters.drop k = _ from w.drop_letters ⟨k, hkL⟩,
      closedPerm_cons_of_ne _ _ (by simp) (by simpa using ht.1) (by simpa using ht.2)]
    exact ih (k := k + 1) (fun j hj => h j (Nat.le_of_succ_le hj)) (by omega)

/-- Below the height `k`, a position leads to its first crossing. -/
lemma closedPerm_drop_top {p : Fin n} {k : ℕ} {c : Fin w.length} (hkc : k ≤ c)
    (hc : w.Touches c p) (h : ∀ j : Fin w.length, k ≤ j → j < c → ¬ w.Touches j p) :
    closedPerm (w.letters.drop k) (.inr p, true) =
      (.inl c, decide (p = left (w.get c).1)) := by
  induction hd : (c : ℕ) - k generalizing k with
  | zero =>
    obtain rfl : k = c := by omega
    rw [drop_letters]
    rcases hc with rfl | rfl
    · rw [closedPerm_cons_left (w.notMem_drop_letters (Nat.lt_succ_self _))]
      simp
    · rw [closedPerm_cons_right (w.notMem_drop_letters (Nat.lt_succ_self _))]
      simp [(left_ne_right _).symm]
  | succ d ih =>
    have hkL : k < w.length := by omega
    have ht := h ⟨k, hkL⟩ le_rfl (by simp [Fin.lt_def]; omega)
    simp only [Touches, not_or] at ht
    rw [show w.letters.drop k = _ from w.drop_letters ⟨k, hkL⟩,
      closedPerm_cons_of_ne _ _ (by simp) (by simpa using ht.1) (by simpa using ht.2)]
    exact ih (k := k + 1) (by omega) (fun j hj => h j (Nat.le_of_succ_le hj)) (by omega)

/-- After a visit comes the visit at the next crossing touching its exit position, as left or right
strand. -/
lemma visitPerm_closureDiagram (u : Fin w.length × Bool) :
    w.closureDiagram.visitPerm u = (w.nextCrossing (w.exitPos u) u.1,
      decide (w.exitPos u = left (w.get (w.nextCrossing (w.exitPos u) u.1)).1)) := by
  have ht := w.touches_exitPos u
  have hout : w.closureDiagram.visitOut u = slotOf w u.1 true (w.exitPos u) := by
    obtain ⟨c, b⟩ := u
    cases b <;> cases hs : (w.get c).2 <;>
      simp [LinkDiagram.visitOut, LinkDiagram.outSlot, slotOf, slotAt, exitPos, closureDiagram,
        left_ne_right] <;> simp_all [List.get_eq_getElem]
  show w.closureDiagram.slotVisit (w.closureDiagram.edge (w.closureDiagram.visitOut u)) = _
  rw [hout, edge_slotOf_out ht]
  refine (fun j p (h : w.Touches j p) => ?_ : ∀ j p, w.Touches j p →
    w.closureDiagram.slotVisit (slotOf w j false p) = (j, decide (p = left (w.get j).1)))
    _ _ (w.touches_nextCrossing ht)
  rcases h with rfl | rfl <;> cases hs : (w.get j).2 <;>
    simp [LinkDiagram.slotVisit, slotOf, slotAt, closureDiagram,
      (left_ne_right _).symm, left_ne_right] <;> simp_all [List.get_eq_getElem]

/-- The state of the diagram follows the state with markers by first return. -/
lemma isReturn_closedPerm_letters :
    IsReturn (closedPerm w.letters) w.closureDiagram.visitPerm
      (Sum.inl : Fin w.length → Fin w.length ⊕ Fin n) := by
  intro u
  have h0 := w.closedPerm_drop_visit u (k := 0) (Nat.zero_le _)
  rw [List.drop_zero] at h0
  have ht := w.touches_exitPos u
  show FirstHit _ _ (closedPerm w.letters (.inl u.1, u.2)) _
  rw [h0]
  erw [visitPerm_closureDiagram]
  rcases nextCrossing_spec ht with ⟨hlt, hb⟩ | ⟨ha, hb⟩
  · rw [w.closedPerm_drop_top (Nat.succ_le_of_lt hlt) (w.touches_nextCrossing ht)
      fun j h₁ h₂ => hb j h₁ h₂]
    exact ⟨[], rfl, by simp⟩
  · rw [w.closedPerm_drop_top_of_untouched fun j hj => ha j hj]
    refine ⟨[(.inr (w.exitPos u), false), (.inr (w.exitPos u), true)],
      ⟨rfl, (closedPerm_apply_false _ _).symm, ?_⟩, List.forall_mem_cons.2
        ⟨fun ⟨_, h⟩ => Sum.inl_ne_inr h, List.forall_mem_singleton.2 fun ⟨_, h⟩ =>
          Sum.inl_ne_inr h⟩⟩
    rw [closedPerm_apply_false]
    exact w.closedPerm_drop_top (k := 0) (Nat.zero_le _) (w.touches_nextCrossing ht)
      fun j _ h₂ => hb j h₂

/-- The closed-up stack of the letters of a word is flat. -/
lemma isFlat_closedPerm_letters : IsFlat (closedPerm w.letters) (Finset.univ.map .inl) := by
  have h := isFlat_closedPerm (n := n) w.nodup_letters
  rwa [map_fst_letters, List.toFinset_finRange] at h

/-- The diagram of a closed word is flat. -/
lemma isFlat_visitPerm_closureDiagram :
    IsFlat w.closureDiagram.visitPerm Finset.univ := by
  exact IsFlat.restrict_of_isReturn w.isReturn_closedPerm_letters Sum.inl_injective
      w.isFlat_closedPerm_letters

section Value

variable {Y : Type*} [DecidableEq Y] [Fintype Y] {R : Type*} [CommRing R] {v : Rˣ}
  {z : R} {g : ℕ → R} (hg : ∀ c, 1 ≤ c → z * g (c + 1) = ((↑v⁻¹ : R) - v) * g c) {m : ℕ}

/-- A skein function computes the skein value of a closed braid from any flat state that returns
to the state with markers without losing a component. -/
theorem eq_skeinValue_of_isReturn {X : Type*} [DecidableEq X] [Finite X] {σ : Equiv.Perm (X × Bool)}
    {F : Equiv.Perm (X × Bool) → Finset X → (X → Bool) → R} (hF : IsSkeinFunction v z g m F)
    {ι : Fin w.length ⊕ Fin n → X} (hι : Function.Injective ι) (hm : w.length ≤ m)
    (hret : IsReturn σ (closedPerm w.letters) ι) (hhit : ∀ a, ∃ u, FirstHit σ ι a u)
    {o : X → Bool} (ho : ∀ c, o (ι (.inl c)) = !(w.get c).2) :
    F σ ((Finset.univ.map .inl).map ⟨ι, hι⟩) o = w.closureDiagram.skeinValue hg := by
  classical
  obtain ⟨F₀, hF₀⟩ :=
    exists_isSkeinFunction (X := Fin w.length ⊕ Fin n) hg w.length
  have hflat := w.isFlat_closedPerm_letters
  rw [hF.eq_of_isReturn hF₀ hι (E := []) (g' := g) (fun c => rfl) (by simp) (by simp)
    (by simp) (fun a _ => hhit a) hret (IsFlat.of_isReturn hret hι hflat) hflat
    (by simpa using hm) (by simp) o]
  let U := Finset.univ.filter fun p => ∀ c, ¬ w.Touches c p
  let E : List (List ((Fin w.length ⊕ Fin n) × Bool)) :=
    U.toList.map fun p => [(.inr p, false), (.inr p, true)]
  have hEmem : ∀ a, a ∈ E.flatten ↔ ∃ p ∈ U, a.1 = .inr p := by
    rintro ⟨x, b⟩
    simp only [E, List.mem_flatten, List.mem_map, Finset.mem_toList]
    refine ⟨fun ⟨_, ⟨p, hp, rfl⟩, ha⟩ => ⟨p, hp, ?_⟩, fun ⟨p, hp, hx⟩ => ⟨_, ⟨p, hp, rfl⟩, ?_⟩⟩
    · simp at ha
      rcases ha with h | h <;> exact h.1
    · cases b <;> simp [show x = .inr p from hx]
  have hfirst : ∀ p, p ∉ U → ∃ c, w.Touches c p ∧ ∀ j, j < c → ¬ w.Touches j p := by
    intro p hp
    have hne : (Finset.univ.filter fun c => w.Touches c p).Nonempty := by
      simpa [U, Finset.filter_nonempty_iff] using hp
    refine ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, fun j hj hj' => ?_⟩
    exact absurd (Finset.min'_le _ j (by simp [hj'])) (not_le.2 hj)
  have h₂ := hF₀.eq_of_isReturn (σ := closedPerm w.letters)
    (LinkDiagram.isSkeinFunction_skeinFunction hg w.length w.closureDiagram.numFreeCircles)
      (Sum.inl_injective (β := Fin n)) (E := E)
    (fun c => congrArg g (show c + E.length = c + w.closureDiagram.numFreeCircles by
      simp [E, U, closureDiagram]))
    (fun b hb => ?_) ?_ (fun a ha => ?_) (fun a ha => ?_) w.isReturn_closedPerm_letters hflat
    w.isFlat_visitPerm_closureDiagram (by simp) (by simp) (o ∘ ι)
  · refine h₂.trans (congrArg _ (funext fun c => ?_))
    exact (ho c).trans rfl
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
    have h := w.closedPerm_drop_top_of_untouched (k := 0) fun j _ =>
      (Finset.mem_filter.1 (Finset.mem_toList.1 hp)).2 j
    exact ⟨by simp, _, rfl, (closedPerm_apply_false _ _).symm,
      by rw [closedPerm_apply_false]; exact h⟩
  · refine List.nodup_flatten.2 ⟨fun b hb => ?_, ?_⟩
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hb
      simp
    · refine List.pairwise_map.2 (U.nodup_toList.imp fun {p q} hpq a ha ha' => ?_)
      simp at ha ha'
      rcases ha with rfl | rfl <;> simp [hpq] at ha'
  · obtain ⟨p, -, hp⟩ := (hEmem a).1 ha
    simp [hp]
  · obtain ⟨⟨c⟩ | p, b⟩ := a
    · exact ⟨(⟨c, _⟩, b), [], rfl, by simp⟩
    · obtain ⟨c, hc, hmin⟩ := hfirst p fun hp => ha ((hEmem _).2 ⟨p, hp, rfl⟩)
      have h : closedPerm w.letters (.inr p, true) = (.inl c, decide (p = left (w.get c).1)) :=
        w.closedPerm_drop_top (k := 0) (Nat.zero_le _) hc fun j _ h => hmin j h
      cases b
      · exact ⟨(c, decide (p = left (w.get c).1)), [(.inr p, false), (.inr p, true)],
          ⟨rfl, (closedPerm_apply_false _ _).symm, by rw [closedPerm_apply_false]; exact h⟩,
          by simp⟩
      · exact ⟨(c, decide (p = left (w.get c).1)), [(.inr p, true)], ⟨rfl, h⟩, by simp⟩

/-- A skein function computes the skein value of a closed braid from the state with markers,
however the letters are labelled. -/
theorem skeinValue_closureDiagram_eq
    {F : Equiv.Perm ((Y ⊕ Fin n) × Bool) → Finset (Y ⊕ Fin n) → (Y ⊕ Fin n → Bool) → R}
    (hF : IsSkeinFunction v z g m F) (e : Fin w.length ≃ Y) (hm : w.length ≤ m)
    {l : List (Y × Fin (n - 1))} (hl : l = w.letters.map (Prod.map e id))
    {o : Y ⊕ Fin n → Bool} (ho : ∀ c, o (.inl (e c)) = !(w.get c).2) :
    F (closedPerm l) (Finset.univ.map .inl) o = w.closureDiagram.skeinValue hg := by
  classical
  subst hl
  have hS : (Finset.univ.map (.inl : Fin w.length ↪ Fin w.length ⊕ Fin n)).map
      ⟨Sum.map e id, e.injective.sumMap Function.injective_id⟩ =
      Finset.univ.map (.inl : Y ↪ Y ⊕ Fin n) := by
    ext (y | p) <;> simp
    exact ⟨e.symm y, e.apply_symm_apply y⟩
  rw [← hS]
  refine w.eq_skeinValue_of_isReturn hg hF _ hm (fun u => ⟨[], (closedPerm_map e.injective
    Function.injective_id (G := id) (fun _ => rfl) (fun _ => rfl) w.letters u : _), by simp⟩)
    (fun a => ⟨(Sum.map e.symm id a.1, a.2), [], ?_, by simp⟩) ho
  rcases a with ⟨y | p, b⟩ <;> simp [IsPath]

end Value

end BraidWord

end Canon
