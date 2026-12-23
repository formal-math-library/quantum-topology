/-
Stacking two Temperley–Lieb diagrams gives a Temperley–Lieb diagram: the invariants of the
joining procedure behind `TemperleyLiebB.stack`.
-/
import Canon.Lemmas.TemperleyLieb.Pairing
import Canon.Lemmas.TemperleyLieb.Ops
import Mathlib.Data.List.FinRange

/-!
# Stacking preserves diagrams

`TemperleyLiebB.stack` joins the middle points of two pairings one index at a time with
`TemperleyLiebB.splice`. This file follows that procedure on the doubled boundary
`(Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)`:

* `splice_involutive`, `splice_eq_self_iff`: splicing an involution at two moved points gives an
  involution, whose fixed points are the old ones and the two joined points;
* `NonInterlacing.splice`: no interlacing pair is created when the two joined points are
  neighbours among the moved points;
* `StackInv`: the state after some middle points have been joined, kept by each step
  (`StackInv.splice`) and by the whole procedure (`stackInv_foldl_finRange`);
* `IsDiagram.stack`: the pairing of `stack σ τ` is a diagram when `σ` and `τ` are.
-/

namespace TemperleyLiebB


section Splice

variable {W : Type*} [DecidableEq W] {s : W → W} {y y' : W}

/-- The partner of the first joined point is sent to the partner of the second. -/
theorem splice_apply_left (hs : ∀ w, s (s w) = w) (hy : s y ≠ y) (hyy' : s y ≠ y') :
    splice s y y' (s y) = s y' := by
  simp [splice, hy, hyy', hs]

/-- The partner of the second joined point is sent to the partner of the first. -/
theorem splice_apply_right (hs : ∀ w, s (s w) = w) (hy' : s y' ≠ y') (hyy' : s y' ≠ y)
    (hne : y ≠ y') : splice s y y' (s y') = s y := by
  simp [splice, hy', hyy', hs, hne.symm]

/-- Splicing an involution at two distinct moved points gives an involution. -/
theorem splice_involutive (hs : ∀ w, s (s w) = w) (hy : s y ≠ y) (hy' : s y' ≠ y')
    (hne : y ≠ y') (w : W) : splice s y y' (splice s y y' w) = w := by
  by_cases h1 : w = y
  · subst h1; simp [splice]
  by_cases h2 : w = y'
  · subst h2; simp [splice]
  by_cases h3 : s w = y
  · have hw : w = s y := by rw [← h3, hs]
    have hyy' : s y ≠ y' := fun h => h2 (by rw [hw, h])
    have hyy'2 : s y' ≠ y := fun h => hyy' (by rw [← h, hs])
    subst hw
    rw [splice_apply_left hs hy hyy', splice_apply_right hs hy' hyy'2 hne]
  by_cases h4 : s w = y'
  · have hw : w = s y' := by rw [← h4, hs]
    have hyy'2 : s y' ≠ y := fun h => h1 (by rw [hw, h])
    have hyy' : s y ≠ y' := fun h => hyy'2 (by rw [← h, hs])
    subst hw
    rw [splice_apply_right hs hy' hyy'2 hne, splice_apply_left hs hy hyy']
  · rw [splice_of_ne h1 h2 h3 h4]
    have h5 : s w ≠ y := h3
    have h6 : s w ≠ y' := h4
    rw [splice_of_ne h5 h6 (by rw [hs]; exact h1) (by rw [hs]; exact h2), hs]

/-- The fixed points of the spliced involution are the two joined points and the old fixed
points. -/
theorem splice_eq_self_iff (hs : ∀ w, s (s w) = w) (hy : s y ≠ y) (hy' : s y' ≠ y')
    (hne : y ≠ y') (w : W) : splice s y y' w = w ↔ w = y ∨ w = y' ∨ s w = w := by
  by_cases h1 : w = y
  · subst h1; simp [splice]
  by_cases h2 : w = y'
  · subst h2; simp [splice]
  by_cases h3 : s w = y
  · have hw : w = s y := by rw [← h3, hs]
    have hyy' : s y ≠ y' := fun h => h2 (by rw [hw, h])
    subst hw
    rw [splice_apply_left hs hy hyy']
    simp only [h1, h2, false_or, hs]
    constructor
    · intro h; exact absurd (by rw [← hs y, ← hs y', h]) hne.symm
    · intro h; exact absurd h.symm hy
  by_cases h4 : s w = y'
  · have hw : w = s y' := by rw [← h4, hs]
    have hyy'2 : s y' ≠ y := fun h => h1 (by rw [hw, h])
    subst hw
    rw [splice_apply_right hs hy' hyy'2 hne]
    simp only [h1, h2, false_or, hs]
    constructor
    · intro h; exact absurd (by rw [← hs y, ← hs y', h]) hne
    · intro h; exact absurd h.symm hy'
  · rw [splice_of_ne h1 h2 h3 h4]
    simp [h1, h2]

end Splice

section NonInterlacing

variable {W : Type*}

/-- No two pairs of the pairing `s` interlace along the positions `pos`: the pattern
`x < z < s x < s z` does not occur. Fixed points never take part in such a pattern. -/
def NonInterlacing (pos : W → ℕ) (s : W → W) : Prop :=
  ∀ x z, pos x < pos z → pos z < pos (s x) → pos (s x) < pos (s z) → False

variable {pos : W → ℕ} {s : W → W}

/-- A pair of a non-interlacing involution encloses a set of points that is stable under the
involution. -/
theorem NonInterlacing.stable (h : NonInterlacing pos s) (hpos : Function.Injective pos)
    (hs : ∀ w, s (s w) = w) {u v : W} (h1 : pos u < pos v) (h2 : pos v < pos (s u)) :
    pos u < pos (s v) ∧ pos (s v) < pos (s u) := by
  have hne1 : pos (s v) ≠ pos (s u) := fun hc => by
    have : v = u := by rw [← hs v, ← hs u, hpos hc]
    rw [this] at h1; exact lt_irrefl _ h1
  have hne2 : pos (s v) ≠ pos u := fun hc => by
    have : v = s u := by rw [← hs v, hpos hc]
    rw [this] at h2; exact lt_irrefl _ h2
  have h3 : ¬ pos (s u) < pos (s v) := fun hc => h u v h1 h2 hc
  have h4 : ¬ pos (s v) < pos u := fun hc => by
    refine h (s v) u hc ?_ ?_
    · rw [hs]; exact h1
    · rw [hs]; exact h2
  omega

/-- The arithmetic behind `NonInterlacing.splice`: six positions, where `Y < Y'` are neighbours,
`Q`, `Q'` are the partners of `Y`, `Y'`, and `E`, `E'` is a further pair lying outside
`[Y, Y']` that interlaces with neither old pair; then `E`, `E'` does not interlace with the new
pair `Q`, `Q'`. -/
theorem interlace_core (Y Y' Q Q' E E' : ℕ) (hYY' : Y < Y')
    (hE : E < Y ∨ Y' < E) (hE' : E' < Y ∨ Y' < E')
    (s1 : Q < E → E < Y → Q < E' ∧ E' < Y) (s2 : Y < E → E < Q → Y < E' ∧ E' < Q)
    (s3 : Q < E' → E' < Y → Q < E ∧ E < Y) (s4 : Y < E' → E' < Q → Y < E ∧ E < Q)
    (s5 : Q' < E → E < Y' → Q' < E' ∧ E' < Y') (s6 : Y' < E → E < Q' → Y' < E' ∧ E' < Q')
    (s7 : Q' < E' → E' < Y' → Q' < E ∧ E < Y') (s8 : Y' < E' → E' < Q' → Y' < E ∧ E < Q') :
    ¬(Q < E ∧ E < Q' ∧ Q' < E') ∧ ¬(Q' < E ∧ E < Q ∧ Q < E') ∧
      ¬(E < Q ∧ Q < E' ∧ E' < Q') ∧ ¬(E < Q' ∧ Q' < E' ∧ E' < Q) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

variable {y y' : W}

/-- The new pair created by splicing at two neighbouring points does not interlace with an old
pair. -/
theorem NonInterlacing.splice_aux (h : NonInterlacing pos s) (hpos : Function.Injective pos)
    (hs : ∀ w, s (s w) = w) (hlt : pos y < pos y')
    (hadj : ∀ w, pos y < pos w → pos w < pos y' → s w = w) {e : W} (he1 : e ≠ y) (he2 : e ≠ y')
    (he3 : s e ≠ y) (he4 : s e ≠ y') (he5 : s e ≠ e) :
    ¬(pos (s y) < pos e ∧ pos e < pos (s y') ∧ pos (s y') < pos (s e)) ∧
    ¬(pos (s y') < pos e ∧ pos e < pos (s y) ∧ pos (s y) < pos (s e)) ∧
    ¬(pos e < pos (s y) ∧ pos (s y) < pos (s e) ∧ pos (s e) < pos (s y')) ∧
    ¬(pos e < pos (s y') ∧ pos (s y') < pos (s e) ∧ pos (s e) < pos (s y)) := by
  have hE : pos e < pos y ∨ pos y' < pos e := by
    have h1 : pos e ≠ pos y := fun hc => he1 (hpos hc)
    have h2 : pos e ≠ pos y' := fun hc => he2 (hpos hc)
    have h3 : ¬(pos y < pos e ∧ pos e < pos y') := fun hc => he5 (hadj e hc.1 hc.2)
    omega
  have hE' : pos (s e) < pos y ∨ pos y' < pos (s e) := by
    have h1 : pos (s e) ≠ pos y := fun hc => he3 (hpos hc)
    have h2 : pos (s e) ≠ pos y' := fun hc => he4 (hpos hc)
    have h3 : ¬(pos y < pos (s e) ∧ pos (s e) < pos y') := fun hc => by
      have := hadj (s e) hc.1 hc.2
      rw [hs] at this; exact he5 this.symm
    omega
  have s1 := fun h1 h2 => h.stable hpos hs (u := s y) (v := e) h1 (by rw [hs]; exact h2)
  have s2 := fun h1 h2 => h.stable hpos hs (u := y) (v := e) h1 h2
  have s3 := fun h1 h2 => h.stable hpos hs (u := s y) (v := s e) h1 (by rw [hs]; exact h2)
  have s4 := fun h1 h2 => h.stable hpos hs (u := y) (v := s e) h1 h2
  have s5 := fun h1 h2 => h.stable hpos hs (u := s y') (v := e) h1 (by rw [hs]; exact h2)
  have s6 := fun h1 h2 => h.stable hpos hs (u := y') (v := e) h1 h2
  have s7 := fun h1 h2 => h.stable hpos hs (u := s y') (v := s e) h1 (by rw [hs]; exact h2)
  have s8 := fun h1 h2 => h.stable hpos hs (u := y') (v := s e) h1 h2
  simp only [hs] at s1 s2 s3 s4 s5 s6 s7 s8
  exact interlace_core (pos y) (pos y') (pos (s y)) (pos (s y')) (pos e) (pos (s e)) hlt hE hE'
    s1 s2 s3 s4 s5 s6 s7 s8

variable [DecidableEq W]

/-- Splicing a non-interlacing involution at two moved points with only fixed points between
them gives a non-interlacing function. -/
theorem NonInterlacing.splice (h : NonInterlacing pos s) (hpos : Function.Injective pos)
    (hs : ∀ w, s (s w) = w) (hy : s y ≠ y) (hy' : s y' ≠ y') (hlt : pos y < pos y')
    (hadj : ∀ w, pos y < pos w → pos w < pos y' → s w = w) :
    NonInterlacing pos (splice s y y') := by
  have hne : y ≠ y' := fun hc => by rw [hc] at hlt; exact lt_irrefl _ hlt
  intro x z hxz hzx hxz'
  have hx1 : x ≠ y := fun hc => by
    subst hc; rw [splice_left] at hzx; exact lt_asymm hxz hzx
  have hx2 : x ≠ y' := fun hc => by
    subst hc; rw [splice_right] at hzx; exact lt_asymm hxz hzx
  have hz1 : z ≠ y := fun hc => by
    subst hc; rw [splice_left] at hxz'; exact lt_asymm hzx hxz'
  have hz2 : z ≠ y' := fun hc => by
    subst hc; rw [splice_right] at hxz'; exact lt_asymm hzx hxz'
  by_cases hx3 : s x = y
  · have hxe : x = s y := by rw [← hx3, hs]
    have hyy' : s y ≠ y' := fun hc => hx2 (by rw [hxe, hc])
    have hyy'2 : s y' ≠ y := fun hc => hyy' (by rw [← hc, hs])
    subst hxe
    rw [splice_apply_left hs hy hyy'] at hzx hxz'
    by_cases hz3 : s z = y
    · have : z = s y := by rw [← hz3, hs]
      subst this; exact lt_irrefl _ hxz
    by_cases hz4 : s z = y'
    · have : z = s y' := by rw [← hz4, hs]
      subst this; exact lt_irrefl _ hzx
    rw [splice_of_ne hz1 hz2 hz3 hz4] at hxz'
    have hz5 : s z ≠ z := fun hc => by rw [hc] at hxz'; exact lt_asymm hzx hxz'
    exact (h.splice_aux hpos hs hlt hadj hz1 hz2 hz3 hz4 hz5).1 ⟨hxz, hzx, hxz'⟩
  by_cases hx4 : s x = y'
  · have hxe : x = s y' := by rw [← hx4, hs]
    have hyy'2 : s y' ≠ y := fun hc => hx1 (by rw [hxe, hc])
    have hyy' : s y ≠ y' := fun hc => hyy'2 (by rw [← hc, hs])
    subst hxe
    rw [splice_apply_right hs hy' hyy'2 hne] at hzx hxz'
    by_cases hz3 : s z = y
    · have : z = s y := by rw [← hz3, hs]
      subst this; exact lt_irrefl _ hzx
    by_cases hz4 : s z = y'
    · have : z = s y' := by rw [← hz4, hs]
      subst this; exact lt_irrefl _ hxz
    rw [splice_of_ne hz1 hz2 hz3 hz4] at hxz'
    have hz5 : s z ≠ z := fun hc => by rw [hc] at hxz'; exact lt_asymm hzx hxz'
    exact (h.splice_aux hpos hs hlt hadj hz1 hz2 hz3 hz4 hz5).2.1 ⟨hxz, hzx, hxz'⟩
  rw [splice_of_ne hx1 hx2 hx3 hx4] at hzx hxz'
  have hx5 : s x ≠ x := fun hc => by rw [hc] at hzx; exact lt_asymm hxz hzx
  by_cases hz3 : s z = y
  · have hze : z = s y := by rw [← hz3, hs]
    have hyy' : s y ≠ y' := fun hc => hz2 (by rw [hze, hc])
    subst hze
    rw [splice_apply_left hs hy hyy'] at hxz'
    exact (h.splice_aux hpos hs hlt hadj hx1 hx2 hx3 hx4 hx5).2.2.1 ⟨hxz, hzx, hxz'⟩
  by_cases hz4 : s z = y'
  · have hze : z = s y' := by rw [← hz4, hs]
    have hyy'2 : s y' ≠ y := fun hc => hz1 (by rw [hze, hc])
    subst hze
    rw [splice_apply_right hs hy' hyy'2 hne] at hxz'
    exact (h.splice_aux hpos hs hlt hadj hx1 hx2 hx3 hx4 hx5).2.2.2 ⟨hxz, hzx, hxz'⟩
  rw [splice_of_ne hz1 hz2 hz3 hz4] at hxz'
  exact h x z hxz hzx hxz'

end NonInterlacing

section Stack

variable {l m p : ℕ}

/-- Position of a boundary point of two strips about to be stacked: the boundary of the lower
strip is read first, then the boundary of the upper strip, so that the two copies of the `j`-th
middle point sit at `l + m - 1 - j` and at `l + m + j`. -/
def stackPos (l m p : ℕ) : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → ℕ
  | Sum.inl x => boundaryPos x
  | Sum.inr x => l + m + boundaryPos x

/-- Distinct points of the doubled boundary have distinct positions. -/
theorem stackPos_injective : Function.Injective (stackPos l m p) := by
  rintro (x | x) (x' | x') h <;> simp only [stackPos] at h
  · exact congrArg Sum.inl (boundaryPos_injective h)
  · have := boundaryPos_lt x; omega
  · have := boundaryPos_lt x'; omega
  · exact congrArg Sum.inr (boundaryPos_injective (by omega))

/-- The state of the stacking procedure when the middle points with index in `D` have been
joined: an involution whose fixed points are exactly the joined points, without interlacing
pairs. -/
def StackInv (D : Fin m → Prop)
    (s : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) : Prop :=
  (∀ w, s (s w) = w) ∧
    (∀ w, s w = w ↔ ∃ j, D j ∧ (w = Sum.inl (Sum.inr j) ∨ w = Sum.inr (Sum.inl j))) ∧
    NonInterlacing (stackPos l m p) s

/-- Two diagrams side by side, before any middle point is joined. -/
theorem stackInv_map {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    (hσ : IsDiagram σ) (hτ : IsDiagram τ) : StackInv (fun _ => False) (Sum.map σ τ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (x | x)
    · simp [hσ.1 x]
    · simp [hτ.1 x]
  · rintro (x | x)
    · simpa using hσ.2.1 x
    · simpa using hτ.2.1 x
  · rintro (x | x) (z | z) h1 h2 h3 <;> simp only [stackPos, Sum.map_inl, Sum.map_inr] at h1 h2 h3
    · exact hσ.2.2 x z h1 h2 h3
    · have := boundaryPos_lt (σ x); exact h2.not_ge (Nat.le_add_right_of_le this.le)
    · have := boundaryPos_lt z; exact h1.not_ge (Nat.le_add_right_of_le this.le)
    · exact hτ.2.2 x z (by omega) (by omega) (by omega)

/-- Joining the next middle point keeps the invariant. -/
theorem StackInv.splice {D : Fin m → Prop}
    {s : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)}
    (h : StackInv D s) {j : Fin m} (hj : ¬ D j) (hlt : ∀ j', j' < j → D j') :
    StackInv (fun j' => D j' ∨ j' = j) (splice s (Sum.inl (Sum.inr j)) (Sum.inr (Sum.inl j))) := by
  obtain ⟨hs, hfix, hni⟩ := h
  have hy : s (Sum.inl (Sum.inr j)) ≠ Sum.inl (Sum.inr j) := fun hc => by
    obtain ⟨j', hj', h' | h'⟩ := (hfix _).mp hc
    · simp only [Sum.inl.injEq, Sum.inr.injEq] at h'; exact hj (h' ▸ hj')
    · simp at h'
  have hy' : s (Sum.inr (Sum.inl j)) ≠ Sum.inr (Sum.inl j) := fun hc => by
    obtain ⟨j', hj', h' | h'⟩ := (hfix _).mp hc
    · simp at h'
    · simp only [Sum.inr.injEq, Sum.inl.injEq] at h'; exact hj (h' ▸ hj')
  have hne : (Sum.inl (Sum.inr j) : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) ≠ Sum.inr (Sum.inl j) := by
    simp
  have hpos : stackPos l m p (Sum.inl (Sum.inr j)) < stackPos l m p (Sum.inr (Sum.inl j)) := by
    simp only [stackPos, boundaryPos]; have := j.isLt; omega
  refine ⟨splice_involutive hs hy hy' hne, fun w => ?_, ?_⟩
  · rw [splice_eq_self_iff hs hy hy' hne, hfix]
    constructor
    · rintro (rfl | rfl | ⟨j', hj', h'⟩)
      · exact ⟨j, Or.inr rfl, Or.inl rfl⟩
      · exact ⟨j, Or.inr rfl, Or.inr rfl⟩
      · exact ⟨j', Or.inl hj', h'⟩
    · rintro ⟨j', hj' | rfl, h'⟩
      · exact Or.inr (Or.inr ⟨j', hj', h'⟩)
      · rcases h' with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
  · refine hni.splice stackPos_injective hs hy hy' hpos fun w h1 h2 => ?_
    rw [hfix]
    rcases w with (i | j') | (j' | k) <;> simp only [stackPos, boundaryPos] at h1 h2
    · have := i.isLt; have := j.isLt; omega
    · exact ⟨j', hlt j' (by rw [Fin.lt_def]; have := j.isLt; have := j'.isLt; omega), Or.inl rfl⟩
    · exact ⟨j', hlt j' (by rw [Fin.lt_def]; omega), Or.inr rfl⟩
    · have := k.isLt; have := j.isLt; omega

/-- Joining the middle points of a list in increasing order, when all other middle points have
been joined before, joins all of them and keeps the invariant. -/
theorem StackInv.foldl (L : List (Fin m)) :
    ∀ (D : Fin m → Prop)
      (s : ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) × ℕ),
      StackInv D s.1 → L.Pairwise (· < ·) → (∀ j ∈ L, ¬ D j) → (∀ j, D j ∨ j ∈ L) →
      StackInv (fun _ => True)
        ((L.map fun j => (Sum.inl (Sum.inr j), Sum.inr (Sum.inl j))).foldl joinStep s).1 := by
  induction L with
  | nil =>
    intro D s h _ _ hall
    have : D = fun _ => True :=
      funext fun j => propext ⟨fun _ => trivial, fun _ => by simpa using hall j⟩
    simpa [this] using h
  | cons j L ih =>
    intro D s h hpw hnot hall
    rw [List.map_cons, List.foldl_cons]
    rw [List.pairwise_cons] at hpw
    refine ih (fun j' => D j' ∨ j' = j) _ ?_ hpw.2 ?_ ?_
    · refine StackInv.splice h (hnot j (List.mem_cons_self)) fun j' hj' => ?_
      rcases hall j' with h' | h'
      · exact h'
      · rcases List.mem_cons.mp h' with rfl | h''
        · exact absurd hj' (lt_irrefl _)
        · exact absurd (hpw.1 j' h'') (lt_asymm hj')
    · rintro j' hj' (h' | rfl)
      · exact hnot j' (List.mem_cons_of_mem _ hj') h'
      · exact lt_irrefl _ (hpw.1 _ hj')
    · intro j'
      rcases hall j' with h' | h'
      · exact Or.inl (Or.inl h')
      · rcases List.mem_cons.mp h' with rfl | h''
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h''

/-- The pairing on the doubled boundary after all middle points have been joined. -/
theorem stackInv_foldl_finRange {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m}
    {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p} (hσ : IsDiagram σ) (hτ : IsDiagram τ) :
    StackInv (fun _ => True)
      (((List.finRange m).map fun j => (Sum.inl (Sum.inr j), Sum.inr (Sum.inl j))).foldl joinStep
        (Sum.map σ τ, 0)).1 :=
  StackInv.foldl (List.finRange m) (fun _ => False) (Sum.map σ τ, 0) (stackInv_map hσ hτ)
    (List.pairwise_lt_finRange m) (fun _ _ h => h) fun j => Or.inr (List.mem_finRange j)

/-- The boundary points of the stacked strip among the points of the two strips: the bottom
points of the lower strip and the top points of the upper one. -/
def outerEmb (l m p : ℕ) : Fin l ⊕ Fin p → (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) :=
  Sum.map Sum.inl Sum.inr

/-- A bottom point of the lower strip, as an outer point. -/
theorem outerEmb_inl (i : Fin l) : outerEmb l m p (Sum.inl i) = Sum.inl (Sum.inl i) := rfl

/-- A top point of the upper strip, as an outer point. -/
theorem outerEmb_inr (k : Fin p) : outerEmb l m p (Sum.inr k) = Sum.inr (Sum.inr k) := rfl

/-- Distinct outer points stay distinct on the doubled boundary. -/
theorem outerEmb_injective : Function.Injective (outerEmb l m p) :=
  Sum.map_injective.mpr ⟨Sum.inl_injective, Sum.inr_injective⟩

/-- Once all middle points are joined, the partner of an outer point is another outer point. -/
theorem outer_eq_of_stackInv
    {s : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)}
    (h : StackInv (fun _ => True) s) (x : Fin l ⊕ Fin p) :
    ∃ x', x' ≠ x ∧ s (outerEmb l m p x) = outerEmb l m p x' := by
  obtain ⟨hs, hfix, -⟩ := h
  have hmid : ∀ j : Fin m, (s (outerEmb l m p x) ≠ Sum.inl (Sum.inr j)) ∧
      (s (outerEmb l m p x) ≠ Sum.inr (Sum.inl j)) := fun j => by
    constructor <;> intro hc
    · have h1 : s (Sum.inl (Sum.inr j)) = Sum.inl (Sum.inr j) := (hfix _).mpr ⟨j, trivial,
        Or.inl rfl⟩
      have h2 : outerEmb l m p x = Sum.inl (Sum.inr j) := by rw [← hs (outerEmb l m p x), hc, h1]
      rcases x with i | k <;> simp [outerEmb] at h2
    · have h1 : s (Sum.inr (Sum.inl j)) = Sum.inr (Sum.inl j) := (hfix _).mpr ⟨j, trivial,
        Or.inr rfl⟩
      have h2 : outerEmb l m p x = Sum.inr (Sum.inl j) := by rw [← hs (outerEmb l m p x), hc, h1]
      rcases x with i | k <;> simp [outerEmb] at h2
  have hnf : s (outerEmb l m p x) ≠ outerEmb l m p x := fun hc => by
    obtain ⟨j, -, h' | h'⟩ := (hfix _).mp hc
    · rcases x with i | k <;> simp [outerEmb] at h'
    · rcases x with i | k <;> simp [outerEmb] at h'
  rcases hsx : s (outerEmb l m p x) with (i | j) | (j | k)
  · exact ⟨Sum.inl i, fun hc => hnf (by rw [hsx, ← hc]; rfl), rfl⟩
  · exact absurd hsx (hmid j).1
  · exact absurd hsx (hmid j).2
  · exact ⟨Sum.inr k, fun hc => hnf (by rw [hsx, ← hc]; rfl), rfl⟩

/-- The outer points lie along the doubled boundary in the order of the boundary of the stacked
strip. -/
theorem stackPos_outerEmb_lt_iff (x z : Fin l ⊕ Fin p) :
    stackPos l m p (outerEmb l m p x) < stackPos l m p (outerEmb l m p z) ↔
      boundaryPos x < boundaryPos z := by
  rcases x with i | k <;> rcases z with i' | k' <;>
    simp only [stackPos, boundaryPos, outerEmb, Sum.map_inl, Sum.map_inr]
  · have := i.isLt; omega
  · have := i'.isLt; omega
  · omega

/-- The pairing of the stacked strip is read off from the pairing on the doubled boundary after
all middle points have been joined. -/
theorem map_stack_fst (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m) (τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p)
    (h : StackInv (fun _ => True)
      (((List.finRange m).map fun j => (Sum.inl (Sum.inr j), Sum.inr (Sum.inl j))).foldl joinStep
        (Sum.map σ τ, 0)).1) (x : Fin l ⊕ Fin p) :
    outerEmb l m p ((stack σ τ).1 x) =
      (((List.finRange m).map fun j => (Sum.inl (Sum.inr j), Sum.inr (Sum.inl j))).foldl joinStep
        (Sum.map σ τ, 0)).1 (outerEmb l m p x) := by
  obtain ⟨x', -, hx'⟩ := outer_eq_of_stackInv h x
  rw [hx']
  have hx'' : (((List.finRange m).map fun j => (Sum.inl (Sum.inr j), Sum.inr (Sum.inl j))).foldl
      joinStep (Sum.map σ τ, 0)).1 (Sum.map Sum.inl Sum.inr x) = outerEmb l m p x' := hx'
  simp only [stack, hx'']
  rcases x' with i | k <;> rfl

/-- **Stacking two diagrams gives a diagram.** The pairing produced by `stack` from two
crossingless pairings is again an involution without fixed points and without interlacing
pairs. -/
theorem IsDiagram.stack {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    (hσ : IsDiagram σ) (hτ : IsDiagram τ) : IsDiagram (stack σ τ).1 := by
  have h := stackInv_foldl_finRange hσ hτ
  have hmap := map_stack_fst σ τ h
  have hinj : Function.Injective (outerEmb l m p) := outerEmb_injective
  refine ⟨fun x => hinj ?_, fun x hc => ?_, fun x z h1 h2 h3 => ?_⟩
  · rw [hmap, hmap, h.1]
  · obtain ⟨x', hne, hx'⟩ := outer_eq_of_stackInv h x
    have := hmap x
    rw [hx', hc] at this
    exact hne (hinj this).symm
  · refine h.2.2 (outerEmb l m p x) (outerEmb l m p z) ?_ ?_ ?_
    · exact (stackPos_outerEmb_lt_iff x z).mpr h1
    · rw [← hmap]; exact (stackPos_outerEmb_lt_iff _ _).mpr h2
    · rw [← hmap, ← hmap]; exact (stackPos_outerEmb_lt_iff _ _).mpr h3

end Stack

end TemperleyLiebB
