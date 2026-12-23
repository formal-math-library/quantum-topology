/-
Discs of index one in a nice surface diagram have one lift to the decomposed diagram.
-/
import Canon.Lemmas.FloerAnalysis.NICE.Classify

/-!
# Splitting the discs of a surface diagram

A surface diagram has, besides its circles, a subsurface `P` with boundary in two kinds of arcs,
one kind avoided by the upper circles and one by the lower ones.  Closed up, the arcs are lines of
the dart map of the other colour than the circles that they avoid, and two of them cross at
marked vertices only.  The decomposed diagram takes two copies of `P`, each glued along one kind
of arc, and a domain lifts to it exactly when its coefficients on `P` split into a part with
jumps along the lower circles only and a part with jumps along the upper circles only, each zero
at the free edges of its copy.

The support of a non-negative domain of index one is a rectangle of squares, or the quotient of
one by a half turn.  Two arcs of different kinds cannot both run through it, as they would cross
inside, so all of the coefficients on `P` go to one of the copies.  This replaces the cut and
count of bigons by the classification of positive domains.

## Main definitions and results

* `Sutured.SurfaceLayout`: the subsurface and the arcs, on darts.
* `Sutured.SurfaceLayout.IsSplit`: a lift of a domain to the two copies.
* `Sutured.SurfaceLayout.existsUnique_isSplit`: a domain of index one has exactly one lift.
-/

namespace Sutured

open FloerAnalysis FloerAnalysis.DartMap

variable {H : Type*}

/-- A subsurface of the surface of a dart map, given by the quadrants inside it, with lines along
its boundary; two of these lines cross at marked vertices only. -/
structure SurfaceLayout (M : DartMap H) (marked : H → Prop) where
  /-- The quadrants inside the subsurface. -/
  inside : H → Prop
  /-- The darts along the added lines. -/
  extra : H → Prop
  /-- The subsurface is a union of regions. -/
  inside_next : ∀ h, inside (M.next h) ↔ inside h
  /-- The added lines are followed eastwards. -/
  extra_east : ∀ h, extra (M.east h) ↔ extra h
  /-- The added lines go straight on through vertices. -/
  extra_rot_rot : ∀ h, extra (M.rot (M.rot h)) ↔ extra h
  /-- The boundary of the subsurface runs along added lines. -/
  extra_of_border : ∀ h, inside h → ¬ inside (M.flip h) → extra h
  /-- Added lines cross at marked vertices only. -/
  marked_of_crossing : ∀ h, extra h → extra (M.rot h) → marked h

namespace SurfaceLayout

variable {M : DartMap H} {marked : H → Prop} (Λ : SurfaceLayout M marked)

/-- An edge along an added line is along it at both ends. -/
theorem extra_flip (h : H) : Λ.extra (M.flip h) ↔ Λ.extra h := by
  rw [← Λ.extra_rot_rot (M.flip h), ← east_apply, Λ.extra_east]

open Classical in
/-- The coefficients of a domain inside the subsurface, zero outside. -/
noncomputable def restrict (D : H → ℤ) (h : H) : ℤ :=
  if Λ.inside h then D h else 0

/-- The function `g` is the part of a domain on the copy of the subsurface that keeps the circles
of colour `e`: it lives inside, vanishes on marked regions, jumps inside along circles of colour
`e` only and vanishes at the free edges of the copy, those of colour `e`. -/
structure IsPart (e : Bool) (g : H → ℤ) : Prop where
  /-- The part is constant on regions. -/
  faceConstant : M.IsFaceConstant g
  /-- The part lives inside. -/
  eq_zero_of_not_inside : ∀ h, ¬ Λ.inside h → g h = 0
  /-- The part vanishes on marked regions. -/
  eq_zero_of_marked : ∀ h, marked h → g h = 0
  /-- The other circles are absent in the copy. -/
  no_jump : ∀ h, Λ.inside h → Λ.inside (M.flip h) → M.colour h = !e → g (M.flip h) = g h
  /-- The part vanishes at the free edges of its copy. -/
  free : ∀ h, Λ.inside h → ¬ Λ.inside (M.flip h) → M.colour h = e → g h = 0

/-- A lift of the domain `D` to the two copies: `g` is the part on the copy of the lower circles,
and the rest inside is that on the copy of the upper ones. -/
def IsSplit (D g : H → ℤ) : Prop :=
  Λ.IsPart false g ∧ Λ.IsPart true (Λ.restrict D - g)

/-- The zero function is a part. -/
theorem isPart_zero (e : Bool) : Λ.IsPart e (0 : H → ℤ) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- An edge at which the coefficients inside cannot go to the copy of colour `e`: a jump along a
circle of the other colour, or a free edge of that copy with a coefficient. -/
def IsObstruction (D : H → ℤ) (e : Bool) (k : H) : Prop :=
  Λ.inside k ∧ (Λ.inside (M.flip k) ∧ M.colour k = !e ∧ D (M.flip k) ≠ D k ∨
    ¬ Λ.inside (M.flip k) ∧ M.colour k = e ∧ D k ≠ 0)

/-- Without obstruction all coefficients inside form a part. -/
theorem isPart_restrict {D : H → ℤ} (hD : M.IsFaceConstant D) (hP : ∀ h, marked h → D h = 0)
    {e : Bool} (hno : ∀ k, ¬ Λ.IsObstruction D e k) : Λ.IsPart e (Λ.restrict D) where
  faceConstant h := by
    by_cases hh : Λ.inside h
    · simp [restrict, hh, (Λ.inside_next h).2 hh, hD h]
    · simp [restrict, hh, mt (Λ.inside_next h).1 hh]
  eq_zero_of_not_inside h hh := by simp [restrict, hh]
  eq_zero_of_marked h hh := by simp [restrict, hP h hh]
  no_jump h h1 h2 h3 := by
    simpa [restrict, h1, h2] using
      by_contra fun he => hno h ⟨h1, Or.inl ⟨h2, h3, he⟩⟩
  free h h1 h2 h3 := by
    simpa [restrict, h1] using by_contra fun he => hno h ⟨h1, Or.inr ⟨h2, h3, he⟩⟩

section Rectangle

variable {h : H} {L n : ℕ}

/-- An added line runs through the inside of the rectangle parallel to its first side. -/
def HasLine (h : H) (L n : ℕ) : Prop :=
  ∃ s, 0 < s ∧ s < n ∧ ∀ j ≤ L, Λ.extra (M.pos h j s)

/-- An added line runs through the inside of the rectangle across its first side. -/
def HasCrossLine (h : H) (L n : ℕ) : Prop :=
  ∃ j, 0 < j ∧ j < L ∧ ∀ s ≤ n, Λ.extra (M.rot (M.pos h j s))

variable (hR : Rectangle M h L n)
include hR

/-- An added line through one edge of a row of vertices runs along the row. -/
theorem hasLine_of_extra {j s : ℕ} (hj : j ≤ L) (hs : 0 < s) (hs' : s < n)
    (hx : Λ.extra (M.pos h j s)) : Λ.HasLine h L n := by
  have key : ∀ i ≤ L, (Λ.extra (M.pos h i s) ↔ Λ.extra (M.pos h 0 s)) := by
    intro i
    induction i with
    | zero => exact fun _ => Iff.rfl
    | succ i ih =>
      intro hi
      rw [← hR.east_pos i hi s hs'.le, Λ.extra_east, ih (Nat.le_of_succ_le hi)]
  exact ⟨s, hs, hs', fun i hi => (key i hi).2 ((key j hj).1 hx)⟩

omit hR in
/-- An added line through one edge of a column of vertices runs along the column. -/
theorem hasCrossLine_of_extra {j s : ℕ} (hj : 0 < j) (hj' : j < L)
    (hx : Λ.extra (M.rot (M.pos h j s))) : Λ.HasCrossLine h L n := by
  have key : ∀ t, (Λ.extra (M.rot (M.pos h j t)) ↔ Λ.extra (M.rot (M.pos h j 0))) := by
    intro t
    induction t with
    | zero => exact Iff.rfl
    | succ t ih =>
      rw [pos_succ_right, north_apply, Λ.extra_rot_rot, Λ.extra_flip, ih]
  exact ⟨j, hj, hj', fun t _ => (key t).2 ((key s).1 hx)⟩

/-- The four corners of a square of the rectangle are inside together. -/
theorem inside_cell {j s : ℕ} (hj : j < L) (hs : s < n) :
    (Λ.inside (M.rot (M.pos h (j + 1) s)) ↔ Λ.inside (M.pos h j s)) ∧
    (Λ.inside (M.rot (M.rot (M.pos h (j + 1) (s + 1)))) ↔ Λ.inside (M.pos h j s)) ∧
    (Λ.inside (M.rot (M.rot (M.rot (M.pos h j (s + 1))))) ↔ Λ.inside (M.pos h j s)) := by
  have a : M.rot (M.pos h (j + 1) s) = M.next (M.pos h j s) := by
    rw [next_eq_rot_east, hR.east_pos j hj s hs.le]
  have b : M.rot (M.rot (M.pos h (j + 1) (s + 1))) = M.next (M.rot (M.pos h (j + 1) s)) := by
    simp only [pos_succ_right, next_apply, north_apply]
  have c : M.next (M.rot (M.rot (M.rot (M.pos h j (s + 1))))) = M.pos h j s := by
    simp only [pos_succ_right, next_apply, north_apply, M.rot_four, M.flip_flip]
  refine ⟨?_, ?_, ?_⟩
  · rw [a, Λ.inside_next]
  · rw [b, Λ.inside_next, a, Λ.inside_next]
  · conv_rhs => rw [← c]
    exact (Λ.inside_next _).symm

/-- Two squares side by side that differ in being inside are parted by a crossing line. -/
theorem hasCrossLine_of_differ {j s : ℕ} (hj : j + 1 < L) (hs : s < n)
    (hd : ¬ (Λ.inside (M.pos h j s) ↔ Λ.inside (M.pos h (j + 1) s))) :
    Λ.HasCrossLine h L n := by
  have hl := (Λ.inside_cell hR (Nat.lt_of_succ_lt hj) hs).1
  have hr := (Λ.inside_cell hR hj hs).2.2
  have hf : M.flip (M.rot (M.pos h (j + 1) s)) =
      M.rot (M.rot (M.rot (M.pos h (j + 1) (s + 1)))) := by
    simp only [pos_succ_right, north_apply, M.rot_four]
  refine Λ.hasCrossLine_of_extra (s := s) j.succ_pos hj ?_
  by_cases hi : Λ.inside (M.pos h j s)
  · exact Λ.extra_of_border _ (hl.2 hi) fun e => hd (iff_of_true hi (hr.1 (hf ▸ e)))
  · have hi' : Λ.inside (M.pos h (j + 1) s) := by tauto
    refine (Λ.extra_flip _).1 (Λ.extra_of_border _ (hf ▸ hr.2 hi') ?_)
    rw [M.flip_flip]
    exact fun e => hi (hl.1 e)

/-- Two squares one above the other that differ in being inside are parted by a line. -/
theorem hasLine_of_differ {j s : ℕ} (hj : j < L) (hs : s + 1 < n)
    (hd : ¬ (Λ.inside (M.pos h j s) ↔ Λ.inside (M.pos h j (s + 1)))) : Λ.HasLine h L n := by
  have hb := (Λ.inside_cell hR hj (Nat.lt_of_succ_lt hs)).2.1
  have hf : M.flip (M.pos h j (s + 1)) = M.rot (M.rot (M.pos h (j + 1) (s + 1))) := by
    rw [← hR.east_pos j hj (s + 1) hs.le, east_apply, M.rot_four]
  refine Λ.hasLine_of_extra hR hj.le s.succ_pos hs ?_
  by_cases hi : Λ.inside (M.pos h j (s + 1))
  · exact Λ.extra_of_border _ hi fun e => hd (iff_of_true (hb.1 (hf ▸ e)) hi)
  · have hi' : Λ.inside (M.pos h j s) := by tauto
    refine (Λ.extra_flip _).1 (Λ.extra_of_border _ (hf ▸ hb.2 hi') ?_)
    rw [M.flip_flip]
    exact hi

/-- A square inside, in a row that starts outside, comes after a crossing line. -/
theorem hasCrossLine_of_inside {j s : ℕ} (hs : s < n) (hj : j < L)
    (h0 : ¬ Λ.inside (M.pos h 0 s)) (hi : Λ.inside (M.pos h j s)) : Λ.HasCrossLine h L n := by
  induction j with
  | zero => exact absurd hi h0
  | succ j ih =>
    by_cases hi' : Λ.inside (M.pos h j s)
    · exact ih (by omega) hi'
    · exact Λ.hasCrossLine_of_differ hR hj hs fun e => hi' (e.2 hi)

/-- A square inside, in a column that starts outside, comes after a line. -/
theorem hasLine_of_inside {j s : ℕ} (hj : j < L) (hs : s < n)
    (h0 : ¬ Λ.inside (M.pos h j 0)) (hi : Λ.inside (M.pos h j s)) : Λ.HasLine h L n := by
  induction s with
  | zero => exact absurd hi h0
  | succ s ih =>
    by_cases hi' : Λ.inside (M.pos h j s)
    · exact ih (by omega) hi'
    · exact Λ.hasLine_of_differ hR hj hs fun e => hi' (e.2 hi)

/-- In an indicator of a rectangle with corners outside, an obstruction to one copy comes with an
added line of that colour through the inside of the rectangle. -/
theorem line_of_isObstruction
    (hcorner : ∀ a b, (a = 0 ∨ a = L) → (b = 0 ∨ b = n) →
      ∀ k, M.AtVertex (M.pos h a b) k → ¬ Λ.inside k)
    (hextra : ∀ k, Λ.extra k → M.indicator h L n (M.flip k) = M.indicator h L n k)
    {e : Bool} {k : H} (hk : Λ.IsObstruction (M.indicator h L n) e k) :
    e = M.colour h ∧ Λ.HasLine h L n ∨ e = (!M.colour h) ∧ Λ.HasCrossLine h L n := by
  set D := M.indicator h L n with hDdef
  have h01 : ∀ q, D q = 0 ∨ D q = 1 := fun q => by
    rw [hDdef, indicator]; split_ifs <;> simp
  -- pass to the end of the edge with coefficient one
  obtain ⟨q, hq1, hq⟩ : ∃ q, D q = 1 ∧
      (Λ.inside q ∧ Λ.inside (M.flip q) ∧ M.colour q = (!e) ∧ D (M.flip q) = 0 ∨
        Λ.extra q ∧ M.colour q = e ∧ D (M.flip q) = 1) := by
    rcases hk.2 with ⟨hin, hc, hne⟩ | ⟨hout, hc, hne⟩
    · rcases h01 k with h0 | h1
      · refine ⟨M.flip k, ?_, Or.inl ⟨hin, ?_, ?_, ?_⟩⟩
        · rcases h01 (M.flip k) with g | g <;> omega
        · rw [M.flip_flip]; exact hk.1
        · rw [M.colour_flip, hc]
        · rw [M.flip_flip, h0]
      · refine ⟨k, h1, Or.inl ⟨hk.1, hin, hc, ?_⟩⟩
        rcases h01 (M.flip k) with g | g <;> omega
    · have hx := Λ.extra_of_border _ hk.1 hout
      refine ⟨k, (h01 k).resolve_left hne, Or.inr ⟨hx, hc, ?_⟩⟩
      rw [hextra k hx]
      exact (h01 k).resolve_left hne
  have hL := hR.width_pos
  have hn := hR.height_pos
  obtain ⟨j, hj, s, hs, hcase⟩ : ∃ j < L, ∃ s < n, q = M.pos h j s ∨
      q = M.rot (M.pos h (j + 1) s) ∨ q = M.rot (M.rot (M.pos h (j + 1) (s + 1))) ∨
      q = M.rot (M.rot (M.rot (M.pos h j (s + 1)))) := by
    rw [hDdef, indicator] at hq1
    split_ifs at hq1 with hex
    · exact hex
    · exact absurd hq1 (by norm_num)
  obtain ⟨cr, ct, cl⟩ := Λ.inside_cell hR hj hs
  have fb : M.flip (M.pos h j s) = M.rot (M.rot (M.pos h (j + 1) s)) := by
    rw [← hR.east_pos j hj s hs.le, east_apply, M.rot_four]
  have ft : M.flip (M.rot (M.rot (M.pos h (j + 1) (s + 1)))) = M.pos h j (s + 1) := by
    rw [← hR.east_pos j hj (s + 1) hs, east_apply, M.rot_four, M.flip_flip]
  have fr : M.flip (M.rot (M.pos h (j + 1) s)) =
      M.rot (M.rot (M.rot (M.pos h (j + 1) (s + 1)))) := by
    simp only [pos_succ_right, north_apply, M.rot_four]
  have fl : M.flip (M.rot (M.rot (M.rot (M.pos h j (s + 1))))) = M.rot (M.pos h j s) := by
    simp only [pos_succ_right, north_apply, M.rot_four, M.flip_flip]
  have c0 : ¬ Λ.inside (M.pos h 0 0) :=
    hcorner 0 0 (Or.inl rfl) (Or.inl rfl) _ (M.atVertex_refl _)
  have cT : ¬ Λ.inside (M.pos h 0 (n - 1)) := by
    rw [← (Λ.inside_cell hR hL (by omega : n - 1 < n)).2.2, Nat.sub_add_cancel hn]
    exact hcorner 0 n (Or.inl rfl) (Or.inr rfl) _ (M.atVertex_refl _).rot.rot.rot
  have cR : ¬ Λ.inside (M.pos h (L - 1) 0) := by
    rw [← (Λ.inside_cell hR (by omega : L - 1 < L) hn).1, Nat.sub_add_cancel hL]
    exact hcorner L 0 (Or.inr rfl) (Or.inl rfl) _ (M.atVertex_refl _).rot
  rcases hcase with rfl | rfl | rfl | rfl <;>
    rcases hq with ⟨hin, -, hc, h0⟩ | ⟨hx, hc, h1⟩ <;>
    simp only [M.colour_rot, colour_pos, Bool.not_not] at hc
  · -- bottom side
    rw [fb, hDdef, (hR.indicator_pos (a := j + 1) (b := s) hj hs.le).2.2.1] at h0
    obtain rfl : s = 0 := by split_ifs at h0 <;> omega
    exact Or.inr ⟨by rw [hc, Bool.not_not], Λ.hasCrossLine_of_inside hR hn hj c0 hin⟩
  · rw [fb, hDdef, (hR.indicator_pos (a := j + 1) (b := s) hj hs.le).2.2.1] at h1
    obtain hs0 : 0 < s := by split_ifs at h1 <;> omega
    exact Or.inl ⟨hc.symm, Λ.hasLine_of_extra hR hj.le hs0 hs hx⟩
  · -- right side
    rw [fr, hDdef, (hR.indicator_pos (a := j + 1) (b := s + 1) hj hs).2.2.2] at h0
    obtain hj0 : j + 1 = L := by split_ifs at h0 <;> omega
    refine Or.inl ⟨?_, ?_⟩
    · revert hc; cases e <;> cases M.colour h <;> simp
    · rw [cr] at hin
      obtain rfl : j = L - 1 := by omega
      exact Λ.hasLine_of_inside hR hj hs cR hin
  · rw [fr, hDdef, (hR.indicator_pos (a := j + 1) (b := s + 1) hj hs).2.2.2] at h1
    obtain hj0 : j + 1 < L := by split_ifs at h1 <;> omega
    exact Or.inr ⟨hc.symm, Λ.hasCrossLine_of_extra j.succ_pos hj0 hx⟩
  · -- top side
    rw [ft, hDdef, (hR.indicator_pos (a := j) (b := s + 1) hj.le hs).1] at h0
    obtain hs0 : s + 1 = n := by split_ifs at h0 <;> omega
    refine Or.inr ⟨by rw [hc, Bool.not_not], ?_⟩
    rw [ct] at hin
    obtain rfl : s = n - 1 := by omega
    exact Λ.hasCrossLine_of_inside hR hs hj cT hin
  · rw [ft, hDdef, (hR.indicator_pos (a := j) (b := s + 1) hj.le hs).1] at h1
    obtain hs0 : s + 1 < n := by split_ifs at h1 <;> omega
    refine Or.inl ⟨hc.symm, Λ.hasLine_of_extra hR hj.le s.succ_pos hs0 ?_⟩
    rw [← ft, Λ.extra_flip]
    exact hx
  · -- left side
    rw [fl, hDdef, (hR.indicator_pos (a := j) (b := s) hj.le hs.le).2.1] at h0
    obtain rfl : j = 0 := by split_ifs at h0 <;> omega
    refine Or.inl ⟨?_, ?_⟩
    · revert hc; cases e <;> cases M.colour h <;> simp
    · rw [cl] at hin
      exact Λ.hasLine_of_inside hR hj hs c0 hin
  · rw [fl, hDdef, (hR.indicator_pos (a := j) (b := s) hj.le hs.le).2.1] at h1
    obtain hj0 : 0 < j := by split_ifs at h1 <;> omega
    refine Or.inr ⟨hc.symm, Λ.hasCrossLine_of_extra (s := s) hj0 hj ?_⟩
    rw [← fl, Λ.extra_flip]
    exact hx

/-- The indicator of a rectangle with corners outside is not obstructed for both copies. -/
theorem not_isObstruction_both
    (hcorner : ∀ a b, (a = 0 ∨ a = L) → (b = 0 ∨ b = n) →
      ∀ k, M.AtVertex (M.pos h a b) k → ¬ Λ.inside k)
    (hextra : ∀ k, Λ.extra k → M.indicator h L n (M.flip k) = M.indicator h L n k)
    (hP : ∀ k, marked k → M.indicator h L n k = 0) :
    (∀ k, ¬ Λ.IsObstruction (M.indicator h L n) false k) ∨
      ∀ k, ¬ Λ.IsObstruction (M.indicator h L n) true k := by
  by_contra hboth
  simp only [not_or, not_forall, not_not] at hboth
  obtain ⟨⟨k, hk⟩, k', hk'⟩ := hboth
  obtain ⟨⟨s, -, hs, hl⟩, j, -, hj, hv⟩ : Λ.HasLine h L n ∧ Λ.HasCrossLine h L n := by
    rcases Λ.line_of_isObstruction hR hcorner hextra hk with ⟨e₁, a⟩ | ⟨e₁, a⟩ <;>
      rcases Λ.line_of_isObstruction hR hcorner hextra hk' with ⟨e₂, b⟩ | ⟨e₂, b⟩
    exacts [by simp [← e₁] at e₂, ⟨a, b⟩, ⟨b, a⟩, by simp [← e₁] at e₂]
  have h1 := (hR.indicator_pos hj.le hs.le).1
  rw [if_pos ⟨hj, hs⟩, hP _ (Λ.marked_of_crossing _ (hl j hj.le) (hv s hs.le))] at h1
  exact absurd h1 (by norm_num)

end Rectangle

/-- The subsurface and its lines lift to a double cover. -/
def doubleCover (c : H → ZMod 2) (hc : ∀ k, c (M.flip k) = c k) :
    SurfaceLayout (M.doubleCover c hc) fun a => marked a.1 where
  inside a := Λ.inside a.1
  extra a := Λ.extra a.1
  inside_next a := Λ.inside_next a.1
  extra_east a := Λ.extra_east a.1
  extra_rot_rot a := Λ.extra_rot_rot a.1
  extra_of_border a := Λ.extra_of_border a.1
  marked_of_crossing a := Λ.marked_of_crossing a.1

variable {x y : H → Prop} {D : H → ℤ}

open Classical in
/-- **A domain of index one goes to one copy.**  Let a non-negative domain of index one of a nice
dart map have no jump along the added lines and no corner inside.  Then all its coefficients
inside form a part for one of the two copies. -/
theorem isPart_restrict_of_indexSum_eq_four [Fintype H]
    (hN : IsNiceDomain M marked x y D) (h4 : indexSum M x y D = 4)
    (hout : ∀ k, ¬ (x k ↔ y k) → ¬ Λ.inside k)
    (hextra : ∀ k, Λ.extra k → D (M.flip k) = D k) :
    Λ.IsPart false (Λ.restrict D) ∨ Λ.IsPart true (Λ.restrict D) := by
  refine Or.imp (Λ.isPart_restrict hN.faceConstant hN.zero_of_marked)
    (Λ.isPart_restrict hN.faceConstant hN.zero_of_marked) ?_
  rcases (hN.rectangle_or_bigon h4).2 with
    ⟨h, L, n, -, -, hR, rfl, hcor, -⟩ | ⟨h, hC, -, c, hc, L, n, hR, hind, hsym, hcor, -, -⟩
  · exact Λ.not_isObstruction_both hR
      (fun a b ha hb k hk => hout k ((hcor k).2 ⟨a, b, ha, hb, hk⟩)) hextra hN.zero_of_marked
  · set N := M.doubleCover c hc with hNdef
    set Ω := Λ.doubleCover c hc
    have down : ∀ p q : H × ZMod 2, N.AtVertex p q → M.AtVertex p.1 q.1 := by
      rintro p q (rfl | rfl | rfl | rfl) <;> simp [AtVertex, hNdef, doubleCover_rot]
    have hLC : ¬ (x (M.pos h L 0) ↔ y (M.pos h L 0)) :=
      (hcor _).2 (Or.inr (M.atVertex_refl _))
    have h0n : (N.pos (h, 0) 0 n).1 = M.rot (M.rot (M.pos h L 0)) := by
      have e := congrArg Prod.fst (hsym L le_rfl 0 (Nat.zero_le _))
      rw [fst_doubleCover_pos, doubleCover_rot, doubleCover_rot, Nat.sub_self, Nat.sub_zero]
        at e
      dsimp only at e
      rw [e, M.rot_four]
    have hLn : (N.pos (h, 0) L n).1 = M.rot (M.rot h) := by
      have e := congrArg Prod.fst (hsym 0 (Nat.zero_le _) 0 (Nat.zero_le _))
      rw [fst_doubleCover_pos, doubleCover_rot, doubleCover_rot, Nat.sub_zero, Nat.sub_zero,
        pos_zero] at e
      dsimp only at e
      exact (congrArg (fun q => M.rot (M.rot q)) e).trans (M.rot_four _) |>.symm
    have hcorner : ∀ a b, (a = 0 ∨ a = L) → (b = 0 ∨ b = n) →
        ∀ k, N.AtVertex (N.pos (h, 0) a b) k → ¬ Ω.inside k := by
      intro a b ha hb k hk
      refine hout k.1 (((down _ _ hk).iff (P := fun q => ¬ (x q ↔ y q)) hN.corner_rot).2 ?_)
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rw [pos_zero]; exact hC
      · rw [h0n, hN.corner_rot, hN.corner_rot]; exact hLC
      · rw [fst_doubleCover_pos]; exact hLC
      · rw [hLn, hN.corner_rot, hN.corner_rot]; exact hC
    have hflip : ∀ a : H × ZMod 2, (N.flip a).1 = M.flip a.1 := fun _ => rfl
    have lift : ∀ e k, Λ.IsObstruction D e k →
        Ω.IsObstruction (N.indicator (h, 0) L n) e (k, 0) := fun e k hk => by
      unfold IsObstruction
      rw [← hind, ← hind]
      exact hk
    refine (Ω.not_isObstruction_both hR hcorner (fun k hk => ?_) fun k hk => ?_).imp
      (fun hno k hk => hno _ (lift _ _ hk)) fun hno k hk => hno _ (lift _ _ hk)
    · rw [← hind, ← hind]; exact hextra k.1 hk
    · rw [← hind]; exact hN.zero_of_marked k.1 hk

/-- Two lifts of one domain agree. -/
theorem IsSplit.eq {g g' : H → ℤ} (hN : IsNiceDomain M marked x y D)
    (hg : Λ.IsSplit D g) (hg' : Λ.IsSplit D g') : g = g' := by
  have hz : ∀ k, Λ.inside k → ¬ Λ.inside (M.flip k) → g k = g' k := fun k h1 h2 => by
    cases hk : M.colour k
    · rw [hg.1.free k h1 h2 hk, hg'.1.free k h1 h2 hk]
    · have a := hg.2.free k h1 h2 hk
      have b := hg'.2.free k h1 h2 hk
      simp only [Pi.sub_apply] at a b
      omega
  have hsub : g - g' = 0 := by
    refine hN.eq_zero_of_no_jump false _ (fun k => ?_) (fun k hk => ?_) fun k hk => ?_
    · simp [hg.1.faceConstant k, hg'.1.faceConstant k]
    · simp [hg.1.eq_zero_of_marked k hk, hg'.1.eq_zero_of_marked k hk]
    by_cases h1 : Λ.inside k <;> by_cases h2 : Λ.inside (M.flip k) <;> simp only [Pi.sub_apply]
    · have a := hg.2.no_jump k h1 h2 (by simpa using hk)
      have b := hg'.2.no_jump k h1 h2 (by simpa using hk)
      simp only [Pi.sub_apply] at a b
      omega
    · rw [hz k h1 h2, hg.1.eq_zero_of_not_inside _ h2, hg'.1.eq_zero_of_not_inside _ h2]
      omega
    · have hk2 := hz (M.flip k) h2 (by rwa [M.flip_flip])
      rw [hk2, hg.1.eq_zero_of_not_inside _ h1, hg'.1.eq_zero_of_not_inside _ h1]
      omega
    · rw [hg.1.eq_zero_of_not_inside _ h1, hg'.1.eq_zero_of_not_inside _ h1,
        hg.1.eq_zero_of_not_inside _ h2, hg'.1.eq_zero_of_not_inside _ h2]
  exact sub_eq_zero.1 hsub

open Classical in
/-- **The lift of a domain of index one.**  A non-negative domain of index one of a nice dart map,
without jump along the added lines and without corner inside, has exactly one lift to the two
copies; its two parts are non-negative. -/
theorem existsUnique_isSplit [Fintype H] (hN : IsNiceDomain M marked x y D)
    (h4 : indexSum M x y D = 4) (hout : ∀ k, ¬ (x k ↔ y k) → ¬ Λ.inside k)
    (hextra : ∀ k, Λ.extra k → D (M.flip k) = D k) :
    (∃! g, Λ.IsSplit D g) ∧
      ∀ g, Λ.IsSplit D g → ∀ k, 0 ≤ g k ∧ g k ≤ Λ.restrict D k := by
  obtain ⟨g, hg, hg0⟩ : ∃ g, Λ.IsSplit D g ∧ ∀ k, 0 ≤ g k ∧ g k ≤ Λ.restrict D k := by
    have hr : ∀ k, 0 ≤ Λ.restrict D k := fun k => by
      unfold restrict; split_ifs <;> simp [hN.nonneg k]
    rcases Λ.isPart_restrict_of_indexSum_eq_four hN h4 hout hextra with hA | hB
    · exact ⟨_, ⟨hA, by rw [sub_self]; exact Λ.isPart_zero true⟩, fun k => ⟨hr k, le_rfl⟩⟩
    · exact ⟨0, ⟨Λ.isPart_zero false, by rw [sub_zero]; exact hB⟩, fun k => ⟨le_rfl, hr k⟩⟩
  exact ⟨⟨g, hg, fun g' hg' => hg'.eq Λ hN hg⟩, fun g' hg' => hg'.eq Λ hN hg ▸ hg0⟩

end SurfaceLayout

end Sutured
