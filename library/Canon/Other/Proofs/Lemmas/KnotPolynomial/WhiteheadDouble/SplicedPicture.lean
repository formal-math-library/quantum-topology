import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.CableLines

/-!
# The cabled double with its turns in a box

The picture of a cabled doubled diagram in which the lower turns of the clasp fill a box: each top
end of the box enters the line of the clasp above it, the box's bottom ends continue into the
cable of the cut diagram, and the upper turns join the middle exits of the clasp.

## Main definitions

* `Canon.CutDiagram.splicedEdge`: the edges of the picture.
* `Canon.CutDiagram.splicedPoint`: where a point of the cable lies in it.
-/

noncomputable section

namespace Canon.CutDiagram

open WhiteheadDouble

variable (K : CutDiagram) {j : ℕ} (r : Fin 4)

/-- The side by which a cluster of lines enters its grid; `r` is the lower left one. -/
def entrySide (h : Fin 2) : Fin 4 := ![r, r + 1] h

/-- The side by which a cluster of lines leaves its grid. -/
def exitSide (h : Fin 2) : Fin 4 := ![r + 3, r + 2] h

/-- The first slot of a line of the clasp. -/
def entrySlot (g h : Fin 2) (p : Fin j) : K.DoublePoint j :=
  .inl (.inl (.inr (g, gridPos (entrySide r h) (p, ⟨0, p.pos⟩)), entrySide r h))

/-- The last slot of a line of the clasp. -/
def exitSlot (g h : Fin 2) (p : Fin j) : K.DoublePoint j :=
  .inl (.inl (.inr (g, gridPos (exitSide r h) (p.rev, ⟨0, p.pos⟩)), exitSide r h))

/-- A point of the cable in the picture: the upper ends of its box are exits of the clasp. -/
def splicedPoint : K.CablePoint (j + 0 + j) → K.DoublePoint j
  | .inl (.inl (x, s)) => .inl (.inl (.inl x, s))
  | .inl (.inr e) => e.elim
  | .inr (.inl u) => .inr (.inl u)
  | .inr (.inr u) => K.exitSlot r (boxEnd.symm u).1 (boxEnd.symm u).1 (boxEnd.symm u).2

/-- What follows the last slot of a line of the clasp. -/
def exitStep (g h : Fin 2) (p : Fin j) : K.DoublePoint j :=
  if h = g then K.splicedPoint r (K.cableStep _ (.inr (.inr (boxEnd (g, p)))))
  else K.exitSlot r g.rev h.rev p.rev

/-- The edges of the picture, as a map. -/
def splicedStep : K.DoublePoint j → K.DoublePoint j
  | .inl (.inl (.inl x, s)) => K.splicedPoint r (K.cableStep _ (.inl (.inl (x, s))))
  | .inl (.inl (.inr (g, ab), s)) =>
    let u := (gridPos s).symm ab
    if (u.2 : ℕ) = 0 then
      if s = r then .inr (.inr (clusterLine ((g, 0), u.1)))
      else if s = r + 1 then .inr (.inr (clusterLine ((g, 1), u.1)))
      else if s = r + 2 then K.exitStep r g 1 u.1.rev
      else K.exitStep r g 0 u.1.rev
    else .inl (.inl (.inr (g, gridPos s (u.1, ⟨(u.2 : ℕ) - 1, by omega⟩)), s + 2))
  | .inl (.inr e) => e.elim
  | .inr (.inl u) => K.splicedPoint r (K.cableStep _ (.inr (.inl u)))
  | .inr (.inr i) => K.entrySlot r (clusterLine.symm i).1.1 (clusterLine.symm i).1.2
      (clusterLine.symm i).2

/-- Top ends enter the lines of the clasp. -/
theorem splicedStep_line (g h : Fin 2) (p : Fin j) :
    K.splicedStep r (.inr (.inr (clusterLine ((g, h), p)))) = K.entrySlot r g h p := by
  simp [splicedStep]

/-- The first slot of a line follows its top end. -/
theorem splicedStep_entrySlot (g h : Fin 2) (p : Fin j) :
    K.splicedStep r (K.entrySlot r g h p) = .inr (.inr (clusterLine ((g, h), p))) := by
  have h1 : ∀ r : Fin 4, r + 1 ≠ r := by decide
  fin_cases h <;> simp [splicedStep, entrySlot, entrySide, h1]

/-- What follows the last slot of a line. -/
theorem splicedStep_exitSlot (g h : Fin 2) (p : Fin j) :
    K.splicedStep r (K.exitSlot r g h p) = K.exitStep r g h p := by
  obtain ⟨r32, r30, r31, r20, r21, -⟩ := BoxSum.slot_ne r
  fin_cases h <;> simp [splicedStep, exitSlot, exitSide, r32, r30, r31, r20, r21]

/-- Between points of the cable the edges are those of the cable. -/
theorem splicedStep_splicedPoint (z : K.CablePoint (j + 0 + j)) :
    K.splicedStep r (K.splicedPoint r z) = K.splicedPoint r (K.cableStep _ z) := by
  rcases z with (⟨x, s⟩ | e) | (u | u)
  · rfl
  · exact e.elim
  · rfl
  · show K.splicedStep r (K.exitSlot r _ _ _) = _
    rw [splicedStep_exitSlot, exitStep, if_pos rfl, Prod.mk.eta, Equiv.apply_symm_apply]

/-- An upper turn joins two exits. -/
theorem splicedStep_turn (g : Fin 2) (p : Fin j) :
    K.splicedStep r (K.exitSlot r g g.rev p) = K.exitSlot r g.rev g p.rev := by
  rw [splicedStep_exitSlot, exitStep, if_neg (by clear * -; revert g; decide), Fin.rev_rev]

/-- Along a line inside a grid. -/
theorem splicedStep_inner (g : Fin 2) (s : Fin 4) (p e e' : Fin j) (h : (e : ℕ) + 1 = e') :
    K.splicedStep r (.inl (.inl (.inr (g, gridPos s (p, e')), s))) =
      .inl (.inl (.inr (g, gridPos s (p, e)), s + 2)) := by
  simp only [splicedStep, Equiv.symm_apply_apply]
  rw [if_neg (by omega)]
  exact congrArg (fun t => (.inl (.inl (.inr (g, gridPos s (p, t)), s + 2)) : K.DoublePoint j))
    (Fin.ext (show (e' : ℕ) - 1 = e by omega))

/-- Along a line inside a grid, backwards. -/
theorem splicedStep_inner' (g : Fin 2) (s : Fin 4) (p e e' : Fin j) (h : (e : ℕ) + 1 = e') :
    K.splicedStep r (.inl (.inl (.inr (g, gridPos s (p, e)), s + 2))) =
      .inl (.inl (.inr (g, gridPos s (p, e')), s)) := by
  have h2 : s + 2 + 2 = s := by clear * -; revert s; decide
  have := K.splicedStep_inner r g (s + 2) p.rev e'.rev e.rev (by simp [Fin.val_rev]; omega)
  rwa [gridPos_add_two, gridPos_add_two, Fin.rev_rev, Fin.rev_rev, Fin.rev_rev, h2] at this

/-- The kinds of points of the picture. -/
theorem cases_doublePoint (z : K.DoublePoint j) :
    (∃ w, z = K.splicedPoint r w) ∨
      (∃ g h p, z = .inr (.inr (clusterLine ((g, h), p))) ∨ z = K.entrySlot r g h p) ∨
      (∃ g p, z = K.exitSlot r g g.rev p) ∨
      ∃ (g : Fin 2) (s : Fin 4) (p e e' : Fin j), (e : ℕ) + 1 = e' ∧
        z = .inl (.inl (.inr (g, gridPos s (p, e')), s)) := by
  rcases z with (⟨x | ⟨g, ab⟩, s⟩ | e) | (u | i)
  · exact .inl ⟨.inl (.inl (x, s)), rfl⟩
  · obtain ⟨⟨p, e⟩, rfl⟩ := (gridPos s).surjective ab
    by_cases he : (e : ℕ) = 0
    swap
    · exact .inr (.inr (.inr ⟨g, s, p, ⟨(e : ℕ) - 1, by omega⟩, e, by simp; omega, rfl⟩))
    have he' : e = ⟨0, p.pos⟩ := Fin.ext he
    subst he'
    have hexit : ∀ h, s = exitSide r h →
        (.inl (.inl (.inr (g, gridPos s (p, ⟨0, p.pos⟩)), s)) : K.DoublePoint j) =
          K.exitSlot r g h p.rev := fun h hs => by simp [exitSlot, hs]
    have hout : ∀ h, s = exitSide r h →
        (∃ w, (.inl (.inl (.inr (g, gridPos s (p, ⟨0, p.pos⟩)), s)) : K.DoublePoint j) =
            K.splicedPoint r w) ∨
          ∃ p', (.inl (.inl (.inr (g, gridPos s (p, ⟨0, p.pos⟩)), s)) : K.DoublePoint j) =
            K.exitSlot r g g.rev p' := fun h hs => by
      by_cases hg : h = g
      · subst hg
        exact .inl ⟨.inr (.inr (boxEnd (h, p.rev))), by simp [splicedPoint, hexit h hs]⟩
      · refine .inr ⟨p.rev, ?_⟩
        rw [hexit h hs, show h = g.rev by clear * - hg; revert h g; decide]
    rcases BoxSum.four_slots r s with e | e | e | e
    · exact .inr (.inl ⟨g, 0, p, .inr (by subst e; rfl)⟩)
    · exact .inr (.inl ⟨g, 1, p, .inr (by subst e; rfl)⟩)
    · rcases hout 1 e with h | ⟨p', h⟩
      exacts [.inl h, .inr (.inr (.inl ⟨g, p', h⟩))]
    · rcases hout 0 e with h | ⟨p', h⟩
      exacts [.inl h, .inr (.inr (.inl ⟨g, p', h⟩))]
  · exact e.elim
  · exact .inl ⟨.inr (.inl u), rfl⟩
  · obtain ⟨⟨⟨g, h⟩, p⟩, rfl⟩ := clusterLine.surjective i
    exact .inr (.inl ⟨g, h, p, .inl rfl⟩)

/-- The edges are an involution. -/
theorem splicedStep_involutive : Function.Involutive (K.splicedStep (j := j) r) := fun z => by
  rcases K.cases_doublePoint r z with
    ⟨w, rfl⟩ | ⟨g, h, p, rfl | rfl⟩ | ⟨g, p, rfl⟩ | ⟨g, s, p, e, e', he, rfl⟩
  · rw [splicedStep_splicedPoint, splicedStep_splicedPoint, cableStep_involutive]
  · rw [splicedStep_line, splicedStep_entrySlot]
  · rw [splicedStep_entrySlot, splicedStep_line]
  · rw [splicedStep_turn]
    have := K.splicedStep_turn r g.rev p.rev
    rwa [Fin.rev_rev, Fin.rev_rev] at this
  · rw [K.splicedStep_inner r g s p e e' he, K.splicedStep_inner' r g s p e e' he]

/-- Different points of the cable lie at different points of the picture. -/
theorem splicedPoint_injective : Function.Injective (K.splicedPoint (j := j) r) := by
  rintro ((⟨x, s⟩ | e) | (u | u)) ((⟨x', s'⟩ | e') | (u' | u')) h <;>
    first
    | exact e.elim
    | exact e'.elim
    | (simp [splicedPoint, exitSlot] at h <;> simp [h]; done)
    | skip
  simp only [splicedPoint, exitSlot, Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq] at h
  obtain ⟨⟨hg, hp⟩, -⟩ := h
  rw [← hg] at hp
  have hp' := congrArg Prod.fst ((gridPos _).injective hp)
  exact congrArg (fun u => Sum.inr (Sum.inr u))
    (boxEnd.symm.injective (Prod.ext hg (Fin.rev_injective hp')))

/-- No edge is a loop at a point. -/
theorem splicedStep_ne (z : K.DoublePoint j) : K.splicedStep r z ≠ z := by
  rcases K.cases_doublePoint r z with
    ⟨w, rfl⟩ | ⟨g, h, p, rfl | rfl⟩ | ⟨g, p, rfl⟩ | ⟨g, s, p, e, e', he, rfl⟩
  · rw [splicedStep_splicedPoint]
    exact fun h => K.cableStep_ne w (K.splicedPoint_injective r h)
  · simp [splicedStep_line, entrySlot]
  · rw [splicedStep_entrySlot, entrySlot]
    simp
  · rw [splicedStep_turn]
    intro h
    simp only [exitSlot, Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq] at h
    have hg := h.1.1
    revert hg
    clear * -
    revert g
    decide
  · rw [K.splicedStep_inner r g s p e e' he]
    simp

/-- The edges of the picture. -/
def splicedEdge (j : ℕ) : Equiv.Perm (K.DoublePoint j) :=
  (K.splicedStep_involutive r).toPerm

@[simp]
theorem splicedEdge_apply (z : K.DoublePoint j) : K.splicedEdge r j z = K.splicedStep r z := rfl

end Canon.CutDiagram

end
