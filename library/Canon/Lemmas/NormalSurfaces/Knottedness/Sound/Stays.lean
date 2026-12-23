/-
A walk of the complex cut into stays between the crossings of the sheets.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Retract

/-!
# Stays

A walk in the lakes of the complex crosses the surface at the visits, the crossings of edges on
its boundary. Between two visits it stays in the open complex, and a cochain that crosses the
surface by given values reads the walk as the values of these stays with the crossing values
between them.

## Main definitions

* `PatternedComplex.Sheets.IsVisit`, `PatternedComplex.Sheets.stays`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Sheets

open Equiv

variable {C : PatternedComplex} (S : C.Sheets)

/-- The dart is on an edge of the boundary of the surface, from outside. -/
noncomputable abbrev IsVisit (d : Fin C.size) : Bool :=
  S.mem (S.openMate d)

/-- The first stay of a walk, and the crossings of the surface, each with the stay after it. -/
noncomputable def stays : List (Fin C.size) → S.unglue.Pi × List (Fin C.size × S.unglue.Pi)
  | [] => (1, [])
  | d :: r =>
    if S.IsVisit d then
      (S.unglue.crossing S.unglue.piCochain.corner d, (S.openMate d,
        S.unglue.crossing S.unglue.piCochain.corner (C.glue (S.openMate d)) * (stays r).1) ::
          (stays r).2)
    else (S.unglue.crossing S.unglue.piCochain.corner d * (stays r).1, (stays r).2)

variable {S}

/-- A stay before the rest multiplies its first value. -/
theorem stays_append {s : List (Fin C.size)} (hs : ∀ e ∈ s, S.IsVisit e = false)
    (r : List (Fin C.size)) :
    S.stays (s ++ r) = (S.unglue.piValue s * (S.stays r).1, (S.stays r).2) := by
  induction s with
  | nil => simp [piValue]
  | cons d s ih =>
    rw [List.forall_mem_cons] at hs
    rw [List.cons_append, stays, if_neg (by simp [hs.1]), ih hs.2]
    refine Prod.ext ?_ rfl
    rw [show S.unglue.piValue (d :: s) = S.unglue.crossing S.unglue.piCochain.corner d *
      S.unglue.piValue s from walkValue_cons _ _ _, mul_assoc]

/-- The crossings listed by the stays are on the surface. -/
theorem mem_of_mem_stays {l : List (Fin C.size)} :
    ∀ x ∈ (S.stays l).2, S.mem x.1 = true := by
  induction l with
  | nil => simp [stays]
  | cons d r ih =>
    cases hd : S.IsVisit d
    · rw [stays, if_neg (by simp [hd])]
      exact ih
    · rw [stays, if_pos hd, List.forall_mem_cons]
      exact ⟨hd, ih⟩

/-- The value of a walk by a cochain that crosses the surface by given values. -/
theorem walkValue_eq_stays {H : Type*} [Group H] {of : S.unglue.Pi →* H} {g : Fin C.size → H}
    {c : C.Cochain H}
    (hc : ∀ d, C.kind d ≠ .glued → C.crossing c.corner d =
      of (S.unglue.crossing S.unglue.piCochain.corner d) *
        if S.mem (S.openMate d) then g (S.openMate d) *
          of (S.unglue.crossing S.unglue.piCochain.corner (C.glue (S.openMate d)))
        else 1)
    {l : List (Fin C.size)} (hl : ∀ d ∈ l, C.kind d ≠ .glued) :
    C.walkValue c.corner l =
      of (S.stays l).1 * ((S.stays l).2.map fun x => g x.1 * of x.2).prod := by
  induction l with
  | nil => simp [stays]
  | cons d r ih =>
    rw [List.forall_mem_cons] at hl
    rw [walkValue_cons, ih hl.2, hc d hl.1, stays]
    cases hd : S.mem (S.openMate d) <;> simp [IsVisit, hd, map_mul, mul_assoc]

/-- Without visits there is one stay. -/
theorem stays_of_no_visit {l : List (Fin C.size)} (hl : ∀ e ∈ l, S.IsVisit e = false) :
    S.stays l = (S.unglue.piValue l, []) := by
  have := stays_append hl []
  rw [List.append_nil] at this
  simpa [stays] using this

/-- The first crossing listed is at the first visit. -/
theorem exists_of_stays_cons {l : List (Fin C.size)} {x : Fin C.size × S.unglue.Pi}
    {q : List (Fin C.size × S.unglue.Pi)} (h : (S.stays l).2 = x :: q) :
    ∃ s b r, l = s ++ b :: r ∧ (∀ e ∈ s, S.IsVisit e = false) ∧ S.IsVisit b = true ∧
      x.1 = S.openMate b ∧
      (S.stays l).1 = S.unglue.piValue s * S.unglue.crossing S.unglue.piCochain.corner b := by
  induction l with
  | nil => simp [stays] at h
  | cons d r ih =>
    cases hd : S.IsVisit d
    · rw [stays, if_neg (by simp [hd])] at h
      obtain ⟨s, b, t, rfl, hs, hb, hx, -⟩ := ih h
      have hs' : ∀ e ∈ d :: s, S.IsVisit e = false := List.forall_mem_cons.2 ⟨hd, hs⟩
      refine ⟨d :: s, b, t, rfl, hs', hb, hx, ?_⟩
      rw [← List.cons_append, stays_append hs', stays, if_pos hb]
    · rw [stays, if_pos hd, List.cons_eq_cons] at h
      refine ⟨[], d, r, rfl, by simp, hd, by rw [← h.1], ?_⟩
      rw [stays, if_pos hd]
      simp [piValue]

/-- Two crossings listed one after the other are at neighbouring visits, and the value between them
is that of the stay. -/
theorem exists_of_stays_pair {l : List (Fin C.size)} {p q : List (Fin C.size × S.unglue.Pi)}
    {e e' : Fin C.size} {h k : S.unglue.Pi} (hl : (S.stays l).2 = p ++ (e, h) :: (e', k) :: q) :
    ∃ P a s b T, l = P ++ a :: s ++ b :: T ∧ S.IsVisit a = true ∧ S.IsVisit b = true ∧
      (∀ u ∈ s, S.IsVisit u = false) ∧ e = S.openMate a ∧ e' = S.openMate b ∧
      h = S.unglue.piValue (C.glue e :: s ++ [b]) := by
  induction l generalizing p with
  | nil => simp [stays] at hl
  | cons d r ih =>
    cases hd : S.IsVisit d
    · rw [stays, if_neg (by simp [hd])] at hl
      obtain ⟨P, a, s, b, T, rfl, hrest⟩ := ih hl
      exact ⟨d :: P, a, s, b, T, by simp, hrest⟩
    · rw [stays, if_pos hd] at hl
      cases p with
      | nil =>
        rw [List.nil_append, List.cons_eq_cons, Prod.mk.injEq] at hl
        obtain ⟨⟨rfl, rfl⟩, hq⟩ := hl
        obtain ⟨s, b, T, hr, hs, hb, he', hv⟩ := exists_of_stays_cons hq
        refine ⟨[], d, s, b, T, by simp [hr], hd, hb, hs, rfl, he', ?_⟩
        rw [hv]
        simp [piValue, walkValue_append]
      | cons z p =>
        rw [List.cons_append, List.cons_eq_cons] at hl
        obtain ⟨P, a, s, b, T, rfl, hrest⟩ := ih hl.2
        exact ⟨d :: P, a, s, b, T, by simp, hrest⟩

/-- Old paths of the complex are paths of the open complex. -/
theorem isPath_unglue {x y : Fin C.size} {l : List (Fin C.size)} (hl : ∀ d ∈ l, S.IsOld d)
    (h : C.IsPath x l y) : S.unglue.IsPath x l y := by
  induction l generalizing x with
  | nil => exact h
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨h₁, h₂⟩ := h
    refine ⟨h₁, ?_⟩
    change S.unglue.IsPath (S.openMate d) l y
    rw [← hl.1.boundaryMate_eq]
    exact ih hl.2 h₂

end NormalSurfaces.Knottedness.PatternedComplex.Sheets
