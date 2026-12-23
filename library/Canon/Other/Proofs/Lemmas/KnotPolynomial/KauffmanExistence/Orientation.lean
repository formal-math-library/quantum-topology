import Canon.Other.Proofs.Lemmas.Combinatorics.MatchingColouring
import Canon.Other.Proofs.Lemmas.Knot.ResolutionSum
import Mathlib.Data.Bool.Basic

/-!
# Orientations of resolved diagrams

A resolution chooses at each crossing a smoothing or straight passage. An orientation of its
circles colours the slots so that every edge and every passage has one end of each colour; at a
straight crossing it then has a sign and singles out the oriented smoothing. When a circle crosses
itself the oriented smoothing cuts it in two, and otherwise both smoothings join two circles.
-/

namespace Canon

namespace UnorientedDiagram

variable (D : UnorientedDiagram)

/-- The circles of a resolution, as classes of slots. -/
abbrev resolveSetoid (π : Fin D.numCrossings → Fin 3) : Setoid (Fin D.numCrossings × Fin 4) :=
  generatedSetoid D.edge (D.resolve π)

/-- Every edge and every passage has one end of each colour. -/
def IsOrientation (π : Fin D.numCrossings → Fin 3) (col : Fin D.numCrossings × Fin 4 → Bool) :
    Prop :=
  ∀ x, col (D.edge x) = !col x ∧ col (D.resolve π x) = !col x

/-- Every resolution has an orientation. -/
theorem exists_isOrientation (π : Fin D.numCrossings → Fin 3) : ∃ col, D.IsOrientation π col :=
  Function.Involutive.exists_twoColouring D.edge_edge D.edge_ne (D.resolve_involutive π)
    (D.resolve_ne π)

/-- The smoothing at `c` that keeps the colours apart. -/
def orientedPairing (col : Fin D.numCrossings × Fin 4 → Bool) (c : Fin D.numCrossings) : Fin 3 :=
  if col (c, 0) = col (c, 1) then 1 else 0

/-- The oriented smoothing is a smoothing and not a straight passage. -/
theorem orientedPairing_ne_two (col : Fin D.numCrossings × Fin 4 → Bool)
    (c : Fin D.numCrossings) : D.orientedPairing col c ≠ 2 := by
  unfold orientedPairing; split <;> decide

/-- The sign of a crossing, the slots `1` and `3` being the lower ones where `o` holds. -/
def crossingSign (col : Fin D.numCrossings × Fin 4 → Bool) (o : Fin D.numCrossings → Bool)
    (c : Fin D.numCrossings) : ℤ :=
  if (col (c, 0) ^^ col (c, 1)) ^^ o c then 1 else -1

/-- The sign of a crossing read off from its oriented smoothing. -/
theorem crossingSign_eq_orientedPairing (col : Fin D.numCrossings × Fin 4 → Bool)
    (o : Fin D.numCrossings → Bool) (c : Fin D.numCrossings) :
    D.crossingSign col o c =
      if decide (D.orientedPairing col c = 0) ^^ o c then 1 else -1 := by
  unfold crossingSign orientedPairing
  cases col (c, 0) <;> cases col (c, 1) <;> simp

/-- Switching a crossing changes its sign. -/
theorem crossingSign_not (col : Fin D.numCrossings × Fin 4 → Bool)
    {o o' : Fin D.numCrossings → Bool}
    {c : Fin D.numCrossings} (h : o' c = !o c) :
    D.crossingSign col o' c = -D.crossingSign col o c := by
  unfold crossingSign
  rw [h]
  cases col (c, 0) <;> cases col (c, 1) <;> cases o c <;> simp

variable {D} {π : Fin D.numCrossings → Fin 3} {col : Fin D.numCrossings × Fin 4 → Bool}
  {c : Fin D.numCrossings}

namespace IsOrientation

/-- The two ends of an edge have opposite colours. -/
theorem edge (h : D.IsOrientation π col) (x : Fin D.numCrossings × Fin 4) :
    col (D.edge x) = !col x := (h x).1

/-- The two ends of a passage have opposite colours. -/
theorem resolve (h : D.IsOrientation π col) (x : Fin D.numCrossings × Fin 4) :
    col (D.resolve π x) = !col x := (h x).2

/-- Opposite slots of a straight crossing have opposite colours. -/
theorem opposite (h : D.IsOrientation π col) (hc : π c = 2) (s : Fin 4) :
    col (c, s + 2) = !col (c, s) := by
  have hs : pairing 2 s = s + 2 := by revert s; decide
  simpa [UnorientedDiagram.resolve, hc, hs] using h.resolve (c, s)

/-- An orientation stays one under a change at `c` whose pairs it keeps apart. -/
theorem update (h : D.IsOrientation π col) {j : Fin 3}
    (hj : ∀ s, col (c, pairing j s) = !col (c, s)) :
    D.IsOrientation (Function.update π c j) col := by
  rintro ⟨d, s⟩
  refine ⟨h.edge _, ?_⟩
  by_cases hd : d = c
  · subst hd; simpa [UnorientedDiagram.resolve] using hj s
  · simpa [UnorientedDiagram.resolve, hd] using h.resolve (d, s)

/-- An orientation orients the oriented smoothing of a straight crossing. -/
theorem update_oriented (h : D.IsOrientation π col) (hc : π c = 2) :
    D.IsOrientation (Function.update π c (D.orientedPairing col c)) col := by
  refine h.update fun s => ?_
  have h2 := h.opposite hc 0
  have h3 := h.opposite hc 1
  rw [show (0 : Fin 4) + 2 = 2 from rfl] at h2
  rw [show (1 : Fin 4) + 2 = 3 from rfl] at h3
  have hdec : ∀ (a b : Bool) (s : Fin 4),
      ![a, b, !a, !b] (pairing (if a = b then 1 else 0) s) = !(![a, b, !a, !b] s) := by decide
  have hv : ∀ s, col (c, s) = ![col (c, 0), col (c, 1), !col (c, 0), !col (c, 1)] s := by
    intro s; fin_cases s <;> simp [h2, h3]
  rw [hv, hv s]
  exact hdec _ _ s

/-- Reversing circles gives an orientation. -/
theorem flip (h : D.IsOrientation π col) {p : Fin D.numCrossings × Fin 4 → Bool}
    (hp : ∀ x, p (D.edge x) = p x ∧ p (D.resolve π x) = p x) :
    D.IsOrientation π fun x => col x ^^ p x := fun x => by
  simp only [h.edge, h.resolve, (hp x).1, (hp x).2, Bool.not_bne, and_self]

/-- An arc outside `c` joins ends of opposite colours. -/
theorem colour_outside (h : D.IsOrientation π col) {s t : Fin 4} (hne : t ≠ s)
    (hst : D.outsideSetoid π c (c, s) (c, t)) : col (c, t) = !col (c, s) :=
  (D.isStopAt_outside π c).colour_exit (Prod.mk_right_injective c) D.edge_edge D.edge_ne
    (D.resolve_involutive π) (D.resolve_ne π) h.edge h.resolve hne hst

end IsOrientation

/-- Each end at `c` is joined outside `c` to at most one other end. -/
theorem outside_exit_unique {s t u : Fin 4} (ht : t ≠ s) (hu : u ≠ s)
    (hst : D.outsideSetoid π c (c, s) (c, t)) (hsu : D.outsideSetoid π c (c, s) (c, u)) : t = u :=
  ((D.isStopAt_outside π c).existsUnique_exit (Prod.mk_right_injective c) D.edge_edge D.edge_ne
    (D.resolve_involutive π) (D.resolve_ne π) s).unique ⟨ht, hst⟩ ⟨hu, hsu⟩

/-- At a straight crossing opposite slots lie on one circle. -/
theorem resolveSetoid_of_eq_two (hc : π c = 2) (s : Fin 4) :
    D.resolveSetoid π (c, s) (c, s + 2) := by
  have hs : pairing 2 s = s + 2 := by revert s; decide
  exact .rel _ _ (Or.inr (by simp [resolve, hc, hs]))

/-- A circle crosses itself at `c` exactly when the arcs outside pair the ends as a smoothing
does; this smoothing is then the oriented one. -/
theorem eq_orientedPairing_of_rel (h : D.IsOrientation π col) (hc : π c = 2) {i : Fin 3}
    (hi : ∀ s, D.outsideSetoid π c (c, s) (c, pairing i s))
    (hself : D.resolveSetoid π (c, 0) (c, 1)) : i = D.orientedPairing col c := by
  have hi2 : i ≠ 2 := by
    rintro rfl
    have hle : D.resolveSetoid π ≤ D.outsideSetoid π c := by
      have := D.le_of_outsideSetoid_le (π := π) (c := c) (j := 2) le_rfl hi
      rwa [← hc, Function.update_eq_self] at this
    exact absurd (outside_exit_unique (s := 0) (by decide) (by decide) (hle hself) (hi 0))
      (by decide)
  have hcol := h.colour_outside (pairing_ne i 0) (hi 0)
  have h13 := h.opposite hc 1
  rw [show (1 : Fin 4) + 2 = 3 from rfl] at h13
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [show pairing 0 0 = 1 from rfl] at hcol
    simp [orientedPairing, hcol]
  · rw [show pairing 1 0 = 3 from rfl, h13] at hcol
    simp [orientedPairing, Bool.not_inj hcol]

/-- At a crossing of a circle with itself the oriented smoothing cuts the circle in two, and the
other smoothing keeps the number of circles. -/
theorem resolveCircles_update_of_self (h : D.IsOrientation π col) (hc : π c = 2)
    (hself : D.resolveSetoid π (c, 0) (c, 1)) :
    D.resolveCircles (Function.update π c (D.orientedPairing col c)) = D.resolveCircles π + 1 ∧
      ∀ j, j ≠ 2 → j ≠ D.orientedPairing col c →
        D.resolveCircles (Function.update π c j) = D.resolveCircles π := by
  obtain ⟨i, hi, hm⟩ := D.exists_resolveCircles_update π c
  obtain rfl := eq_orientedPairing_of_rel h hc hi hself
  have h2 := hm 2 (D.orientedPairing_ne_two col c).symm
  rw [← hc, Function.update_eq_self] at h2
  refine ⟨h2.symm, fun j hj hj' => ?_⟩
  have := hm j hj'
  omega

/-- The oriented smoothing separates the two arcs at a crossing of a circle with itself. -/
theorem not_rel_update_orientedPairing (h : D.IsOrientation π col) (hc : π c = 2)
    (hself : D.resolveSetoid π (c, 0) (c, 1)) :
    ¬ D.resolveSetoid (Function.update π c (D.orientedPairing col c)) (c, 0) (c, 2) := by
  obtain ⟨i, hi, -⟩ := D.exists_resolveCircles_update π c
  obtain rfl := eq_orientedPairing_of_rel h hc hi hself
  intro e
  have := outside_exit_unique (s := 0) (by decide) (pairing_ne _ _)
    (D.le_of_outsideSetoid_le le_rfl hi e) (hi 0)
  revert this
  unfold orientedPairing
  split <;> decide

/-- Every orientation of a smoothing of a crossing of a circle with itself orients the oriented
smoothing. -/
theorem IsOrientation.update_orientedPairing (h : D.IsOrientation π col) (hc : π c = 2)
    (hself : D.resolveSetoid π (c, 0) (c, 1)) {j : Fin 3}
    {col' : Fin D.numCrossings × Fin 4 → Bool}
    (h' : D.IsOrientation (Function.update π c j) col') :
    D.IsOrientation (Function.update π c (D.orientedPairing col c)) col' := by
  obtain ⟨i, hi, -⟩ := D.exists_resolveCircles_update π c
  obtain rfl := eq_orientedPairing_of_rel h hc hi hself
  refine (Function.update_idem (f := π) (a := c) j _) ▸ h'.update fun s => ?_
  exact h'.colour_outside (pairing_ne _ s) (by rw [D.outsideSetoid_update]; exact hi s)

/-- The two smoothings of a crossing between two circles join them. -/
theorem resolveCircles_update_of_mixed (hc : π c = 2)
    (hmix : ¬ D.resolveSetoid π (c, 0) (c, 1)) {j : Fin 3} (hj : j ≠ 2) :
    D.resolveCircles (Function.update π c j) + 1 = D.resolveCircles π := by
  obtain ⟨i, hi, hm⟩ := D.exists_resolveCircles_update π c
  obtain rfl : i = 2 := by
    by_contra h2
    refine hmix ?_
    have hle : D.outsideSetoid π c ≤ D.resolveSetoid π := (D.isStopAt_outside π c).le
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact hle (hi 0)
    · exact .trans _ _ _ (hle (hi 0)) (resolveSetoid_of_eq_two hc 3)
  have h2 := hm j hj
  rwa [← hc, Function.update_eq_self] at h2

/-- When the two arcs of a smoothing at `c` lie on different circles, straight passage makes them
one circle that crosses itself at `c`, with that smoothing oriented for a suitable orientation. -/
theorem exists_isOrientation_update_two {i : Fin 3} (hi : i ≠ 2) (hc : π c = i)
    (hsep : ¬ D.resolveSetoid π (c, 0) (c, 2)) :
    D.resolveSetoid (Function.update π c 2) (c, 0) (c, 1) ∧
      ∃ col, D.IsOrientation (Function.update π c 2) col ∧ D.IsOrientation π col ∧
        D.orientedPairing col c = i := by
  obtain ⟨k, hk, -⟩ := D.exists_resolveCircles_update π c
  have hle : D.outsideSetoid π c ≤ D.resolveSetoid π := (D.isStopAt_outside π c).le
  obtain rfl : k = i := by
    by_contra hne
    refine hsep ?_
    have hr : ∀ s, D.resolveSetoid π (c, s) (c, pairing i s) := fun s =>
      .rel _ _ (Or.inr (by simp [resolve, hc]))
    have hk' : ∀ s, D.resolveSetoid π (c, s) (c, pairing k s) := fun s => hle (hk s)
    obtain ⟨rfl | rfl, rfl | rfl | rfl⟩ :
        (i = 0 ∨ i = 1) ∧ (k = 0 ∨ k = 1 ∨ k = 2) := by omega
    all_goals first
      | exact absurd rfl hne
      | exact hk' 0
      | exact .trans _ _ _ (hr 0) (hk' 1)
      | exact .trans _ _ _ (hk' 0) (hr 1)
  set π' := Function.update π c 2 with hπ'
  have hk' : ∀ s, D.outsideSetoid π' c (c, s) (c, pairing k s) := fun s => by
    rw [hπ', D.outsideSetoid_update]; exact hk s
  have hc' : π' c = 2 := Function.update_self ..
  have hself : D.resolveSetoid π' (c, 0) (c, 1) := by
    have h0 := (D.isStopAt_outside π' c).le (hk' 0)
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact h0
    · exact .trans _ _ _ h0 (resolveSetoid_of_eq_two hc' 3)
  obtain ⟨col, hcol⟩ := D.exists_isOrientation π'
  have heq := eq_orientedPairing_of_rel hcol hc' hk' hself
  refine ⟨hself, col, hcol, ?_, heq.symm⟩
  have := hcol.update (c := c) (j := π c) fun s => by
    rw [hc]; exact hcol.colour_outside (pairing_ne _ s) (hk' s)
  rwa [hπ', Function.update_idem, Function.update_eq_self] at this

end UnorientedDiagram

end Canon
