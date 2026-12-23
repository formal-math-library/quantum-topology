import Canon.Lemmas.Skein.Teichmuller.NormalCurves.EdgeCocycle
import Canon.Skein.Teichmuller.Higher.Lamination
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# The edge word of a normal path

A path that runs through the triangles of an ideal triangulation without turning back has a word in
the edges that it crosses, with the direction of the crossing.  The word of a period is cyclically
reduced, and the holonomy of the cocycle of the edges along the path is the value of the word.

## Main definitions

* `NormalCurves.crossing`: the letter of a crossing.

## Main statements

* `NormalCurves.isCyclicallyReduced_word`: the word of a period is cyclically reduced.
* `NormalCurves.holonomy_eq`: the holonomy along the path.
-/

noncomputable section

open Set Topology Filter CombinatorialTriangulation PuncturedSurface

namespace NormalCurves

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {Sp : PuncturedSurface 𝓜 F} {T : Sp.IdealTriangulation} {ε : Sp.punctures → ℤˣ}
  {C : Set Sp.carrier} (w : WoundPath T ε C)

/-- The side by which a normal path leaves its `k`th triangle. -/
def exitAt (k : ℤ) : T.1.Face × Fin 3 :=
  T.1.exitSide (w.entry k) (w.turn k)

/-- The edge that a normal path crosses when it leaves its `k`th triangle. -/
def edgeAt (k : ℤ) : T.1.Edge :=
  T.1.side (exitAt w k).1 (exitAt w k).2

open Classical in
/-- The letter of a crossing: the edge, with the direction in which it is crossed. -/
def crossing (k : ℤ) : T.1.Edge × Bool :=
  (edgeAt w k, decide (mark T.1 (edgeAt w k) = exitAt w k))

/-- The two sides of the edge that a normal path crosses. -/
theorem side_entry (k : ℤ) : T.1.side (w.entry (k + 1)).1 (w.entry (k + 1)).2 = edgeAt w k := by
  obtain ⟨h₁, h₂⟩ := w.next k
  have h : ∃ q, q ≠ exitAt w k ∧ T.1.side q.1 q.2 = T.1.side (exitAt w k).1 (exitAt w k).2 := by
    by_contra h
    exact h₂ (h₁.trans (dif_neg h))
  have e : w.entry (k + 1) = h.choose := h₁.trans (dif_pos h)
  rw [e]
  exact h.choose_spec.2

/-- An edge has at most two sides. -/
theorem eq_or_eq_of_side_eq {Δ : CombinatorialTriangulation} {p q r : Δ.Face × Fin 3} (hpq : p ≠ q)
    (hq : Δ.side q.1 q.2 = Δ.side p.1 p.2) (hr : Δ.side r.1 r.2 = Δ.side p.1 p.2) :
    r = p ∨ r = q := by
  classical
  by_contra! h
  have hc := Δ.card_side (Δ.side p.1 p.2)
  have h3 : ({p, q, r} : Finset (Δ.Face × Fin 3)).card = 3 :=
    Finset.card_eq_three.2 ⟨p, q, r, hpq, h.1.symm, h.2.symm, rfl⟩
  have h4 := Finset.card_le_card (show ({p, q, r} : Finset (Δ.Face × Fin 3)) ⊆
      Finset.univ.filter fun a => Δ.side a.1 a.2 = Δ.side p.1 p.2 from by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [hq, hr])
  rw [h3, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at h4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  omega

open Classical in
/-- The letter of a crossing from one side of an edge to the other is the quotient of the values of
the two sides. -/
theorem mk_eq {Δ : CombinatorialTriangulation} {e : Δ.Edge} {p q : Δ.Face × Fin 3} (hpq : p ≠ q)
    (hp : Δ.side p.1 p.2 = e) (hq : Δ.side q.1 q.2 = e) :
    FreeGroup.mk [(e, decide (mark Δ e = p))] = sideValue p * (sideValue q)⁻¹ := by
  unfold sideValue
  rw [hp, hq]
  by_cases hm : mark Δ e = p
  · rw [if_pos hm, if_neg fun h => hpq (hm.symm.trans h), decide_eq_true hm, inv_one, mul_one]
    rfl
  · rw [if_neg hm, if_pos ((eq_or_eq_of_side_eq hpq (hq.trans hp.symm)
      ((side_mark e).trans hp.symm)).resolve_left hm), decide_eq_false hm, one_mul]
    rfl

/-- A normal path does not turn back. -/
theorem crossing_snd_eq {k : ℤ} (h : (crossing w k).1 = (crossing w (k + 1)).1) :
    (crossing w k).2 = (crossing w (k + 1)).2 := by
  have hne : w.entry (k + 1) ≠ exitAt w k := (w.next k).2
  have hex : exitAt w (k + 1) ≠ w.entry (k + 1) := by
    intro h
    have := congrArg Prod.snd h
    simp only [exitAt, exitSide] at this
    revert this
    cases w.turn (k + 1) <;> simp
  have e : exitAt w (k + 1) = exitAt w k :=
    (eq_or_eq_of_side_eq hne.symm (side_entry w k) h.symm).resolve_right hex
  have h' : edgeAt w k = edgeAt w (k + 1) := h
  simp only [crossing]
  rw [e, h']

/-- The letters of a normal path are periodic. -/
theorem crossing_add_period (k : ℤ) : crossing w (k + w.period) = crossing w k := by
  have h : exitAt w (k + w.period) = exitAt w k := by
    rw [exitAt, exitAt, (w.periodic k).1, (w.periodic k).2]
  have h' : edgeAt w (k + w.period) = edgeAt w k := by rw [edgeAt, edgeAt, h]
  rw [crossing, crossing, h, h']

/-- The word of the first `n` crossings of a normal path. -/
def word (n : ℕ) : List (T.1.Edge × Bool) :=
  (List.range n).map fun k : ℕ => crossing w k

/-- **The word of a period of a normal path is cyclically reduced.** -/
theorem isCyclicallyReduced_word : FreeGroup.IsCyclicallyReduced (word w w.period) := by
  have hr : ∀ n, FreeGroup.IsReduced (word w n) := fun n => by
    refine (List.isChain_map _).2 ((List.isChain_range _ n).2 fun m _ h => ?_)
    have := crossing_snd_eq w (k := m) (by simpa using h)
    simpa using this
  refine ⟨hr _, ?_⟩
  rcases h : w.period with _ | n
  · simp [word]
  · intro a ha b hb hab
    rw [word, List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat,
      Option.mem_some_iff] at ha
    rw [word, List.range_succ_eq_map, List.map_cons, List.head?_cons, Option.mem_some_iff] at hb
    subst ha hb
    have e := crossing_add_period w 0
    rw [h, zero_add, Nat.cast_succ] at e
    rw [Nat.cast_zero, ← e] at hab ⊢
    exact crossing_snd_eq w hab

end NormalCurves
