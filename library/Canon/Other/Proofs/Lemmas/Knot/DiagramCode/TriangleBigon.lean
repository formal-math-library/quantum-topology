import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.InsertBigon
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Triangle
import Canon.Other.Proofs.Lemmas.LinkHomology.Transport

/-!
# A third move as a partial resolution of a second one

Let a triangle be slid. Pushing the two strands that leave it at the ends of its upper side over
one another puts in a bigon of crossings `d`, `g`. If of `c` and `d` exactly the one named by the
parity of `u` gets the `B`-smoothing, what is left is the slid diagram: its circles in every state
are those of the enlarged diagram in the corresponding state.

## Main results

* `Canon.LinkDiagram.triangleBigon`: the enlarged diagram.
* `Canon.LinkDiagram.exists_triangleBigon`: its properties, in the form used for invariance under
  the third move.
-/

noncomputable section

namespace Canon

private theorem four_cases : ∀ w v : Fin 4, w = v ∨ w + 1 = v ∨ w + 2 = v ∨ w + 3 = v := by decide

namespace LinkDiagram

open UnorientedDiagram LinkHomology

variable {D D' : LinkDiagram}

/-- The slot shift at the near corner that keeps the directions of the strands. -/
def bigonTurn (u : Fin 4) : Fin 4 := if (u : ℕ) % 2 = 0 then u else u + 2

theorem bigonTurn_mod (u : Fin 4) : (bigonTurn u : ℕ) % 2 = (u : ℕ) % 2 := by
  revert u
  decide

private theorem isOutgoing_add_two (p : Bool) (v : Fin 4) :
    (![false, p, true, !p] : Fin 4 → Bool) (v + 2) =
      !((![false, p, true, !p] : Fin 4 → Bool) v) := by
  revert p v
  decide

variable {a b c : Fin D.numCrossings} {s t u : Fin 4}

theorem triangleBigon_ne (h : D.IsTriangle a b c s t u) :
    ((a, s + 1) : Fin D.numCrossings × Fin 4) ≠ (b, t + 3) := fun e => h.1 (congrArg Prod.fst e)

/-- The strands leaving at the ends of the upper side point as the lower strands at the third
corner. -/
theorem isOutgoing_triangle (h : D.IsTriangle a b c s t u) :
    D.isOutgoing (a, s + 1) = D.isOutgoing (c, u + 1) ∧
      D.isOutgoing (b, t + 3) = D.isOutgoing (c, u) := by
  have h1 : D.isOutgoing (D.edge (c, u + 1)) = !D.isOutgoing (c, u + 1) :=
    D.edge_outgoing (c, u + 1)
  have h2 : D.isOutgoing (D.edge (b, t + 1)) = !D.isOutgoing (b, t + 1) :=
    D.edge_outgoing (b, t + 1)
  rw [h.2.2.2.2.2.1] at h1
  rw [h.2.2.2.2.1] at h2
  have ea : s + 3 + 2 = s + 1 := ((by decide : ∀ v : Fin 4, v + 3 + 2 = v + 1) s)
  have eb : t + 1 + 2 = t + 3 := ((by decide : ∀ v : Fin 4, v + 1 + 2 = v + 3) t)
  constructor
  · rw [← ea]
    refine (isOutgoing_add_two (D.isPositive a) (s + 3)).trans ?_
    show (!D.isOutgoing (a, s + 3)) = _
    rw [h1, Bool.not_not]
  · rw [← eb]
    refine (isOutgoing_add_two (D.isPositive b) (t + 1)).trans ?_
    exact h2.symm

/-- The signs of the enlarged diagram: `g` like the third corner, `d` opposite. -/
def triangleBigonSign (D : LinkDiagram) (c : Fin D.numCrossings) (i : Fin (D.numCrossings + 2)) :
    Bool :=
  Fin.addCases D.isPositive (fun k => if k = 0 then !D.isPositive c else D.isPositive c) i

theorem triangleBigonSign_castAdd (D : LinkDiagram) (c i : Fin D.numCrossings) :
    D.triangleBigonSign c (i.castAdd 2) = D.isPositive i := by simp [triangleBigonSign]

theorem triangleBigonSign_nearCorner (D : LinkDiagram) (c : Fin D.numCrossings) :
    D.triangleBigonSign c D.toUnorientedDiagram.nearCorner = !D.isPositive c := by
  simp [triangleBigonSign, nearCorner]

/-- The diagram with a bigon put in beside the upper side of a triangle. -/
def triangleBigon (h : D.IsTriangle a b c s t u) : LinkDiagram where
  toUnorientedDiagram :=
    D.toUnorientedDiagram.insertBigon (a, s + 1) (b, t + 3) (bigonTurn u) u (triangleBigon_ne h)
  isPositive := D.triangleBigonSign c
  edge_outgoing := by
    obtain ⟨o₁, o₂⟩ := isOutgoing_triangle h
    let O : Fin (D.numCrossings + 2) × Fin 4 → Bool := fun x =>
      ![false, D.triangleBigonSign c x.1, true, !D.triangleBigonSign c x.1] x.2
    intro (x : Fin (D.numCrossings + 2) × Fin 4)
    show O (D.toUnorientedDiagram.bigonEdge (a, s + 1) (b, t + 3) (bigonTurn u) u x) = !O x
    have hold : ∀ y, O (D.toUnorientedDiagram.bigonSlot y) = D.isOutgoing y := fun y => by
      simp [O, triangleBigonSign, bigonSlot, isOutgoing]
    have hnear : ∀ v, O (D.toUnorientedDiagram.nearCorner, v) =
        ![false, !D.isPositive c, true, D.isPositive c] v := fun v => by
      simp [O, triangleBigonSign, nearCorner]
    have hfar : ∀ v, O (D.toUnorientedDiagram.farCorner, v) = D.isOutgoing (c, v) := fun v => by
      simp [O, triangleBigonSign, farCorner, isOutgoing]
    have turned : ∀ (p : Bool) (u : Fin 4),
        let o : Fin 4 → Bool := ![false, p, true, !p]
        let o' : Fin 4 → Bool := ![false, !p, true, p]
        o' (bigonTurn u) = o u ∧ o' (bigonTurn u + 1) = (!o (u + 1)) ∧
          o' (bigonTurn u + 2) = (!o u) ∧ o' (bigonTurn u + 3) = o (u + 1) := by decide
    obtain ⟨n₀, n₁, n₂, n₃⟩ := turned (D.isPositive c) u
    have hO : ∀ v, D.isOutgoing (c, v) =
        (![false, D.isPositive c, true, !D.isPositive c] : Fin 4 → Bool) v := fun _ => rfl
    have two := isOutgoing_add_two (D.isPositive c)
    have e13 : u + 1 + 2 = u + 3 := (by decide : ∀ v : Fin 4, v + 1 + 2 = v + 3) u
    have t0 : D.isOutgoing (c, u + 2) = !D.isOutgoing (c, u) := two u
    have t1 : D.isOutgoing (c, u + 3) = !D.isOutgoing (c, u + 1) := by rw [← e13]; exact two (u + 1)
    have out : ∀ y, D.isOutgoing (D.edge y) = !D.isOutgoing y := D.edge_outgoing
    rw [← hO] at n₀ n₁ n₂ n₃
    rcases bigon_cases x with ⟨y, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [bigonEdge_old]
      split_ifs with h₁ h₂ h₃ h₄
      · rw [h₁, hnear, hold, o₁, n₁]
      · rw [h₂, hnear, hold, o₂, n₂]
      · rw [h₃, hfar, hold, out, o₁, Bool.not_not]
      · rw [h₄, hfar, hold, out, o₂, Bool.not_not]
      · rw [hold, hold, out]
    · rcases four_cases (bigonTurn u) v with rfl | rfl | rfl | rfl
      · rw [bigonEdge_near₀, hfar, hnear, n₀, t0]
      · rw [bigonEdge_near₁, hold, hnear, n₁, o₁, Bool.not_not]
      · rw [bigonEdge_near₂, hold, hnear, n₂, o₂, Bool.not_not]
      · rw [bigonEdge_near₃, hfar, hnear, n₃, t1]
    · rcases four_cases u v with rfl | rfl | rfl | rfl
      · rw [bigonEdge_far₀]
        split_ifs with h'
        · rw [hfar, hfar, ← o₁, ← o₂, ← h', out]
        · rw [hold, hfar, out, o₂]
      · rw [bigonEdge_far₁]
        split_ifs with h'
        · rw [hfar, hfar, ← o₂, ← o₁, ← h', out]
        · rw [hold, hfar, out, o₁]
      · rw [bigonEdge_far₂, hnear, hfar, n₀, t0, Bool.not_not]
      · rw [bigonEdge_far₃, hnear, hfar, n₃, t1, Bool.not_not]

theorem triangleBigon_isPlanar (h : D.IsTriangle a b c s t u) (hD : D.IsPlanar) :
    (triangleBigon h).IsPlanar :=
  hD.insertBigon (bigonTurn u) u h.1 h.2.2.2.1 (triangleBigon_ne h)

theorem triangleBigon_isReidemeisterTwo (h : D.IsTriangle a b c s t u) :
    (triangleBigon h).IsReidemeisterTwo D :=
  ⟨D.toUnorientedDiagram.nearCorner, D.toUnorientedDiagram.farCorner, bigonTurn u, u + 2,
    Fin.castAdd 2,
    D.toUnorientedDiagram.insertBigon_isBigon _ _ _ _ (triangleBigon_ne h) (bigonTurn_mod u),
    D.toUnorientedDiagram.insertBigon_isErasure _ _ _ _ (triangleBigon_ne h),
    fun x => (triangleBigonSign_castAdd D c x).symm⟩

/-- The numbers of positive and of negative crossings each grow by one. -/
theorem triangleBigon_counts (h : D.IsTriangle a b c s t u) :
    (triangleBigon h).numPositive = D.numPositive + 1 ∧
      (triangleBigon h).numNegative = D.numNegative + 1 := by
  simp only [numPositive, numNegative, Finset.card_filter]
  show (∑ i : Fin (D.numCrossings + 2), if D.triangleBigonSign c i = true then 1 else 0) = _ ∧
    (∑ i : Fin (D.numCrossings + 2), if D.triangleBigonSign c i = false then 1 else 0) = _
  simp only [Fin.sum_univ_add, Fin.sum_univ_two, triangleBigonSign, Fin.addCases_left,
    Fin.addCases_right]
  constructor <;> cases D.isPositive c <;> simp

end LinkDiagram

namespace UnorientedDiagram

variable {D D' : UnorientedDiagram} (a b c : Fin D.numCrossings) (s t u : Fin 4)

/-- The crossing of the enlarged code at which a corner of the slid triangle lies. -/
def resolvedCrossing (x : Fin D.numCrossings) : Fin (D.numCrossings + 2) :=
  if x = c then D.farCorner else if x = a then b.castAdd 2 else if x = b then a.castAdd 2
  else x.castAdd 2

/-- The shift of the slots at that crossing. -/
def resolvedShift (x : Fin D.numCrossings) : Fin 4 :=
  if x = c then 0 else if x = a then t - s + 2 else if x = b then s - t + 2 else 0

/-- A slot of the slid diagram as a slot of the enlarged one. -/
def resolvedSlot (x : Fin D.numCrossings × Fin 4) : Fin (D.numCrossings + 2) × Fin 4 :=
  (resolvedCrossing a b c x.1, x.2 + resolvedShift a b c s t x.1)

/-- The slot of the slid diagram on the circle of a slot of the enlarged one. -/
def resolvedBack (w : Fin 4) (x : Fin (D.numCrossings + 2) × Fin 4) :
    Fin D.numCrossings × Fin 4 :=
  Fin.addCases
    (fun i => if i = c then ![(a, s + 3), (b, t + 1), (b, t + 1), (a, s + 3)] (x.2 - u)
      else if i = a then (b, x.2 + (t - s + 2))
      else if i = b then (a, x.2 + (s - t + 2)) else (i, x.2))
    (fun k => if k = 0 then ![(b, t + 3), (b, t + 3), (a, s + 1), (a, s + 1)] (x.2 - w)
      else (c, x.2)) x.1

/-- The slots at the ends of the two cut edges and of the two lower sides of the triangle. -/
def IsMovedSlot (y : Fin D.numCrossings × Fin 4) : Prop :=
  y = (a, s + 1) ∨ y = (b, t + 3) ∨ y = (a, s + 3) ∨ y = (c, u + 1) ∨ y = (b, t + 1) ∨ y = (c, u)

/-- The state of the enlarged code that corresponds to a state of the slid one: exactly one of
`c` and the near corner gets the `B`-smoothing. -/
def resolvedState (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (B : Finset (Fin D'.numCrossings)) : Finset (Fin (D.numCrossings + 2)) :=
  insert (if (u : ℕ) % 2 = 0 then c.castAdd 2 else D.nearCorner)
    (B.image fun i => resolvedCrossing a b c (e.symm i))

/-- The arcs of that state. -/
def resolvedPartner (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (B : Finset (Fin D'.numCrossings)) (x : Fin (D.numCrossings + 2) × Fin 4) :
    Fin (D.numCrossings + 2) × Fin 4 :=
  (x.1, if x.1 ∈ resolvedState a b c u e B then ![3, 2, 1, 0] x.2 else ![1, 0, 3, 2] x.2)

variable {a b c s t u}

private theorem slot_sums : ∀ s t : Fin 4, s + (t - s + 2) = t + 2 ∧
    s + 1 + (t - s + 2) = t + 3 ∧ s + 2 + (t - s + 2) = t ∧ s + 3 + (t - s + 2) = t + 1 := by
  decide

private theorem slot_undo : ∀ s t v : Fin 4, v + (t - s + 2) + (s - t + 2) = v := by decide

section Back

variable {w : Fin 4}

theorem resolvedBack_old (y : Fin D.numCrossings × Fin 4) :
    resolvedBack a b c s t u w (D.bigonSlot y) =
      if y.1 = c then ![(a, s + 3), (b, t + 1), (b, t + 1), (a, s + 3)] (y.2 - u)
      else if y.1 = a then (b, y.2 + (t - s + 2))
      else if y.1 = b then (a, y.2 + (s - t + 2)) else y := by
  simp [resolvedBack, bigonSlot]

theorem resolvedBack_near (v : Fin 4) : resolvedBack a b c s t u w (D.nearCorner, v) =
    ![(b, t + 3), (b, t + 3), (a, s + 1), (a, s + 1)] (v - w) := by
  simp [resolvedBack, nearCorner]

theorem resolvedBack_far (v : Fin 4) :
    resolvedBack a b c s t u w (D.farCorner, v) = (c, v) := by
  simp [resolvedBack, farCorner]

variable (h : D.IsTriangle a b c s t u)
include h

theorem resolvedSlot_a (v : Fin 4) :
    resolvedSlot a b c s t (a, v) = D.bigonSlot (b, v + (t - s + 2)) := by
  simp [resolvedSlot, resolvedCrossing, resolvedShift, bigonSlot, h.2.2.1.symm]

theorem resolvedSlot_b (v : Fin 4) :
    resolvedSlot a b c s t (b, v) = D.bigonSlot (a, v + (s - t + 2)) := by
  simp [resolvedSlot, resolvedCrossing, resolvedShift, bigonSlot, h.2.1, h.1.symm]

omit h in
theorem resolvedSlot_c (v : Fin 4) : resolvedSlot a b c s t (c, v) = (D.farCorner, v) := by
  simp [resolvedSlot, resolvedCrossing, resolvedShift]

theorem resolvedBack_resolvedSlot (x : Fin D.numCrossings × Fin 4) :
    resolvedBack a b c s t u w (resolvedSlot a b c s t x) = x := by
  obtain ⟨hab, hbc, hca, -⟩ := id h
  obtain ⟨i, v⟩ := x
  by_cases hi : i = c
  · subst i
    rw [resolvedSlot_c, resolvedBack_far]
  by_cases hia : i = a
  · subst i
    rw [resolvedSlot_a h, resolvedBack_old, if_neg hbc, if_neg hab.symm, if_pos rfl, slot_undo]
  by_cases hib : i = b
  · subst i
    rw [resolvedSlot_b h, resolvedBack_old, if_neg hca.symm, if_pos rfl, slot_undo]
  rw [show resolvedSlot a b c s t (i, v) = D.bigonSlot (i, v) by
      simp [resolvedSlot, resolvedCrossing, resolvedShift, bigonSlot, hi, hia, hib],
    resolvedBack_old, if_neg hi, if_neg hia, if_neg hib]

/-- Away from the moved slots the slot on the same circle is the slid one. -/
theorem resolvedBack_slide {y : Fin D.numCrossings × Fin 4} (hy : ¬ IsMovedSlot a b c s t u y) :
    resolvedBack a b c s t u w (D.bigonSlot y) = D.triangleSlide a b c s t u y := by
  obtain ⟨hab, hbc, hca, -⟩ := id h
  obtain ⟨e1, e2, e3, e4, -, -, -, e8, -, e10, -, -⟩ := D.triangleSlide_apply s t u hab hbc hca
  obtain ⟨i, v⟩ := y
  simp only [IsMovedSlot, not_or] at hy
  rw [resolvedBack_old]
  by_cases hi : i = c
  · subst i
    rw [if_pos rfl]
    rcases four_cases u v with rfl | rfl | rfl | rfl
    · exact absurd rfl hy.2.2.2.2.2
    · exact absurd rfl hy.2.2.2.1
    · rw [add_sub_cancel_left]; exact e8.symm
    · rw [add_sub_cancel_left]; exact e10.symm
  rw [if_neg hi]
  by_cases hia : i = a
  · subst i
    rw [if_pos rfl]
    rcases four_cases s v with rfl | rfl | rfl | rfl
    · rw [(slot_sums s t).1]; exact e1.symm
    · exact absurd rfl hy.1
    · rw [(slot_sums s t).2.2.1]; exact e2.symm
    · exact absurd rfl hy.2.2.1
  rw [if_neg hia]
  by_cases hib : i = b
  · subst i
    rw [if_pos rfl]
    rcases four_cases t v with rfl | rfl | rfl | rfl
    · rw [(slot_sums t s).1]; exact e3.symm
    · exact absurd rfl hy.2.2.2.2.1
    · rw [(slot_sums t s).2.2.1]; exact e4.symm
    · exact absurd rfl hy.2.1
  rw [if_neg hib]
  exact (triangleSlide_apply_of_ne s t u hia hib hi).symm

theorem resolvedBack_moved :
    resolvedBack a b c s t u w (D.bigonSlot (a, s + 3)) = (b, t + 1) ∧
    resolvedBack a b c s t u w (D.bigonSlot (a, s + 1)) = (b, t + 3) ∧
    resolvedBack a b c s t u w (D.bigonSlot (b, t + 1)) = (a, s + 3) ∧
    resolvedBack a b c s t u w (D.bigonSlot (b, t + 3)) = (a, s + 1) ∧
    resolvedBack a b c s t u w (D.bigonSlot (c, u)) = (a, s + 3) ∧
    resolvedBack a b c s t u w (D.bigonSlot (c, u + 1)) = (b, t + 1) := by
  obtain ⟨hab, hbc, hca, -⟩ := id h
  simp [resolvedBack_old, hab.symm, hbc, hca.symm, (slot_sums s t).2.1, (slot_sums s t).2.2.2,
    (slot_sums t s).2.1, (slot_sums t s).2.2.2]

end Back

section Circles

variable (h : D.IsTriangle a b c s t u)
include h

/-- The two lower sides. -/
theorem IsTriangle.edge_lower : D.edge (a, s + 3) = (c, u + 1) ∧ D.edge (c, u) = (b, t + 1) :=
  ⟨by rw [← h.2.2.2.2.2.1, D.edge_edge], by rw [← h.2.2.2.2.1, D.edge_edge]⟩

/-- An edge reaches a moved slot only from one, or from a cut end. -/
theorem isMovedSlot_edge {y : Fin D.numCrossings × Fin 4}
    (hy : IsMovedSlot a b c s t u (D.edge y)) :
    IsMovedSlot a b c s t u y ∨ y = D.edge (a, s + 1) ∨ y = D.edge (b, t + 3) := by
  obtain ⟨-, -, -, -, ebc, eca, -⟩ := id h
  obtain ⟨eca', ebc'⟩ := h.edge_lower
  have ey : ∀ z, D.edge y = z → y = D.edge z := fun z hz => by rw [← hz, D.edge_edge]
  rcases hy with hy | hy | hy | hy | hy | hy <;> have := ey _ hy
  · exact Or.inr (Or.inl this)
  · exact Or.inr (Or.inr this)
  · rw [eca'] at this; exact Or.inl (by simp [IsMovedSlot, this])
  · rw [eca] at this; exact Or.inl (by simp [IsMovedSlot, this])
  · rw [ebc] at this; exact Or.inl (by simp [IsMovedSlot, this])
  · rw [ebc'] at this; exact Or.inl (by simp [IsMovedSlot, this])

/-- The far ends of the cut edges are not moved, unless they are each other. -/
theorem not_isMovedSlot_far :
    (D.edge (a, s + 1) ≠ (b, t + 3) → ¬ IsMovedSlot a b c s t u (D.edge (a, s + 1))) ∧
      (D.edge (b, t + 3) ≠ (a, s + 1) → ¬ IsMovedSlot a b c s t u (D.edge (b, t + 3))) := by
  obtain ⟨hab, hbc, hca, -, ebc, eca, -⟩ := id h
  obtain ⟨eca', ebc'⟩ := h.edge_lower
  have k : ∀ v : Fin 4, v + 1 ≠ v + 3 ∧ v + 3 ≠ v + 1 := by decide
  have back : ∀ {y z}, D.edge y = z → y = D.edge z := fun {y z} hz => by rw [← hz, D.edge_edge]
  constructor <;> intro hne hy <;> rcases hy with hy | hy | hy | hy | hy | hy
  · exact D.edge_ne _ hy
  · exact hne hy
  · exact hca (congrArg Prod.fst ((back hy).trans eca')).symm
  · exact (k s).1 (congrArg Prod.snd ((back hy).trans eca))
  · exact hca (congrArg Prod.fst ((back hy).trans ebc)).symm
  · exact hab (congrArg Prod.fst ((back hy).trans ebc'))
  · exact hne hy
  · exact D.edge_ne _ hy
  · exact hbc (congrArg Prod.fst ((back hy).trans eca'))
  · exact hab (congrArg Prod.fst ((back hy).trans eca)).symm
  · exact hbc (congrArg Prod.fst ((back hy).trans ebc))
  · exact (k t).2 (congrArg Prod.snd ((back hy).trans ebc'))

theorem resolvedCrossing_injective : Function.Injective (resolvedCrossing a b c) := by
  obtain ⟨hab, hbc, hca, -⟩ := h
  have hf : ∀ i : Fin D.numCrossings, i.castAdd 2 ≠ D.farCorner := fun i =>
    D.bigonSlot_fst_ne_farCorner (i, 0)
  intro i j hij
  unfold resolvedCrossing at hij
  split_ifs at hij <;> first
    | exact absurd hij (hf _)
    | exact absurd hij.symm (hf _)
    | simp_all [Fin.castAdd_inj]

theorem resolvedCrossing_range (i : Fin (D.numCrossings + 2)) :
    i ∈ Set.range (resolvedCrossing a b c) ↔ i ≠ c.castAdd 2 ∧ i ≠ D.nearCorner := by
  obtain ⟨hab, hbc, hca, -⟩ := h
  constructor
  · rintro ⟨x, rfl⟩
    have hf : ∀ i : Fin D.numCrossings, i.castAdd 2 ≠ D.nearCorner := fun i =>
      D.bigonSlot_fst_ne_nearCorner (i, 0)
    have hg : ∀ i : Fin D.numCrossings, D.farCorner ≠ i.castAdd 2 := fun i =>
      (D.bigonSlot_fst_ne_farCorner (i, 0)).symm
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> unfold resolvedCrossing at e <;> split_ifs at e with h₁
    exacts [hg _ e, hbc (Fin.castAdd_injective _ _ e), hca (Fin.castAdd_injective _ _ e).symm,
      h₁ (Fin.castAdd_injective _ _ e), D.nearCorner_ne_farCorner e.symm, hf _ e, hf _ e, hf _ e]
  · rintro ⟨h₁, h₂⟩
    induction i using Fin.addCases with
    | left i =>
      have hic : i ≠ c := fun e => h₁ (by rw [e])
      by_cases hia : i = a
      · exact ⟨b, by simp [resolvedCrossing, hbc, hab.symm, hia]⟩
      by_cases hib : i = b
      · exact ⟨a, by simp [resolvedCrossing, hca.symm, hib]⟩
      exact ⟨i, by simp [resolvedCrossing, hic, hia, hib]⟩
    | right k =>
      fin_cases k
      · exact absurd rfl h₂
      · exact ⟨c, by simp [resolvedCrossing, farCorner]⟩

theorem resolvedShift_even (x : Fin D.numCrossings) :
    (resolvedShift a b c s t x : ℕ) % 2 = 0 := by
  obtain ⟨-, -, -, -, -, -, hs, ht⟩ := h
  have key : ∀ s t : Fin 4, (s : ℕ) % 2 = 1 → (t : ℕ) % 2 = 1 →
      ((t - s + 2 : Fin 4) : ℕ) % 2 = 0 := by decide
  unfold resolvedShift
  split_ifs
  exacts [rfl, key s t hs ht, key t s ht hs, rfl]

variable (e : Fin D.numCrossings ≃ Fin D'.numCrossings) (B : Finset (Fin D'.numCrossings))

theorem resolvedCrossing_mem_iff (x : Fin D.numCrossings) :
    resolvedCrossing a b c x ∈ resolvedState a b c u e B ↔ e x ∈ B := by
  simp only [resolvedState, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (h' | ⟨i, hi, hix⟩)
    · exfalso
      have := (resolvedCrossing_range h _).1 ⟨x, rfl⟩
      split_ifs at h'
      exacts [this.1 h', this.2 h']
    · rwa [← resolvedCrossing_injective h hix, e.apply_symm_apply]
  · exact fun hx => Or.inr ⟨e x, hx, by rw [e.symm_apply_apply]⟩

/-- The arcs at a corner of the slid triangle are its own, shifted. -/
theorem resolvedPartner_slot (x : Fin D.numCrossings × Fin 4) :
    resolvedPartner a b c u e B (resolvedSlot a b c s t x) =
      resolvedSlot a b c s t (x.1, (D'.smoothPartner B (e x.1, x.2)).2) := by
  have key : ∀ v r : Fin 4, (r : ℕ) % 2 = 0 →
      (![3, 2, 1, 0] : Fin 4 → Fin 4) (v + r) = (![3, 2, 1, 0] : Fin 4 → Fin 4) v + r ∧
      (![1, 0, 3, 2] : Fin 4 → Fin 4) (v + r) = (![1, 0, 3, 2] : Fin 4 → Fin 4) v + r := by decide
  obtain ⟨k₁, k₂⟩ := key x.2 _ (resolvedShift_even h x.1)
  have := resolvedCrossing_mem_iff h e B x.1
  by_cases hx : e x.1 ∈ B <;>
    simp [resolvedPartner, resolvedSlot, smoothPartner, hx, this, k₁, k₂]

theorem resolvedPartner_c (v : Fin 4) :
    resolvedPartner a b c u e B (D.bigonSlot (c, u + v)) =
      D.bigonSlot (c, u + ![3, 2, 1, 0] v) := by
  have hno : ∀ i, resolvedCrossing a b c i ≠ c.castAdd 2 := fun i =>
    ((resolvedCrossing_range h _).1 ⟨i, rfl⟩).1
  have key : ∀ u v : Fin 4, (if (u : ℕ) % 2 = 0 then (![3, 2, 1, 0] : Fin 4 → Fin 4) (u + v)
      else (![1, 0, 3, 2] : Fin 4 → Fin 4) (u + v)) =
      u + (![3, 2, 1, 0] : Fin 4 → Fin 4) v := by decide
  have hc : c.castAdd 2 ∈ resolvedState a b c u e B ↔ (u : ℕ) % 2 = 0 := by
    simp only [resolvedState, Finset.mem_insert, Finset.mem_image, hno, and_false, exists_false,
      or_false]
    split_ifs with hu
    · exact iff_of_true rfl hu
    · exact iff_of_false (D.bigonSlot_fst_ne_nearCorner (c, 0)) hu
  refine Prod.ext rfl ?_
  show (if c.castAdd 2 ∈ resolvedState a b c u e B then (![3, 2, 1, 0] : Fin 4 → Fin 4) (u + v)
    else (![1, 0, 3, 2] : Fin 4 → Fin 4) (u + v)) = _
  rw [if_congr hc rfl rfl]
  exact key u v

theorem resolvedPartner_near {w : Fin 4} (hw : (w : ℕ) % 2 = (u : ℕ) % 2) (v : Fin 4) :
    resolvedPartner a b c u e B (D.nearCorner, w + v) = (D.nearCorner, w + ![1, 0, 3, 2] v) := by
  have hno : ∀ i, resolvedCrossing a b c i ≠ D.nearCorner := fun i =>
    ((resolvedCrossing_range h _).1 ⟨i, rfl⟩).2
  have key : ∀ w u v : Fin 4, (w : ℕ) % 2 = (u : ℕ) % 2 →
      (if ¬(u : ℕ) % 2 = 0 then (![3, 2, 1, 0] : Fin 4 → Fin 4) (w + v)
        else (![1, 0, 3, 2] : Fin 4 → Fin 4) (w + v)) =
      w + (![1, 0, 3, 2] : Fin 4 → Fin 4) v := by decide
  have hd : D.nearCorner ∈ resolvedState a b c u e B ↔ ¬(u : ℕ) % 2 = 0 := by
    simp only [resolvedState, Finset.mem_insert, Finset.mem_image, hno, and_false, exists_false,
      or_false]
    split_ifs with hu
    · exact iff_of_false (D.bigonSlot_fst_ne_nearCorner (c, 0)).symm (not_not.2 hu)
    · exact iff_of_true rfl hu
  refine Prod.ext rfl ?_
  show (if D.nearCorner ∈ resolvedState a b c u e B then (![3, 2, 1, 0] : Fin 4 → Fin 4) (w + v)
    else (![1, 0, 3, 2] : Fin 4 → Fin 4) (w + v)) = _
  rw [if_congr hd rfl rfl]
  exact key w u v hw

variable {w : Fin 4}

/-- Every slot of the enlarged code is on the circle of a corresponding one. -/
theorem resolved_cover (hw : (w : ℕ) % 2 = (u : ℕ) % 2) (z : Fin (D.numCrossings + 2) × Fin 4) :
    generatedSetoid (D.bigonEdge (a, s + 1) (b, t + 3) w u) (resolvedPartner a b c u e B) z
      (resolvedSlot a b c s t (resolvedBack a b c s t u w z)) := by
  set R := generatedSetoid (D.bigonEdge (a, s + 1) (b, t + 3) w u)
    (resolvedPartner a b c u e B)
  have eX : ∀ z, R z (D.bigonEdge (a, s + 1) (b, t + 3) w u z) := fun z => .rel _ _ (Or.inl rfl)
  have pX : ∀ z, R z (resolvedPartner a b c u e B z) := fun z => .rel _ _ (Or.inr rfl)
  obtain ⟨hab, hbc, hca, -, ebc, eca, -⟩ := id h
  obtain ⟨eca', ebc'⟩ := h.edge_lower
  have k : ∀ v : Fin 4, v + 1 ≠ v + 3 ∧ v + 3 ≠ v + 1 := by decide
  have back : ∀ {y z}, y = D.edge z → D.edge y = z := fun {y z} hz => by rw [hz, D.edge_edge]
  have c0 : R (D.bigonSlot (c, u)) (resolvedSlot a b c s t (a, s + 3)) := by
    rw [resolvedSlot_a h, (slot_sums s t).2.2.2]
    have := eX (D.bigonSlot (c, u))
    rwa [bigonEdge_old, if_neg (fun h' => hca (congrArg Prod.fst h')),
      if_neg (fun h' => hbc (congrArg Prod.fst h').symm),
      if_neg (fun h' => hab (congrArg Prod.fst (ebc'.symm.trans (back h'))).symm),
      if_neg (fun h' => (k t).1 (congrArg Prod.snd (ebc'.symm.trans (back h')))), ebc'] at this
  have c1 : R (D.bigonSlot (c, u + 1)) (resolvedSlot a b c s t (b, t + 1)) := by
    rw [resolvedSlot_b h, (slot_sums t s).2.1]
    have := eX (D.bigonSlot (c, u + 1))
    rw [bigonEdge_old, if_neg (fun h' => hca (congrArg Prod.fst h')),
      if_neg (fun h' => hbc (congrArg Prod.fst h').symm),
      if_neg (fun h' => (k s).2 (congrArg Prod.snd (eca.symm.trans (back h')))),
      if_neg (fun h' => hab (congrArg Prod.fst (eca.symm.trans (back h')))), eca] at this
    have e13 : t + 1 + (s - t + 2) = s + 3 := (slot_sums t s).2.1
    simpa [e13] using this
  have d1 : R (D.nearCorner, w + 1) (resolvedSlot a b c s t (b, t + 3)) := by
    rw [resolvedSlot_b h, (slot_sums t s).2.2.2]
    have := eX (D.nearCorner, w + 1)
    rwa [bigonEdge_near₁] at this
  have d2 : R (D.nearCorner, w + 2) (resolvedSlot a b c s t (a, s + 1)) := by
    rw [resolvedSlot_a h, (slot_sums s t).2.1]
    have := eX (D.nearCorner, w + 2)
    rwa [bigonEdge_near₂] at this
  rcases bigon_cases z with ⟨⟨i, v⟩, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rw [resolvedBack_old]
    by_cases hi : i = c
    · subst i
      rw [if_pos rfl]
      rcases four_cases u v with rfl | rfl | rfl | rfl
      · rw [sub_self]; exact c0
      · rw [add_sub_cancel_left]; exact c1
      · rw [add_sub_cancel_left]
        refine R.trans' ?_ c1
        have := pX (D.bigonSlot (c, u + 2))
        rwa [resolvedPartner_c h] at this
      · rw [add_sub_cancel_left]
        refine R.trans' ?_ c0
        have := pX (D.bigonSlot (c, u + 3))
        rw [resolvedPartner_c h] at this
        simpa using this
    rw [if_neg hi]
    by_cases hia : i = a
    · subst i
      rw [if_pos rfl, resolvedSlot_b h, slot_undo]
    rw [if_neg hia]
    by_cases hib : i = b
    · subst i
      rw [if_pos rfl, resolvedSlot_a h, slot_undo]
    rw [if_neg hib, show resolvedSlot a b c s t (i, v) = D.bigonSlot (i, v) by
      simp [resolvedSlot, resolvedCrossing, resolvedShift, bigonSlot, hi, hia, hib]]
  · rw [resolvedBack_near]
    rcases four_cases w v with rfl | rfl | rfl | rfl
    · rw [sub_self]
      refine R.trans' ?_ d1
      have := pX (D.nearCorner, w + 0)
      rw [resolvedPartner_near h e B hw] at this
      simpa using this
    · rw [add_sub_cancel_left]; exact d1
    · rw [add_sub_cancel_left]; exact d2
    · rw [add_sub_cancel_left]
      refine R.trans' ?_ d2
      have := pX (D.nearCorner, w + 3)
      rwa [resolvedPartner_near h e B hw] at this
  · rw [resolvedBack_far, resolvedSlot_c]

/-- The arcs of the enlarged code go to arcs of the slid one or to single slots. -/
theorem resolved_arc (hw : (w : ℕ) % 2 = (u : ℕ) % 2) (z : Fin (D.numCrossings + 2) × Fin 4) :
    D'.stateSetoid B (Prod.map e id (resolvedBack a b c s t u w z))
      (Prod.map e id (resolvedBack a b c s t u w (resolvedPartner a b c u e B z))) := by
  obtain ⟨j, v⟩ := z
  by_cases hj : j ∈ Set.range (resolvedCrossing a b c)
  · obtain ⟨i, rfl⟩ := hj
    rw [show ((resolvedCrossing a b c i, v) : Fin (D.numCrossings + 2) × Fin 4) =
        resolvedSlot a b c s t (i, v - resolvedShift a b c s t i) by simp [resolvedSlot],
      resolvedPartner_slot h, resolvedBack_resolvedSlot h, resolvedBack_resolvedSlot h]
    exact .rel _ _ (Or.inr rfl)
  rw [resolvedCrossing_range h, not_and_or, not_ne_iff, not_ne_iff] at hj
  rcases hj with rfl | rfl
  · obtain ⟨r, rfl⟩ : ∃ r, v = u + r := ⟨v - u, (add_sub_cancel u v).symm⟩
    rw [show ((c.castAdd 2, u + r) : Fin (D.numCrossings + 2) × Fin 4) =
      D.bigonSlot (c, u + r) from rfl, resolvedPartner_c h]
    simp only [resolvedBack_old, if_true, add_sub_cancel_left]
    fin_cases r <;> exact Setoid.refl' _ _
  · obtain ⟨r, rfl⟩ : ∃ r, v = w + r := ⟨v - w, (add_sub_cancel w v).symm⟩
    rw [resolvedPartner_near h e B hw]
    simp only [resolvedBack_near, add_sub_cancel_left]
    fin_cases r <;> exact Setoid.refl' _ _

variable (hslide : ∀ x, Prod.map e id (D.triangleSlide a b c s t u (D.edge x)) =
  D'.edge (Prod.map e id (D.triangleSlide a b c s t u x)))
include hslide

omit h in
theorem slide_rel (y : Fin D.numCrossings × Fin 4) :
    D'.stateSetoid B (Prod.map e id (D.triangleSlide a b c s t u y))
      (Prod.map e id (D.triangleSlide a b c s t u (D.edge y))) :=
  .rel _ _ (Or.inl (hslide y).symm)

/-- The edges of the enlarged code go to edges of the slid one or to single slots. -/
theorem resolved_edge (z : Fin (D.numCrossings + 2) × Fin 4) :
    D'.stateSetoid B (Prod.map e id (resolvedBack a b c s t u w z))
      (Prod.map e id (resolvedBack a b c s t u w
        (D.bigonEdge (a, s + 1) (b, t + 3) w u z))) := by
  obtain ⟨hab, hbc, hca, -, ebc, eca, -⟩ := id h
  obtain ⟨eca', ebc'⟩ := h.edge_lower
  obtain ⟨-, -, -, -, e5, e6, e7, -, e9, -, e11, e12⟩ := D.triangleSlide_apply s t u hab hbc hca
  obtain ⟨a3, a1, b1, b3, c0, c1⟩ := resolvedBack_moved (w := w) h
  obtain ⟨far₁, far₂⟩ := not_isMovedSlot_far h
  have hs := slide_rel e B hslide
  rcases bigon_cases z with ⟨y, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rw [bigonEdge_old]
    split_ifs with h₁ h₂ h₃ h₄
    · rw [h₁, a1, resolvedBack_near, add_sub_cancel_left]; rfl
    · rw [h₂, b3, resolvedBack_near, add_sub_cancel_left]; rfl
    · rw [resolvedBack_far, h₃, resolvedBack_slide h (far₁ (fun h' => h₂ (h₃.trans h')))]
      have := hs (D.edge (a, s + 1))
      rwa [D.edge_edge, e12] at this
    · rw [resolvedBack_far, h₄, resolvedBack_slide h (far₂ (fun h' => h₁ (h₄.trans h')))]
      have := hs (D.edge (b, t + 3))
      rwa [D.edge_edge, e6] at this
    · by_cases hy : IsMovedSlot a b c s t u y
      · rcases hy with hy | hy | hy | hy | hy | hy
        · exact absurd hy h₁
        · exact absurd hy h₂
        · rw [hy, eca', a3, c1]
        · rw [hy, eca, a3, c1]
        · rw [hy, ebc, b1, c0]
        · rw [hy, ebc', b1, c0]
      · have hy' : ¬ IsMovedSlot a b c s t u (D.edge y) := fun hh => by
          rcases isMovedSlot_edge h hh with hh | hh | hh
          exacts [hy hh, h₃ hh, h₄ hh]
        rw [resolvedBack_slide h hy, resolvedBack_slide h hy']
        exact hs y
  · rcases four_cases w v with rfl | rfl | rfl | rfl
    · rw [bigonEdge_near₀, resolvedBack_near, resolvedBack_far, sub_self]
      have := hs (c, u)
      rwa [ebc', e7, e5] at this
    · rw [bigonEdge_near₁, resolvedBack_near, a1, add_sub_cancel_left]; rfl
    · rw [bigonEdge_near₂, resolvedBack_near, b3, add_sub_cancel_left]; rfl
    · rw [bigonEdge_near₃, resolvedBack_near, resolvedBack_far, add_sub_cancel_left]
      have := hs (c, u + 1)
      rwa [eca, e9, e11] at this
  · rcases four_cases u v with rfl | rfl | rfl | rfl
    · rw [bigonEdge_far₀]
      have := hs (b, t + 3)
      rw [e6] at this
      split_ifs with h₁
      · rw [resolvedBack_far, resolvedBack_far]
        rwa [h₁, e12] at this
      · rw [resolvedBack_far, resolvedBack_slide h (far₂ h₁)]
        exact this
    · rw [bigonEdge_far₁]
      have := hs (a, s + 1)
      rw [e12] at this
      split_ifs with h₁
      · rw [resolvedBack_far, resolvedBack_far]
        rwa [h₁, e6] at this
      · rw [resolvedBack_far, resolvedBack_slide h (far₁ h₁)]
        exact this
    · rw [bigonEdge_far₂, resolvedBack_near, resolvedBack_far, sub_self]
      have := hs (b, t + 1)
      rwa [ebc, e5, e7] at this
    · rw [bigonEdge_far₃, resolvedBack_near, resolvedBack_far, add_sub_cancel_left]
      have := hs (a, s + 3)
      rwa [eca', e11, e9] at this

/-- The edges of the slid code are runs of the enlarged one. -/
theorem resolved_edge_slid (hw : (w : ℕ) % 2 = (u : ℕ) % 2) (x : Fin D'.numCrossings × Fin 4) :
    generatedSetoid (D.bigonEdge (a, s + 1) (b, t + 3) w u) (resolvedPartner a b c u e B)
      (resolvedSlot a b c s t (e.symm x.1, x.2))
      (resolvedSlot a b c s t (e.symm (D'.edge x).1, (D'.edge x).2)) := by
  set R := generatedSetoid (D.bigonEdge (a, s + 1) (b, t + 3) w u)
    (resolvedPartner a b c u e B)
  set σ := D.triangleSlide a b c s t u
  obtain ⟨hab, hbc, hca, -, ebc, eca, -⟩ := id h
  obtain ⟨eca', ebc'⟩ := h.edge_lower
  obtain ⟨-, -, -, -, e5, e6, e7, -, e9, -, e11, e12⟩ := D.triangleSlide_apply s t u hab hbc hca
  obtain ⟨far₁, far₂⟩ := not_isMovedSlot_far h
  have eX : ∀ z, R z (D.bigonEdge (a, s + 1) (b, t + 3) w u z) := fun z => .rel _ _ (Or.inl rfl)
  have cov := resolved_cover h e B hw
  obtain ⟨y, rfl⟩ : ∃ y, Prod.map e id (σ y) = x := ⟨σ.symm (e.symm x.1, x.2), by simp⟩
  rw [← hslide y]
  simp only [Prod.map_fst, Prod.map_snd, id, e.symm_apply_apply, Prod.mk.eta]
  have slid : ∀ y, ¬ IsMovedSlot a b c s t u y →
      R (D.bigonSlot y) (resolvedSlot a b c s t (σ y)) := fun y hy => by
    have := cov (D.bigonSlot y)
    rwa [resolvedBack_slide h hy] at this
  have P₁case : R (resolvedSlot a b c s t (σ (a, s + 1)))
      (resolvedSlot a b c s t (σ (D.edge (a, s + 1)))) := by
    rw [e12, resolvedSlot_c]
    have := eX (D.farCorner, u + 1)
    rw [bigonEdge_far₁] at this
    split_ifs at this with hQ
    · rwa [hQ, e6, resolvedSlot_c]
    · exact R.trans' this (slid _ (far₁ hQ))
  have P₂case : R (resolvedSlot a b c s t (σ (b, t + 3)))
      (resolvedSlot a b c s t (σ (D.edge (b, t + 3)))) := by
    rw [e6, resolvedSlot_c]
    have := eX (D.farCorner, u)
    rw [bigonEdge_far₀] at this
    split_ifs at this with hQ
    · rwa [hQ, e12, resolvedSlot_c]
    · exact R.trans' this (slid _ (far₂ hQ))
  have acase : R (resolvedSlot a b c s t (σ (a, s + 3)))
      (resolvedSlot a b c s t (σ (c, u + 1))) := by
    rw [e11, e9, resolvedSlot_c]
    have h1 := eX (D.farCorner, u + 3)
    rw [bigonEdge_far₃] at h1
    have := cov (D.nearCorner, w + 3)
    rw [resolvedBack_near, add_sub_cancel_left] at this
    exact R.trans' h1 this
  have bcase : R (resolvedSlot a b c s t (σ (b, t + 1))) (resolvedSlot a b c s t (σ (c, u))) := by
    rw [e5, e7, resolvedSlot_c]
    have h1 := eX (D.farCorner, u + 2)
    rw [bigonEdge_far₂] at h1
    have := cov (D.nearCorner, w)
    rw [resolvedBack_near, sub_self] at this
    exact R.trans' h1 this
  by_cases hy : IsMovedSlot a b c s t u y
  · rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact P₁case
    · exact P₂case
    · rw [eca']; exact acase
    · rw [eca]; exact R.symm' acase
    · rw [ebc]; exact bcase
    · rw [ebc']; exact R.symm' bcase
  by_cases h₃ : y = D.edge (a, s + 1)
  · rw [h₃, D.edge_edge]; exact R.symm' P₁case
  by_cases h₄ : y = D.edge (b, t + 3)
  · rw [h₄, D.edge_edge]; exact R.symm' P₂case
  have hy' : ¬ IsMovedSlot a b c s t u (D.edge y) := fun hh => by
    rcases isMovedSlot_edge h hh with hh | hh | hh
    exacts [hy hh, h₃ hh, h₄ hh]
  refine R.trans' (R.symm' (slid y hy)) (R.trans' ?_ (slid _ hy'))
  have := eX (D.bigonSlot y)
  rwa [bigonEdge_old, if_neg (fun h' => hy (Or.inl h')),
    if_neg (fun h' => hy (Or.inr (Or.inl h'))), if_neg h₃, if_neg h₄] at this

/-- The circles of a state of the slid code are those of the enlarged one in the state that
corresponds. -/
theorem resolved_circles (hw : (w : ℕ) % 2 = (u : ℕ) % 2) (x y : Fin D'.numCrossings × Fin 4) :
    generatedSetoid (D.bigonEdge (a, s + 1) (b, t + 3) w u) (resolvedPartner a b c u e B)
        (resolvedSlot a b c s t (e.symm x.1, x.2)) (resolvedSlot a b c s t (e.symm y.1, y.2)) ↔
      D'.stateSetoid B x y := by
  refine generatedSetoid_iff_of_retraction
    (fun x : Fin D'.numCrossings × Fin 4 => resolvedSlot a b c s t (e.symm x.1, x.2))
    (fun z => Prod.map e id (resolvedBack a b c s t u w z))
    (resolved_edge h e B hslide) (resolved_arc h e B hw)
    (resolved_edge_slid h e B hslide hw) (fun x => ?_) (fun x => ?_) x y
  · refine .rel _ _ (Or.inr ?_)
    rw [resolvedPartner_slot h, e.apply_symm_apply]
    rfl
  · simp [resolvedBack_resolvedSlot h]

end Circles

end UnorientedDiagram

namespace LinkDiagram

open UnorientedDiagram LinkHomology

variable {D D' : LinkDiagram} {a b c : Fin D.numCrossings} {s t u : Fin 4}

/-- For a triangle slide from `D` to `D'` there is a planar diagram `X` which a second move takes
to `D` and which, resolved at two crossings, has in every state the circles of `D'`. -/
theorem exists_triangleBigon (hD : D.IsPlanar) (h : D.IsTriangle a b c s t u)
    (hfree : D'.numFreeCircles = D.numFreeCircles)
    (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (hsign : ∀ x, D'.isPositive (e x) = D.isPositive x)
    (hslide : ∀ x, Prod.map e id (D.triangleSlide a b c s t u (D.edge x)) =
      D'.edge (Prod.map e id (D.triangleSlide a b c s t u x))) :
    ∃ (X : LinkDiagram) (old : Fin D.numCrossings → Fin X.numCrossings)
      (d g : Fin X.numCrossings) (w : Fin 4)
      (f : Fin D'.numCrossings → Fin X.numCrossings) (r : Fin D'.numCrossings → Fin 4)
      (φ : MarkedPoint D'.toUnorientedDiagram → MarkedPoint X.toUnorientedDiagram),
      X.IsPlanar ∧ X.IsReidemeisterTwo D ∧
      X.numPositive = D'.numPositive + 1 ∧ X.numNegative = D'.numNegative + 1 ∧
      X.IsErasure {d, g} D.toUnorientedDiagram old ∧
      (∀ i, X.isPositive (old i) = D.isPositive i) ∧ X.isPositive d = !D.isPositive c ∧
      Function.Injective old ∧ d ≠ g ∧ (∀ i, old i ≠ d ∧ old i ≠ g) ∧
      (w : ℕ) % 2 = (u : ℕ) % 2 ∧
      X.edge (old a, s) = (old b, t) ∧ X.edge (old b, t + 1) = (old c, u) ∧
      X.edge (old c, u + 1) = (old a, s + 3) ∧
      X.edge (old a, s + 1) = (d, w + 1) ∧ X.edge (d, w + 2) = (old b, t + 3) ∧
      X.edge (d, w) = (g, u + 2) ∧ X.edge (d, w + 3) = (g, u + 3) ∧
      Function.Injective f ∧ (∀ i, i ∈ Set.range f ↔ i ≠ old c ∧ i ≠ d) ∧
      f (e a) = old b ∧ f (e b) = old a ∧ f (e c) = g ∧
      (∀ i, X.isPositive (f i) = D'.isPositive i ∨ f i = old a ∨ f i = old b) ∧
      (∀ i, (r i : ℕ) % 2 = 0) ∧ (∀ i v, φ (.inl (i, v)) = .inl (f i, v + r i)) ∧
      ∀ B : Finset (Fin D'.numCrossings),
        let B' := insert (if (u : ℕ) % 2 = 0 then old c else d) (B.image f)
        CirclesAgree φ B B' ∧ ∀ q, ∃ p, markedCircle q B' = markedCircle (φ p) B' := by
  set X := triangleBigon h
  obtain ⟨hab, hbc, hca, eab, ebc, eca, -, -⟩ := id h
  have hP := triangleBigon_ne h
  have hpos : D'.numPositive = D.numPositive ∧ D'.numNegative = D.numNegative := by
    constructor <;> refine (Finset.card_bij' (fun i _ => e.symm i) (fun i _ => e i) ?_ ?_
      (fun i _ => e.apply_symm_apply i) (fun i _ => e.symm_apply_apply i)) <;> intro i hi <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢ <;>
      first
        | (rw [hsign]; exact hi)
        | (rw [← hsign, e.apply_symm_apply]; exact hi)
  let φ : MarkedPoint D'.toUnorientedDiagram → MarkedPoint X.toUnorientedDiagram :=
    Sum.map (fun x => resolvedSlot a b c s t (e.symm x.1, x.2)) (Fin.cast hfree)
  have side : ∀ y z, D.edge y = z → y ≠ (a, s + 1) → y ≠ (b, t + 3) → z ≠ (a, s + 1) →
      z ≠ (b, t + 3) → X.edge (D.toUnorientedDiagram.bigonSlot y) =
        D.toUnorientedDiagram.bigonSlot z := by
    rintro y z rfl h₁ h₂ h₃ h₄
    show D.toUnorientedDiagram.bigonEdge (a, s + 1) (b, t + 3) (bigonTurn u) u _ = _
    rw [bigonEdge_old, if_neg h₁, if_neg h₂, if_neg, if_neg]
    · exact fun hy => h₄ (by rw [hy, D.edge_edge])
    · exact fun hy => h₃ (by rw [hy, D.edge_edge])
  have k4 : ∀ v : Fin 4, v ≠ v + 1 ∧ v ≠ v + 3 ∧ v + 1 ≠ v + 3 ∧ v + 3 ≠ v + 1 := by decide
  refine ⟨X, Fin.castAdd 2, D.toUnorientedDiagram.nearCorner, D.toUnorientedDiagram.farCorner,
    bigonTurn u, fun i => resolvedCrossing a b c (e.symm i),
    fun i => resolvedShift a b c s t (e.symm i), φ, triangleBigon_isPlanar h hD,
    triangleBigon_isReidemeisterTwo h, ?_, ?_,
    D.toUnorientedDiagram.insertBigon_isErasure _ _ _ _ hP,
    fun i => triangleBigonSign_castAdd D c i, triangleBigonSign_nearCorner D c,
    Fin.castAdd_injective _ _,
    nearCorner_ne_farCorner _, fun i => ⟨D.toUnorientedDiagram.bigonSlot_fst_ne_nearCorner (i, 0),
      D.toUnorientedDiagram.bigonSlot_fst_ne_farCorner (i, 0)⟩, bigonTurn_mod u,
    ?_, ?_, ?_, ?_, ?_, bigonEdge_near₀ _ _ _ _ _, bigonEdge_near₃ _ _ _ _ _,
    (resolvedCrossing_injective h).comp e.symm.injective, fun i => ?_,
    ?_, ?_, ?_, fun i => ?_, fun i => resolvedShift_even h _, fun i v => rfl, fun B => ?_⟩
  · rw [(triangleBigon_counts h).1, hpos.1]
  · rw [(triangleBigon_counts h).2, hpos.2]
  · exact side _ _ eab (fun e' => (k4 s).1 (congrArg Prod.snd e'))
      (fun e' => hab (congrArg Prod.fst e')) (fun e' => hab (congrArg Prod.fst e').symm)
      (fun e' => (k4 t).2.1 (congrArg Prod.snd e'))
  · exact side _ _ ebc (fun e' => hab (congrArg Prod.fst e').symm)
      (fun e' => (k4 t).2.2.1 (congrArg Prod.snd e')) (fun e' => hca (congrArg Prod.fst e'))
      (fun e' => hbc (congrArg Prod.fst e').symm)
  · exact side _ _ eca (fun e' => hca (congrArg Prod.fst e'))
      (fun e' => hbc (congrArg Prod.fst e').symm) (fun e' => (k4 s).2.2.2 (congrArg Prod.snd e'))
      (fun e' => hab (congrArg Prod.fst e'))
  · exact (bigonEdge_old _ _ _ _ _ (a, s + 1)).trans (if_pos rfl)
  · exact bigonEdge_near₂ _ _ _ _ _
  · refine Iff.trans ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, fun ⟨x, hx⟩ => ⟨e x, ?_⟩⟩
      (resolvedCrossing_range h i)
    show resolvedCrossing a b c (e.symm (e x)) = i
    rw [e.symm_apply_apply, hx]
  · show resolvedCrossing a b c (e.symm (e a)) = b.castAdd 2
    simp [resolvedCrossing, hca.symm]
  · show resolvedCrossing a b c (e.symm (e b)) = a.castAdd 2
    simp [resolvedCrossing, hbc, hab.symm]
  · show resolvedCrossing a b c (e.symm (e c)) = D.toUnorientedDiagram.farCorner
    simp [resolvedCrossing]
  · have hi : D'.isPositive i = D.isPositive (e.symm i) := by
      rw [← hsign, e.apply_symm_apply]
    by_cases hc : e.symm i = c
    · left
      rw [hi, hc]
      show D.triangleBigonSign c (resolvedCrossing a b c (e.symm i)) = _
      simp [triangleBigonSign, resolvedCrossing, hc, farCorner]
    by_cases ha : e.symm i = a
    · exact Or.inr (Or.inr (by simp [resolvedCrossing, ha, hca.symm]; rfl))
    by_cases hb : e.symm i = b
    · exact Or.inr (Or.inl (by simp [resolvedCrossing, hb, hbc, hab.symm]; rfl))
    left
    rw [hi]
    show D.triangleBigonSign c (resolvedCrossing a b c (e.symm i)) = _
    simp [triangleBigonSign, resolvedCrossing, hc, ha, hb]
  · intro B'
    have hiff := resolved_circles h e B hslide (bigonTurn_mod u)
    have hcov := fun z => resolved_cover h e B (bigonTurn_mod u) z
    refine ⟨?_, fun q => ?_⟩
    · rintro (x | i) (y | j)
      · exact (markedCircle_inl_eq_iff _).trans ((hiff x y).trans (markedCircle_inl_eq_iff _).symm)
      · exact iff_of_false (markedCircle_inr_ne_inl _ _ _).symm (markedCircle_inr_ne_inl _ _ _).symm
      · exact iff_of_false (markedCircle_inr_ne_inl _ _ _) (markedCircle_inr_ne_inl _ _ _)
      · refine (markedCircle_inr_eq_iff _).trans
          (Iff.trans ?_ (markedCircle_inr_eq_iff _).symm)
        exact ⟨fun h' => congrArg Sum.inr (Fin.cast_injective _ (Sum.inr.inj h')),
          fun h' => congrArg φ h'⟩
    · rcases q with z | j
      · refine ⟨.inl (Prod.map e id (resolvedBack a b c s t u (bigonTurn u) z)),
          (markedCircle_inl_eq_iff _).2 ?_⟩
        show generatedSetoid _ _ z (resolvedSlot a b c s t _)
        simp only [Prod.map_fst, Prod.map_snd, id, e.symm_apply_apply]
        exact hcov z
      · exact ⟨.inr (Fin.cast hfree.symm j), by simp [φ]; rfl⟩

end LinkDiagram

end Canon

end
