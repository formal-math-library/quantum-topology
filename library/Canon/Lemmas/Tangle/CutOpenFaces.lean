import Canon.Lemmas.Tangle.CutOpen
import Canon.Lemmas.Tangle.PlanarResolve
import Canon.Lemmas.Perm.MulSwaps
import Canon.Lemmas.Perm.CycleTransfer
import Canon.Lemmas.Diagram.Dart

/-!
# The faces of a link diagram cut open

A tangle code is drawn on the sphere with the region outside the strip contracted to a vertex,
about which the end points follow each other clockwise along the boundary of the strip; its
faces are the cycles of "follow an arc, then turn to the next dart counterclockwise"
(`TangleB.RawPD.IsPlanar`).  For a link diagram cut open along the arcs through the darts `x 0`, …,
`x (k - 1)` (`Diagram.PD.cutOpen`) these faces are compared with the faces of the link diagram:
if for every `j` the start of the arc `j + 1` and the other end of the arc `j` lie on one face
of the link diagram, and these faces are pairwise different, then each of them is cut in two by
the new vertex and the other faces are unchanged, so the cut diagram has `k - 1` more faces
(`Diagram.PD.numCycles_face_cutOpen`).

* `TangleB.RawPD.rotPerm_apply_inr_inl_succ`, `TangleB.RawPD.rotPerm_apply_inr_inr_of_lt`,
  `TangleB.RawPD.rotPerm_apply_inr_inl_zero`, `TangleB.RawPD.rotPerm_apply_inr_inr_last`: the turn
  about the region outside the strip.
* `Diagram.PD.cutOpenFacePerm`: a step around a face of the cut diagram, and its values.
* `Diagram.PD.card_cycles_face_cutOpen_eq`: the faces of the cut diagram are the cycles of the
  first return to the darts at the crossings.
* `Diagram.PD.numCycles_face_cutOpen`: the count.
-/

/-- The rotation of `Fin n` moves the first point to the last one. -/
theorem finRotate_symm_apply_zero {n : ℕ} (hn : 0 < n) :
    (finRotate n).symm ⟨0, hn⟩ = ⟨n - 1, by omega⟩ := by
  rw [Equiv.symm_apply_eq]
  cases n with
  | zero => omega
  | succ m => exact finRotate_last'.symm

namespace TangleB

namespace RawPD

open Sum

variable {a b : ℕ} (D : RawPD a b)

/-- About the region outside the strip, the turn goes from an end point of the bottom line to
the one on its left. -/
theorem rotPerm_apply_inr_inl_succ (i : ℕ) (hi : i + 1 < a) :
    D.rotPerm (inr (inl ⟨i + 1, hi⟩)) = inr (inl ⟨i, by omega⟩) := by
  rw [rotPerm_apply_inr]
  congr 1
  rw [Equiv.symm_apply_eq]
  have h1 : boundaryEquiv a b (inl ⟨i + 1, hi⟩) = ⟨i + 1, by omega⟩ :=
    Fin.ext (val_boundaryEquiv _)
  have h2 : boundaryEquiv a b (inl ⟨i, by omega⟩) = ⟨i, by omega⟩ :=
    Fin.ext (val_boundaryEquiv _)
  rw [h1, h2, finRotate_symm_apply_succ]

/-- About the region outside the strip, the turn goes from an end point of the top line to the
one on its right. -/
theorem rotPerm_apply_inr_inr_of_lt (j : ℕ) (hj : j + 1 < b) :
    D.rotPerm (inr (inr ⟨j, by omega⟩)) = inr (inr ⟨j + 1, hj⟩) := by
  rw [rotPerm_apply_inr]
  congr 1
  rw [Equiv.symm_apply_eq]
  have h1 : boundaryEquiv a b (inr ⟨j, by omega⟩) = ⟨a + (b - 2 - j) + 1, by omega⟩ :=
    Fin.ext ((val_boundaryEquiv _).trans (by show a + (b - 1 - j) = a + (b - 2 - j) + 1; omega))
  have h2 : boundaryEquiv a b (inr ⟨j + 1, hj⟩) = ⟨a + (b - 2 - j), by omega⟩ :=
    Fin.ext ((val_boundaryEquiv _).trans (by show a + (b - 1 - (j + 1)) = a + (b - 2 - j); omega))
  rw [h1, h2, finRotate_symm_apply_succ]

/-- About the region outside the strip, the turn goes from the leftmost end point of the bottom
line to the leftmost end point of the top line. -/
theorem rotPerm_apply_inr_inl_zero (ha : 0 < a) (hb : 0 < b) :
    D.rotPerm (inr (inl ⟨0, ha⟩)) = inr (inr ⟨0, hb⟩) := by
  rw [rotPerm_apply_inr]
  congr 1
  rw [Equiv.symm_apply_eq]
  have h1 : boundaryEquiv a b (inl ⟨0, ha⟩) = ⟨0, by omega⟩ := Fin.ext (val_boundaryEquiv _)
  have h2 : boundaryEquiv a b (inr ⟨0, hb⟩) = ⟨a + b - 1, by omega⟩ :=
    Fin.ext ((val_boundaryEquiv _).trans (by show a + (b - 1 - 0) = a + b - 1; omega))
  rw [h1, h2, finRotate_symm_apply_zero]

/-- About the region outside the strip, the turn goes from the rightmost end point of the top
line to the rightmost end point of the bottom line. -/
theorem rotPerm_apply_inr_inr_last (ha : 0 < a) (hb : 0 < b) :
    D.rotPerm (inr (inr ⟨b - 1, by omega⟩)) = inr (inl ⟨a - 1, by omega⟩) := by
  rw [rotPerm_apply_inr]
  congr 1
  rw [Equiv.symm_apply_eq]
  have h1 : boundaryEquiv a b (inr ⟨b - 1, by omega⟩) = ⟨a - 1 + 1, by omega⟩ :=
    Fin.ext ((val_boundaryEquiv _).trans (by show a + (b - 1 - (b - 1)) = a - 1 + 1; omega))
  have h2 : boundaryEquiv a b (inl ⟨a - 1, by omega⟩) = ⟨a - 1, by omega⟩ :=
    Fin.ext (val_boundaryEquiv _)
  rw [h1, h2, finRotate_symm_apply_succ]

end RawPD

end TangleB

namespace Diagram

namespace PD

open Sum Equiv

variable (E : PD) {k : ℕ} {x : Fin k → E.Dart} (hx : Function.Injective x)
  (hxe : ∀ i j, E.edge (x i) ≠ x j)

/-- One step around a face of the cut diagram, the region outside the strip being contracted
to a vertex: along an arc, then a turn to the next dart counterclockwise. -/
noncomputable def cutOpenFacePerm : Perm (E.Dart ⊕ (Fin k ⊕ Fin k)) :=
  (E.cutOpen hx hxe).rotPerm * (E.cutOpen hx hxe).edgePerm

/-- A face step of the cut diagram from an end point of the bottom line. -/
theorem cutOpen_face_inr_inl (i : Fin k) :
    E.cutOpenFacePerm hx hxe (inr (inl i)) =
      inl (E.rot (x i)) :=
  (E.cutOpen hx hxe).rotPerm_apply_inl (x i)

/-- A face step of the cut diagram from an end point of the top line. -/
theorem cutOpen_face_inr_inr (i : Fin k) :
    E.cutOpenFacePerm hx hxe (inr (inr i)) =
      inl (E.rot (E.edge (x i))) :=
  (E.cutOpen hx hxe).rotPerm_apply_inl (E.edge (x i))

/-- A face step of the cut diagram along an arc that is not cut. -/
theorem cutOpen_face_inl_of_ne {d : E.Dart} (h1 : ∀ i, x i ≠ d) (h2 : ∀ i, E.edge (x i) ≠ d) :
    E.cutOpenFacePerm hx hxe (inl d) =
      inl (E.rot (E.edge d)) := by
  have e1 : (E.cutOpen hx hxe).edgePerm (inl d) = inl (E.edge d) := cutEdge_of_ne E h1 h2
  exact (congrArg (E.cutOpen hx hxe).rotPerm e1).trans
    ((E.cutOpen hx hxe).rotPerm_apply_inl (E.edge d))

/-- A face step of the cut diagram from the start of the cut arc `i + 1` leads to the end point
`i` of the bottom line. -/
theorem cutOpen_face_x_succ (i : ℕ) (hi : i + 1 < k) :
    E.cutOpenFacePerm hx hxe (inl (x ⟨i + 1, hi⟩)) =
      inr (inl ⟨i, by omega⟩) := by
  have e1 : (E.cutOpen hx hxe).edgePerm (inl (x ⟨i + 1, hi⟩)) = inr (inl ⟨i + 1, hi⟩) :=
    cutEdge_x E hx _
  exact (congrArg (E.cutOpen hx hxe).rotPerm e1).trans
    ((E.cutOpen hx hxe).rotPerm_apply_inr_inl_succ i hi)

/-- A face step of the cut diagram from the start of the first cut arc leads to the first end
point of the top line. -/
theorem cutOpen_face_x_zero (hk : 0 < k) :
    E.cutOpenFacePerm hx hxe (inl (x ⟨0, hk⟩)) =
      inr (inr ⟨0, hk⟩) := by
  have e1 : (E.cutOpen hx hxe).edgePerm (inl (x ⟨0, hk⟩)) = inr (inl ⟨0, hk⟩) :=
    cutEdge_x E hx _
  exact (congrArg (E.cutOpen hx hxe).rotPerm e1).trans
    ((E.cutOpen hx hxe).rotPerm_apply_inr_inl_zero hk hk)

/-- A face step of the cut diagram from the other end of the cut arc `i` leads to the end point
`i + 1` of the top line. -/
theorem cutOpen_face_edge_x_of_lt (i : ℕ) (hi : i + 1 < k) :
    E.cutOpenFacePerm hx hxe
        (inl (E.edge (x ⟨i, by omega⟩))) = inr (inr ⟨i + 1, hi⟩) := by
  have e1 : (E.cutOpen hx hxe).edgePerm (inl (E.edge (x ⟨i, by omega⟩))) =
      inr (inr ⟨i, by omega⟩) := cutEdge_edge_x E hx hxe _
  exact (congrArg (E.cutOpen hx hxe).rotPerm e1).trans
    ((E.cutOpen hx hxe).rotPerm_apply_inr_inr_of_lt i hi)

/-- A face step of the cut diagram from the other end of the last cut arc leads to the last end
point of the bottom line. -/
theorem cutOpen_face_edge_x_last (hk : 0 < k) :
    E.cutOpenFacePerm hx hxe
        (inl (E.edge (x ⟨k - 1, by omega⟩))) = inr (inl ⟨k - 1, by omega⟩) := by
  have e1 : (E.cutOpen hx hxe).edgePerm (inl (E.edge (x ⟨k - 1, by omega⟩))) =
      inr (inr ⟨k - 1, by omega⟩) := cutEdge_edge_x E hx hxe _
  exact (congrArg (E.cutOpen hx hxe).rotPerm e1).trans
    ((E.cutOpen hx hxe).rotPerm_apply_inr_inr_last hk hk)

/-- The first dart at a crossing met on the way around a face of the cut diagram from a given
dart: the dart itself, or the dart after the end point. -/
def cutOpenNext (E : PD) {k : ℕ} (x : Fin k → E.Dart) : E.Dart ⊕ (Fin k ⊕ Fin k) → E.Dart :=
  Sum.elim id (Sum.elim (fun i => E.rot (x i)) (fun i => E.rot (E.edge (x i))))

/-- The faces of the cut diagram are the cycles of the permutation of the darts of the link
diagram that follows a face of the cut diagram to the next dart at a crossing. -/
theorem card_cycles_face_cutOpen_eq (ψ : Perm E.Dart)
    (hψ : ∀ d, E.cutOpenNext x
      (E.cutOpenFacePerm hx hxe (inl d)) = ψ d) :
    Nat.card (Quotient (Perm.SameCycle.setoid (E.cutOpenFacePerm hx hxe))) =
      Nat.card (Quotient (Perm.SameCycle.setoid ψ)) := by
  have hinr : ∀ p : Fin k ⊕ Fin k,
      E.cutOpenFacePerm hx hxe (inr p) =
        inl (E.cutOpenNext x (inr p)) := by
    rintro (i | i)
    · exact E.cutOpen_face_inr_inl hx hxe i
    · exact E.cutOpen_face_inr_inr hx hxe i
  refine Perm.card_cycles_eq_of_semiconj _ ψ (E.cutOpenNext x) inl ?_ ?_ ?_ ?_
  · rintro (d | p)
    · exact ⟨1, by rw [zpow_one, hψ]; rfl⟩
    · rw [hinr]
      exact Perm.SameCycle.refl _ _
  · intro d
    rcases hw : E.cutOpenFacePerm hx hxe (inl d) with d' | p
    · refine ⟨1, ?_⟩
      rw [zpow_one, hw, ← hψ, hw]
      rfl
    · refine ⟨2, ?_⟩
      have h2 : ((2 : ℕ) : ℤ) = 2 := rfl
      rw [← h2, zpow_natCast, pow_two, Perm.mul_apply, hw, hinr, ← hψ, hw]
  · intro d
    exact Perm.SameCycle.refl _ _
  · rintro (d | p)
    · exact Perm.SameCycle.refl _ _
    · exact ⟨1, by rw [zpow_one, hinr]⟩

/-- **The faces of a link diagram cut open.**  Let the arcs through the darts `x 0`, …,
`x (k - 1)` of a link diagram be cut, and suppose that for every `j` with `j + 1 < k` the start
`x (j + 1)` of one arc and the other end of the arc before it lie on one face of the diagram,
these `k - 1` faces being pairwise different.  Then the cut diagram, with the region outside
the strip contracted to a vertex, has `k - 1` more faces than the link diagram. -/
theorem numCycles_face_cutOpen
    (hs : ∀ (j : ℕ) (hj : j + 1 < k),
      (E.rotPerm * E.edgePerm).SameCycle (x ⟨j + 1, hj⟩) (E.edge (x ⟨j, by omega⟩)))
    (hd : ∀ (i j : ℕ) (hi : i + 1 < k) (hj : j + 1 < k), i ≠ j →
      ¬ (E.rotPerm * E.edgePerm).SameCycle (x ⟨i + 1, hi⟩) (x ⟨j + 1, hj⟩)) :
    numCycles ((E.cutOpen hx hxe).rotPerm * (E.cutOpen hx hxe).edgePerm) =
      E.numFaces + (k - 1) := by
  classical
  have hy : Function.Injective fun i => E.edge (x i) := fun i j h => by
    have e2 := congrArg E.edge h
    simp only [E.edge_edge] at e2
    exact hx e2
  unfold numFaces
  rw [numCycles_eq_natCard, numCycles_eq_natCard]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine E.card_cycles_face_cutOpen_eq hx hxe _ fun d => ?_
    rw [E.cutOpen_face_inl_of_ne hx hxe (fun i => i.elim0) (fun i => i.elim0)]
    rfl
  · -- the points of the transpositions
    let p : ℕ → E.Dart := fun n => if h : n + 1 < k then x ⟨n + 1, h⟩ else x ⟨0, hk⟩
    let q : ℕ → E.Dart := fun n => if h : n < k then E.edge (x ⟨n, h⟩) else E.edge (x ⟨0, hk⟩)
    have hp : ∀ n (h : n + 1 < k), p n = x ⟨n + 1, h⟩ := fun n h => dif_pos h
    have hq : ∀ n (h : n < k), q n = E.edge (x ⟨n, h⟩) := fun n h => dif_pos h
    have hpp : ∀ i < k - 1, ∀ j < i, p i ≠ p j := by
      intro i hi j hj e
      rw [hp i (by omega), hp j (by omega)] at e
      have := congrArg Fin.val (hx e)
      simp only at this
      omega
    have hqq : ∀ i < k - 1, ∀ j < i, q i ≠ q j := by
      intro i hi j hj e
      rw [hq i (by omega), hq j (by omega)] at e
      have := congrArg Fin.val (hy e)
      simp only at this
      omega
    have hpq : ∀ i < k - 1, ∀ j < k - 1, p i ≠ q j := by
      intro i hi j hj e
      rw [hp i (by omega), hq j (by omega)] at e
      exact hxe _ _ e.symm
    have key := Perm.card_cycles_mulSwaps (E.rotPerm * E.edgePerm) p q (k - 1)
      (fun i hi => hpq i hi i hi)
      (fun i hi => by
        rw [hp i (by omega), hq i (by omega)]
        exact hs i (by omega))
      (fun i hi j hj => by
        rw [hp i (by omega), hp j (by omega)]
        exact hd i j (by omega) (by omega) (by omega))
    rw [← key]
    refine E.card_cycles_face_cutOpen_eq hx hxe _ fun d => ?_
    by_cases h1 : ∃ i, x i = d
    · obtain ⟨⟨i, hi⟩, rfl⟩ := h1
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [E.cutOpen_face_x_zero hx hxe hk, Perm.mulSwaps_apply_of_forall_ne]
        · rfl
        · intro n hn e
          rw [hp n (by omega)] at e
          have := congrArg Fin.val (hx e)
          simp only at this
          omega
        · intro n hn e
          rw [hq n (by omega)] at e
          exact hxe _ _ e.symm
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [E.cutOpen_face_x_succ hx hxe i' hi, ← hp i' hi,
          Perm.mulSwaps_apply_left _ p q (k - 1) hpp hqq hpq (by omega), hq i' (by omega)]
        show E.rot (x ⟨i', _⟩) = E.rot (E.edge (E.edge (x ⟨i', _⟩)))
        rw [E.edge_edge]
    · by_cases h2 : ∃ i, E.edge (x i) = d
      · obtain ⟨⟨i, hi⟩, rfl⟩ := h2
        by_cases hik : i + 1 < k
        · rw [E.cutOpen_face_edge_x_of_lt hx hxe i hik, ← hq i hi,
            Perm.mulSwaps_apply_right _ p q (k - 1) hpp hqq hpq (by omega), hp i hik]
          rfl
        · have hi' : i = k - 1 := by omega
          subst hi'
          rw [E.cutOpen_face_edge_x_last hx hxe hk, Perm.mulSwaps_apply_of_forall_ne]
          · show E.rot (x ⟨k - 1, _⟩) = E.rot (E.edge (E.edge (x ⟨k - 1, _⟩)))
            rw [E.edge_edge]
          · intro n hn e
            rw [hp n (by omega)] at e
            exact hxe _ _ e
          · intro n hn e
            rw [hq n (by omega)] at e
            have := congrArg Fin.val (hy e)
            simp only at this
            omega
      · have h1' : ∀ i, x i ≠ d := fun i hi => h1 ⟨i, hi⟩
        have h2' : ∀ i, E.edge (x i) ≠ d := fun i hi => h2 ⟨i, hi⟩
        rw [E.cutOpen_face_inl_of_ne hx hxe h1' h2', Perm.mulSwaps_apply_of_forall_ne]
        · rfl
        · intro n hn e
          rw [hp n (by omega)] at e
          exact h1' _ e.symm
        · intro n hn e
          rw [hq n (by omega)] at e
          exact h2' _ e.symm

end PD

end Diagram

