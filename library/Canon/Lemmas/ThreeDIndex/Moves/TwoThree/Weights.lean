/-
Edge rows and cusp lattices under a 2–3 move.
-/
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Edges

/-!
# Rows and lattices under a 2–3 move

With the edges of the new triangulation read as the old edges and one more, a kept tetrahedron has
its old row, the new edge is the middle pair of each new tetrahedron, and the rows of an old edge
satisfy the six relations of the bipyramid.  Restriction to the old edges maps the new cusp lattice
onto the old one, bijectively.
-/

noncomputable section

open Finset Equiv ThreeDIndex.Moves

namespace TuraevViro.GluedTetrahedra

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

namespace TwoThreeMove

variable {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : TwoThreeMove T T')
  {E : Option T.Edge ≃ T'.Edge}

/-- A kept tetrahedron keeps its rows. -/
theorem edgeCount_keep
    (hE : ∀ t a c, a ≠ c → E.symm (T'.joinEdge t a c) = m.edgeOrigin t a c)
    (t : {t : T.Tet // t ∉ Set.range m.oldTet}) (j : Fin 3) (o : Option T.Edge) :
    (T'.edgeCount (E o) (m.keep t).1 j : ℤ) = o.elim 0 fun e => (T.edgeCount e t.1 j : ℤ) := by
  classical
  obtain ⟨n, hn, rfl⟩ := exists_pairIndex_eq j
  have h {a c : Fin 4} (hac : a ≠ c) :
      T'.joinEdge (m.keep t).1 a c = E o ↔ some (T.joinEdge t.1 a c) = o := by
    rw [← m.edgeOrigin_keep t a c, ← hE _ _ _ hac, Equiv.symm_apply_eq]
  rw [T'.incidence_pairIndex (E o) _ hn]
  simp only [h (hn.ne (show (0 : Fin 4) ≠ 1 by decide)), h (hn.ne (show (2 : Fin 4) ≠ 3 by decide))]
  cases o with
  | none => simp
  | some e =>
    simp only [Option.elim_some, T.incidence_pairIndex e _ hn, Option.some.injEq]

open Classical in
/-- The indicator of an edge at the names of two vertices. -/
def nameIndicator (o : Option T.Edge) (u w : Fin 5) : ℤ :=
  if m.nameEdge u w = o then 1 else 0

/-- The rows of the two old tetrahedra in the names of the vertices. -/
theorem edgeCount_oldTet (e : T.Edge) (i : Fin 2) (c : Fin 3) :
    (T.edgeCount e (m.oldTet i.rev) (m.oldCoord i c) : ℤ) =
      m.nameIndicator (some e) (oldNames i c 0) (oldNames i c 1) +
        m.nameIndicator (some e) (oldNames i c 2) (oldNames i c 3) := by
  classical
  have h {a b : Fin 4} (hab : a ≠ b) :
      T.joinEdge (m.oldTet i.rev) (m.oldVertex i.rev (oldNames i c a))
        (m.oldVertex i.rev (oldNames i c b)) = e ↔
      m.nameEdge (oldNames i c a) (oldNames i c b) = some e := by
    have hn := m.nameEdge_label i.rev ((m.injective_oldVertex_names i c).ne hab)
    rw [m.oldLabel_oldVertex (oldNames_ne i c a), m.oldLabel_oldVertex (oldNames_ne i c b)] at hn
    rw [hn, Option.some.injEq]
  rw [m.oldCoord_apply,
    T.incidence_pairIndex e _ (m.injective_oldVertex_names i c)]
  simp only [nameIndicator, h (show (0 : Fin 4) ≠ 1 by decide), h (show (2 : Fin 4) ≠ 3 by decide)]

/-- The rows of the three new tetrahedra in the names of the vertices. -/
theorem edgeCount_newTet
    (hE : ∀ t a c, a ≠ c → E.symm (T'.joinEdge t a c) = m.edgeOrigin t a c)
    (o : Option T.Edge) (k : Fin 3) (c : Fin 3) :
    (T'.edgeCount (E o) (m.newTet k) (m.newCoord k c) : ℤ) =
      m.nameIndicator o (newNames k c 0) (newNames k c 1) +
        m.nameIndicator o (newNames k c 2) (newNames k c 3) := by
  classical
  have h {a b : Fin 4} (hab : a ≠ b) :
      T'.joinEdge (m.newTet k) (m.newVertex k (newNames k c a))
        (m.newVertex k (newNames k c b)) = E o ↔
      m.nameEdge (newNames k c a) (newNames k c b) = o := by
    rw [← Equiv.symm_apply_eq, hE _ _ _ ((m.injective_newVertex_names k c).ne hab),
      m.edgeOrigin_newTet, m.newLabel_newVertex (newNames_ne k c a),
      m.newLabel_newVertex (newNames_ne k c b)]
  rw [m.newCoord_apply,
    T'.incidence_pairIndex (E o) _ (m.injective_newVertex_names k c)]
  simp only [nameIndicator, h (show (0 : Fin 4) ≠ 1 by decide), h (show (2 : Fin 4) ≠ 3 by decide)]

/-- The rows of an old edge satisfy the six relations. -/
theorem bipyramidRelation_edgeCount
    (hE : ∀ t a c, a ≠ c → E.symm (T'.joinEdge t a c) = m.edgeOrigin t a c) (e : T.Edge) :
    BipyramidRelation (fun i c => (T.edgeCount e (m.oldTet i.rev) (m.oldCoord i c) : ℤ))
      (fun k c => (T'.edgeCount (E (some e)) (m.newTet k) (m.newCoord k c) : ℤ)) := by
  simp only [m.edgeCount_oldTet, m.edgeCount_newTet hE]
  refine bipyramidRelation_edge _ ?_
  simp [nameIndicator, nameEdge, IsPole]

/-- The new edge is the first edge of the middle pair of each new tetrahedron. -/
theorem edgeCount_none
    (hE : ∀ t a c, a ≠ c → E.symm (T'.joinEdge t a c) = m.edgeOrigin t a c) (k c : Fin 3) :
    (T'.edgeCount (E none) (m.newTet k) (m.newCoord k c) : ℤ) = if c = 1 then 1 else 0 := by
  classical
  have h1 : ∀ k c, (IsPole (newNames k c 0) ∧ IsPole (newNames k c 1)) ↔ c = 1 := by
    unfold IsPole
    decide +kernel
  have h2 : ∀ k c, ¬(IsPole (newNames k c 2) ∧ IsPole (newNames k c 3)) := by
    unfold IsPole
    decide +kernel
  rw [m.edgeCount_newTet hE]
  by_cases hc : c = 1
  · subst hc
    simp [nameIndicator, nameEdge, (h1 k 1).2 rfl, h2 k 1]
  · simp [nameIndicator, nameEdge, mt (h1 k c).1 hc, h2 k c, hc]

/-- An element of the new cusp lattice restricts to one of the old. -/
theorem restrict_mem_cuspLattice
    (hE : ∀ t a c, a ≠ c → E (some (T.joinEdge t a c)) = m.edgeImage t a c)
    {s : T'.Edge → ℤ} (hs : s ∈ T'.cuspLattice) :
    (fun e => s (E (some e))) ∈ T.cuspLattice := by
  obtain ⟨u, hu⟩ := T'.mem_cuspLattice_iff.1 hs
  refine T.mem_cuspLattice_iff.2 ⟨fun h => u (Quot.lift m.cuspImage ?_ h), fun t a b hab => ?_⟩
  · rintro x y ⟨f, hx, ha, hy⟩
    have := (m.image_neighbourSide (T.side (f, false))).2 x.2 ha
    rw [neighbourSide_side_false, gluingPerm_side_false, ← hy, ← hx] at this
    exact this.symm
  show (s (E _) : ℚ) = u (m.cuspImage (t, a)) + u (m.cuspImage (t, b))
  rw [hE t a b hab]
  by_cases ht : t ∈ Set.range m.oldTet
  · obtain ⟨j, rfl⟩ := ht
    set v := m.oldLabel j a
    set w := m.oldLabel j b
    obtain ⟨hv, hw, -⟩ := freeNewTet_spec v w
    rw [m.edgeImage_oldTet, m.cuspImage_oldTet, m.cuspImage_oldTet, ← m.newCusp_eq hv,
      ← m.newCusp_eq hw, newEdge,
      hu _ _ _ ((m.newVertex_injOn _).ne hv hw ((m.oldLabel_injective j).ne hab))]
  · rw [m.edgeImage_keep ⟨t, ht⟩, m.cuspImage_keep ⟨t, ht⟩, m.cuspImage_keep ⟨t, ht⟩,
      hu _ _ _ hab]

/-- An element of the old cusp lattice has exactly one extension to the new edge. -/
theorem existsUnique_extend_mem_cuspLattice
    (hE : ∀ t a c, a ≠ c → E.symm (T'.joinEdge t a c) = m.edgeOrigin t a c)
    {w : T.Edge → ℤ} (hw : w ∈ T.cuspLattice) :
    ∃! z, (fun e => extendWeight w z (E.symm e)) ∈ T'.cuspLattice := by
  obtain ⟨u, hu⟩ := T.mem_cuspLattice_iff.1 hw
  have hold {v x : Fin 5} (hvx : v ≠ x) (hp : ¬(IsPole v ∧ IsPole x)) :
      (w (m.oldEdge v x) : ℚ) = u (m.oldCusp v) + u (m.oldCusp x) := by
    obtain ⟨hv, hx, -⟩ := freeOldTet_spec v x fun h => hp ⟨h.1, h.2.1⟩
    rw [← m.oldCusp_eq hv, ← m.oldCusp_eq hx, oldEdge,
      hu _ _ _ ((m.oldVertex_injOn _).ne hv hx hvx)]
  have e02 := hold (v := 0) (x := 2) (by decide) (by simp [IsPole])
  have e34 := hold (v := 3) (x := 4) (by decide) (by simp [IsPole])
  have e23 := hold (v := 2) (x := 3) (by decide) (by simp [IsPole])
  refine ⟨w (m.oldEdge 0 2) + w (m.oldEdge 3 4) - w (m.oldEdge 2 3), ?_, fun z hz => ?_⟩
  · refine T'.mem_cuspLattice_iff.2 ⟨fun h => u (Quot.lift m.cuspOrigin ?_ h), fun t a b hab => ?_⟩
    · rintro x y ⟨f, hx, ha, hy⟩
      have := (m.origin_neighbourSide (T'.side (f, false))).2 x.2 ha
      rw [neighbourSide_side_false, gluingPerm_side_false, ← hy, ← hx] at this
      exact this.symm
    show (extendWeight w _ (E.symm _) : ℚ) = u (m.cuspOrigin (t, a)) + u (m.cuspOrigin (t, b))
    rw [hE t a b hab]
    by_cases ht : t ∈ Set.range m.newTet
    · obtain ⟨k, rfl⟩ := ht
      rw [m.edgeOrigin_newTet, m.cuspOrigin_newTet, m.cuspOrigin_newTet]
      have hne := (m.newLabel_injective k).ne hab
      generalize m.newLabel k a = v, m.newLabel k b = x at hne ⊢
      by_cases hp : IsPole v ∧ IsPole x
      · rw [nameEdge, if_pos hp, extendWeight_none]
        push_cast
        obtain ⟨hv | hv, hx | hx⟩ := hp <;> subst hv hx
        · exact absurd rfl hne
        · linarith
        · linarith
        · exact absurd rfl hne
      · rw [nameEdge, if_neg hp, extendWeight_some]
        exact hold hne hp
    · obtain ⟨s, hs⟩ := m.keep.surjective ⟨t, ht⟩
      obtain rfl : (m.keep s).1 = t := congrArg Subtype.val hs
      rw [m.edgeOrigin_keep, m.cuspOrigin_keep, m.cuspOrigin_keep, extendWeight_some, hu _ _ _ hab]
  · obtain ⟨v, hv⟩ := T'.mem_cuspLattice_iff.1 hz
    have hnew {x y : Fin 5} (hxy : x ≠ y) (hx : x ≠ missedNew 0) (hy : y ≠ missedNew 0) :
        (extendWeight w z (m.nameEdge x y) : ℚ) =
          v (T'.cuspAt (m.newTet 0) (m.newVertex 0 x)) +
            v (T'.cuspAt (m.newTet 0) (m.newVertex 0 y)) := by
      have hne := (m.newVertex_injOn 0).ne hx hy hxy
      have := hv (m.newTet 0) _ _ hne
      rwa [hE _ _ _ hne, m.edgeOrigin_newTet, m.newLabel_newVertex hx, m.newLabel_newVertex hy]
        at this
    have h04 := hnew (x := 0) (y := 4) (by decide) (by decide) (by decide)
    have h02 := hnew (x := 0) (y := 2) (by decide) (by decide) (by decide)
    have h34 := hnew (x := 3) (y := 4) (by decide) (by decide) (by decide)
    have h23 := hnew (x := 2) (y := 3) (by decide) (by decide) (by decide)
    simp [nameEdge, IsPole, extendWeight] at h04 h02 h34 h23
    have : (z : ℚ) = w (m.oldEdge 0 2) + w (m.oldEdge 3 4) - w (m.oldEdge 2 3) := by linarith
    exact_mod_cast this

end TwoThreeMove

end TuraevViro.GluedTetrahedra

end
