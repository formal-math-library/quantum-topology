/-
The edges, cusps and cusp lattices of the two sides of a 2–3 move.
-/
import Canon.Lemmas.ThreeDIndex.EdgeLift
import Canon.Lemmas.ThreeDIndex.Moves.Lattice
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Labels
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Turning

/-!
# Edges and cusps under a 2–3 move

An edge of the bipyramid other than the new one is given by the names of its ends, in the old as
well as in the new tetrahedra.  So the edges of the new triangulation are those of the old one and
one more, with rows satisfying the relations of the bipyramid, and the cusps are the same.  An
element of the old cusp lattice has exactly one extension to the new edge.
-/

noncomputable section

open Finset Equiv ThreeDIndex.Moves

namespace TuraevViro.GluedTetrahedra

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- A new tetrahedron with the vertices named `u` and `w`. -/
def freeNewTet (u w : Fin 5) : Fin 3 :=
  if u ≠ 1 ∧ w ≠ 1 then 0 else if u ≠ 2 ∧ w ≠ 2 then 1 else 2

/-- An old tetrahedron with the vertices named `u` and `w`. -/
def freeOldTet (u w : Fin 5) : Fin 2 :=
  if u ≠ 4 ∧ w ≠ 4 then 0 else 1

theorem freeNewTet_spec : ∀ u w : Fin 5,
    u ≠ missedNew (freeNewTet u w) ∧ w ≠ missedNew (freeNewTet u w) ∧
      freeNewTet u w = freeNewTet w u := by
  decide

theorem freeOldTet_spec : ∀ u w : Fin 5, ¬(IsPole u ∧ IsPole w ∧ u ≠ w) →
    u ≠ missedOld (freeOldTet u w) ∧ w ≠ missedOld (freeOldTet u w) ∧
      freeOldTet u w = freeOldTet w u := by
  unfold IsPole
  decide

/-- Each old tetrahedron has a pole. -/
theorem exists_pole_ne : ∀ j : Fin 2, ∃ p, IsPole p ∧ p ≠ missedOld j := by
  unfold IsPole
  decide

namespace TwoThreeMove

variable {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : TwoThreeMove T T')

/-- The edge between the vertices named `u` and `w` in the new triangulation. -/
def newEdge (u w : Fin 5) : T'.Edge :=
  T'.joinEdge (m.newTet (freeNewTet u w)) (m.newVertex (freeNewTet u w) u)
    (m.newVertex (freeNewTet u w) w)

/-- The edge between the vertices named `u` and `w`, not both poles, in the old triangulation. -/
def oldEdge (u w : Fin 5) : T.Edge :=
  T.joinEdge (m.oldTet (freeOldTet u w)) (m.oldVertex (freeOldTet u w) u)
    (m.oldVertex (freeOldTet u w) w)

open Classical in
/-- The old edge with the given names of its ends, none at the new edge. -/
def nameEdge (u w : Fin 5) : Option T.Edge :=
  if IsPole u ∧ IsPole w then none else some (m.oldEdge u w)

/-- The cusp of the vertex named `v` in the old triangulation. -/
def oldCusp (v : Fin 5) : T.Cusp :=
  T.cuspAt (m.oldTet (freeOldTet v v)) (m.oldVertex (freeOldTet v v) v)

/-- The cusp of the vertex named `v` in the new triangulation. -/
def newCusp (v : Fin 5) : T'.Cusp :=
  T'.cuspAt (m.newTet (freeNewTet v v)) (m.newVertex (freeNewTet v v) v)

/-- An inner side of the bipyramid leads to the other old tetrahedron and keeps the names. -/
theorem neighbourSide_pole {j : Fin 2} {b : Fin 4} (h : IsPole (m.oldLabel j b)) :
    (T.neighbourSide (m.oldTet j) b).1 = m.oldTet j.rev ∧
      ∀ v, v ≠ b → m.oldLabel j.rev (T.gluingPerm (m.oldTet j) b v) = m.oldLabel j v := by
  have h0 := m.oldLabel_oldVertex (show (0 : Fin 5) ≠ missedOld 0 by decide)
  obtain ⟨hn, hg⟩ := m.neighbourSide_inner h0
  have hpole : ∀ (j : Fin 2) (v : Fin 5), IsPole v → v ≠ missedOld j →
      (j = 0 ∧ v = 0) ∨ (j = 1 ∧ v = 4) := by
    unfold IsPole
    decide
  obtain ⟨rfl, hb⟩ | ⟨rfl, hb⟩ := hpole j _ h (m.oldLabel_ne j b)
  · obtain rfl : b = m.oldVertex 0 0 := by rw [← hb, m.oldVertex_oldLabel]
    exact ⟨congrArg Prod.fst hn, hg⟩
  · obtain rfl : b = m.oldVertex 1 4 := by rw [← hb, m.oldVertex_oldLabel]
    have hn' := T.neighbourSide_neighbourSide (m.oldTet 0) (m.oldVertex 0 0)
    have hg' := T.gluingPerm_neighbourSide (m.oldTet 0) (m.oldVertex 0 0)
    rw [hn] at hn' hg'
    rw [hn', hg']
    refine ⟨rfl, fun v hv => ?_⟩
    have hw : (T.gluingPerm (m.oldTet 0) (m.oldVertex 0 0)).symm v ≠ m.oldVertex 0 0 := fun e => hv
      (by
        rw [← Equiv.apply_symm_apply (T.gluingPerm (m.oldTet 0) (m.oldVertex 0 0)) v, e,
          gluingPerm_apply_self, hn])
    have := hg _ hw
    rw [Equiv.apply_symm_apply] at this
    exact this.symm

theorem newEdge_eq {k : Fin 3} {u w : Fin 5} (huw : u ≠ w) (hu : u ≠ missedNew k)
    (hw : w ≠ missedNew k) :
    T'.joinEdge (m.newTet k) (m.newVertex k u) (m.newVertex k w) = m.newEdge u w := by
  obtain ⟨hu', hw', -⟩ := freeNewTet_spec u w
  rw [newEdge]
  generalize freeNewTet u w = l at hu' hw' ⊢
  rcases eq_or_ne k l with rfl | hkl
  · rfl
  have hl := m.newLabel_newVertex (missedNew_injective.ne hkl.symm)
  obtain ⟨hn, hg⟩ := m.neighbourSide_newTet hkl hl
  have hne {v : Fin 5} (hv : v ≠ missedNew k) (hv' : v ≠ missedNew l) :
      m.newVertex k v ≠ m.newVertex k (missedNew l) := fun e =>
    hv' (by rw [← m.newLabel_newVertex hv, e, hl])
  have hlab {v : Fin 5} (hv : v ≠ missedNew k) (hv' : v ≠ missedNew l) :
      T'.gluingPerm (m.newTet k) (m.newVertex k (missedNew l)) (m.newVertex k v) =
        m.newVertex l v :=
    m.newLabel_injective l (by
      rw [hg _ (hne hv hv'), m.newLabel_newVertex hv, m.newLabel_newVertex hv'])
  rw [← T'.joinEdge_neighbourSide (fun e => huw ((m.newVertex_injOn k) hu hw e)) (hne hu hu')
    (hne hw hw'), hn, hlab hu hu', hlab hw hw']

theorem newCusp_eq {k : Fin 3} {v : Fin 5} (hv : v ≠ missedNew k) :
    T'.cuspAt (m.newTet k) (m.newVertex k v) = m.newCusp v := by
  obtain ⟨hv', -, -⟩ := freeNewTet_spec v v
  rw [newCusp]
  generalize freeNewTet v v = l at hv' ⊢
  rcases eq_or_ne k l with rfl | hkl
  · rfl
  have hl := m.newLabel_newVertex (missedNew_injective.ne hkl.symm)
  obtain ⟨hn, hg⟩ := m.neighbourSide_newTet hkl hl
  have hne : m.newVertex k v ≠ m.newVertex k (missedNew l) := fun e =>
    hv' (by rw [← m.newLabel_newVertex hv, e, hl])
  rw [← T'.cuspAt_neighbourSide hne, hn]
  congr 1
  exact m.newLabel_injective l (by
    rw [hg _ hne, m.newLabel_newVertex hv, m.newLabel_newVertex hv'])

theorem oldEdge_eq {j : Fin 2} {u w : Fin 5} (huw : u ≠ w) (hu : u ≠ missedOld j)
    (hw : w ≠ missedOld j) :
    T.joinEdge (m.oldTet j) (m.oldVertex j u) (m.oldVertex j w) = m.oldEdge u w := by
  have key : ∀ (j : Fin 2) (u w : Fin 5), u ≠ missedOld j → w ≠ missedOld j →
      j = freeOldTet u w ∨ (¬IsPole u ∧ ¬IsPole w ∧ freeOldTet u w = j.rev) := by
    unfold IsPole
    decide
  obtain rfl | ⟨hu0, hw0, hj⟩ := key j u w hu hw
  · rfl
  obtain ⟨p, hp, hpj⟩ := exists_pole_ne j
  have hpl := m.oldLabel_oldVertex hpj
  obtain ⟨hn, hg⟩ := m.neighbourSide_pole (b := m.oldVertex j p) (hpl.symm ▸ hp)
  have hne {v : Fin 5} (hv : v ≠ missedOld j) (hv0 : ¬IsPole v) :
      m.oldVertex j v ≠ m.oldVertex j p := fun e =>
    hv0 ((m.oldVertex_injOn j hv hpj e) ▸ hp)
  have hlab {v : Fin 5} (hv : v ≠ missedOld j) (hv0 : ¬IsPole v) :
      T.gluingPerm (m.oldTet j) (m.oldVertex j p) (m.oldVertex j v) = m.oldVertex j.rev v :=
    m.oldLabel_injective _ (by
      rw [hg _ (hne hv hv0), m.oldLabel_oldVertex hv,
        m.oldLabel_oldVertex fun (e : v = missedOld j.rev) =>
          hv0 (by rw [e]; exact isPole_missedOld _)])
  rw [oldEdge, hj, ← T.joinEdge_neighbourSide (fun e => huw (m.oldVertex_injOn j hu hw e))
    (hne hu hu0) (hne hw hw0), hn, hlab hu hu0, hlab hw hw0]

theorem oldCusp_eq {j : Fin 2} {v : Fin 5} (hv : v ≠ missedOld j) :
    T.cuspAt (m.oldTet j) (m.oldVertex j v) = m.oldCusp v := by
  have key : ∀ (j : Fin 2) (v : Fin 5), v ≠ missedOld j →
      j = freeOldTet v v ∨ (¬IsPole v ∧ freeOldTet v v = j.rev) := by
    unfold IsPole
    decide
  obtain rfl | ⟨hv0, hj⟩ := key j v hv
  · rfl
  obtain ⟨p, hp, hpj⟩ := exists_pole_ne j
  have hpl := m.oldLabel_oldVertex hpj
  obtain ⟨hn, hg⟩ := m.neighbourSide_pole (b := m.oldVertex j p) (hpl.symm ▸ hp)
  have hne : m.oldVertex j v ≠ m.oldVertex j p := fun e =>
    hv0 ((m.oldVertex_injOn j hv hpj e) ▸ hp)
  rw [oldCusp, hj, ← T.cuspAt_neighbourSide hne, hn]
  congr 1
  exact m.oldLabel_injective _ (by
    rw [hg _ hne, m.oldLabel_oldVertex hv,
      m.oldLabel_oldVertex fun (e : v = missedOld j.rev) =>
        hv0 (by rw [e]; exact isPole_missedOld _)])

theorem newEdge_label (k : Fin 3) {a c : Fin 4} (h : a ≠ c) :
    T'.joinEdge (m.newTet k) a c = m.newEdge (m.newLabel k a) (m.newLabel k c) := by
  rw [← m.newEdge_eq ((m.newLabel_injective k).ne h) (m.newLabel_ne k a) (m.newLabel_ne k c),
    m.newVertex_newLabel, m.newVertex_newLabel]

theorem oldEdge_label (j : Fin 2) {a c : Fin 4} (h : a ≠ c) :
    T.joinEdge (m.oldTet j) a c = m.oldEdge (m.oldLabel j a) (m.oldLabel j c) := by
  rw [← m.oldEdge_eq ((m.oldLabel_injective j).ne h) (m.oldLabel_ne j a) (m.oldLabel_ne j c),
    m.oldVertex_oldLabel, m.oldVertex_oldLabel]

theorem nameEdge_label (j : Fin 2) {a c : Fin 4} (h : a ≠ c) :
    m.nameEdge (m.oldLabel j a) (m.oldLabel j c) = some (T.joinEdge (m.oldTet j) a c) := by
  have key : ∀ (j : Fin 2) (u w : Fin 5), u ≠ missedOld j → w ≠ missedOld j → u ≠ w →
      ¬(IsPole u ∧ IsPole w) := by
    unfold IsPole
    decide
  rw [nameEdge, if_neg (key j _ _ (m.oldLabel_ne j a) (m.oldLabel_ne j c)
    ((m.oldLabel_injective j).ne h)), m.oldEdge_label j h]

theorem newEdge_comm (u w : Fin 5) : m.newEdge u w = m.newEdge w u := by
  rw [newEdge, newEdge, (freeNewTet_spec u w).2.2, joinEdge, joinEdge, TetEdge.join_comm]

theorem nameEdge_comm (u w : Fin 5) : m.nameEdge u w = m.nameEdge w u := by
  by_cases h : IsPole u ∧ IsPole w
  · rw [nameEdge, nameEdge, if_pos h, if_pos h.symm]
  · rw [nameEdge, nameEdge, if_neg h, if_neg fun h' => h h'.symm, oldEdge, oldEdge,
      (freeOldTet_spec u w fun h' => h ⟨h'.1, h'.2.1⟩).2.2, joinEdge, joinEdge, TetEdge.join_comm]

open Classical in
/-- The edge of the new triangulation at two vertices of an old tetrahedron. -/
def edgeImage (t : T.Tet) (a c : Fin 4) : T'.Edge :=
  if h : t ∈ Set.range m.oldTet then m.newEdge (m.oldLabel h.choose a) (m.oldLabel h.choose c)
  else T'.joinEdge (m.keep ⟨t, h⟩).1 a c

open Classical in
/-- The old edge, if any, at two vertices of a new tetrahedron. -/
def edgeOrigin (t : T'.Tet) (a c : Fin 4) : Option T.Edge :=
  if h : t ∈ Set.range m.newTet then m.nameEdge (m.newLabel h.choose a) (m.newLabel h.choose c)
  else some (T.joinEdge (m.keep.symm ⟨t, h⟩).1 a c)

open Classical in
/-- The new cusp at a vertex of an old tetrahedron. -/
def cuspImage (x : T.Tet × Fin 4) : T'.Cusp :=
  if h : x.1 ∈ Set.range m.oldTet then m.newCusp (m.oldLabel h.choose x.2)
  else T'.cuspAt (m.keep ⟨x.1, h⟩).1 x.2

open Classical in
/-- The old cusp at a vertex of a new tetrahedron. -/
def cuspOrigin (x : T'.Tet × Fin 4) : T.Cusp :=
  if h : x.1 ∈ Set.range m.newTet then m.oldCusp (m.newLabel h.choose x.2)
  else T.cuspAt (m.keep.symm ⟨x.1, h⟩).1 x.2

theorem edgeImage_oldTet (j : Fin 2) (a c : Fin 4) :
    m.edgeImage (m.oldTet j) a c = m.newEdge (m.oldLabel j a) (m.oldLabel j c) := by
  have h : m.oldTet j ∈ Set.range m.oldTet := ⟨j, rfl⟩
  rw [edgeImage, dif_pos h, m.oldTet_injective h.choose_spec]

theorem edgeOrigin_newTet (k : Fin 3) (a c : Fin 4) :
    m.edgeOrigin (m.newTet k) a c = m.nameEdge (m.newLabel k a) (m.newLabel k c) := by
  have h : m.newTet k ∈ Set.range m.newTet := ⟨k, rfl⟩
  rw [edgeOrigin, dif_pos h, m.newTet_injective h.choose_spec]

theorem cuspImage_oldTet (j : Fin 2) (a : Fin 4) :
    m.cuspImage (m.oldTet j, a) = m.newCusp (m.oldLabel j a) := by
  have h : m.oldTet j ∈ Set.range m.oldTet := ⟨j, rfl⟩
  rw [cuspImage, dif_pos h, m.oldTet_injective h.choose_spec]

theorem cuspOrigin_newTet (k : Fin 3) (a : Fin 4) :
    m.cuspOrigin (m.newTet k, a) = m.oldCusp (m.newLabel k a) := by
  have h : m.newTet k ∈ Set.range m.newTet := ⟨k, rfl⟩
  rw [cuspOrigin, dif_pos h, m.newTet_injective h.choose_spec]

theorem edgeImage_keep (t : {t : T.Tet // t ∉ Set.range m.oldTet}) (a c : Fin 4) :
    m.edgeImage t.1 a c = T'.joinEdge (m.keep t).1 a c := by
  rw [edgeImage, dif_neg t.2]

theorem edgeOrigin_keep (t : {t : T.Tet // t ∉ Set.range m.oldTet}) (a c : Fin 4) :
    m.edgeOrigin (m.keep t).1 a c = some (T.joinEdge t.1 a c) := by
  rw [edgeOrigin, dif_neg (m.keep t).2]
  simp

theorem cuspImage_keep (t : {t : T.Tet // t ∉ Set.range m.oldTet}) (a : Fin 4) :
    m.cuspImage (t.1, a) = T'.cuspAt (m.keep t).1 a := by
  rw [cuspImage, dif_neg t.2]

theorem cuspOrigin_keep (t : {t : T.Tet // t ∉ Set.range m.oldTet}) (a : Fin 4) :
    m.cuspOrigin ((m.keep t).1, a) = T.cuspAt t.1 a := by
  rw [cuspOrigin, dif_neg (m.keep t).2]
  simp

/-- Corresponding sides have corresponding edges and cusps. -/
theorem image_sideCorr {x : T.Tet × Fin 4} {x' : T'.Tet × Fin 4} {φ : Perm (Fin 4)}
    (h : m.SideCorr x x' φ) :
    (∀ a c, a ≠ c → a ≠ x.2 → c ≠ x.2 →
        m.edgeImage x.1 a c = T'.joinEdge x'.1 (φ a) (φ c) ∧
          m.edgeOrigin x'.1 (φ a) (φ c) = some (T.joinEdge x.1 a c)) ∧
      ∀ a, a ≠ x.2 → m.cuspImage (x.1, a) = T'.cuspAt x'.1 (φ a) ∧
        m.cuspOrigin (x'.1, φ a) = T.cuspAt x.1 a := by
  obtain ⟨hx, rfl, rfl⟩ | ⟨j, k, hj, hl, rfl, rfl⟩ := h.cases
  · exact ⟨fun a c _ _ _ => ⟨m.edgeImage_keep ⟨x.1, hx⟩ a c, m.edgeOrigin_keep ⟨x.1, hx⟩ a c⟩,
      fun a _ => ⟨m.cuspImage_keep ⟨x.1, hx⟩ a, m.cuspOrigin_keep ⟨x.1, hx⟩ a⟩⟩
  refine ⟨fun a c hac ha hc => ?_, fun a ha => ?_⟩ <;> rw [hj]
  · rw [m.edgeImage_oldTet, m.edgeOrigin_newTet,
      m.newEdge_label k ((m.outerMap j k).injective.ne hac), m.newLabel_outerMap_of_ne hl ha,
      m.newLabel_outerMap_of_ne hl hc, m.nameEdge_label j hac]
    exact ⟨rfl, rfl⟩
  · rw [m.cuspImage_oldTet, m.cuspOrigin_newTet, m.newLabel_outerMap_of_ne hl ha,
      ← m.newCusp_eq (m.oldLabel_ne j a ∘ fun e => absurd
        (m.oldLabel_injective j (e.trans hl.symm)) ha : m.oldLabel j a ≠ missedNew k),
      ← m.oldCusp_eq (m.oldLabel_ne j a), m.oldVertex_oldLabel]
    refine ⟨congrArg _ (m.newLabel_injective k ?_), rfl⟩
    rw [m.newLabel_newVertex fun e => ha (m.oldLabel_injective j (e.trans hl.symm)),
      m.newLabel_outerMap_of_ne hl ha]

/-- The images of edges and cusps respect the gluings of the old triangulation. -/
theorem image_neighbourSide (x : T.Tet × Fin 4) :
    (∀ a c, a ≠ c → a ≠ x.2 → c ≠ x.2 →
        m.edgeImage (T.neighbourSide x.1 x.2).1 (T.gluingPerm x.1 x.2 a)
          (T.gluingPerm x.1 x.2 c) = m.edgeImage x.1 a c) ∧
      ∀ a, a ≠ x.2 → m.cuspImage ((T.neighbourSide x.1 x.2).1, T.gluingPerm x.1 x.2 a) =
        m.cuspImage (x.1, a) := by
  by_cases h : ∀ j, x.1 = m.oldTet j → ¬IsPole (m.oldLabel j x.2)
  · obtain ⟨x', φ, hx⟩ := m.exists_sideCorr h
    obtain ⟨y', ψ, hy⟩ := m.exists_sideCorr_neighbourSide hx
    obtain ⟨hn, hg⟩ := m.glue_outer x x' φ hx y' ψ hy
    have hne {a : Fin 4} (ha : a ≠ x.2) :
        T.gluingPerm x.1 x.2 a ≠ (T.neighbourSide x.1 x.2).2 :=
      T.gluingPerm_apply_self x.1 x.2 ▸ (T.gluingPerm x.1 x.2).injective.ne ha
    have hne' {a : Fin 4} (ha : a ≠ x.2) : φ a ≠ x'.2 := hx.apply ▸ φ.injective.ne ha
    have hg' (a : Fin 4) : ψ (T.gluingPerm x.1 x.2 a) = T'.gluingPerm x'.1 x'.2 (φ a) := by
      simp [hg, Perm.mul_apply]
    refine ⟨fun a c hac ha hc => ?_, fun a ha => ?_⟩
    · rw [((m.image_sideCorr hy).1 _ _ ((T.gluingPerm x.1 x.2).injective.ne hac) (hne ha)
        (hne hc)).1, ((m.image_sideCorr hx).1 a c hac ha hc).1, ← hn, hg', hg',
        T'.joinEdge_neighbourSide (φ.injective.ne hac) (hne' ha) (hne' hc)]
    · rw [((m.image_sideCorr hy).2 _ (hne ha)).1, ((m.image_sideCorr hx).2 a ha).1, ← hn, hg',
        T'.cuspAt_neighbourSide (hne' ha)]
  · push Not at h
    obtain ⟨j, hj, hp⟩ := h
    obtain ⟨hn, hg⟩ := m.neighbourSide_pole hp
    rw [hj, hn]
    refine ⟨fun a c _ ha hc => ?_, fun a ha => ?_⟩
    · rw [m.edgeImage_oldTet, m.edgeImage_oldTet, hg a ha, hg c hc]
    · rw [m.cuspImage_oldTet, m.cuspImage_oldTet, hg a ha]

/-- The origins of edges and cusps respect the gluings of the new triangulation. -/
theorem origin_neighbourSide (x' : T'.Tet × Fin 4) :
    (∀ a c, a ≠ c → a ≠ x'.2 → c ≠ x'.2 →
        m.edgeOrigin (T'.neighbourSide x'.1 x'.2).1 (T'.gluingPerm x'.1 x'.2 a)
          (T'.gluingPerm x'.1 x'.2 c) = m.edgeOrigin x'.1 a c) ∧
      ∀ a, a ≠ x'.2 → m.cuspOrigin ((T'.neighbourSide x'.1 x'.2).1, T'.gluingPerm x'.1 x'.2 a) =
        m.cuspOrigin (x'.1, a) := by
  obtain ⟨k, l, hkl, hx, hl⟩ | ⟨x, φ, hx⟩ := m.inner_or_sideCorr x'
  · obtain ⟨hn, hg⟩ := m.neighbourSide_newTet hkl hl
    rw [hx, congrArg Prod.fst hn]
    refine ⟨fun a c _ ha hc => ?_, fun a ha => ?_⟩
    · rw [m.edgeOrigin_newTet, m.edgeOrigin_newTet, hg a ha, hg c hc]
    · rw [m.cuspOrigin_newTet, m.cuspOrigin_newTet, hg a ha]
  · obtain ⟨y', ψ, hy⟩ := m.exists_sideCorr_neighbourSide hx
    obtain ⟨hn, hg⟩ := m.glue_outer x x' φ hx y' ψ hy
    have hne {a : Fin 4} (ha : a ≠ x'.2) : φ⁻¹ a ≠ x.2 := fun e =>
      ha (by rw [← hx.apply, ← e, Perm.inv_def, Equiv.apply_symm_apply])
    have hne' {a : Fin 4} (ha : a ≠ x'.2) :
        T.gluingPerm x.1 x.2 (φ⁻¹ a) ≠ (T.neighbourSide x.1 x.2).2 :=
      T.gluingPerm_apply_self x.1 x.2 ▸ (T.gluingPerm x.1 x.2).injective.ne (hne ha)
    rw [hn, hg]
    refine ⟨fun a c hac ha hc => ?_, fun a ha => ?_⟩
    · have h1 := ((m.image_sideCorr hx).1 _ _ (φ⁻¹.injective.ne hac) (hne ha) (hne hc)).2
      simp only [Perm.inv_def, Equiv.apply_symm_apply] at h1
      rw [← Perm.inv_def] at h1
      rw [Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
        ((m.image_sideCorr hy).1 _ _ ((T.gluingPerm x.1 x.2).injective.ne (φ⁻¹.injective.ne hac))
          (hne' ha) (hne' hc)).2, h1,
        T.joinEdge_neighbourSide (φ⁻¹.injective.ne hac) (hne ha) (hne hc)]
    · have h1 := ((m.image_sideCorr hx).2 _ (hne ha)).2
      simp only [Perm.inv_def, Equiv.apply_symm_apply] at h1
      rw [← Perm.inv_def] at h1
      rw [Perm.mul_apply, Perm.mul_apply, ((m.image_sideCorr hy).2 _ (hne' ha)).2, h1,
        T.cuspAt_neighbourSide (hne ha)]

/-- The edges of the new triangulation are the old ones and one more. -/
theorem exists_edgeEquiv : ∃ E : Option T.Edge ≃ T'.Edge,
    (∀ t a c, a ≠ c → E (some (T.joinEdge t a c)) = m.edgeImage t a c) ∧
      ∀ t a c, a ≠ c → E.symm (T'.joinEdge t a c) = m.edgeOrigin t a c := by
  obtain ⟨f, hf⟩ := T.exists_edgeLift m.edgeImage
    (fun t a c _ => by
      by_cases h : t ∈ Set.range m.oldTet
      · obtain ⟨j, rfl⟩ := h
        rw [m.edgeImage_oldTet, m.edgeImage_oldTet, m.newEdge_comm]
      · rw [m.edgeImage_keep ⟨t, h⟩, m.edgeImage_keep ⟨t, h⟩, joinEdge, joinEdge,
          TetEdge.join_comm])
    (fun f a c hac ha hc => by
      have := (m.image_neighbourSide (T.side (f, false))).1 a c hac ha hc
      rwa [neighbourSide_side_false, gluingPerm_side_false] at this)
  obtain ⟨g, hg⟩ := T'.exists_edgeLift m.edgeOrigin
    (fun t a c _ => by
      by_cases h : t ∈ Set.range m.newTet
      · obtain ⟨k, rfl⟩ := h
        rw [m.edgeOrigin_newTet, m.edgeOrigin_newTet, m.nameEdge_comm]
      · obtain ⟨s, hs⟩ := m.keep.surjective ⟨t, h⟩
        obtain rfl : (m.keep s).1 = t := congrArg Subtype.val hs
        rw [m.edgeOrigin_keep, m.edgeOrigin_keep, joinEdge, joinEdge, TetEdge.join_comm])
    (fun f a c hac ha hc => by
      have := (m.origin_neighbourSide (T'.side (f, false))).1 a c hac ha hc
      rwa [neighbourSide_side_false, gluingPerm_side_false] at this)
  have h04 : m.newVertex (freeNewTet 0 4) 0 ≠ m.newVertex (freeNewTet 0 4) 4 :=
    (m.newVertex_injOn _).ne (freeNewTet_spec 0 4).1 (freeNewTet_spec 0 4).2.1 (by decide)
  have hnone : g (m.newEdge 0 4) = none := by
    rw [newEdge, hg _ _ _ h04, m.edgeOrigin_newTet,
      m.newLabel_newVertex (freeNewTet_spec 0 4).1, m.newLabel_newVertex (freeNewTet_spec 0 4).2.1,
      nameEdge, if_pos ⟨Or.inl rfl, Or.inr rfl⟩]
  refine ⟨⟨fun o => o.elim (m.newEdge 0 4) f, g, fun o => ?_, fun e => ?_⟩, hf, hg⟩
  · cases o with
    | none => exact hnone
    | some e =>
      obtain ⟨t, a, c, hac, rfl⟩ := T.exists_joinEdge e
      show g (f _) = _
      rw [hf t a c hac]
      by_cases h : t ∈ Set.range m.oldTet
      · obtain ⟨j, rfl⟩ := h
        set u := m.oldLabel j a
        set w := m.oldLabel j c
        obtain ⟨hu, hw, -⟩ := freeNewTet_spec u w
        rw [m.edgeImage_oldTet, newEdge, hg _ _ _
          ((m.newVertex_injOn _).ne hu hw ((m.oldLabel_injective j).ne hac)),
          m.edgeOrigin_newTet, m.newLabel_newVertex hu, m.newLabel_newVertex hw,
          m.nameEdge_label j hac]
      · rw [m.edgeImage_keep ⟨t, h⟩, hg _ _ _ hac, m.edgeOrigin_keep]
  · obtain ⟨t, a, c, hac, rfl⟩ := T'.exists_joinEdge e
    show (g _).elim _ f = _
    rw [hg t a c hac]
    by_cases h : t ∈ Set.range m.newTet
    · obtain ⟨k, rfl⟩ := h
      rw [m.edgeOrigin_newTet, m.newEdge_label k hac]
      have hne := (m.newLabel_injective k).ne hac
      generalize m.newLabel k a = u, m.newLabel k c = w at hne ⊢
      by_cases hp : IsPole u ∧ IsPole w
      · rw [nameEdge, if_pos hp]
        obtain ⟨hu | hu, hw | hw⟩ := hp <;> subst hu hw
        · exact absurd rfl hne
        · rfl
        · exact m.newEdge_comm 0 4
        · exact absurd rfl hne
      · obtain ⟨hu, hw, -⟩ := freeOldTet_spec u w fun h' => hp ⟨h'.1, h'.2.1⟩
        rw [nameEdge, if_neg hp, oldEdge, Option.elim_some,
          hf _ _ _ ((m.oldVertex_injOn _).ne hu hw hne), m.edgeImage_oldTet,
          m.oldLabel_oldVertex hu, m.oldLabel_oldVertex hw]
    · obtain ⟨s, hs⟩ := m.keep.surjective ⟨t, h⟩
      obtain rfl : (m.keep s).1 = t := congrArg Subtype.val hs
      rw [m.edgeOrigin_keep, Option.elim_some, hf _ _ _ hac, m.edgeImage_keep]

end TwoThreeMove

end TuraevViro.GluedTetrahedra

end
