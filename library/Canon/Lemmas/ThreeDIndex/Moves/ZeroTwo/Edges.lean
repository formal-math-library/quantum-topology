/-
The edges of the two sides of a 0–2 move.
-/
import Canon.Lemmas.ThreeDIndex.EdgeLift
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.PullVertex

/-!
# Edges under a 0–2 move

An edge before the move other than the common edge of the two faces is one edge after it.  Every
edge after the move is one of these, one of the two halves of the common edge, or the new edge of
valence two.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- The edge from the first to the second vertex of an ordering. -/
theorem edge_leadingEdge (T : GluedTetrahedra M) (t : T.Tet) (π : Perm (Fin 4)) :
    T.edge t (leadingEdge π) = T.joinEdge t (π 0) (π 1) :=
  congrArg (T.edge t) (Subtype.ext (by simp [leadingEdge, TetEdge.join, TetEdge.mk']))

/-- The order of the ends does not matter. -/
theorem joinEdge_comm (T : GluedTetrahedra M) (t : T.Tet) (a c : Fin 4) :
    T.joinEdge t a c = T.joinEdge t c a := by
  rw [joinEdge, joinEdge, TetEdge.join_comm]

namespace ZeroTwoMove

variable {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T')

/-- The common edge of the two faces. -/
def splitEdge : T.Edge :=
  T.joinEdge (m.outerSide 0).1 (m.outerMap 0 0) (m.outerMap 0 1)

/-- The half of the common edge at the new tetrahedron `p`. -/
def halfEdge (p : Fin 2) : T'.Edge :=
  T'.joinEdge (m.pillow p) (m.label p 0) (m.label p 1)

/-- The new edge of valence two. -/
def middleEdge : T'.Edge :=
  T'.joinEdge (m.pillow 0) (m.label 0 2) (m.label 0 3)

/-- The two halves differ. -/
theorem halfEdge_ne : m.halfEdge 0 ≠ m.halfEdge 1 := by
  simpa only [halfEdge, ← edge_leadingEdge] using m.split

/-- The two new tetrahedra share their edges, apart from the halves of the common edge. -/
theorem joinEdge_pillow_succ (p : Fin 2) {v w : Fin 4} (h : v ≠ w)
    (h01 : ({v, w} : Finset (Fin 4)) ≠ {0, 1}) :
    T'.joinEdge (m.pillow (p + 1)) (m.label (p + 1) v) (m.label (p + 1) w) =
      T'.joinEdge (m.pillow p) (m.label p v) (m.label p w) := by
  have key : ∀ v w : Fin 4, v ≠ w → ({v, w} : Finset (Fin 4)) ≠ {0, 1} →
      ∃ o, (o = 0 ∨ o = 1) ∧ v ≠ o ∧ w ≠ o := by decide
  obtain ⟨o, ho, hv, hw⟩ := key v w h h01
  obtain ⟨hn, hg⟩ := m.glue_pillow_inner p o ho
  rw [← T'.joinEdge_neighbourSide ((m.label p).injective.ne h) ((m.label p).injective.ne hv)
    ((m.label p).injective.ne hw), hn, hg]
  simp

/-- An edge of a new tetrahedron at a face of the cavity is an edge of the side glued to it. -/
theorem joinEdge_pillow_outer (p i : Fin 2) {v w : Fin 4} (h : v ≠ w) (hv : v ≠ cavityApex i)
    (hw : w ≠ cavityApex i) :
    T'.joinEdge (m.keep (m.cutSide p i).1).1 (m.cutMap p i v) (m.cutMap p i w) =
      T'.joinEdge (m.pillow p) (m.label p v) (m.label p w) := by
  obtain ⟨hn, hg⟩ := m.glue_pillow_outer p i
  rw [← T'.joinEdge_neighbourSide ((m.label p).injective.ne h) ((m.label p).injective.ne hv)
    ((m.label p).injective.ne hw), hn, hg]
  simp

/-- The two sides of a cut face have the same edges. -/
theorem joinEdge_cutSide (p i : Fin 2) {v w : Fin 4} (h : v ≠ w) (hv : v ≠ cavityApex i)
    (hw : w ≠ cavityApex i) :
    T.joinEdge (m.cutSide p i).1 (m.cutMap p i v) (m.cutMap p i w) =
      T.joinEdge (m.outerSide i).1 (m.outerMap i v) (m.outerMap i w) := by
  obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
  · rfl
  · simp only [cutSide, cutMap, if_neg (show ¬((1 : Fin 2) = 0) by decide), Perm.mul_apply]
    exact T.joinEdge_neighbourSide ((m.outerMap i).injective.ne h)
      (m.outerMap_apex i ▸ (m.outerMap i).injective.ne hv)
      (m.outerMap_apex i ▸ (m.outerMap i).injective.ne hw)

/-- Both faces contain the common edge. -/
theorem joinEdge_outerSide (i : Fin 2) {v w : Fin 4}
    (h : ({v, w} : Finset (Fin 4)) = {0, 1}) :
    T.joinEdge (m.outerSide i).1 (m.outerMap i v) (m.outerMap i w) = m.splitEdge := by
  have hb : T.joinEdge (m.outerSide i).1 (m.outerMap i 0) (m.outerMap i 1) = m.splitEdge := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rfl
    · simpa only [splitEdge, ← edge_leadingEdge] using m.common_edge.symm
  have key : ∀ v w : Fin 4, ({v, w} : Finset (Fin 4)) = {0, 1} →
      (v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0) := by decide
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := key v w h
  · exact hb
  · rw [joinEdge_comm, hb]

/-- A gluing of two edges before the move holds after it, or they are halves of the common
edge. -/
theorem joinEdge_keep_gluingPerm (t : T.Tet) {a b c : Fin 4} (hac : a ≠ c) (ha : a ≠ b)
    (hc : c ≠ b) :
    T'.joinEdge (m.keep (T.neighbourSide t b).1).1 (T.gluingPerm t b a) (T.gluingPerm t b c) =
        T'.joinEdge (m.keep t).1 a c ∨
      ((∃ p, T'.joinEdge (m.keep t).1 a c = m.halfEdge p) ∧
        (∃ p, T'.joinEdge (m.keep (T.neighbourSide t b).1).1 (T.gluingPerm t b a)
          (T.gluingPerm t b c) = m.halfEdge p) ∧ T.joinEdge t a c = m.splitEdge) := by
  rcases m.cut_or_glue_keep t b with ⟨p, i, hpi⟩ | ⟨hn, hg⟩
  · obtain rfl : t = (m.cutSide p i).1 := congrArg Prod.fst hpi
    obtain rfl : b = (m.cutSide p i).2 := congrArg Prod.snd hpi
    obtain ⟨v, rfl⟩ := (m.cutMap p i).surjective a
    obtain ⟨w, rfl⟩ := (m.cutMap p i).surjective c
    have hvw : v ≠ w := fun e => hac (congrArg _ e)
    have hv : v ≠ cavityApex i := fun e => ha (by rw [e, cutMap_apex])
    have hw : w ≠ cavityApex i := fun e => hc (by rw [e, cutMap_apex])
    rw [m.neighbourSide_cutSide, ← Perm.mul_apply, ← Perm.mul_apply, m.gluingPerm_cutSide,
      m.joinEdge_pillow_outer (p + 1) i hvw hv hw, m.joinEdge_pillow_outer p i hvw hv hw]
    by_cases h01 : ({v, w} : Finset (Fin 4)) = {0, 1}
    · have key : ∀ v w : Fin 4, ({v, w} : Finset (Fin 4)) = {0, 1} →
          (v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0) := by decide
      have hh : ∀ q, T'.joinEdge (m.pillow q) (m.label q v) (m.label q w) = m.halfEdge q := by
        intro q
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := key v w h01
        · rfl
        · exact T'.joinEdge_comm _ _ _
      exact Or.inr ⟨⟨p, hh p⟩, ⟨p + 1, hh (p + 1)⟩, by
        rw [m.joinEdge_cutSide p i hvw hv hw, m.joinEdge_outerSide i h01]⟩
    · exact Or.inl (m.joinEdge_pillow_succ p hvw h01)
  · left
    rw [← T'.joinEdge_neighbourSide (t := (m.keep t).1) hac ha hc, hn, hg]

/-- The edge before the move at two named vertices of the cavity, none at the new edge. -/
def pillowOrigin (v w : Fin 4) : Option T.Edge :=
  if ({v, w} : Finset (Fin 4)) = {2, 3} then none
  else some (T.joinEdge (m.outerSide (faceOf v w)).1 (m.outerMap (faceOf v w) v)
    (m.outerMap (faceOf v w) w))

/-- The named edge is read on either side of every face through it. -/
theorem pillowOrigin_eq (p i : Fin 2) {v w : Fin 4} (h : v ≠ w) (hv : v ≠ cavityApex i)
    (hw : w ≠ cavityApex i) :
    m.pillowOrigin v w =
      some (T.joinEdge (m.cutSide p i).1 (m.cutMap p i v) (m.cutMap p i w)) := by
  obtain ⟨h23, hi⟩ := eq_faceOf v w i h hv hw
  rw [pillowOrigin, if_neg h23, m.joinEdge_cutSide p i h hv hw, Option.some.injEq]
  rcases hi with rfl | ⟨rfl, hf, hvw⟩
  · rfl
  · have h01 : ({v, w} : Finset (Fin 4)) = {0, 1} := by
      rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact pair_comm _ _
    rw [m.joinEdge_outerSide _ h01, m.joinEdge_outerSide _ h01]

open Classical in
/-- The edge before the move, if any, at two vertices of a tetrahedron after it. -/
def edgeOrigin (t : T'.Tet) (a c : Fin 4) : Option T.Edge :=
  if h : ∃ p, m.pillow p = t then
    m.pillowOrigin ((m.label h.choose).symm a) ((m.label h.choose).symm c)
  else some (T.joinEdge (m.keep.symm ⟨t, fun ⟨p, hp⟩ => h ⟨p, hp⟩⟩) a c)

theorem edgeOrigin_keep (t : T.Tet) (a c : Fin 4) :
    m.edgeOrigin (m.keep t).1 a c = some (T.joinEdge t a c) := by
  have h : ¬∃ p, m.pillow p = (m.keep t).1 := fun ⟨p, hp⟩ => (m.keep t).2 ⟨p, hp⟩
  rw [edgeOrigin, dif_neg h]
  simp

theorem edgeOrigin_pillow (p : Fin 2) (v w : Fin 4) :
    m.edgeOrigin (m.pillow p) (m.label p v) (m.label p w) = m.pillowOrigin v w := by
  have h : ∃ q, m.pillow q = m.pillow p := ⟨p, rfl⟩
  rw [edgeOrigin, dif_pos h, m.pillow_injective h.choose_spec, symm_apply_apply, symm_apply_apply]

/-- Edges after the move have a well-defined origin. -/
theorem exists_origin : ∃ g : T'.Edge → Option T.Edge,
    (∀ t a c, a ≠ c → g (T'.joinEdge (m.keep t).1 a c) = some (T.joinEdge t a c)) ∧
      ∀ p v w, v ≠ w → g (T'.joinEdge (m.pillow p) (m.label p v) (m.label p w)) =
        m.pillowOrigin v w := by
  have glue : ∀ (x : T'.Tet × Fin 4) (a c : Fin 4), a ≠ c → a ≠ x.2 → c ≠ x.2 →
      m.edgeOrigin (T'.neighbourSide x.1 x.2).1 (T'.gluingPerm x.1 x.2 a)
        (T'.gluingPerm x.1 x.2 c) = m.edgeOrigin x.1 a c := by
    rintro ⟨t', b⟩ a c hac ha hc
    rcases m.tet_cases t' with ⟨p, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨o, rfl⟩ := (m.label p).surjective b
      obtain ⟨v, rfl⟩ := (m.label p).surjective a
      obtain ⟨w, rfl⟩ := (m.label p).surjective c
      rw [m.edgeOrigin_pillow]
      rcases apex_cases o with ho | ⟨i, rfl⟩
      · obtain ⟨h1, h2⟩ := m.glue_pillow_inner p o ho
        simp only [h1, h2, Perm.mul_apply, Perm.inv_def, symm_apply_apply, edgeOrigin_pillow]
      · obtain ⟨h1, h2⟩ := m.glue_pillow_outer p i
        simp only [h1, h2, Perm.mul_apply, Perm.inv_def, symm_apply_apply, edgeOrigin_keep]
        exact (m.pillowOrigin_eq p i (fun e => hac (congrArg _ e)) (fun e => ha (congrArg _ e))
          fun e => hc (congrArg _ e)).symm
    · rw [m.edgeOrigin_keep]
      rcases m.cut_or_glue_keep t b with ⟨p, i, hpi⟩ | ⟨hn, hg⟩
      · obtain rfl : t = (m.cutSide p i).1 := congrArg Prod.fst hpi
        obtain rfl : b = (m.cutSide p i).2 := congrArg Prod.snd hpi
        obtain ⟨v, rfl⟩ := (m.cutMap p i).surjective a
        obtain ⟨w, rfl⟩ := (m.cutMap p i).surjective c
        simp only [(m.glue_cutSide p i).1, (m.glue_cutSide p i).2, Perm.mul_apply, Perm.inv_def,
          symm_apply_apply, edgeOrigin_pillow]
        exact m.pillowOrigin_eq p i (fun e => hac (congrArg _ e))
          (fun e => ha (by rw [e, cutMap_apex])) fun e => hc (by rw [e, cutMap_apex])
      · simp only [hn, hg, edgeOrigin_keep, T.joinEdge_neighbourSide hac ha hc]
  obtain ⟨g, hg⟩ := T'.exists_edgeLift m.edgeOrigin
    (fun t a c _ => by
      rcases m.tet_cases t with ⟨p, rfl⟩ | ⟨t, rfl⟩
      · obtain ⟨v, rfl⟩ := (m.label p).surjective a
        obtain ⟨w, rfl⟩ := (m.label p).surjective c
        rw [m.edgeOrigin_pillow, m.edgeOrigin_pillow, pillowOrigin, pillowOrigin,
          pair_comm w v, T.joinEdge_comm _ (m.outerMap _ v)]
        simp only [faceOf, or_comm (a := w = 3)]
      · rw [m.edgeOrigin_keep, m.edgeOrigin_keep, T.joinEdge_comm])
    fun f a c hac ha hc => by
      have := glue (T'.side (f, false)) a c hac ha hc
      rwa [neighbourSide_side_false, gluingPerm_side_false] at this
  exact ⟨g, fun t a c h => (hg _ _ _ h).trans (m.edgeOrigin_keep t a c),
    fun p v w h => (hg _ _ _ ((m.label p).injective.ne h)).trans (m.edgeOrigin_pillow p v w)⟩

/-- A kept occurrence of the common edge is one of its halves. -/
theorem exists_halfEdge (t : T.Tet) {a c : Fin 4} (hac : a ≠ c)
    (h : T.joinEdge t a c = m.splitEdge) : ∃ p, T'.joinEdge (m.keep t).1 a c = m.halfEdge p := by
  obtain ⟨Q, hQ⟩ := T.exists_edgeLift (X := Prop)
    (fun t a c => ∃ p, T'.joinEdge (m.keep t).1 a c = m.halfEdge p)
    (fun t a c _ => by simp only [T'.joinEdge_comm (m.keep t).1 c a])
    fun f a c hac ha hc => by
      have := m.joinEdge_keep_gluingPerm (T.side (f, false)).1 hac ha hc
      rw [neighbourSide_side_false, gluingPerm_side_false] at this
      rcases this with e | ⟨e1, e2, -⟩
      · rw [e]
      · exact propext (iff_of_true e2 e1)
  have h0 : (m.outerMap 0) 0 ≠ (m.outerMap 0) 1 := (m.outerMap 0).injective.ne (by decide)
  rw [← hQ t a c hac, h, splitEdge, hQ _ _ _ h0]
  have := m.joinEdge_pillow_outer 0 0 (v := 0) (w := 1) (by decide) (by decide) (by decide)
  exact ⟨0, this⟩

/-- **The edges after the move**: the edges before it other than the common edge, its two halves,
and the new edge. -/
theorem exists_edgeEquiv :
    ∃ E : Option ({e // e ≠ m.splitEdge} ⊕ Fin 2) ≃ T'.Edge,
      E none = m.middleEdge ∧ (∀ p, E (some (Sum.inr p)) = m.halfEdge p) ∧
        ∀ t a c, a ≠ c → ∀ h : T.joinEdge t a c ≠ m.splitEdge,
          T'.joinEdge (m.keep t).1 a c = E (some (Sum.inl ⟨_, h⟩)) := by
  classical
  obtain ⟨g, hgk, hgp⟩ := m.exists_origin
  obtain ⟨ψ, hψ⟩ := T.exists_edgeLift
    (fun t a c => if T.joinEdge t a c = m.splitEdge then m.middleEdge
      else T'.joinEdge (m.keep t).1 a c)
    (fun t a c _ => by simp only [T.joinEdge_comm t c a, T'.joinEdge_comm (m.keep t).1 c a])
    fun f a c hac ha hc => by
      have hT := T.joinEdge_glue f hac ha hc
      by_cases hs : T.joinEdge (T.side (f, false)).1 a c = m.splitEdge
      · rw [if_pos hs, if_pos (hT.trans hs)]
      · rw [if_neg hs, if_neg fun e => hs (hT.symm.trans e)]
        have := m.joinEdge_keep_gluingPerm (T.side (f, false)).1 hac ha hc
        rw [neighbourSide_side_false, gluingPerm_side_false] at this
        rcases this with e | ⟨-, -, e⟩
        · exact e
        · exact absurd e hs
  have hkeep (t : T.Tet) (a c : Fin 4) (hac : a ≠ c) (h : T.joinEdge t a c ≠ m.splitEdge) :
      T'.joinEdge (m.keep t).1 a c = ψ (T.joinEdge t a c) := by
    rw [hψ t a c hac, if_neg h]
  let Φ : Option ({e // e ≠ m.splitEdge} ⊕ Fin 2) → T'.Edge :=
    fun x => x.elim m.middleEdge (Sum.elim (fun e => ψ e.1) m.halfEdge)
  have h0 : g m.middleEdge = none := by
    rw [middleEdge, hgp 0 2 3 (by decide), pillowOrigin, if_pos rfl]
  have hhalf (p : Fin 2) : g (m.halfEdge p) = some m.splitEdge := by
    rw [halfEdge, hgp p 0 1 (by decide), pillowOrigin, if_neg (by decide),
      m.joinEdge_outerSide _ rfl]
  have hψg (e : {e // e ≠ m.splitEdge}) : g (ψ e.1) = some e.1 := by
    obtain ⟨e, he⟩ := e
    obtain ⟨t, a, c, hac, rfl⟩ := T.exists_joinEdge e
    rw [← hkeep t a c hac he, hgk t a c hac]
  have hinj : Function.Injective Φ := by
    intro x y h
    have hg := congrArg g h
    rcases x with _ | e | p <;> rcases y with _ | e' | q <;>
      simp only [Φ, Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr, h0, hψg,
        hhalf, reduceCtorEq, Option.some.injEq] at hg
    · rfl
    · rw [Subtype.ext hg]
    · exact absurd hg e.2
    · exact absurd hg.symm e'.2
    · have : p = q := by
        by_contra hne
        fin_cases p <;> fin_cases q <;> simp_all [Φ]
        · exact m.halfEdge_ne h
        · exact m.halfEdge_ne h.symm
      rw [this]
  have hkeep' (t : T.Tet) (a c : Fin 4) (hac : a ≠ c) :
      ∃ x, Φ x = T'.joinEdge (m.keep t).1 a c := by
    by_cases hs : T.joinEdge t a c = m.splitEdge
    · obtain ⟨p, hp⟩ := m.exists_halfEdge t hac hs
      exact ⟨some (Sum.inr p), hp.symm⟩
    · exact ⟨some (Sum.inl ⟨_, hs⟩), (hkeep t a c hac hs).symm⟩
  have hsurj : Function.Surjective Φ := by
    intro e'
    obtain ⟨t', a, c, hac, rfl⟩ := T'.exists_joinEdge e'
    rcases m.tet_cases t' with ⟨p, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨v, rfl⟩ := (m.label p).surjective a
      obtain ⟨w, rfl⟩ := (m.label p).surjective c
      have hvw : v ≠ w := fun e => hac (congrArg _ e)
      by_cases h23 : ({v, w} : Finset (Fin 4)) = {2, 3}
      · refine ⟨none, ?_⟩
        have key : ∀ v w : Fin 4, ({v, w} : Finset (Fin 4)) = {2, 3} →
            (v = 2 ∧ w = 3) ∨ (v = 3 ∧ w = 2) := by decide
        have hp : T'.joinEdge (m.pillow p) (m.label p v) (m.label p w) =
            T'.joinEdge (m.pillow 0) (m.label 0 v) (m.label 0 w) := by
          fin_cases p
          · rfl
          · exact m.joinEdge_pillow_succ 0 hvw (by rw [h23]; decide)
        rw [hp]
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := key v w h23
        · rfl
        · exact T'.joinEdge_comm _ _ _
      · obtain ⟨hv, hw⟩ := faceOf_spec v w hvw h23
        rw [← m.joinEdge_pillow_outer p (faceOf v w) hvw hv hw]
        exact hkeep' _ _ _ ((m.cutMap p _).injective.ne hvw)
    · exact hkeep' t a c hac
  exact ⟨Equiv.ofBijective Φ ⟨hinj, hsurj⟩, rfl, fun _ => rfl,
    fun t a c hac h => hkeep t a c hac h⟩

end ZeroTwoMove

end TuraevViro.GluedTetrahedra

end
