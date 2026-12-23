/-
Names for the edges of a drawing with single ends.
-/
import Canon.Lemmas.PlaneMaps.Rename

/-!
# Different names for different edges

Every drawing has names for its edges with which an edge has at most one end of either kind at the
vertices, one at which it starts and one at which it stops.

## Main definitions and results

* `CategoryTheory.PivotalCategoryB.exists_hasNames_nodup`: these names.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w t v u z

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {X : Type w} {K : X → SignedCoupon obj} {E : Type z}

/-- The ends of a row, as the other ends of strands. -/
abbrev rowEnds (s : List ((L × Bool) × E)) : List (Bool × E) :=
  s.map fun a => (!a.1.2, a.2)

theorem vertexEnds_append (T T' : List (NamedVertex obj E ⊕ E)) :
    vertexEnds (T ++ T') = vertexEnds T ++ vertexEnds T' := by
  simp [vertexEnds]

theorem vertexEnds_map {F : Type*} (g : E → F) (T : List (NamedVertex obj E ⊕ E)) :
    vertexEnds (T.map (renamePiece g)) = (vertexEnds T).map fun a => (a.1, g a.2) := by
  simp only [vertexEnds, verticesOf_map_renamePiece, List.flatMap_map, List.map_flatMap,
    NamedVertex.rename, List.map_map]
  rfl

/-- The names of the ends at the vertices. -/
theorem map_snd_vertexEnds (T : List (NamedVertex obj E ⊕ E)) :
    ((vertexEnds T).map _root_.Prod.snd : Multiset E) =
      (verticesOf T : Multiset (NamedVertex obj E)).bind fun v =>
        ((v.1.map _root_.Prod.snd : List E) : Multiset E) := by
  rw [List.map_flatMap, ← Multiset.coe_bind]
  simp [Function.comp_def]

/-- An edge has ends of two kinds. -/
theorem count_map_snd [DecidableEq E] (l : List (Bool × E)) (e : E) :
    (l.map _root_.Prod.snd).count e = l.count (true, e) + l.count (false, e) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨_ | _, e'⟩ := a <;> simp [List.count_cons, ih] <;> omega

/-- An edge with two ends at the vertices has an end of either kind. -/
theorem mem_of_two_le_count [DecidableEq E] {l : List (Bool × E)} (h : l.Nodup) {e : E}
    (he : 2 ≤ (l.map _root_.Prod.snd).count e) : (true, e) ∈ l := by
  rw [count_map_snd] at he
  have := List.nodup_iff_count_le_one.1 h (false, e)
  exact List.count_pos_iff.1 (by omega)

/-- Two ends joined by a new arc: their names become one. -/
theorem nodup_join [DecidableEq E] {l m : List (Bool × E)} {i : Bool} {e e' : E} (hl : l.Nodup)
    (h : l.Perm ((!i, e) :: (i, e') :: m)) :
    (m.map fun a => (a.1, if a.2 = e' then e else a.2)).Nodup := by
  have hn := h.nodup_iff.1 hl
  simp only [List.nodup_cons, List.mem_cons, not_or] at hn
  refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hn.2.2
  obtain ⟨j, n⟩ := x
  obtain ⟨j', n'⟩ := y
  obtain ⟨rfl, h2⟩ := Prod.mk.inj hxy
  have h3 : ∀ {k}, (j, k) ∈ m → (k = e → j = i) ∧ (k = e' → j = !i) := fun {k} hk =>
    ⟨fun h => by
      subst h
      cases i <;> cases j <;> simp_all,
    fun h => by
      subst h
      cases i <;> cases j <;> simp_all⟩
  have h4 := h3 hx
  have h5 := h3 hy
  simp only at h2
  split_ifs at h2 with h6 h7 h7
  · rw [h6, h7]
  · have := (h4.2 h6).symm.trans (h5.1 h2.symm)
    cases i <;> simp at this
  · have := (h4.1 h2).symm.trans (h5.2 h7)
    cases i <;> simp at this
  · rw [h2]

/-- New names for the ends at a piece. -/
theorem nodup_new {l : List (Bool × ℕ)} (hl : l.Nodup) {N : ℕ} (hN : ∀ y ∈ l, y.2 < N)
    {w : List ((L × Bool) × ℕ)} (hw : (w.map _root_.Prod.snd).Nodup) (hw' : ∀ a ∈ w, N ≤ a.2) :
    (l ++ ((w.map fun a => (a.1.2, a.2)) ++ rowEnds w)).Nodup := by
  have hw1 : w.Nodup := hw.of_map _
  have hinj := List.inj_on_of_nodup_map hw
  refine hl.append (List.Nodup.append ?_ ?_ ?_) ?_
  · exact hw1.map_on fun x hx y hy h => hinj hx hy (Prod.mk.inj h).2
  · exact hw1.map_on fun x hx y hy h => hinj hx hy (Prod.mk.inj h).2
  · intro y hy hy'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    obtain ⟨a', ha', h⟩ := List.mem_map.1 hy'
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain rfl := hinj ha' ha h2
    simp at h1
  · intro y hy hy'
    have h1 := hN y hy
    rcases List.mem_append.1 hy' with hy' | hy' <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy' <;>
      exact absurd h1 (not_lt.2 (hw' a ha))

/-- One layer more with single ends. -/
theorem exists_hasNames_nodup_layer [IsEmpty X] {b c p q : List (L × Bool)}
    {d : drawingRow K [] ⟶ drawingRow K b} {x : DrawingPiece obj X}
    {ha : p ++ (pieceDom K x ++ q) = b} {hb : p ++ (pieceCod K x ++ q) = c}
    {s : List ((L × Bool) × ℕ)} {T : List (NamedVertex obj ℕ ⊕ ℕ)} (h : HasNames K d [] s T)
    (hn : (vertexEnds T ++ rowEnds s).Nodup) :
    ∃ (s' : List ((L × Bool) × ℕ)) (T' : List (NamedVertex obj ℕ ⊕ ℕ)),
      HasNames K (d ≫ drawingLayer K p x q b c ha hb) [] s' T' ∧
        (vertexEnds T' ++ rowEnds s').Nodup := by
  obtain ⟨P, R, rfl, hP, hR⟩ := List.map_eq_append_iff.1 (h.map_fst.trans ha.symm)
  obtain ⟨M, Q, rfl, hM, hQ⟩ := List.map_eq_append_iff.1 hR
  obtain ⟨N, hN⟩ : ∃ N, ∀ y ∈ vertexEnds T ++ rowEnds (P ++ (M ++ Q)), y.2 < N :=
    ⟨((vertexEnds T ++ rowEnds (P ++ (M ++ Q))).map _root_.Prod.snd).sum + 1, fun y hy =>
      Nat.lt_succ_of_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem hy))⟩
  rcases x with v | ⟨y, i, _ | _⟩ | x
  · obtain rfl : M = [] := List.map_eq_nil_iff.1 hM
    let w : List ((L × Bool) × ℕ) := v.1.mapIdx fun j y => (y, N + j)
    have hw : w.map _root_.Prod.fst = v.1 := List.ext_getElem (by simp [w]) (by simp [w])
    have hw' : w.map _root_.Prod.snd = (List.range v.1.length).map (N + ·) :=
      List.ext_getElem (by simp [w]) (by simp [w])
    have hn' := nodup_new hn hN (w := w) (hw' ▸ List.nodup_range.map fun _ _ => Nat.add_left_cancel)
      fun a ha => by
        have := List.mem_map_of_mem (f := _root_.Prod.snd) ha
        rw [hw'] at this
        obtain ⟨j, -, h⟩ := List.mem_map.1 this
        exact h ▸ Nat.le_add_right N j
    refine ⟨_, _, h.vertex_of_eq hP hQ (v := ⟨w, v.2 ≫ eqToHom (congrArg (fun a =>
      rowObj (endRow obj a)) hw.symm)⟩) (mk_comp_eqToHom hw _ _) ha hb, ?_⟩
    refine (List.Perm.nodup_iff (List.perm_iff_count.2 fun a => ?_)).1 hn'
    have : vertexEnds (obj := obj) [.inl ⟨w, v.2 ≫
        eqToHom (congrArg (fun a => rowObj (endRow obj a)) hw.symm)⟩] =
          w.map fun a => (a.1.2, a.2) := List.append_nil _
    rw [vertexEnds_append, this]
    simp only [rowEnds, List.map_append, List.count_append, List.nil_append]
    omega
  · obtain rfl : M = [] := List.map_eq_nil_iff.1 hM
    have hn' := nodup_new hn hN (w := [((y, i), N)]) (by simp) (by simp)
    refine ⟨_, _, h.cup_of_eq hP hQ y i N ha hb, ?_⟩
    refine (List.Perm.nodup_iff (List.perm_iff_count.2 fun a => ?_)).1 hn'
    have : vertexEnds (obj := obj) [.inr N] = [] := rfl
    rw [vertexEnds_append, this]
    simp only [rowEnds, List.map_append, List.count_append, List.nil_append, List.map_cons,
      List.map_nil, List.append_nil, List.count_cons, List.count_nil, Bool.not_not]
    omega
  · obtain ⟨⟨_, e⟩, M', rfl, rfl, hM'⟩ := List.map_eq_cons_iff.1 hM
    obtain ⟨⟨_, e'⟩, M'', rfl, rfl, hM''⟩ := List.map_eq_cons_iff.1 hM'
    obtain rfl : M'' = [] := List.map_eq_nil_iff.1 hM''
    let g : ℕ → ℕ := fun n => if n = e' then e else n
    have h' := h.rename g
    have hM₁ : renameEnds g (P ++ ([((y, i), e), ((y, !i), e')] ++ Q)) =
        renameEnds g P ++ ([((y, i), e), ((y, !i), e)] ++ renameEnds g Q) := by
      simp [g]
    rw [hM₁] at h'
    refine ⟨_, _, h'.cap_of_eq ((map_fst_renameEnds g P).trans hP)
      ((map_fst_renameEnds g Q).trans hQ) ha hb, ?_⟩
    have h₁ := nodup_join (e := e) (e' := e') (i := i) (m := vertexEnds T ++ rowEnds (P ++ Q)) hn
      (List.perm_iff_count.2 fun a => by
        simp only [rowEnds, List.map_append, List.count_append, List.map_cons, List.map_nil,
          List.count_cons, List.count_nil, Bool.not_not]
        omega)
    have h₂ : vertexEnds (obj := obj) [.inr e] = [] := rfl
    rw [vertexEnds_append, h₂, List.append_nil, vertexEnds_map]
    simpa [Function.comp_def, g] using h₁
  · exact (IsEmpty.false x).elim

/-- Every drawing without ends below has names with single ends. -/
theorem exists_hasNames_nodup_row [IsEmpty X] : ∀ {b : Drawings K} (d : drawingRow K [] ⟶ b),
    ∃ (s : List ((L × Bool) × ℕ)) (T : List (NamedVertex obj ℕ ⊕ ℕ)), HasNames K d [] s T ∧
      (vertexEnds T ++ rowEnds s).Nodup
  | _, .nil => ⟨[], [], .id [], List.nodup_nil⟩
  | c, .cons (b := b) d ⟨(_, _, _), ha, hb⟩ =>
    let ⟨_, _, h, hn⟩ := exists_hasNames_nodup_row d
    exists_hasNames_nodup_layer (b := b) (c := c) (ha := ha) (hb := hb) h hn

/-- **Every closed drawing has names for its edges with single ends**: an edge has at most one end
of either kind at the vertices. -/
theorem exists_hasNames_nodup [IsEmpty X] (D : drawingRow K [] ⟶ drawingRow K []) :
    ∃ T : List (NamedVertex obj ℕ ⊕ ℕ), HasNames K D [] [] T ∧ (vertexEnds T).Nodup := by
  obtain ⟨s, T, h, hn⟩ := exists_hasNames_nodup_row D
  obtain rfl : s = [] := List.map_eq_nil_iff.1 h.map_fst
  exact ⟨T, h, by simpa using hn⟩

end CategoryTheory.PivotalCategoryB
