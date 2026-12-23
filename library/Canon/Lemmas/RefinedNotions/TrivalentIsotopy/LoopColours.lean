/-
The closed components of a picture get colours of their own.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.ReadRenamed
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.ReadValid

/-!
# New colours for the closed components of a picture

The closed components of a sliced picture may be coloured at will: new colours are carried from the
upper end of the picture to the lower one, and a closed component gets its colour at its last
maximum.

## Main definition and results

* `RefinedNotions.TrivalentIsotopy.Respects`: the edges of a diagram have one colour at both ends.
* `RefinedNotions.TrivalentIsotopy.respects_read`: the colours of the ends of a picture.
* `RefinedNotions.TrivalentIsotopy.exists_renaming_loops`: colours that tell the closed components from
  each other.
-/

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered

namespace RefinedNotions.TrivalentIsotopy

/-- The edges of the diagram `D` have one colour at both ends, for the colours `c` of the ends. -/
def Respects (c : End → Label) (D : WFoamB.Diagram Bool) : Prop :=
  ∀ s ∈ D.strands, c s.1 = c s.2.2

/-- The colour at an end of a diagram whose tangle ends are those of the row `t`. -/
def colourAt (t : List (TangleEnd Label)) : End → Label
  | End.tangle i => (t[i]?.map Prod.fst).getD .edge
  | End.leg _ _ => .edge
  | End.cap _ => .edge

variable {c : End → Label} {D : WFoamB.Diagram Bool} {A B t : List (TangleEnd Label)}

theorem respects_mapEnds {f : End → End} : Respects c (D.mapEnds f) ↔ Respects (c ∘ f) D :=
  List.forall_mem_map

theorem respects_insertAt {ε : End} {x : Mark} :
    Respects c (insertAt ε x D) ↔ Respects c D := by
  simp only [Respects, insertAt, setStrands, strands_mk, List.forall_mem_map]
  refine forall₂_congr fun s _ => ?_
  split_ifs <;> rfl

/-- Two edges of the diagram `D` are joined at an end: if they are one edge, this end may have any
colour, and else it has the colour of another end. -/
theorem respects_fuse {ε : End} (h₁ : (sides true D).count ε = 1)
    (h₂ : (sides false D).count ε = 1) :
    ((∃ m, (WFoamB.Diagram.fuse ε D).loops = m :: D.loops) ∧ ∀ c v,
        Respects (Function.update c ε v) D ↔ Respects c (WFoamB.Diagram.fuse ε D)) ∨
      (WFoamB.Diagram.fuse ε D).loops = D.loops ∧ ∃ ε', ∀ c v,
        Respects (Function.update c ε v) D ↔ v = c ε' ∧
          Respects c (WFoamB.Diagram.fuse ε D) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (strandInto_isSome_iff.2
    (List.count_pos_iff.1 (h₁ ▸ Nat.one_pos)))
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (strandFrom_isSome_iff.2
    (List.count_pos_iff.1 (h₂ ▸ Nat.one_pos)))
  have hxm : x ∈ D.strands := List.mem_of_find?_eq_some hx
  have hxe : x.2.2 = ε := by simpa using List.find?_some hx
  have hym : y ∈ D.strands := List.mem_of_find?_eq_some hy
  have hye : y.1 = ε := by simpa using List.find?_some hy
  have hne (f : Strand → End) (h : (D.strands.map f).count ε = 1) {z : Strand}
      (hz : z ∈ D.strands) (hf : f z = ε) {s : Strand} (hs : s ∈ D.strands.erase z) : f s ≠ ε := by
    rw [((List.perm_cons_erase hz).map f).count_eq, List.map_cons, hf, List.count_cons_self,
      Nat.add_eq_right, List.count_eq_zero] at h
    exact fun e => h (e ▸ List.mem_map_of_mem hs)
  have hD (c : End → Label) {z : Strand} (hz : z ∈ D.strands) :
      Respects c D ↔ c z.1 = c z.2.2 ∧ ∀ s ∈ D.strands.erase z, c s.1 = c s.2.2 := by
    simp only [Respects, (List.perm_cons_erase hz).mem_iff, List.forall_mem_cons]
  by_cases hxy : x = y
  · subst hxy
    have e : WFoamB.Diagram.fuse ε D =
        (D.setStrands (D.strands.erase x)).setLoops (x.2.1 :: D.loops) := by
      simp [WFoamB.Diagram.fuse, hx, hy]
    rw [e]
    refine .inl ⟨⟨_, rfl⟩, fun c v => (hD _ hxm).trans ?_⟩
    rw [hxe, hye, eq_self, true_and]
    refine forall₂_congr fun s hs => ?_
    rw [Function.update_of_ne (hne Prod.fst h₂ hxm hye hs),
      Function.update_of_ne (hne (fun s => s.2.2) h₁ hxm hxe hs)]
  · have e : WFoamB.Diagram.fuse ε D = D.setStrands
        ((x.1, x.2.1 ++ y.2.1, y.2.2) :: (D.strands.erase x).erase y) := by
      simp [WFoamB.Diagram.fuse, hx, hy, hxy]
    rw [e]
    have hyx : y ∈ D.strands.erase x := (List.mem_erase_of_ne (Ne.symm hxy)).2 hym
    have hx₁ : x.1 ≠ ε := hne Prod.fst h₂ hym hye ((List.mem_erase_of_ne hxy).2 hxm)
    have hy₂ : y.2.2 ≠ ε := hne (fun s => s.2.2) h₁ hxm hxe hyx
    refine .inr ⟨rfl, x.1, fun c v => (hD _ hxm).trans ?_⟩
    have hs : (∀ s ∈ (D.strands.erase x).erase y, Function.update c ε v s.1 =
        Function.update c ε v s.2.2) ↔ ∀ s ∈ (D.strands.erase x).erase y, c s.1 = c s.2.2 := by
      refine forall₂_congr fun s hs => ?_
      have hs' : s ∈ (D.strands.erase y).erase x := List.erase_comm x y ▸ hs
      rw [Function.update_of_ne (hne Prod.fst h₂ hym hye (List.mem_of_mem_erase hs')),
        Function.update_of_ne (hne (fun s => s.2.2) h₁ hxm hxe (List.mem_of_mem_erase hs))]
    simp only [(List.perm_cons_erase hyx).mem_iff, List.forall_mem_cons, hs, hxe, hye,
      Function.update_self, Function.update_of_ne hx₁, Function.update_of_ne hy₂, Respects,
      strands_mk, setStrands]
    constructor
    · rintro ⟨rfl, h, h'⟩
      exact ⟨rfl, h, h'⟩
    · rintro ⟨rfl, h, h'⟩
      exact ⟨rfl, h, h'⟩

theorem colourAt_left {i : ℕ} (hi : i < A.length) :
    colourAt (A ++ B) (End.tangle i) = colourAt A (End.tangle i) :=
  congrArg (fun a : Option (TangleEnd Label) => (a.map Prod.fst).getD .edge)
    (List.getElem?_append_left hi)

theorem colourAt_right {i : ℕ} :
    colourAt (A ++ B) (End.tangle (A.length + i)) = colourAt B (End.tangle i) :=
  congrArg (fun a : Option (TangleEnd Label) => (a.map Prod.fst).getD .edge)
    ((List.getElem?_append_right (by omega)).trans (by rw [Nat.add_sub_cancel_left]))

theorem colourAt_cross (x y : TangleEnd Label) :
    colourAt (A ++ y :: x :: B) ∘ End.map (Equiv.swap A.length (A.length + 1)) id id =
      colourAt (A ++ x :: y :: B) := by
  refine funext fun ε => ?_
  obtain i | ⟨n, l⟩ | m := ε
  · change colourAt _ (End.tangle (Equiv.swap A.length (A.length + 1) i)) =
      colourAt _ (End.tangle i)
    obtain hi | ⟨j, rfl⟩ := Nat.lt_or_ge i A.length |>.imp_right Nat.exists_eq_add_of_le
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), colourAt_left hi, colourAt_left hi]
    · obtain _ | _ | j := j
      · change colourAt _ (End.tangle (Equiv.swap A.length (A.length + 1) A.length)) = _
        rw [Equiv.swap_apply_left, colourAt_right, colourAt_right]
        rfl
      · rw [Equiv.swap_apply_right, colourAt_right]
        exact colourAt_right (i := 0)
      · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), colourAt_right, colourAt_right]
        rfl
  · rfl
  · rfl

theorem colourAt_cup (x y : TangleEnd Label) :
    colourAt (A ++ x :: y :: B) ∘ End.map (fun i => if i < A.length then i else i + 2) id id =
      colourAt (A ++ B) := by
  refine funext fun ε => ?_
  obtain i | ⟨n, l⟩ | m := ε
  · change colourAt _ (End.tangle (if i < A.length then i else i + 2)) = colourAt _ (End.tangle i)
    obtain hi | ⟨j, rfl⟩ := Nat.lt_or_ge i A.length |>.imp_right Nat.exists_eq_add_of_le
    · rw [if_pos hi, colourAt_left hi, colourAt_left hi]
    · rw [if_neg (by omega), Nat.add_assoc, colourAt_right, colourAt_right]
      rfl
  · rfl
  · rfl

theorem colourAt_vertex (x y : TangleEnd Label) (b : Bool) (n : ℕ) :
    (colourAt (A ++ x :: y :: B) ∘ fun ε => if ε = End.tangle A.length then End.leg n 0 else
      ε.map (fun i => if i < A.length then i else i + 1) id id) =
      colourAt (A ++ (Label.edge, b) :: B) := by
  refine funext fun ε => ?_
  obtain i | ⟨n, l⟩ | m := ε
  · obtain hi | ⟨j, rfl⟩ := Nat.lt_or_ge i A.length |>.imp_right Nat.exists_eq_add_of_le
    · refine (congrArg (colourAt _) (if_neg fun e => hi.ne (Sum.inl.inj e))).trans ?_
      change colourAt _ (End.tangle (if i < A.length then i else i + 1)) = _
      rw [if_pos hi, colourAt_left hi]
      exact (colourAt_left hi).symm
    · obtain _ | j := j
      · exact (congrArg (colourAt _) (if_pos rfl)).trans
          (colourAt_right (A := A) (B := (Label.edge, b) :: B) (i := 0)).symm
      · refine (congrArg (colourAt _) (if_neg fun e => (Nat.lt_add_of_pos_right j.succ_pos).ne'
          (Sum.inl.inj e))).trans ?_
        change colourAt _ (End.tangle (if _ < A.length then _ else _ + 1)) = _
        rw [if_neg (by omega), Nat.add_assoc, colourAt_right]
        exact (colourAt_right (A := A) (B := (Label.edge, b) :: B) (i := j + 1)).symm
  · rfl
  · rfl

theorem colourAt_cap (v : Label) (b b' : Bool) :
    Function.update (colourAt (A ++ B) ∘
        End.map (shiftDown [A.length, A.length + 1]) id id) (End.tangle A.length) v ∘
      merge A.length = colourAt (A ++ (v, b) :: (v, b') :: B) := by
  have h (k : ℕ) : shiftDown [A.length, A.length + 1] k =
      if k ≤ A.length then k else if k = A.length + 1 then A.length else k - 2 := by
    rw [shiftDown_pair]
    split_ifs <;> omega
  have hne {i : ℕ} (hi : i ≠ A.length) : End.tangle i ≠ End.tangle A.length :=
    fun e => hi (Sum.inl.inj e)
  refine funext fun ε => ?_
  obtain i | ⟨n, l⟩ | m := ε
  · change (Function.update _ _ _ : End → Label)
      (End.tangle (if i = A.length + 1 then A.length else i)) =
      colourAt _ (End.tangle i)
    obtain hi | ⟨j, rfl⟩ := Nat.lt_or_ge i A.length |>.imp_right Nat.exists_eq_add_of_le
    · rw [if_neg (by omega), Function.update_of_ne (hne hi.ne), colourAt_left hi]
      change colourAt _ (End.tangle (shiftDown _ i)) = _
      rw [h, if_pos hi.le, colourAt_left hi]
    · rw [colourAt_right]
      obtain _ | _ | j := j
      · rw [if_neg (by omega)]
        exact Function.update_self ..
      · rw [if_pos rfl, Function.update_self]
        rfl
      · rw [if_neg (by omega), Function.update_of_ne (hne (by omega))]
        change colourAt _ (End.tangle (shiftDown _ _)) = _
        rw [h, if_neg (by omega), if_neg (by omega)]
        exact colourAt_right (i := j)
  · exact Function.update_of_ne (fun e => by cases e) ..
  · exact Function.update_of_ne (fun e => by cases e) ..

variable {x y : TangleEnd Label}

theorem respects_setChords {cs : List Bool} : Respects c (D.setChords cs) ↔ Respects c D :=
  Iff.rfl

theorem respects_cross {o : Bool} {n : ℕ} :
    Respects (colourAt (A ++ y :: x :: B)) (cross A.length o n D) ↔
      Respects (colourAt (A ++ x :: y :: B)) D := by
  rw [cross, respects_mapEnds, respects_insertAt, respects_insertAt, colourAt_cross]

theorem respects_cup {up : Bool} :
    Respects (colourAt (A ++ x :: y :: B)) (cup A.length up D) ↔
      x.1 = y.1 ∧ Respects (colourAt (A ++ B)) D := by
  refine List.forall_mem_cons.trans (and_congr ?_ ?_)
  · have hx : colourAt (A ++ x :: y :: B) (End.tangle A.length) = x.1 := colourAt_right (i := 0)
    have hy : colourAt (A ++ x :: y :: B) (End.tangle (A.length + 1)) = y.1 :=
      colourAt_right (i := 1)
    rw [← hx, ← hy]
    cases up
    exacts [Iff.rfl, eq_comm]
  · exact respects_mapEnds.trans (by rw [colourAt_cup])

theorem respects_vertex {v : Vertex} (b : Bool) :
    Respects (colourAt (A ++ x :: y :: B)) (vertex A.length v D) ↔
      (x.1 = .edge ∧ y.1 = .edge) ∧ Respects (colourAt (A ++ (Label.edge, b) :: B)) D := by
  refine List.forall_mem_cons.trans ((and_congr ?_ (List.forall_mem_cons.trans
    (and_congr ?_ ?_))).trans and_assoc.symm)
  · have hx : colourAt (A ++ x :: y :: B) (End.tangle A.length) = x.1 := colourAt_right (i := 0)
    rw [← hx, edge]
    cases v.away 2
    exacts [Iff.rfl, eq_comm]
  · have hy : colourAt (A ++ x :: y :: B) (End.tangle (A.length + 1)) = y.1 :=
      colourAt_right (i := 1)
    rw [← hy, edge]
    cases v.away 1
    exacts [Iff.rfl, eq_comm]
  · exact respects_mapEnds.trans (by rw [colourAt_vertex (b := b)])

/-- The end at which a maximum joins two edges is not a tangle end of the other strands. -/
theorem tangle_notMem_joined {b : Bool} {V : List Vertex} : End.tangle A.length ∉
    rowSides b 0 A ++ rowSides b (A.length + 2) B ++ V.flatMap (legSides b) := by
  rw [List.mem_append, List.mem_append, tangle_mem_rowSides, tangle_mem_rowSides]
  rintro ((⟨a, ⟨-, h⟩, -⟩ | ⟨a, ⟨h, -⟩, -⟩) | h)
  · simp at h
  · omega
  · exact tangle_notMem_legs h

/-- A maximum closes a component, which may have any colour, or joins two edges, which have the
colour of another end. -/
theorem HasSides.respects_cap {V : List Vertex} {x : TangleEnd Label}
    (h : HasSides D (A ++ x.flip :: x :: B) V) :
    ((∃ m, (contract A.length (A.length + 1) D).loops = [m]) ∧
        ∀ a b v i j, a.length = A.length → (Respects (colourAt (a ++ (v, i) :: (v, j) :: b)) D ↔
          Respects (colourAt (a ++ b)) (contract A.length (A.length + 1) D))) ∨
      (contract A.length (A.length + 1) D).loops = [] ∧
        ∃ ε, ∀ a b v i j, a.length = A.length →
          (Respects (colourAt (a ++ (v, i) :: (v, j) :: b)) D ↔ v = colourAt (a ++ b) ε ∧
            Respects (colourAt (a ++ b)) (contract A.length (A.length + 1) D)) := by
  have h1 (b : Bool) : (sides b (D.mapEnds (merge A.length))).count (End.tangle A.length) = 1 := by
    rw [(h.perm_joined b).count_eq, List.count_cons_self, List.count_eq_zero.2]
    exact tangle_notMem_joined
  rw [h.contract_eq]
  obtain ⟨⟨m, hm⟩, hD⟩ | ⟨hm, ε, hD⟩ := respects_fuse (h1 true) (h1 false)
  · refine .inl ⟨⟨m, hm.trans (congrArg (m :: ·) h.loops)⟩, fun a b v i j ha => ?_⟩
    rw [← colourAt_cap, ← respects_mapEnds, ha, hD]
    exact respects_mapEnds.symm
  · refine .inr ⟨hm.trans h.loops, ε.map (shiftDown [A.length, A.length + 1]) id id,
      fun a b v i j ha => ?_⟩
    rw [← colourAt_cap, ← respects_mapEnds, ha, hD]
    exact and_congr Iff.rfl respects_mapEnds.symm

theorem label_colourAt (ρ : Renaming) (t : List (TangleEnd Label)) (ε : End) :
    ρ.label (colourAt t ε) = colourAt (t.map ρ.strand) ε := by
  obtain i | ⟨n, l⟩ | m := ε
  · change ρ.label ((t[i]?.map Prod.fst).getD .edge) =
      ((t.map ρ.strand)[i]?.map Prod.fst).getD .edge
    rw [List.getElem?_map]
    cases t[i]? <;> rfl
  · rfl
  · rfl

theorem read_concat (w : List (SimpleTangle Label Vertex)) (l : SimpleTangle Label Vertex) :
    read [] (w ++ [l]) = readLayer 0 (read [] w) l :=
  List.foldl_append

theorem isPath_concat_iff {s : List (TangleEnd Label)} {w : List (SimpleTangle Label Vertex)}
    {l : SimpleTangle Label Vertex} :
    IsPath TangleEnd.flip Vertex.bot Vertex.top s (w ++ [l]) t ↔
      IsPath TangleEnd.flip Vertex.bot Vertex.top s w (Layer.dom TangleEnd.flip Vertex.bot l) ∧
        Layer.cod TangleEnd.flip Vertex.top l = t := by
  rw [SlicedWord.isPath_append_iff]
  exact ⟨fun ⟨r, h, h1, h2⟩ => ⟨h1 ▸ h, h2⟩, fun ⟨h, h2⟩ => ⟨_, h, rfl, h2⟩⟩

/-- The edges that are read off a word have one colour at both ends. -/
theorem respects_read {w : List (SimpleTangle Label Vertex)}
    (hw : IsPath TangleEnd.flip Vertex.bot Vertex.top [] w t) :
    Respects (colourAt t) (read [] w).1 := by
  induction w using List.reverseRecOn generalizing t with
  | nil => exact fun s hs => absurd hs (by simp [read, readRow])
  | append_singleton w l ih =>
    obtain ⟨hw', rfl⟩ := isPath_concat_iff.1 hw
    rw [read_concat]
    have h := ih hw'
    have hs := hasSides_read hw'
    obtain ⟨A, v | a | a | ⟨a, b, o⟩, B⟩ := l <;>
      simp only [Layer.dom, Layer.cod, Piece.dom, Piece.cod, List.append_assoc, List.cons_append,
        List.nil_append, readLayer, Nat.zero_add] at h hs ⊢
    · exact (respects_vertex _).2 ⟨⟨rfl, rfl⟩, h⟩
    · exact hs.respects_cap.elim (fun h' => (h'.2 _ _ _ _ _ rfl).1 h) fun ⟨_, ε, h'⟩ =>
        ((h' _ _ _ _ _ rfl).1 h).2
    · exact respects_cup.2 ⟨rfl, h⟩
    · exact respects_setChords.2 (respects_cross.2 h)

theorem vertex_eq_self {ρ : Renaming} (hρ : ρ.number = _root_.id) (v : Vertex) :
    ρ.vertex v = v := by
  rw [Renaming.vertex, hρ]
  rfl

/-- New colours do not change the edges that are read off a picture. -/
theorem read_map_layer_fst {ρ : Renaming} (hρ : ρ.number = _root_.id)
    (w : List (SimpleTangle Label Vertex)) : (read [] (w.map ρ.layer)).1 = (read [] w).1 := by
  have h : End.map _root_.id ρ.number _root_.id = _root_.id := by
    funext ε
    rw [hρ]
    obtain i | ⟨n, l⟩ | m := ε <;> rfl
  rw [ρ.read_map_layer (hρ ▸ Function.injective_id), Renaming.reading, h]
  exact congrArg ((read [] w).1.setStrands ·) (List.map_id _)

theorem exists_colours {ρ : Renaming} (hρ : ρ.number = _root_.id)
    {w : List (SimpleTangle Label Vertex)}
    (hw : IsPath TangleEnd.flip Vertex.bot Vertex.top [] w (t.map ρ.strand))
    (ht : Respects (colourAt t) (read [] w).1)
    (h : (List.range (read [] w).2.length).map ρ.loop = ((read [] w).2.map Prod.fst).reverse) :
    ∃ u : List (SimpleTangle Label Vertex), IsPath TangleEnd.flip Vertex.bot Vertex.top [] u t ∧
      u.map ρ.layer = w ∧ (read [] u).2.map Prod.fst =
        ((List.range (read [] w).2.length).map Label.loop).reverse := by
  induction w using List.reverseRecOn generalizing t with
  | nil =>
    obtain rfl : t = [] := List.map_eq_nil_iff.1 (show [] = t.map ρ.strand from hw).symm
    exact ⟨[], rfl, rfl, rfl⟩
  | append_singleton w l ih =>
    obtain ⟨hw', e⟩ := isPath_concat_iff.1 hw
    have hr := respects_read hw'
    have hs := hasSides_read hw'
    rw [read_concat] at h ht ⊢
    obtain ⟨A, v | a | a | ⟨a, b, o⟩, B⟩ := l <;>
      simp only [Layer.dom, Layer.cod, Piece.dom, Piece.cod, List.append_assoc, List.cons_append,
        List.nil_append, readLayer, Nat.zero_add] at e h hs hr ht hw' ⊢
    · obtain ⟨A, t₁, rfl, rfl, e₁⟩ := List.map_eq_append_iff.1 e.symm
      obtain ⟨⟨_, _⟩, t₂, rfl, hx, e₂⟩ := List.map_eq_cons_iff.1 e₁
      obtain ⟨⟨_, _⟩, B, rfl, hy, rfl⟩ := List.map_eq_cons_iff.1 e₂
      rw [List.length_map] at ht
      obtain ⟨⟨rfl, rfl⟩, ht'⟩ := (respects_vertex !v.away 0).1 ht
      obtain ⟨u, hu, hu1, hu2⟩ := ih (t := A ++ (Label.edge, !v.away 0) :: B)
        (by rw [List.map_append]; exact hw') ht' h
      refine ⟨u ++ [(A, .inl v, B)], isPath_concat_iff.2 ⟨?_, ?_⟩, ?_, ?_⟩
      · simpa [Layer.dom, Piece.dom, Vertex.bot] using hu
      · simp only [Layer.cod, Piece.cod, Vertex.top, List.append_assoc, List.cons_append,
          List.nil_append, ← show _ = v.away 2 from congrArg Prod.snd hx,
          ← show _ = v.away 1 from congrArg Prod.snd hy]
        rfl
      · simp [hu1, Renaming.layer, Renaming.piece, vertex_eq_self hρ]
      · rw [read_concat]
        exact hu2
    · obtain ⟨A, B, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 e.symm
      have ht' : Respects (colourAt (A ++ B)) (contract A.length (A.length + 1) (read [] w).1) := by
        rw [List.length_map] at ht
        exact ht
      rw [List.length_map] at h ⊢
      obtain ⟨v, hv, hr', h', hn⟩ : ∃ v, ρ.label v = a.1 ∧
          Respects (colourAt (A ++ (v, !a.2) :: (v, a.2) :: B)) (read [] w).1 ∧
          (List.range (read [] w).2.length).map ρ.loop = ((read [] w).2.map Prod.fst).reverse ∧
          ((contract A.length (A.length + 1) (read [] w).1).loops.map fun _ => v) ++
            ((List.range (read [] w).2.length).map Label.loop).reverse =
              ((List.range ((contract A.length (A.length + 1) (read [] w).1).loops.map
                (a.1, ·) ++ (read [] w).2).length).map Label.loop).reverse := by
        have hs := hs.respects_cap
        rw [List.length_map] at hs
        obtain ⟨⟨m, hm⟩, hv⟩ | ⟨hm, ε, hv⟩ := hs
        · rw [hm] at h ⊢
          have h : (List.range ((read [] w).2.length + 1)).map ρ.loop =
            (a.1 :: (read [] w).2.map Prod.fst).reverse := h
          rw [List.range_succ, List.map_append, List.reverse_cons] at h
          obtain ⟨h1, h2⟩ := List.append_inj' h rfl
          exact ⟨.loop (read [] w).2.length, (List.cons.inj h2).1, (hv _ _ _ _ _ rfl).2 ht', h1,
            by simp [List.range_succ]⟩
        · rw [hm] at h ⊢
          refine ⟨colourAt (A ++ B) ε, ?_, (hv _ _ _ _ _ rfl).2 ⟨rfl, ht'⟩, h, rfl⟩
          rw [label_colourAt, List.map_append]
          exact ((hv _ _ _ _ _ (List.length_map _)).1 hr).1.symm
      obtain ⟨u, hu, hu1, hu2⟩ := ih (t := A ++ (v, !a.2) :: (v, a.2) :: B) (by
        rw [List.map_append]
        simpa [Renaming.strand, hv, TangleEnd.flip] using hw') hr' h'
      refine ⟨u ++ [(A, .inr (.inl (v, a.2)), B)], isPath_concat_iff.2 ⟨?_, ?_⟩, ?_, ?_⟩
      · simpa [Layer.dom, Piece.dom, TangleEnd.flip] using hu
      · simp [Layer.cod, Piece.cod]
      · simp [hu1, Renaming.layer, Renaming.piece, Renaming.strand, hv]
      · have e : (read [] w).1 = (read [] u).1 := by
          rw [← hu1, read_map_layer_fst hρ]
        rw [read_concat, ← hn, e, ← hu2]
        simp [readLayer]
    · obtain ⟨A, t₁, rfl, rfl, e₁⟩ := List.map_eq_append_iff.1 e.symm
      obtain ⟨⟨c, i⟩, t₂, rfl, rfl, e₂⟩ := List.map_eq_cons_iff.1 e₁
      obtain ⟨⟨_, j⟩, B, rfl, hj, rfl⟩ := List.map_eq_cons_iff.1 e₂
      obtain rfl : j = !i := congrArg Prod.snd hj
      rw [List.length_map] at ht
      obtain ⟨rfl, ht'⟩ := respects_cup.1 ht
      obtain ⟨u, hu, hu1, hu2⟩ := ih (t := A ++ B) (by rw [List.map_append]; exact hw') ht' h
      refine ⟨u ++ [(A, .inr (.inr (.inl (c, i))), B)], isPath_concat_iff.2 ⟨?_, ?_⟩, ?_, ?_⟩
      · simpa [Layer.dom, Piece.dom] using hu
      · simp [Layer.cod, Piece.cod, TangleEnd.flip]
      · simp [hu1, Renaming.layer, Renaming.piece]
      · rw [read_concat]
        exact hu2
    · obtain ⟨A, t₁, rfl, rfl, e₁⟩ := List.map_eq_append_iff.1 e.symm
      obtain ⟨y, t₂, rfl, rfl, e₂⟩ := List.map_eq_cons_iff.1 e₁
      obtain ⟨x, B, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e₂
      rw [List.length_map] at ht
      obtain ⟨u, hu, hu1, hu2⟩ := ih (t := A ++ x :: y :: B) (by rw [List.map_append]; exact hw')
        (respects_cross.1 (respects_setChords.1 ht)) h
      refine ⟨u ++ [(A, .inr (.inr (.inr (x, y, o))), B)], isPath_concat_iff.2 ⟨?_, ?_⟩, ?_, ?_⟩
      · simpa [Layer.dom, Piece.dom] using hu
      · simp [Layer.cod, Piece.cod]
      · simp [hu1, Renaming.layer, Renaming.piece]
      · rw [read_concat]
        exact hu2

/-- **The closed components of a picture get colours of their own**: every picture whose ends have
the colour `edge` comes from a picture in which the closed components have the colours of different
numbers. -/
theorem exists_renaming_loops {w : List (SimpleTangle Label Vertex)} (ht : ∀ a ∈ t, a.1 = .edge)
    (hw : IsPath TangleEnd.flip Vertex.bot Vertex.top [] w t) :
    ∃ (ρ : Renaming) (u : List (SimpleTangle Label Vertex)),
      IsPath TangleEnd.flip Vertex.bot Vertex.top [] u t ∧ u.map ρ.layer = w ∧
        (read [] w).2.map Prod.fst = ((read [] u).2.map Prod.fst).map ρ.label ∧
        ((read [] u).2.map Prod.fst).Perm ((List.range (read [] u).2.length).map Label.loop) ∧
          ∀ k ≥ (read [] u).2.length, ρ.loop k = .edge := by
  let ρ : Renaming := ⟨fun k => ((read [] w).2.map Prod.fst).reverse[k]?.getD .edge, _root_.id⟩
  have e : t.map ρ.strand = t := ρ.map_strand ht
  obtain ⟨u, hu, hu1, hu2⟩ := exists_colours (ρ := ρ) rfl (e.symm ▸ hw) (respects_read hw)
    (List.ext_getElem (by simp) fun i h _ => by
      have hi : i < (read [] w).2.length := by simpa using h
      simp [ρ, hi])
  have hn : (read [] u).2.length = (read [] w).2.length := by
    simpa using congrArg List.length hu2
  refine ⟨ρ, u, hu, hu1, ?_, ?_, fun k hk => ?_⟩
  · rw [← hu1, ρ.read_map_layer Function.injective_id, Renaming.reading, List.map_map, List.map_map]
    rfl
  · rw [hn, hu2]
    exact List.reverse_perm _
  · have h : ((read [] w).2.map Prod.fst).reverse.length ≤ k := by simpa [← hn] using hk
    exact congrArg (·.getD .edge) (List.getElem?_eq_none h)

end RefinedNotions.TrivalentIsotopy
