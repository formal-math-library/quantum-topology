/-
The colours of the strands of a sliced picture.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Values

/-!
# Colours on the strands of a sliced picture

Values that every strand keeps, like its colour, are those at the ends of the picture, at the legs
of its vertices and at its closed components.

## Main result

* `RefinedNotions.TrivalentIsotopy.FitsRows.exists_reads_mem`: the colours on the rows of a picture.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered Function

set_option quotPrecheck false

/-- The vertices of a word. -/
local notation "vertices" =>
  List.filterMap (fun l : SimpleTangle Label Vertex => Sum.getLeft? l.2.1)

set_option quotPrecheck true

variable {α : Type*} {F : Mark → Bool → α} {E : End → α} {D : Diagram Bool}
  {A B t : List (TangleEnd Label)} {a : TangleEnd Label} {V : List Vertex} {u v : List α}

/-- A value that all marks of an edge keep is the same at its two ends. -/
theorem eq_of_runs (hF : ∀ x, F x true = F x false) {w : List Mark} {a b : α}
    (h : Runs id F a w b) : a = b := by
  induction w generalizing a with
  | nil => exact h.symm
  | cons x w ih => exact h.1.symm.trans ((hF x).symm.trans (ih h.2))

/-- A maximum closes the edge between its ends. -/
theorem HasSides.loops_ne_nil (h : HasSides D (A ++ a.flip :: a :: B) V)
    (hV : (V.map Vertex.number).Nodup) {s : Strand} (hs : s ∈ D.strands)
    (h₀ : merge A.length s.1 = End.tangle A.length)
    (h₁ : merge A.length s.2.2 = End.tangle A.length) :
    (contract A.length (A.length + 1) D).loops ≠ [] := by
  have hm : ∀ b, End.tangle A.length ∈ sides b (D.mapEnds (merge A.length)) := fun b =>
    (h.perm_joined b).mem_iff.2 List.mem_cons_self
  have hs' : (merge A.length s.1, s.2.1, merge A.length s.2.2) ∈
      (D.mapEnds (merge A.length)).strands := List.mem_map.2 ⟨s, hs, rfl⟩
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (strandInto_isSome_iff.2 (hm true))
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (strandFrom_isSome_iff.2 (hm false))
  have e₁ : u = _ := List.inj_on_of_nodup_map (h.nodup_merge hV true) (List.mem_of_find?_eq_some hu)
    hs' ((by simpa using List.find?_some hu : u.2.2 = End.tangle A.length).trans h₁.symm)
  have e₀ : v = _ := List.inj_on_of_nodup_map (h.nodup_merge hV false) (List.mem_of_find?_eq_some hv)
    hs' ((by simpa using List.find?_some hv : v.1 = End.tangle A.length).trans h₀.symm)
  rw [h.contract_eq]
  change (fuse (End.tangle A.length) (D.mapEnds (merge A.length))).loops ≠ []
  rw [e₁] at hu
  rw [e₀] at hv
  rw [fuse_of_eq hu hv]
  exact List.cons_ne_nil _ _

/-- The values at the tangle ends are those of the row. -/
theorem values_mem {x : List α} {i : ℕ} (hi : i < x.length) : values E x (End.tangle i) ∈ x := by
  change x.getD i _ ∈ x
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-- The value at a maximum that closes no component is found at another end. -/
theorem HasSides.mem_of_follows (h : HasSides D (A ++ a.flip :: a :: B) V)
    (hV : (V.map Vertex.number).Nodup) (hF : ∀ x, F x true = F x false) {x y : List α} {z : α}
    (hx : x.length = A.length) (hy : y.length = B.length)
    (hf : Follows id F (values E (x ++ z :: z :: y)) (values E (x ++ z :: z :: y)) D)
    (hl : (contract A.length (A.length + 1) D).loops = []) :
    z ∈ x ++ y ∨ ∃ k ∈ V, ∃ j, z = E (End.leg k.number j) := by
  have key : ∀ {b e}, e ∈ sides b D → e ≠ End.tangle A.length → e ≠ End.tangle (A.length + 1) →
      values E (x ++ z :: z :: y) e = z → z ∈ x ++ y ∨ ∃ k ∈ V, ∃ j, z = E (End.leg k.number j) := by
    intro b e he h₀ h₁ hz
    rcases List.mem_append.1 ((h.perm b).mem_iff.1 he) with h' | h'
    · obtain ⟨⟨a, i⟩, ha, h'⟩ := List.mem_filterMap.1 h'
      split_ifs at h'
      obtain rfl := Option.some.inj h'
      have hi := (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 ha)).1
      rw [← hx] at h₀ h₁
      rw [values_of_ne E x y z z h₀ h₁] at hz
      refine Or.inl (hz ▸ values_mem ?_)
      have h₀ : i ≠ x.length := fun e => h₀ (congrArg End.tangle e)
      have h₁ : i ≠ x.length + 1 := fun e => h₁ (congrArg End.tangle e)
      rw [shiftDown_pair]
      simp only [List.length_append, List.length_cons] at hi ⊢
      split_ifs <;> omega
    · obtain ⟨k, hk, hv⟩ := List.mem_flatMap.1 h'
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hv
      exact Or.inr ⟨k, hk, l, hz.symm⟩
  have h₀ : values E (x ++ z :: z :: y) (End.tangle A.length) = z := by rw [← hx, values_self]
  obtain ⟨s, hs, e⟩ : ∃ s ∈ D.strands, s.1 = End.tangle A.length ∨ s.2.2 = End.tangle A.length := by
    have := (h.tangle_mem (i := A.length) (a := a.flip) (by simp) _).2 rfl
    unfold sides at this
    obtain ⟨s, hs, e⟩ := List.mem_map.1 this
    split_ifs at e
    exacts [⟨s, hs, Or.inr e⟩, ⟨s, hs, Or.inl e⟩]
  have hr := eq_of_runs hF (hf.1 s hs)
  have hne : ∀ {e₀ e₁ : End}, e₀ = End.tangle A.length → e₁ = End.tangle A.length ∨
      e₁ = End.tangle (A.length + 1) → merge A.length e₀ = End.tangle A.length ∧
        merge A.length e₁ = End.tangle A.length := fun h h' => ⟨merge_eq.2 (Or.inl h), merge_eq.2 h'⟩
  rcases e with e | e
  · refine key (b := true) (List.mem_map_of_mem (f := fun s : Strand => s.2.2) hs) (fun e' => ?_)
      (fun e' => ?_) (hr ▸ e ▸ h₀)
    · exact h.loops_ne_nil hV hs (hne e (Or.inl e')).1 (hne e (Or.inl e')).2 hl
    · exact h.loops_ne_nil hV hs (hne e (Or.inr e')).1 (hne e (Or.inr e')).2 hl
  · refine key (b := false) (List.mem_map_of_mem (f := fun s : Strand => s.1) hs) (fun e' => ?_)
      (fun e' => ?_) (hr.trans (e ▸ h₀))
    · exact h.loops_ne_nil hV hs (hne e (Or.inl e')).2 (hne e (Or.inl e')).1 hl
    · exact h.loops_ne_nil hV hs (hne e (Or.inr e')).2 (hne e (Or.inr e')).1 hl

/-- The values on the row below a simple tangle are found on the row above it, at a leg or at a
component that it closes. -/
theorem FitsLayer.mem {R : Reading} {l : SimpleTangle Label Vertex}
    (hf : FitsLayer id F E R.1.chords.length l u v) (h : HasSides R.1 (l.bottom Vertex.bot) V)
    (hV : (V.map Vertex.number).Nodup) (hF : ∀ x, F x true = F x false)
    (hr : Follows id F (values E u) (values E u) R.1) {K : List α} {L : List (Label × List Mark)}
    (hL : (readLayer 0 R l).2 = L ++ R.2) (hK : List.Forall₂ (fun a c => Closes l u a.1 c) L K)
    {z : α} (hz : z ∈ u) :
    z ∈ v ∨ (∃ k ∈ V ++ vertices [l], ∃ j, z = E (End.leg k.number j)) ∨ z ∈ K := by
  obtain ⟨A, k | a | a | ⟨a, b, o⟩, B⟩ := l <;> obtain ⟨x, y, b₀, b₁, hx, hy, hf, rfl, rfl⟩ := hf
  · obtain ⟨rfl, rfl⟩ := hf
    simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hz ⊢
    rcases hz with hz | rfl | hz
    · exact Or.inl (Or.inl hz)
    · exact Or.inr (Or.inl ⟨k, Or.inr (by simp), 0, rfl⟩)
    · exact Or.inl (Or.inr (Or.inr hz))
  · obtain ⟨e, rfl, rfl⟩ := hf
    simp only [SimpleTangle.bottom, ElementaryTangle.bottom, Piece.dom, List.append_assoc,
      List.cons_append, List.nil_append] at h
    simp only [List.append_assoc, List.cons_append, List.nil_append, id_eq] at hr hz ⊢
    have hz : z ∈ x ++ y ∨ z = e := by
      simp only [List.mem_append, List.mem_cons] at hz ⊢
      tauto
    rcases hz with hz | rfl
    · exact Or.inl hz
    by_cases hl : (contract A.length (A.length + 1) R.1).loops = []
    · exact (h.mem_of_follows hV hF hx hy hr hl).imp id fun ⟨k, hk, hj⟩ =>
        Or.inl ⟨k, List.mem_append_left _ hk, hj⟩
    · simp only [readLayer, Nat.zero_add, List.append_left_inj] at hL
      obtain ⟨w, W, e⟩ := List.exists_cons_of_ne_nil hl
      rw [← hL, e, List.map_cons] at hK
      obtain ⟨c, K, ⟨A', a', B', e', -, hc⟩, -, rfl⟩ := List.forall₂_cons_left_iff.1 hK
      obtain rfl : A = A' := congrArg Prod.fst e'
      have hx : x.length = A.length := hx
      rw [← hx] at hc
      refine Or.inr (Or.inr (List.mem_cons.2 (Or.inl ?_)))
      simpa [eq_comm] using hc
  · obtain ⟨e, rfl, rfl⟩ := hf
    simp only [List.append_nil, List.mem_append] at hz ⊢
    tauto
  · obtain ⟨rfl, rfl⟩ := hf
    have h₁ : ∀ x i, F x (!i) = F x i := fun x i => by cases i <;> simp [hF]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, h₁, id_eq] at hz ⊢
    tauto

/-- The colours on the rows of a word are those on its highest row, at its legs and at the
components that it closes. -/
theorem FitsRows.mem {w : List (SimpleTangle Label Vertex)} (hF : ∀ x, F x true = F x false) :
    ∀ {s : List (TangleEnd Label)} {V : List Vertex} {R : Reading},
      IsPath TangleEnd.flip Vertex.bot Vertex.top s w t → HasSides R.1 s V →
      ((V ++ vertices w).map Vertex.number).Nodup →
      ∀ {u : List α} {rs : List (List α)} {C₀ : List α},
      FitsRows id F E R.1.chords.length w u rs → Reads id F (values E u) C₀ R →
      ∃ K L, Reads id F (values E (rs.getLastD u)) (K ++ C₀) (w.foldl (readLayer 0) R) ∧
        (w.foldl (readLayer 0) R).2 = L ++ R.2 ∧
          List.Forall₂ (fun a c => ClosesIn w (u :: rs) a.1 c) L K ∧
          ∀ r ∈ u :: rs, ∀ z ∈ r, z ∈ rs.getLastD u ∨
            (∃ k ∈ V ++ vertices w, ∃ j, z = E (End.leg k.number j)) ∨ z ∈ K := by
  induction w with
  | nil =>
    rintro s V R rfl - - u _ C₀ rfl hr
    exact ⟨[], [], hr, rfl, .nil, fun r hr z hz => Or.inl (List.mem_singleton.1 hr ▸ hz)⟩
  | cons l w ih =>
    rintro s V R ⟨rfl, hw⟩ hR hn u _ C₀ ⟨v, rs, rfl, hl, hrs⟩ hr
    have hv : vertices (l :: w) = vertices [l] ++ vertices w := by
      rw [← List.filterMap_append, List.singleton_append]
    rw [hv, ← List.append_assoc] at hn ⊢
    have hV : (V.map Vertex.number).Nodup := by
      rw [List.append_assoc, List.map_append] at hn
      exact hn.of_append_left
    obtain ⟨K, L, h1, h2, h3⟩ := hl.exists_reads hR hV (fun _ => rfl) hr
    have h0 := fun {z} => hl.mem hR hV hF hr.1 h2 h3 (z := z)
    rw [← length_chords_readLayer R l] at hrs
    obtain ⟨K', L', h4, h5, h6, h7⟩ := ih hw (V := V ++ vertices [l])
      (by obtain ⟨A, k | a | a | a, B⟩ := l <;> exact HasSides.readLayer hR) hn hrs h1
    refine ⟨K' ++ K, L' ++ L, ?_, ?_, ?_, ?_⟩
    · rw [List.append_assoc]
      cases rs <;> exact h4
    · rw [List.foldl_cons, h5, h2, List.append_assoc]
    · exact List.rel_append (h6.imp fun a c h => h.cons l u)
        (h3.imp fun a c h => ⟨0, l, u, rfl, rfl, h⟩)
    · have key : ∀ r ∈ v :: rs, ∀ z ∈ r, z ∈ (v :: rs).getLastD u ∨
          (∃ k ∈ V ++ vertices [l] ++ vertices w, ∃ j, z = E (End.leg k.number j)) ∨
            z ∈ K' ++ K := fun r hr z hz => by
        rw [show (v :: rs).getLastD u = rs.getLastD v by cases rs <;> rfl]
        exact (h7 r hr z hz).imp_right (Or.imp_right (List.mem_append_left _))
      intro r hr z hz
      rcases List.mem_cons.1 hr with rfl | hr
      · rcases h0 hz with h | ⟨k, hk, h⟩ | h
        · exact key v List.mem_cons_self z h
        · exact Or.inr (Or.inl ⟨k, List.mem_append_left _ hk, h⟩)
        · exact Or.inr (Or.inr (List.mem_append_right _ h))
      · exact key r hr z hz

variable {w : List (SimpleTangle Label Vertex)}

/-- **The colours on the rows of a picture** are those at its ends, at its legs and at its closed
components. -/
theorem FitsRows.exists_reads_mem (hF : ∀ x, F x true = F x false)
    (hw : IsPath TangleEnd.flip Vertex.bot Vertex.top [] w t)
    (hn : ((vertices w).map Vertex.number).Nodup) {rs : List (List α)}
    (h : FitsRows id F E 0 w [] rs) (ht : rs.getLastD [] = topRow E t.length) :
    ∃ C, Reads id F E C (read [] w) ∧
      List.Forall₂ (fun a c => ClosesIn w ([] :: rs) a.1 c) (read [] w).2 C ∧
        ∀ r ∈ rs, ∀ z ∈ r, z ∈ topRow E t.length ∨
          (∃ k ∈ vertices w, ∃ j, z = E (End.leg k.number j)) ∨ z ∈ C := by
  obtain ⟨K, L, h1, h2, h3, h4⟩ := FitsRows.mem hF hw hasSides_readRow hn h
    (C₀ := []) ⟨⟨fun s hs => absurd hs List.not_mem_nil, fun s hs => absurd hs List.not_mem_nil⟩,
      .nil⟩
  obtain rfl : (read [] w).2 = L := h2.trans (List.append_nil _)
  rw [ht, List.append_nil] at h1
  rw [ht, List.nil_append] at h4
  exact ⟨K, (reads_values hw).1 h1, h3, fun r hr => h4 r (List.mem_cons_of_mem _ hr)⟩

end RefinedNotions.TrivalentIsotopy
