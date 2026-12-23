import Canon.WFoam.ArrowFoam
import Canon.Lemmas.WFoam.ArrowValid
import Canon.Lemmas.WFoam.WenParityOps

/-!
# Twisting a cap

The cap twist `WFoamB.Diagram.capWen c` puts a wen on the edge at the cap number `c`, next to
the cap. It commutes with every operation on arrow diagrams, so the differences of a valid
diagram and its twist at one of its caps span a subspace of the formal combinations of arrow
diagrams that is stable under all the operations (`WFoamB.ArrowSpace.stable_capWenSpan`); this
subspace contains the difference of the two sides of every CW relation
(`WFoamB.ArrowSpace.single_sub_single_dropAt_mem_capWenSpan`).
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-- A wen is put on the strand `s` next to each of its ends that is the cap number `c`. -/
def capWenStrand (c : ℕ) (s : Strand) : Strand :=
  (s.1, (if s.1 = End.cap c then [Mark.wen] else []) ++ s.2.1 ++
    (if s.2.2 = End.cap c then [Mark.wen] else []), s.2.2)

/-- The cap twist: a wen is put on the edge at the cap number `c`, next to the cap. -/
def capWen (c : ℕ) (d : Diagram σ) : Diagram σ :=
  d.setStrands (d.strands.map (capWenStrand c))

/-! ### The twist of a strand -/

/-- A strand neither end of which is the cap number `c` is unchanged by the twist at that cap. -/
theorem capWenStrand_of_ne {c : ℕ} {s : Strand} (h1 : s.1 ≠ End.cap c) (h2 : s.2.2 ≠ End.cap c) :
    capWenStrand c s = s := by
  unfold capWenStrand
  rw [if_neg h1, if_neg h2, List.nil_append, List.append_nil]

/-- The twist of strands at the cap number `c` is injective. -/
theorem capWenStrand_injective (c : ℕ) : Function.Injective (capWenStrand c) := by
  rintro ⟨a, w, b⟩ ⟨a', w', b'⟩ h
  simp only [capWenStrand, Prod.mk.injEq] at h
  obtain ⟨rfl, h, rfl⟩ := h
  rw [List.append_left_inj, List.append_right_inj] at h
  rw [h]

/-- The twist of a strand that stops at the twisted cap and does not start there. -/
theorem capWenStrand_cap {c : ℕ} {a : End} (ha : a ≠ End.cap c) (w : List Mark) :
    capWenStrand c (a, w, End.cap c) = (a, w ++ [Mark.wen], End.cap c) := by
  unfold capWenStrand
  rw [if_neg ha, if_pos rfl, List.nil_append]

/-- The twist of a reversed strand is the reversed twist. -/
theorem capWenStrand_reverse (c : ℕ) (s : Strand) :
    capWenStrand c (s.2.2, s.2.1.reverse, s.1) =
      ((capWenStrand c s).2.2, (capWenStrand c s).2.1.reverse, (capWenStrand c s).1) := by
  unfold capWenStrand
  simp only [List.reverse_append, List.append_assoc]
  by_cases h1 : s.1 = End.cap c <;> by_cases h2 : s.2.2 = End.cap c <;> simp [h1, h2]

/-- The twist of two strands joined at an end that is not the twisted cap. -/
theorem capWenStrand_join {c : ℕ} {ε : End} (hε : ε ≠ End.cap c) {x y : Strand}
    (hx : x.2.2 = ε) (hy : y.1 = ε) :
    capWenStrand c (x.1, x.2.1 ++ y.2.1, y.2.2) =
      ((capWenStrand c x).1, (capWenStrand c x).2.1 ++ (capWenStrand c y).2.1,
        (capWenStrand c y).2.2) := by
  unfold capWenStrand
  simp only [hx, hy, if_neg hε, List.append_nil, List.nil_append, List.append_assoc]

/-- Twisting a strand does not change its arrow ends. -/
theorem filter_capWenStrand (c : ℕ) (s : Strand) (p : Mark → Bool) (hp : p Mark.wen = true) :
    ((capWenStrand c s).1, (capWenStrand c s).2.1.filter p, (capWenStrand c s).2.2) =
      capWenStrand c (s.1, s.2.1.filter p, s.2.2) := by
  unfold capWenStrand
  by_cases h1 : s.1 = End.cap c <;> by_cases h2 : s.2.2 = End.cap c <;>
    simp [h1, h2, List.filter_append, hp]

/-- Twisting a strand commutes with renaming the chords. -/
theorem map_capWenStrand (c : ℕ) (s : Strand) (f : ℕ → ℕ) :
    ((capWenStrand c s).1, (capWenStrand c s).2.1.map (Mark.map f), (capWenStrand c s).2.2) =
      capWenStrand c (s.1, s.2.1.map (Mark.map f), s.2.2) := by
  unfold capWenStrand
  by_cases h1 : s.1 = End.cap c <;> by_cases h2 : s.2.2 = End.cap c <;>
    simp [h1, h2, Mark.map]

/-- A mark that is not a wen lies on the twisted strand exactly when it lies on the strand. -/
theorem mem_capWenStrand {c : ℕ} {s : Strand} {x : Mark} (hx : x ≠ Mark.wen) :
    x ∈ (capWenStrand c s).2.1 ↔ x ∈ s.2.1 := by
  unfold capWenStrand
  by_cases h1 : s.1 = End.cap c <;> by_cases h2 : s.2.2 = End.cap c <;>
    simp [h1, h2, hx]

/-- Twisting a strand keeps the number of its arrow ends. -/
theorem length_sub_wenCount_capWenStrand (c : ℕ) (s : Strand) :
    (capWenStrand c s).2.1.length - wenCount (capWenStrand c s).2.1 =
      s.2.1.length - wenCount s.2.1 := by
  unfold capWenStrand wenCount
  by_cases h1 : s.1 = End.cap c <;> by_cases h2 : s.2.2 = End.cap c <;>
    simp [h1, h2, List.count_append]

/-! ### The twisted diagram -/

/-- A cap twist keeps the number of tangle ends. -/
@[simp] theorem ends_capWen (c : ℕ) (d : Diagram σ) : (d.capWen c).ends = d.ends := rfl

/-- A cap twist keeps the vertices. -/
@[simp] theorem vertices_capWen (c : ℕ) (d : Diagram σ) : (d.capWen c).vertices = d.vertices :=
  rfl

/-- A cap twist keeps the number of caps. -/
@[simp] theorem caps_capWen (c : ℕ) (d : Diagram σ) : (d.capWen c).caps = d.caps := rfl

/-- The strands of a twisted diagram are the twisted strands of the diagram. -/
@[simp] theorem strands_capWen (c : ℕ) (d : Diagram σ) :
    (d.capWen c).strands = d.strands.map (capWenStrand c) := rfl

/-- A cap twist keeps the words of the closed components. -/
@[simp] theorem loops_capWen (c : ℕ) (d : Diagram σ) : (d.capWen c).loops = d.loops := rfl

/-- A cap twist keeps the chords. -/
@[simp] theorem chords_capWen (c : ℕ) (d : Diagram σ) : (d.capWen c).chords = d.chords := rfl

/-- The strand that stops at an end, after a cap twist. -/
theorem strandInto_capWen (c : ℕ) (d : Diagram σ) (ε : End) :
    (d.capWen c).strandInto ε = (d.strandInto ε).map (capWenStrand c) := by
  unfold strandInto
  rw [strands_capWen, List.find?_map]
  rfl

/-- The strand that starts at an end, after a cap twist. -/
theorem strandFrom_capWen (c : ℕ) (d : Diagram σ) (ε : End) :
    (d.capWen c).strandFrom ε = (d.strandFrom ε).map (capWenStrand c) := by
  unfold strandFrom
  rw [strands_capWen, List.find?_map]
  rfl

/-- The strand at an end, after a cap twist. -/
theorem strandAt_capWen (c : ℕ) (d : Diagram σ) (ε : End) :
    (d.capWen c).strandAt ε = (d.strandAt ε).map (capWenStrand c) := by
  unfold strandAt
  rw [strands_capWen, List.find?_map]
  rfl

/-- A cap twist keeps the directions of the ends. -/
theorem isOut_capWen (c : ℕ) (d : Diagram σ) (ε : End) : (d.capWen c).isOut ε = d.isOut ε := by
  unfold isOut
  rw [strandInto_capWen, Option.isSome_map]

/-- A cap twist keeps the directions of the tangle ends. -/
theorem boundary_capWen (c : ℕ) (d : Diagram σ) : (d.capWen c).boundary = d.boundary := by
  unfold boundary
  rw [ends_capWen]
  exact List.map_congr_left fun i _ => isOut_capWen c d _

/-- A cap twist keeps the ends of the strands. -/
theorem strandEnds_capWen (c : ℕ) (d : Diagram σ) : (d.capWen c).strandEnds = d.strandEnds := by
  unfold strandEnds
  rw [strands_capWen, List.flatMap_map]
  rfl

/-- A cap twist keeps the arrow ends. -/
theorem filter_marks_capWen (c : ℕ) (d : Diagram σ) :
    (d.capWen c).marks.filter (fun x => x ≠ Mark.wen) =
      d.marks.filter (fun x => x ≠ Mark.wen) := by
  unfold marks words
  rw [strands_capWen, loops_capWen, List.flatten_append, List.flatten_append,
    List.filter_append, List.filter_append, List.map_map]
  congr 1
  rw [List.filter_flatten, List.filter_flatten, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply, capWenStrand]
  by_cases h1 : s.1 = End.cap c <;> by_cases h2 : s.2.2 = End.cap c <;>
    simp [h1, h2, List.filter_append]

/-- A cap twist of a diagram is valid exactly when the diagram is. -/
theorem valid_capWen (c : ℕ) (d : Diagram σ) : (d.capWen c).Valid ↔ d.Valid := by
  unfold Valid
  rw [strandEnds_capWen, filter_marks_capWen]
  rfl

/-! ### Cap twists and the operations on diagrams -/

/-- Two caps are the same end exactly when they have the same number. -/
theorem _root_.WFoamB.End.cap_inj {a b : ℕ} : End.cap a = End.cap b ↔ a = b :=
  ⟨fun h => Sum.inr.inj (Sum.inr.inj h), congrArg End.cap⟩

/-- A renaming of the ends that carries the caps `c` and no other to `c'` carries the cap `c`
and no other end to the cap `c'`. -/
theorem _root_.WFoamB.End.map_eq_cap (f g : ℕ → ℕ) {h : ℕ → ℕ} {c c' : ℕ}
    (hh : ∀ k, h k = c' ↔ k = c) (e : End) : End.map f g h e = End.cap c' ↔ e = End.cap c := by
  rcases e with i | ⟨v, l⟩ | k
  · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · change End.cap (h k) = End.cap c' ↔ End.cap k = End.cap c
    rw [End.cap_inj, End.cap_inj, hh]

/-- A renaming of the ends that fixes the caps carries the cap `c` and no other end to the cap `c`.
-/
theorem _root_.WFoamB.End.map_id_eq_cap (f g : ℕ → ℕ) (c : ℕ) (e : End) :
    End.map f g id e = End.cap c ↔ e = End.cap c :=
  End.map_eq_cap f g (fun _ => Iff.rfl) e

/-- A renaming of the ends that shifts the caps by `n` has no value at a cap below `n`. -/
theorem _root_.WFoamB.End.map_add_ne_cap (f g : ℕ → ℕ) {c n : ℕ} (hc : c < n) (e : End) :
    End.map f g (· + n) e ≠ End.cap c := by
  rcases e with i | ⟨v, l⟩ | k
  · exact fun h => by cases h
  · exact fun h => by cases h
  · change End.cap (k + n) ≠ End.cap c
    rw [Ne, End.cap_inj]
    omega

/-- A cap twist commutes with replacing the number of tangle ends. -/
theorem setEnds_capWen (c n : ℕ) (d : Diagram σ) :
    (d.capWen c).setEnds n = (d.setEnds n).capWen c := rfl

/-- A cap twist commutes with replacing the types of the vertices. -/
theorem setVertices_capWen (c : ℕ) (vs : List Bool) (d : Diagram σ) :
    (d.capWen c).setVertices vs = (d.setVertices vs).capWen c := rfl

/-- A cap twist commutes with replacing the attributes of the chords. -/
theorem setChords_capWen {τ : Type} (c : ℕ) (cs : List τ) (d : Diagram σ) :
    (d.capWen c).setChords cs = (d.setChords cs).capWen c := rfl

/-- A cap twist commutes with a renaming of the ends under which the twisted cap, and no
other end, becomes the cap `c'`. -/
theorem mapEnds_capWen {c c' : ℕ} {f : End → End} (hf : ∀ e, f e = End.cap c' ↔ e = End.cap c)
    (d : Diagram σ) : (d.capWen c).mapEnds f = (d.mapEnds f).capWen c' := by
  have h : ((d.strands.map (capWenStrand c)).map fun s : Strand => (f s.1, s.2.1, f s.2.2)) =
      (d.strands.map fun s : Strand => (f s.1, s.2.1, f s.2.2)).map (capWenStrand c') := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply, capWenStrand, hf]
  unfold capWen mapEnds setStrands
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk]
  rw [h]

/-- Joining two strands at an end that is not the twisted cap commutes with the cap twist. -/
theorem fuse_capWen {c : ℕ} {ε : End} (hε : ε ≠ End.cap c) (d : Diagram σ) :
    fuse ε (d.capWen c) = (fuse ε d).capWen c := by
  cases hx : d.strandInto ε with
  | none =>
    rw [fuse_of_strandInto_eq_none hx,
      fuse_of_strandInto_eq_none (by rw [strandInto_capWen, hx]; rfl)]
  | some x =>
    cases hy : d.strandFrom ε with
    | none =>
      rw [fuse_of_strandFrom_eq_none hy,
        fuse_of_strandFrom_eq_none (by rw [strandFrom_capWen, hy]; rfl)]
    | some y =>
      have hx' : (d.capWen c).strandInto ε = some (capWenStrand c x) := by
        rw [strandInto_capWen, hx]
        rfl
      have hy' : (d.capWen c).strandFrom ε = some (capWenStrand c y) := by
        rw [strandFrom_capWen, hy]
        rfl
      have hx2 : x.2.2 = ε := by simpa using List.find?_some hx
      have hy1 : y.1 = ε := by simpa using List.find?_some hy
      by_cases hxy : x = y
      · subst hxy
        have hfix : capWenStrand c x = x := capWenStrand_of_ne (hy1 ▸ hε) (hx2 ▸ hε)
        rw [fuse_of_eq hx hy, fuse_of_eq hx' hy', hfix]
        unfold capWen setStrands setLoops
        simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk]
        rw [List.map_erase (capWenStrand_injective c), hfix]
      · rw [fuse_of_ne hx hy hxy, fuse_of_ne hx' hy' ((capWenStrand_injective c).ne hxy)]
        unfold capWen setStrands
        simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk, List.map_cons]
        rw [List.map_erase (capWenStrand_injective c), List.map_erase (capWenStrand_injective c),
          capWenStrand_join hε hx2 hy1]

/-- Gluing two tangle ends commutes with a cap twist. -/
theorem contract_capWen (c i j : ℕ) (d : Diagram σ) :
    contract i j (d.capWen c) = (contract i j d).capWen c := by
  unfold contract
  rw [ends_capWen, isOut_capWen, isOut_capWen]
  split_ifs with h
  · simp only []
    rw [mapEnds_capWen (End.map_id_eq_cap _ _ c), fuse_capWen (fun h => by cases h),
      mapEnds_capWen (End.map_id_eq_cap _ _ c), setEnds_capWen]
  · rfl

/-- Gluing several pairs of tangle ends commutes with a cap twist. -/
theorem contractLast_capWen (c n : ℕ) : ∀ (m : ℕ) (d : Diagram σ),
    contractLast n m (d.capWen c) = (contractLast n m d).capWen c
  | 0, _ => rfl
  | m + 1, d => by
    unfold contractLast
    rw [contract_capWen, contractLast_capWen c n m]

/-- The disjoint union with a diagram, placed first, none of whose strands ends at the cap
that the twisted cap becomes: the twist of the second diagram is a twist of the union. -/
theorem juxt_capWen_right (c : ℕ) {a : Diagram σ}
    (ha : ∀ s ∈ a.strands, s.1 ≠ End.cap (c + a.caps) ∧ s.2.2 ≠ End.cap (c + a.caps))
    (b : Diagram σ) : juxt a (b.capWen c) = (juxt a b).capWen (c + a.caps) := by
  have h1 : a.strands.map (capWenStrand (c + a.caps)) = a.strands := by
    conv_rhs => rw [← List.map_id a.strands]
    exact List.map_congr_left fun s hs => capWenStrand_of_ne (ha s hs).1 (ha s hs).2
  have he : ∀ e, End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) e =
      End.cap (c + a.caps) ↔ e = End.cap c :=
    End.map_eq_cap _ _ fun k => Nat.add_right_cancel_iff
  have h2 : ((b.strands.map (capWenStrand c)).map fun s : Strand =>
      (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) s.1,
        s.2.1.map (Mark.map (· + a.chords.length)),
        End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) s.2.2)) =
      (b.strands.map fun s : Strand =>
        (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) s.1,
          s.2.1.map (Mark.map (· + a.chords.length)),
          End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) s.2.2)).map
        (capWenStrand (c + a.caps)) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply, capWenStrand, he]
    by_cases h1 : s.1 = End.cap c <;> by_cases h2 : s.2.2 = End.cap c <;>
      simp [h1, h2, Mark.map]
  unfold juxt capWen setStrands
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk, List.map_append]
  rw [h1, h2]

/-- The disjoint union with a diagram placed second: the twist of the first diagram at one of
its caps is a twist of the union. -/
theorem juxt_capWen_left {c : ℕ} {a : Diagram σ} (hc : c < a.caps) (b : Diagram σ) :
    juxt (a.capWen c) b = (juxt a b).capWen c := by
  have h2 : (b.strands.map fun s : Strand =>
      (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) s.1,
        s.2.1.map (Mark.map (· + a.chords.length)),
        End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) s.2.2)).map
        (capWenStrand c) =
      b.strands.map fun s : Strand =>
        (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) s.1,
          s.2.1.map (Mark.map (· + a.chords.length)),
          End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) s.2.2) := by
    rw [List.map_map]
    exact List.map_congr_left fun s _ =>
      capWenStrand_of_ne (End.map_add_ne_cap _ _ hc _) (End.map_add_ne_cap _ _ hc _)
  unfold juxt capWen setStrands
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk, List.map_append]
  rw [h2]

/-- The action of a wiring diagram commutes with a cap twist. -/
theorem rewire_capWen (c : ℕ) {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out) (d : Diagram σ) :
    rewire D (d.capWen c) = (rewire D d).capWen c := by
  have h : juxt (ofWiring D) (d.capWen c) = (juxt (ofWiring D) d).capWen c :=
    juxt_capWen_right c (a := ofWiring D) (fun s hs => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hs
      exact ⟨fun h => (by cases h), fun h => (by cases h)⟩) d
  unfold rewire
  rw [boundary_capWen]
  split_ifs with hb
  · rw [h, contractLast_capWen]
  · rfl

/-- Reversing an edge commutes with a cap twist. -/
theorem switch_capWen (c : ℕ) (flip : σ → σ) (ε : End) (d : Diagram σ) :
    switch flip ε (d.capWen c) = (switch flip ε d).capWen c := by
  unfold switch
  rw [strandAt_capWen]
  cases hs : d.strandAt ε with
  | none => rfl
  | some s =>
    have h1 : ((d.strands.map (capWenStrand c)).map fun t =>
        if t = capWenStrand c s then
          ((capWenStrand c s).2.2, (capWenStrand c s).2.1.reverse, (capWenStrand c s).1)
        else t) =
        (d.strands.map fun t => if t = s then (s.2.2, s.2.1.reverse, s.1) else t).map
          (capWenStrand c) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, (capWenStrand_injective c).eq_iff]
      split_ifs
      · exact (capWenStrand_reverse c s).symm
      · rfl
    have h2 : (fun a : σ × ℕ =>
        if Mark.over a.2 ∈ (capWenStrand c s).2.1 ↔ Mark.under a.2 ∈ (capWenStrand c s).2.1
        then a.1 else flip a.1) =
        fun a => if Mark.over a.2 ∈ s.2.1 ↔ Mark.under a.2 ∈ s.2.1 then a.1 else flip a.1 := by
      funext a
      simp only [mem_capWenStrand (c := c) (s := s) (x := Mark.over a.2) (fun h => by cases h),
        mem_capWenStrand (c := c) (s := s) (x := Mark.under a.2) (fun h => by cases h)]
    simp only [Option.map_some]
    unfold capWen setStrands setChords
    simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk]
    rw [h1, h2]

/-- A mark that is not a wen is a mark of the twisted diagram exactly when it is a mark of the
diagram. -/
theorem mem_marks_capWen (c : ℕ) (d : Diagram σ) {x : Mark} (hx : x ≠ Mark.wen) :
    x ∈ (d.capWen c).marks ↔ x ∈ d.marks := by
  have h := congrArg (fun l => x ∈ l) (filter_marks_capWen c d)
  simpa [List.mem_filter, hx] using h

/-- A cap twist commutes with a renaming of the chords. -/
theorem mapMarks_capWen (c : ℕ) (f : ℕ → ℕ) (d : Diagram σ) :
    (d.capWen c).mapMarks (Mark.map f) = (d.mapMarks (Mark.map f)).capWen c := by
  have h : ((d.strands.map (capWenStrand c)).map fun s : Strand =>
      (s.1, s.2.1.map (Mark.map f), s.2.2)) =
      (d.strands.map fun s : Strand => (s.1, s.2.1.map (Mark.map f), s.2.2)).map
        (capWenStrand c) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun s _ => map_capWenStrand c s f
  unfold mapMarks capWen setStrands setLoops
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk]
  rw [h]

/-- Forgetting the chords without marks commutes with a cap twist. -/
theorem compact_capWen (c : ℕ) (d : Diagram σ) : compact (d.capWen c) = (compact d).capWen c := by
  have hu : ((List.range d.chords.length).filter fun k =>
      decide (Mark.over k ∉ (d.capWen c).marks ∧ Mark.under k ∉ (d.capWen c).marks)) =
      (List.range d.chords.length).filter fun k =>
        decide (Mark.over k ∉ d.marks ∧ Mark.under k ∉ d.marks) := by
    refine List.filter_congr fun k _ => ?_
    simp only [mem_marks_capWen c d (x := Mark.over k) (fun h => by cases h),
      mem_marks_capWen c d (x := Mark.under k) (fun h => by cases h)]
  unfold compact
  simp only [chords_capWen, hu]
  rw [mapMarks_capWen, setChords_capWen]

/-- Removing chords commutes with a cap twist. -/
theorem removeChords_capWen (c : ℕ) (cs : List ℕ) (d : Diagram σ) :
    removeChords cs (d.capWen c) = (removeChords cs d).capWen c := by
  have h : ((d.strands.map (capWenStrand c)).map fun s : Strand =>
      (s.1, s.2.1.filter fun x => decide (∀ k ∈ cs, x.chord ≠ some k), s.2.2)) =
      (d.strands.map fun s : Strand =>
        (s.1, s.2.1.filter fun x => decide (∀ k ∈ cs, x.chord ≠ some k), s.2.2)).map
        (capWenStrand c) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun s _ => filter_capWenStrand c s _
      (decide_eq_true fun _ _ h => by cases h)
  unfold removeChords
  rw [← compact_capWen]
  congr 1
  unfold capWen setStrands setLoops
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk]
  rw [h]

/-- Erasing a strand that the cap twist does not change commutes with the cap twist. -/
theorem setStrands_erase_capWen (c : ℕ) (d : Diagram σ) {s : Strand}
    (hs : capWenStrand c s = s) (L : List Strand) (hL : L.map (capWenStrand c) = L) :
    (d.capWen c).setStrands (L ++ (d.capWen c).strands.erase s) =
      (d.setStrands (L ++ d.strands.erase s)).capWen c := by
  unfold capWen setStrands
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk, List.map_append]
  rw [List.map_erase (capWenStrand_injective c), hs, hL]

/-- Deleting a long strand commutes with a cap twist. -/
theorem delete_capWen (c : ℕ) (ε : End) (d : Diagram σ) :
    Diagram.delete ε (d.capWen c) = (Diagram.delete ε d).capWen c := by
  cases hs : d.strandAt ε with
  | none => rw [delete_of_none hs, delete_of_none (by rw [strandAt_capWen, hs]; rfl)]
  | some s =>
    have hs' : (d.capWen c).strandAt ε = some (capWenStrand c s) := by
      rw [strandAt_capWen, hs]
      rfl
    by_cases ht : ∃ i j, s.1 = End.tangle i ∧ s.2.2 = End.tangle j
    · obtain ⟨i, j, hi, hj⟩ := ht
      obtain ⟨a, w, b⟩ := s
      simp only at hi hj
      subst hi hj
      have hfix : capWenStrand c (End.tangle i, w, End.tangle j) =
          (End.tangle i, w, End.tangle j) :=
        capWenStrand_of_ne (fun h => by cases h) (fun h => by cases h)
      rw [hfix] at hs'
      rw [delete_of_tangle hs, delete_of_tangle hs', ends_capWen]
      split_ifs
      · have h := setStrands_erase_capWen c d hfix [] rfl
        rw [List.nil_append, List.nil_append] at h
        rw [h, removeChords_capWen, mapEnds_capWen (End.map_id_eq_cap _ _ c), setEnds_capWen]
      · rfl
    · rw [delete_of_not_tangle hs fun i j h => ht ⟨i, j, h⟩,
        delete_of_not_tangle hs' fun i j h => ht ⟨i, j, h⟩]

/-- Unzipping an edge between two vertices commutes with a cap twist. -/
theorem edgeUnzipWith_capWen (c v v' : ℕ) (wi wo : List Mark) {d : Diagram σ}
    (h : ∀ s, d.strandFrom (End.leg v 0) = some s → s.2.2 ≠ End.cap c) :
    edgeUnzipWith v v' wi wo (d.capWen c) = (edgeUnzipWith v v' wi wo d).capWen c := by
  cases hs : d.strandFrom (End.leg v 0) with
  | none =>
    unfold edgeUnzipWith
    rw [strandFrom_capWen, hs]
    rfl
  | some s =>
    have hs1 : s.1 = End.leg v 0 := by simpa using List.find?_some hs
    have hfix : capWenStrand c s = s := capWenStrand_of_ne (hs1 ▸ fun h => by cases h) (h s hs)
    have hs' : (d.capWen c).strandFrom (End.leg v 0) = some s := by
      rw [strandFrom_capWen, hs, Option.map_some, hfix]
    have hL : [((End.leg v 1, wi, End.leg v' 1) : Strand), (End.leg v 2, wo, End.leg v' 2)].map
        (capWenStrand c) = [(End.leg v 1, wi, End.leg v' 1), (End.leg v 2, wo, End.leg v' 2)] := by
      rw [List.map_cons, List.map_cons, List.map_nil,
        capWenStrand_of_ne (fun h => by cases h) (fun h => by cases h),
        capWenStrand_of_ne (fun h => by cases h) (fun h => by cases h)]
    have h0 := setStrands_erase_capWen c d hfix _ hL
    simp only [List.cons_append, List.nil_append] at h0
    rw [edgeUnzipWith_of hs, edgeUnzipWith_of hs', h0]
    simp only [List.foldr_cons, List.foldr_nil]
    rw [fuse_capWen (fun h => by cases h), fuse_capWen (fun h => by cases h),
      fuse_capWen (fun h => by cases h), fuse_capWen (fun h => by cases h),
      mapEnds_capWen (End.map_id_eq_cap _ _ c), setVertices_capWen]
    rfl

/-- Unzipping a capped edge commutes with the twist of another cap. -/
theorem discUnzipWith_capWen_of_ne {c c' : ℕ} (v : ℕ) (wi wo : List Mark) {d : Diagram σ}
    (hc : c ≠ c') (hcd : c ≠ d.caps)
    (h : ∀ s, d.strandFrom (End.leg v 0) = some s → s.2.2 ≠ End.cap c) :
    discUnzipWith v c' wi wo (d.capWen c) = (discUnzipWith v c' wi wo d).capWen c := by
  cases hs : d.strandFrom (End.leg v 0) with
  | none =>
    unfold discUnzipWith
    rw [strandFrom_capWen, hs]
    rfl
  | some s =>
    have hs1 : s.1 = End.leg v 0 := by simpa using List.find?_some hs
    have hfix : capWenStrand c s = s := capWenStrand_of_ne (hs1 ▸ fun h => by cases h) (h s hs)
    have hs' : (d.capWen c).strandFrom (End.leg v 0) = some s := by
      rw [strandFrom_capWen, hs, Option.map_some, hfix]
    have h0 : mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c') ::
        (End.leg v 2, wo, End.cap d.caps) :: (d.capWen c).strands.erase s) d.loops d.chords =
        (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c') ::
          (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase s) d.loops d.chords).capWen c := by
      unfold capWen setStrands
      simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk, List.map_cons]
      rw [List.map_erase (capWenStrand_injective c), hfix,
        capWenStrand_of_ne (fun h => by cases h) (fun h => hc (End.cap_inj.1 h).symm),
        capWenStrand_of_ne (fun h => by cases h) (fun h => hcd (End.cap_inj.1 h).symm)]
    rw [discUnzipWith_of hs, discUnzipWith_of hs']
    simp only [List.foldr_cons, List.foldr_nil, ends_capWen, vertices_capWen, caps_capWen,
      loops_capWen, chords_capWen]
    rw [h0, fuse_capWen (fun h => by cases h), fuse_capWen (fun h => by cases h),
      mapEnds_capWen (End.map_id_eq_cap _ _ c), setVertices_capWen]

/-- Unzipping the capped edge at a twisted cap: the wen goes to both copies of the edge, so
both new caps are twisted. -/
theorem discUnzipWith_capWen_self {c : ℕ} (v : ℕ) (wi wo : List Mark) {d : Diagram σ}
    {w : List Mark} (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c))
    (hcd : c ≠ d.caps)
    (hd : ∀ s ∈ d.strands, s.1 ≠ End.cap d.caps ∧ s.2.2 ≠ End.cap d.caps) :
    discUnzipWith v c (wi ++ [Mark.wen]) (wo ++ [Mark.wen]) (d.capWen c) =
      ((discUnzipWith v c wi wo d).capWen d.caps).capWen c := by
  have hs' : (d.capWen c).strandFrom (End.leg v 0) =
      some (capWenStrand c (End.leg v 0, w, End.cap c)) := by
    rw [strandFrom_capWen, hs]
    rfl
  have h1 : (d.strands.erase (End.leg v 0, w, End.cap c)).map (capWenStrand d.caps) =
      d.strands.erase (End.leg v 0, w, End.cap c) := by
    conv_rhs => rw [← List.map_id (d.strands.erase (End.leg v 0, w, End.cap c))]
    exact List.map_congr_left fun s hs =>
      capWenStrand_of_ne (hd s (List.mem_of_mem_erase hs)).1 (hd s (List.mem_of_mem_erase hs)).2
  have h0 : mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi ++ [Mark.wen], End.cap c) ::
      (End.leg v 2, wo ++ [Mark.wen], End.cap d.caps) ::
        (d.capWen c).strands.erase (capWenStrand c (End.leg v 0, w, End.cap c))) d.loops d.chords =
      ((mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
        (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
          d.loops d.chords).capWen d.caps).capWen c := by
    unfold capWen setStrands
    simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk, List.map_cons]
    rw [h1, List.map_erase (capWenStrand_injective c)]
    have e1 : capWenStrand c (capWenStrand d.caps (End.leg v 1, wi, End.cap c)) =
        (End.leg v 1, wi ++ [Mark.wen], End.cap c) := by
      rw [capWenStrand_of_ne (c := d.caps) (fun h => by cases h) (fun h => hcd (End.cap_inj.1 h)),
        capWenStrand_cap (fun h => by cases h)]
    have e2 : capWenStrand c (capWenStrand d.caps (End.leg v 2, wo, End.cap d.caps)) =
        (End.leg v 2, wo ++ [Mark.wen], End.cap d.caps) := by
      rw [capWenStrand_cap (fun h => by cases h),
        capWenStrand_of_ne (fun h => by cases h) (fun h => hcd (End.cap_inj.1 h).symm)]
    rw [e1, e2]
  rw [discUnzipWith_of hs, discUnzipWith_of hs']
  simp only [List.foldr_cons, List.foldr_nil, ends_capWen, vertices_capWen, caps_capWen,
    loops_capWen, chords_capWen]
  rw [h0, fuse_capWen (fun h => by cases h), fuse_capWen (fun h => by cases h),
    fuse_capWen (fun h => by cases h), fuse_capWen (fun h => by cases h),
    mapEnds_capWen (End.map_id_eq_cap _ _ c), mapEnds_capWen (End.map_id_eq_cap _ _ d.caps),
    setVertices_capWen, setVertices_capWen]

/-- A capped edge can be unzipped in the twisted diagram exactly when it can in the diagram. -/
theorem discUnzippable_capWen (c v c' : ℕ) (d : Diagram σ) :
    DiscUnzippable v c' (d.capWen c) ↔ DiscUnzippable v c' d := by
  unfold DiscUnzippable
  rw [isOut_capWen, isOut_capWen, strandFrom_capWen]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨s, hs, hsw⟩ := Option.map_eq_some_iff.1 hw
    have h1 : s.1 = End.leg v 0 := congrArg Prod.fst hsw
    have h2 : s.2.2 = End.cap c' := congrArg (fun x : Strand => x.2.2) hsw
    exact ⟨s.2.1, by rw [hs, ← h1, ← h2]⟩
  · rintro ⟨w, hw⟩
    rw [hw]
    exact ⟨_, rfl⟩

/-- An edge between two vertices can be unzipped in the twisted diagram exactly when it can in
the diagram. -/
theorem edgeUnzippable_capWen (c v v' : ℕ) (d : Diagram σ) :
    EdgeUnzippable v v' (d.capWen c) ↔ EdgeUnzippable v v' d := by
  have hfix : ∀ w, capWenStrand c (End.leg v 0, w, End.leg v' 0) = (End.leg v 0, w, End.leg v' 0) :=
    fun w => capWenStrand_of_ne (fun h => by cases h) (fun h => by cases h)
  unfold EdgeUnzippable
  simp only [isOut_capWen, strandFrom_capWen, Option.isSome_map, vertices_capWen]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨s, hs, hsw⟩ := Option.map_eq_some_iff.1 hw
    have hs' : s = (End.leg v 0, w, End.leg v' 0) :=
      capWenStrand_injective c (hsw.trans (hfix w).symm)
    exact ⟨w, by rw [hs, hs'], h⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨w, by rw [hw, Option.map_some, hfix], h⟩

/-! ### Cap twists of valid diagrams -/

/-- A cap is an end of the skeleton exactly when its number is below the number of caps. -/
theorem cap_mem_skeletonEnds {d : Diagram σ} {c : ℕ} : End.cap c ∈ d.skeletonEnds ↔ c < d.caps := by
  unfold skeletonEnds
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ((⟨i, -, h⟩ | ⟨v, -, h | h | h⟩) | ⟨k, hk, h⟩)
    · cases h
    · cases h
    · cases h
    · cases h
    · rw [← End.cap_inj.1 h]
      exact hk
  · exact fun h => Or.inr ⟨c, h, rfl⟩

/-- No strand of a valid diagram starts or stops at a cap that the diagram does not have. -/
theorem Valid.ne_cap {d : Diagram σ} (hd : d.Valid) {c : ℕ} (hc : d.caps ≤ c) {s : Strand}
    (hs : s ∈ d.strands) : s.1 ≠ End.cap c ∧ s.2.2 ≠ End.cap c := by
  have h : ∀ e ∈ [s.1, s.2.2], e ≠ End.cap c := by
    intro e he h
    have he' : e ∈ d.strandEnds := List.mem_flatMap.2 ⟨s, hs, he⟩
    rw [h] at he'
    exact absurd (cap_mem_skeletonEnds.1 (hd.1.mem_iff.1 he')) (Nat.not_lt.2 hc)
  exact ⟨h _ List.mem_cons_self, h _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- The twist of a valid diagram at a cap that it does not have is the diagram. -/
theorem Valid.capWen_of_le {d : Diagram σ} (hd : d.Valid) {c : ℕ} (hc : d.caps ≤ c) :
    d.capWen c = d := by
  have h : d.strands.map (capWenStrand c) = d.strands := by
    conv_rhs => rw [← List.map_id d.strands]
    exact List.map_congr_left fun s hs => capWenStrand_of_ne (hd.ne_cap hc hs).1 (hd.ne_cap hc hs).2
  unfold capWen setStrands
  rw [h]
  exact mk_eta d

/-- Two strands of a list of strands with pairwise different ends: the start of one is not the
stop of the other, and they are equal if they have the same start or the same stop. -/
theorem eq_of_nodup_endsOf : ∀ {L : List Strand}, (endsOf L).Nodup → ∀ {s s' : Strand},
    s ∈ L → s' ∈ L → s.1 ≠ s'.2.2 ∧ (s.1 = s'.1 → s = s') ∧ (s.2.2 = s'.2.2 → s = s')
  | [], _, _, _, hs, _ => absurd hs List.not_mem_nil
  | t :: L, h, s, s', hs, hs' => by
    rw [endsOf_cons, List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have hm : ∀ {u : Strand}, u ∈ L → u.1 ∈ endsOf L ∧ u.2.2 ∈ endsOf L := fun {u} hu =>
      ⟨List.mem_flatMap.2 ⟨u, hu, List.mem_cons_self⟩,
        List.mem_flatMap.2 ⟨u, hu, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
    rcases List.mem_cons.1 hs with rfl | hu <;> rcases List.mem_cons.1 hs' with rfl | hu'
    · exact ⟨h1, fun _ => rfl, fun _ => rfl⟩
    · exact ⟨fun e => h2 (e ▸ (hm hu').2), fun e => absurd (e ▸ (hm hu').1) h2,
        fun e => absurd (e ▸ (hm hu').2) h3⟩
    · exact ⟨fun e => h3 (e ▸ (hm hu).1), fun e => absurd (e ▸ (hm hu).1) h2,
        fun e => absurd (e ▸ (hm hu).2) h3⟩
    · exact eq_of_nodup_endsOf h4 hu hu'

/-- A valid diagram with a wen next to a cap is the twist, at this cap, of the diagram without
the wen. -/
theorem capWen_dropAt {d : Diagram σ} (hd : d.Valid) {k : ℕ}
    (h : NextTo Mark.wen (End.cap k) d) : (dropAt (End.cap k) d).capWen k = d := by
  obtain ⟨s₀, hs₀, h₀⟩ := h
  have hnd : (endsOf d.strands).Nodup := ((valid_iff d).1 hd).1.nodup_strandEnds
  have key : ∀ s ∈ d.strands, capWenStrand k
      (if s.1 = End.cap k then (s.1, s.2.1.tail, s.2.2)
        else if s.2.2 = End.cap k then (s.1, s.2.1.dropLast, s.2.2) else s) = s := by
    intro s hs
    have hss := eq_of_nodup_endsOf hnd hs hs
    have hs0 := eq_of_nodup_endsOf hnd hs hs₀
    have h0s := eq_of_nodup_endsOf hnd hs₀ hs
    by_cases h1 : s.1 = End.cap k
    · have h2 : s.2.2 ≠ End.cap k := fun e => hss.1 (h1.trans e.symm)
      rw [if_pos h1]
      rcases h₀ with ⟨e, hw⟩ | ⟨e, -⟩
      · rw [← hs0.2.1 (h1.trans e.symm)] at hw
        obtain ⟨t, ht⟩ : ∃ t, s.2.1 = Mark.wen :: t := by
          cases hl : s.2.1 with
          | nil => rw [hl] at hw; cases hw
          | cons a t => rw [hl] at hw; cases hw; exact ⟨t, rfl⟩
        unfold capWenStrand
        simp only [if_pos h1, if_neg h2, ht, List.tail_cons, List.append_nil,
          List.singleton_append]
        exact Prod.ext rfl (Prod.ext ht.symm rfl)
      · exact absurd (h1.trans e.symm) hs0.1
    · rw [if_neg h1]
      by_cases h2 : s.2.2 = End.cap k
      · rw [if_pos h2]
        rcases h₀ with ⟨e, -⟩ | ⟨e, hw⟩
        · exact absurd (e.trans h2.symm) h0s.1
        · rw [← hs0.2.2 (h2.trans e.symm)] at hw
          obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.1 hw
          unfold capWenStrand
          simp only [if_neg h1, if_pos h2, ht, List.dropLast_concat, List.nil_append]
          exact Prod.ext rfl (Prod.ext ht.symm rfl)
      · rw [if_neg h2]
        exact capWenStrand_of_ne h1 h2
  have hmap : (d.strands.map fun s : Strand =>
      if s.1 = End.cap k then (s.1, s.2.1.tail, s.2.2)
      else if s.2.2 = End.cap k then (s.1, s.2.1.dropLast, s.2.2) else s).map (capWenStrand k) =
      d.strands := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id d.strands]
    exact List.map_congr_left key
  unfold capWen dropAt setStrands
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk]
  rw [hmap]
  exact mk_eta d

end Diagram

/-! ### Cap twists and the auxiliary operations on arrow diagrams -/

namespace ArrowOp

/-- The orientation switch of a twisted arrow diagram. -/
theorem switch_capWen (c : ℕ) (ε : End) (d : Diagram Unit) :
    switch ε (d.capWen c) = (switch ε d).map (Prod.map id (capWen c)) := by
  unfold switch
  rw [strandAt_capWen]
  cases hs : d.strandAt ε with
  | none => rfl
  | some s =>
    simp only [Option.map_some, List.map_cons, List.map_nil, Prod.map_apply, id_eq]
    rw [length_sub_wenCount_capWenStrand, Diagram.switch_capWen]

/-- The number of arrow tails among the marks of a word does not see the wens. -/
theorem countP_isTail_filter (l : List Mark) :
    (l.filter fun x => x ≠ Mark.wen).countP isTail = l.countP isTail := by
  rw [List.countP_filter]
  refine congrArg (fun p => List.countP p l) (funext fun x => ?_)
  rcases x with (a | a) | u <;> rfl

/-- Wenjugation of a twisted arrow diagram. -/
theorem wenjugate_capWen (c : ℕ) (d : Diagram Unit) :
    wenjugate (d.capWen c) = (wenjugate d).map (Prod.map id (capWen c)) := by
  unfold wenjugate
  rw [← countP_isTail_filter, filter_marks_capWen, countP_isTail_filter]
  rfl

/-- The deletion of a long strand of a twisted arrow diagram. -/
theorem delete_capWen (c : ℕ) (ε : End) (d : Diagram Unit) :
    delete ε (d.capWen c) = (delete ε d).map (Prod.map id (capWen c)) := by
  unfold delete
  rw [strandAt_capWen]
  cases hs : d.strandAt ε with
  | none => rfl
  | some s =>
    obtain ⟨a, w, b⟩ := s
    rcases a with i | a
    · rcases b with j | b
      · have hfix : capWenStrand c (Sum.inl i, w, Sum.inl j) = (Sum.inl i, w, Sum.inl j) :=
          capWenStrand_of_ne (fun h => by cases h) (fun h => by cases h)
        simp only [Option.map_some, hfix]
        split_ifs
        · simp only [List.map_cons, List.map_nil, Prod.map_apply, id_eq, Diagram.delete_capWen]
        · rfl
      · rfl
    · rfl

/-- The distributions of the marks of a word that ends with a wen. -/
theorem splitWord_append_wen (w : List Mark) :
    splitWord (w ++ [Mark.wen]) =
      (splitWord w).map fun p => (p.1 ++ [Mark.wen], p.2 ++ [Mark.wen]) := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    simp only [List.cons_append, splitWord]
    split_ifs with hx
    · rw [ih, List.map_map, List.map_map]
      rfl
    · rw [ih, List.flatMap_map, List.map_flatMap]
      rfl

/-- The unzip, from the stem of a vertex, of a twisted valid arrow diagram: its terms are the
twists of the terms of the unzip, at the same cap or, when the unzipped edge ends at the
twisted cap, at this cap and the new one. -/
theorem unzipFrom_capWen {d : Diagram Unit} (hd : d.Valid) {c : ℕ} (hc : c < d.caps) (v : ℕ) :
    unzipFrom v (d.capWen c) = (unzipFrom v d).map (Prod.map id (capWen c)) ∨
      unzipFrom v (d.capWen c) =
        (unzipFrom v d).map (Prod.map id fun t => (t.capWen d.caps).capWen c) := by
  unfold unzipFrom
  rw [strandFrom_capWen]
  cases hs : d.strandFrom (End.leg v 0) with
  | none => exact Or.inl rfl
  | some s =>
    obtain ⟨a, w, b⟩ := s
    have ha : a = End.leg v 0 := by simpa using List.find?_some hs
    subst ha
    rcases b with k | ⟨v', l⟩ | c'
    · exact Or.inl rfl
    · left
      have hfix : capWenStrand c (End.leg v 0, w, Sum.inr (Sum.inl (v', l))) =
          (End.leg v 0, w, Sum.inr (Sum.inl (v', l))) :=
        capWenStrand_of_ne (fun h => by cases h) (fun h => by cases h)
      simp only [Option.map_some, hfix, edgeUnzippable_capWen]
      split_ifs
      · rw [List.map_map]
        refine List.map_congr_left fun p _ => ?_
        have h := edgeUnzipWith_capWen c v v' p.1 p.2 (d := d) fun s hs' => by
          rw [hs] at hs'
          cases hs'
          exact fun h => by cases h
        simp only [Function.comp_apply, Prod.map_apply, id_eq, h]
      · rfl
    · by_cases hcc : c' = c
      · subst hcc
        right
        have hfix : capWenStrand c' (End.leg v 0, w, Sum.inr (Sum.inr c')) =
            (End.leg v 0, w ++ [Mark.wen], Sum.inr (Sum.inr c')) :=
          capWenStrand_cap (fun h => by cases h) w
        simp only [Option.map_some, hfix, discUnzippable_capWen]
        split_ifs
        · rw [splitWord_append_wen, List.map_map, List.map_map]
          refine List.map_congr_left fun p _ => ?_
          have h := discUnzipWith_capWen_self v p.1 p.2 hs (Nat.ne_of_lt hc)
            fun s hs' => hd.ne_cap le_rfl hs'
          simp only [Function.comp_apply, Prod.map_apply, id_eq, h]
        · simp only [List.map_cons, List.map_nil, Prod.map_apply, id_eq,
            hd.capWen_of_le le_rfl]
      · left
        have hfix : capWenStrand c (End.leg v 0, w, Sum.inr (Sum.inr c')) =
            (End.leg v 0, w, Sum.inr (Sum.inr c')) :=
          capWenStrand_of_ne (fun h => by cases h) (fun h => hcc (End.cap_inj.1 h))
        simp only [Option.map_some, hfix, discUnzippable_capWen]
        split_ifs
        · rw [List.map_map]
          refine List.map_congr_left fun p _ => ?_
          have h := discUnzipWith_capWen_of_ne v p.1 p.2 (d := d) (Ne.symm hcc) (Nat.ne_of_lt hc)
            fun s hs' => by
              rw [hs] at hs'
              cases hs'
              exact fun h => hcc (End.cap_inj.1 h)
          simp only [Function.comp_apply, Prod.map_apply, id_eq, h]
        · rfl

/-- The unzip of a twisted valid arrow diagram: its terms are the twists of the terms of the
unzip, at the same cap or, when the unzipped edge ends at the twisted cap, at this cap and
the new one. -/
theorem unzip_capWen {d : Diagram Unit} (hd : d.Valid) {c : ℕ} (hc : c < d.caps) (ε : End) :
    unzip ε (d.capWen c) = (unzip ε d).map (Prod.map id (capWen c)) ∨
      unzip ε (d.capWen c) =
        (unzip ε d).map (Prod.map id fun t => (t.capWen d.caps).capWen c) := by
  rcases ε with k | ⟨v, l⟩ | k
  · exact Or.inl rfl
  · by_cases hl : l = 0
    · subst hl
      unfold unzip
      simp only [if_true]
      rw [strandFrom_capWen, strandInto_capWen]
      cases hf : d.strandFrom (End.leg v 0) with
      | some s => exact unzipFrom_capWen hd hc v
      | none =>
        cases hi : d.strandInto (End.leg v 0) with
        | none => exact Or.inl rfl
        | some s =>
          obtain ⟨a, w, b⟩ := s
          rcases a with k | ⟨v', l'⟩ | c'
          · exact Or.inl rfl
          · simp only [Option.map_none, Option.map_some, capWenStrand]
            split_ifs
            · exact unzipFrom_capWen hd hc v'
            · exact Or.inl rfl
          · simp only [Option.map_none, Option.map_some, capWenStrand]
            simp only [Diagram.switch_capWen, discUnzippable_capWen, caps_capWen]
            have hd3 : (Diagram.switch id (End.leg v 2) (Diagram.switch id (End.leg v 1)
                (Diagram.switch id (End.leg v 0) d))).Valid :=
              (valid_switch _ _ _).2 ((valid_switch _ _ _).2 ((valid_switch _ _ _).2 hd))
            have hcs : ∀ (ε : End) (e : Diagram Unit), (Diagram.switch id ε e).caps = e.caps := by
              intro ε e
              unfold Diagram.switch
              split <;> rfl
            have hc3 : (Diagram.switch id (End.leg v 2) (Diagram.switch id (End.leg v 1)
                (Diagram.switch id (End.leg v 0) d))).caps = d.caps := by
              rw [hcs, hcs, hcs]
            generalize Diagram.switch id (End.leg v 2) (Diagram.switch id (End.leg v 1)
              (Diagram.switch id (End.leg v 0) d)) = d3 at hd3 hc3 ⊢
            by_cases hD : DiscUnzippable v c' d3
            · rw [if_pos hD, if_pos hD]
              rcases unzipFrom_capWen hd3 (hc3.symm ▸ hc) v with h | h
              · left
                rw [h, List.map_map, List.map_map]
                refine List.map_congr_left fun t _ => ?_
                simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, Prod.map_apply, id_eq,
                  Diagram.switch_capWen]
              · right
                rw [h, hc3, List.map_map, List.map_map]
                refine List.map_congr_left fun t _ => ?_
                simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, Prod.map_apply, id_eq,
                  Diagram.switch_capWen]
            · rw [if_neg hD, if_neg hD]
              exact Or.inl rfl
    · unfold unzip
      simp only [if_neg hl]
      exact Or.inl rfl
  · exact Or.inl rfl

/-- An auxiliary operation on a twisted valid arrow diagram: its terms are the twists of the
terms of the operation on the diagram, at the same cap or, for the unzip of the edge at the
twisted cap, at this cap and the new one. -/
theorem aux_capWen {d : Diagram Unit} (hd : d.Valid) {c : ℕ} (hc : c < d.caps)
    (i : (End ⊕ End ⊕ End) ⊕ Unit) :
    aux i (d.capWen c) = (aux i d).map (Prod.map id (capWen c)) ∨
      aux i (d.capWen c) = (aux i d).map (Prod.map id fun t => (t.capWen d.caps).capWen c) := by
  rcases i with (ε | ε | ε) | u
  · exact Or.inl (switch_capWen c ε d)
  · exact unzip_capWen hd hc ε
  · exact Or.inl (delete_capWen c ε d)
  · exact Or.inl (wenjugate_capWen c d)

end ArrowOp

/-! ### The subspace spanned by the cap twists -/

namespace ArrowSpace

/-- The subspace of the formal combinations of arrow diagrams spanned by the differences of a
valid diagram and its twist at one of its caps. -/
noncomputable def capWenSpan (K : Type*) [Field K] : Submodule K (Diagram Unit →₀ K) :=
  Submodule.span K {r | ∃ (e : Diagram Unit) (c : ℕ), e.Valid ∧ c < e.caps ∧
    r = Finsupp.single e 1 - Finsupp.single (e.capWen c) 1}

variable (K : Type*) [Field K]

/-- The difference of a valid diagram and its twist at any cap number lies in the span of the
cap twists. -/
theorem single_sub_single_capWen_mem {e : Diagram Unit} (he : e.Valid) (c : ℕ) :
    Finsupp.single e (1 : K) - Finsupp.single (e.capWen c) 1 ∈ capWenSpan K := by
  by_cases hc : c < e.caps
  · exact Submodule.subset_span ⟨e, c, he, hc, rfl⟩
  · rw [he.capWen_of_le (not_lt.1 hc), sub_self]
    exact Submodule.zero_mem _

/-- A combination of diagrams minus the combination of their images under a map `R` lies in
the span of the cap twists as soon as this holds for each of the diagrams. -/
theorem formalSum_sub_formalSum_map_mem (R : Diagram Unit → Diagram Unit)
    (ts : List (ℤ × Diagram Unit))
    (h : ∀ t ∈ ts, Finsupp.single t.2 (1 : K) - Finsupp.single (R t.2) 1 ∈ capWenSpan K) :
    ArrowRel.formalSum K ts - ArrowRel.formalSum K (ts.map (Prod.map id R)) ∈ capWenSpan K := by
  induction ts with
  | nil =>
    rw [List.map_nil, sub_self]
    exact Submodule.zero_mem _
  | cons t ts ih =>
    have h1 := h t List.mem_cons_self
    have h2 := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    have e : ArrowRel.formalSum K (t :: ts) -
        ArrowRel.formalSum K ((t :: ts).map (Prod.map id R)) =
        (t.1 : K) • (Finsupp.single t.2 (1 : K) - Finsupp.single (R t.2) 1) +
          (ArrowRel.formalSum K ts - ArrowRel.formalSum K (ts.map (Prod.map id R))) := by
      simp only [ArrowRel.formalSum, List.map_cons, List.sum_cons, Prod.map_fst, Prod.map_snd,
        id_eq, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
      exact add_sub_add_comm _ _ _ _
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) h2

/-- The span of the cap twists is stable under disjoint union with any valid diagram, under
the action of every wiring diagram and under every auxiliary operation. -/
theorem stable_capWenSpan : Stable K (capWenSpan K) := by
  have gen : ∀ (T : (Diagram Unit →₀ K) →ₗ[K] (Diagram Unit →₀ K)),
      (∀ (e : Diagram Unit) (c : ℕ), e.Valid → c < e.caps →
        T (Finsupp.single e 1) - T (Finsupp.single (e.capWen c) 1) ∈ capWenSpan K) →
      ∀ x ∈ capWenSpan K, T x ∈ capWenSpan K := by
    intro T hT x hx
    refine (Submodule.span_le.2 ?_ : capWenSpan K ≤ (capWenSpan K).comap T) hx
    rintro _ ⟨e, c, he, hc, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, map_sub]
    exact hT e c he hc
  refine ⟨fun a => gen _ fun e c he hc => ?_, fun a x hx => ?_,
    fun ins out W => gen _ fun e c he hc => ?_, fun i => gen _ fun e c he hc => ?_⟩
  · have hv := (valid_capWen c e).2 he
    unfold juxtLin
    simp only [Finsupp.linearCombination_single, one_smul]
    unfold juxtTerms
    by_cases ha : a.Valid
    · rw [if_pos ⟨ha, he⟩, if_pos ⟨ha, hv⟩,
        juxt_capWen_right c (fun s hs => ha.ne_cap (Nat.le_add_left _ _) hs) e]
      have h := formalSum_sub_formalSum_map_mem K (capWen (c + a.caps)) [(1, Diagram.juxt a e)]
        fun t ht => by
          rw [List.mem_singleton] at ht
          rw [ht]
          exact single_sub_single_capWen_mem K (ha.juxt he) _
      exact h
    · rw [if_neg fun h => ha h.1, if_neg fun h => ha h.1, sub_self]
      exact Submodule.zero_mem _
  · have hT : ∀ (e : Diagram Unit) (c : ℕ), e.Valid → c < e.caps →
        (juxtLin K).flip (Finsupp.single a 1) (Finsupp.single e 1) -
          (juxtLin K).flip (Finsupp.single a 1) (Finsupp.single (e.capWen c) 1) ∈
            capWenSpan K := by
      intro e c he hc
      have hv := (valid_capWen c e).2 he
      rw [LinearMap.flip_apply, LinearMap.flip_apply]
      unfold juxtLin
      simp only [Finsupp.linearCombination_single, one_smul]
      unfold juxtTerms
      by_cases ha : a.Valid
      · rw [if_pos ⟨he, ha⟩, if_pos ⟨hv, ha⟩, juxt_capWen_left hc a]
        have h := formalSum_sub_formalSum_map_mem K (capWen c) [(1, Diagram.juxt e a)]
          fun t ht => by
            rw [List.mem_singleton] at ht
            rw [ht]
            exact single_sub_single_capWen_mem K (he.juxt ha) _
        exact h
      · rw [if_neg fun h => ha h.2, if_neg fun h => ha h.2, sub_self]
        exact Submodule.zero_mem _
    exact gen _ hT x hx
  · have hv := (valid_capWen c e).2 he
    unfold rewireLin
    simp only [Finsupp.linearCombination_single, one_smul]
    unfold guard
    have hr : (Diagram.rewire W e).Valid := he.rewire W
    have hr' : (Diagram.rewire W (e.capWen c)).Valid := hv.rewire W
    rw [if_pos he, if_pos hv, if_pos (by simpa using hr), if_pos (by simpa using hr'),
      rewire_capWen]
    have h := formalSum_sub_formalSum_map_mem K (capWen c) [(1, Diagram.rewire W e)]
      fun t ht => by
        rw [List.mem_singleton] at ht
        rw [ht]
        exact single_sub_single_capWen_mem K hr _
    exact h
  · have hv := (valid_capWen c e).2 he
    unfold auxLin
    simp only [Finsupp.linearCombination_single, one_smul]
    unfold guard
    rw [if_pos he, if_pos hv, if_pos fun t ht => ArrowOp.valid_of_mem_aux he i ht,
      if_pos fun t ht => ArrowOp.valid_of_mem_aux hv i ht]
    rcases ArrowOp.aux_capWen he hc i with h | h
    · rw [h]
      exact formalSum_sub_formalSum_map_mem K _ _ fun t ht =>
        single_sub_single_capWen_mem K (ArrowOp.valid_of_mem_aux he i ht) c
    · rw [h]
      refine formalSum_sub_formalSum_map_mem K _ _ fun t ht => ?_
      have ht' := ArrowOp.valid_of_mem_aux he i ht
      have e1 := single_sub_single_capWen_mem K ht' e.caps
      have e2 := single_sub_single_capWen_mem K ((valid_capWen e.caps t.2).2 ht') c
      have e3 := Submodule.add_mem _ e1 e2
      rwa [sub_add_sub_cancel] at e3

/-- The difference of the two sides of a CW relation between valid diagrams, a wen next to a
cap being removed, lies in the span of the cap twists. -/
theorem single_sub_single_dropAt_mem_capWenSpan {d : Diagram Unit} {k : ℕ} (hd : d.Valid)
    (hd' : (dropAt (End.cap k) d).Valid) (hk : k < d.caps)
    (h : NextTo Mark.wen (End.cap k) d) :
    Finsupp.single d 1 - Finsupp.single (dropAt (End.cap k) d) 1 ∈ capWenSpan K := by
  have h1 : Finsupp.single (dropAt (End.cap k) d) (1 : K) -
      Finsupp.single ((dropAt (End.cap k) d).capWen k) 1 ∈ capWenSpan K :=
    Submodule.subset_span ⟨_, k, hd', hk, rfl⟩
  rw [capWen_dropAt hd h] at h1
  have h2 := Submodule.neg_mem _ h1
  rwa [neg_sub] at h2

end ArrowSpace

end WFoamB
