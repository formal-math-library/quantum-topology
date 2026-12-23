import Canon.Lemmas.WFoam.StrandFamily
import Canon.Lemmas.WFoam.CappedFamily

/-!
# Arrow diagrams on two strands placed on the vertex

One half of Lemma 4.6 of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects
II*: an arrow diagram on two strands, placed on the two edges that merge at the vertex, is an
arrow diagram on the skeleton of the vertex (`WFoamB.ArrowSpace.of_place_vertex_mem`), for
the foams with wens and for the orientable foams. The diagram on two strands is built from
single arrows by wiring diagrams (`WFoamB.ArrowSpace.exists_isStrands_onPart`), and one more
wiring diagram attaches its two strands to the vertex (`WFoamB.VertexPlace.rewire_wVertex`).
The other half, that every arrow diagram on the skeleton of the vertex is of this form, is
`WFoamB.ArrowSpace.part_vertex_le_map` and `WFoamB.ArrowSpace.part_vertex_le_map_wen`.
-/

namespace WFoamB

open Diagram

namespace VertexPlace

/-- The wiring diagram that attaches the two strands of a diagram on two strands to the two
edges that merge at a vertex. -/
def wVertex : WiringDiagram [[false, false, true, true], [false, false, true]]
    [false, false, true] :=
  WiringDiagram.ofList [3, 4, 9, 0, 1, 7, 8, 5, 6, 2] 0 (by decide)

/-- Attaching a diagram on two strands to the vertex at which two edges merge: the word of the
first strand lies on the outer edge, the word of the second strand on the inner edge, and the
stem carries no mark. -/
theorem rewire_wVertex (x₁ x₂ : List Mark) (p : ℕ) :
    Diagram.rewire wVertex (juxt (CappedStrand.twoStrands x₁ x₂ p) (vertex true)) =
      Diagram.mk 3 [true] 0 [(End.tangle 0, x₁, End.leg 0 2), (End.tangle 1, x₂, End.leg 0 1),
        (End.leg 0 0, [], End.tangle 2)] [] (List.replicate p ()) := by
  let g : Mark → List Mark
    | Mark.over 0 => x₁
    | Mark.over 1 => x₂
    | _ => []
  have e : juxt (CappedStrand.twoStrands x₁ x₂ p) (vertex true) =
      (Diagram.mk 7 [true] 0 [(End.tangle 0, [Mark.over 0], End.tangle 2),
        (End.tangle 1, [Mark.over 1], End.tangle 3), (End.tangle 4, [], End.leg 0 2),
        (End.tangle 5, [], End.leg 0 1), (End.leg 0 0, [], End.tangle 6)] []
          ([] : List Unit)).reword (fun w => w.flatMap g) (List.replicate p ()) := by
    change Diagram.mk 7 [true] 0 [(End.tangle 0, x₁, End.tangle 2),
      (End.tangle 1, x₂, End.tangle 3), (End.tangle 4, [], End.leg 0 2),
      (End.tangle 5, [], End.leg 0 1), (End.leg 0 0, [], End.tangle 6)] []
        (List.replicate p () ++ []) = _
    rw [List.append_nil]
    unfold reword
    simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  have hd : Diagram.rewire wVertex (Diagram.mk 7 [true] 0
      [(End.tangle 0, [Mark.over 0], End.tangle 2), (End.tangle 1, [Mark.over 1], End.tangle 3),
        (End.tangle 4, [], End.leg 0 2), (End.tangle 5, [], End.leg 0 1),
        (End.leg 0 0, [], End.tangle 6)] [] ([] : List Unit)) =
      Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.over 0], End.leg 0 2),
        (End.tangle 1, [Mark.over 1], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)] [] [] := by
    decide
  rw [e, rewire_reword _ _ rfl (fun u v => List.flatMap_append) wVertex, hd]
  unfold reword
  simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

end VertexPlace

namespace ArrowSpace

variable {K : Type*} [Field K] {o : Bool}

/-- The vertex at which two edges merge is an arrow diagram without arrows on its own
skeleton. -/
theorem onPart_vertex : OnPart K o (vertex true) 0 := by
  cases o
  · exact ⟨(vertexGen false).1,
      mk_skeleton_eq_mk (M := WRel) (u := foamAux) (vertexOf true true false false) (by decide),
      Submodule.mem_map_of_mem (gen_mem_combOn K _ _ _ _ _
        (Sum.inl (Sum.inr (Sum.inl (true, true, false, false)))))⟩
  · exact ⟨(vertexGen true).1,
      mk_skeleton_eq_mk (M := ORel) (u := ofoamAux) (vertexOf true true false false)
        (by decide),
      Submodule.mem_map_of_mem (gen_mem_combOn K _ _ _ _ _
        (Sum.inr (Sum.inl (true, true, false, false))))⟩

/-- The diagram on two strands with given words, in which every end of each of `n` arrows
occurs exactly once, is a valid diagram of edges between tangle ends. -/
theorem isStrands_twoStrands {w₀ w₁ : List Mark} {n : ℕ}
    (h : [w₀, w₁].flatten.Perm ((List.range n).flatMap fun c => [Mark.over c, Mark.under c])) :
    IsStrands (CappedStrand.twoStrands w₀ w₁ n) [w₀, w₁] n := by
  refine ⟨⟨?_, ?_⟩, rfl, rfl, rfl, List.length_replicate, List.Perm.refl _⟩
  · change [End.tangle 0, End.tangle 2, End.tangle 1, End.tangle 3].Perm
      [End.tangle 0, End.tangle 1, End.tangle 2, End.tangle 3]
    decide
  · change (([w₀, w₁].flatten).filter fun x => decide (x ≠ Mark.wen)).Perm
      ((List.range (List.replicate n ()).length).flatMap fun c => [Mark.over c, Mark.under c])
    rw [List.length_replicate, List.filter_eq_self.2 fun x hx => ?_]
    · exact h
    · obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 (h.subset hx)
      rcases List.mem_cons.1 hc with rfl | hc'
      · rfl
      · rw [List.mem_singleton.1 hc']
        rfl

variable (K o) in
/-- **Every arrow diagram on two strands, placed on the two edges that merge at the vertex,
is an arrow diagram on the skeleton of the vertex** (one half of Lemma 4.6 of Bar-Natan and
Dancso, *Finite type invariants of w-knotted objects II*): its class lies in the space of
arrow diagrams on the skeleton of the vertex, in the degree given by its number of arrows. -/
theorem of_place_vertex_mem (D : StrandDiagram 2) :
    of K o (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] D) ∈
      part K o (vertexGen o).1 D.degree := by
  have hplace : StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] D =
      Diagram.mk 3 [true] 0
        [(End.tangle 0, (D.1 0).map (Sum.elim Mark.over Mark.under), End.leg 0 2),
          (End.tangle 1, (D.1 1).map (Sum.elim Mark.over Mark.under), End.leg 0 1),
          (End.leg 0 0, [], End.tangle 2)] [] (List.replicate D.degree ()) := by
    change Diagram.mk 3 [true] 0
      [(End.tangle 0, [] ++ ((D.1 0).map (Sum.elim Mark.over Mark.under) ++ []), End.leg 0 2),
        (End.tangle 1, [] ++ ((D.1 1).map (Sum.elim Mark.over Mark.under) ++ []), End.leg 0 1),
        (End.leg 0 0, [] ++ [], End.tangle 2)] [] (List.replicate D.degree ()) = _
    rw [List.nil_append, List.nil_append, List.append_nil, List.append_nil]
    rfl
  have hwords : [(D.1 0).map (Sum.elim Mark.over Mark.under),
      (D.1 1).map (Sum.elim Mark.over Mark.under)].flatten.Perm
      ((List.range D.degree).flatMap fun c => [Mark.over c, Mark.under c]) := by
    have h1 := List.Perm.map (Sum.elim Mark.over Mark.under) D.2
    rw [List.map_flatMap] at h1
    refine List.Perm.trans (List.Perm.of_eq ?_) h1
    change _ = ((List.finRange 2).flatMap D.1).map _
    rw [show List.finRange 2 = [0, 1] from rfl, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_nil, List.map_append, List.map_append, List.flatten_cons, List.flatten_cons,
      List.flatten_nil]
    rfl
  obtain ⟨d, hd, h⟩ := exists_isStrands_onPart (K := K) (o := o) D.degree _ hwords
  have h2 := isStrands_twoStrands hwords
  have h4 := (h.of_isStrands hd h2).rewire_two VertexPlace.wVertex onPart_vertex h2.1
    (by decide : (vertex true : Diagram Unit).Valid)
  rw [VertexPlace.rewire_wVertex, ← hplace] at h4
  refine h4.mem_part ?_
  have hf : ∀ w : List (ℕ ⊕ ℕ), (w.map (Sum.elim Mark.over Mark.under)).filter
      (fun x => decide (x = Mark.wen)) = [] := by
    intro w
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    intro h
    have h' : Sum.elim Mark.over Mark.under y = Mark.wen := of_decide_eq_true h
    cases y <;> cases h'
  have hsk : ((StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] D).skeleton :
      Diagram Bool) = (vertexOf true true false false : Diagram Bool).skeleton := by
    rw [hplace]
    change Diagram.mk 3 [true] 0
      [(End.tangle 0, ((D.1 0).map (Sum.elim Mark.over Mark.under)).filter
          (fun x => decide (x = Mark.wen)), End.leg 0 2),
        (End.tangle 1, ((D.1 1).map (Sum.elim Mark.over Mark.under)).filter
          (fun x => decide (x = Mark.wen)), End.leg 0 1),
        (End.leg 0 0, [], End.tangle 2)] [] [] = _
    rw [hf, hf]
    rfl
  cases o
  · exact (congrArg (Quot.mk _) hsk).trans (mk_skeleton_eq_mk (M := WRel) (u := foamAux)
      (vertexOf true true false false) (by decide))
  · exact (congrArg (Quot.mk _) hsk).trans (mk_skeleton_eq_mk (M := ORel) (u := ofoamAux)
      (vertexOf true true false false) (by decide))

end ArrowSpace

end WFoamB
