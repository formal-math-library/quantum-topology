import Canon.Lemmas.WFoam.StrandFamily

/-!
# Arrow diagrams on one strand placed after the wen

An arrow diagram on one strand, placed on the strand of the wen after the wen, is an arrow
diagram on the skeleton of the wen (`WFoamB.ArrowSpace.of_place_wen_mem`), for the foams with
wens of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*. The diagram on
one strand is built from single arrows by wiring diagrams
(`WFoamB.ArrowSpace.exists_isStrands_onPart`), and one more wiring diagram joins the strand of
the wen to it (`WFoamB.WenPlace.rewire_wJoin`).
-/

namespace WFoamB

open Diagram

namespace WenPlace

/-- The wiring diagram that joins the end of a first strand to the start of a second
strand. -/
def wJoin : WiringDiagram [[false, true], [false, true]] [false, true] :=
  WiringDiagram.ofList [2, 5, 0, 4, 3, 1] 0 (by decide)

/-- The arrow diagram on one strand with the word `w` of marks and `n` arrows. -/
def oneStrand (w : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 2 [] 0 [(End.tangle 0, w, End.tangle 1)] [] (List.replicate n ())

/-- Joining the strand of the wen to an arrow diagram on one strand: the wen comes first. -/
theorem rewire_wJoin (x : List Mark) (p : ℕ) :
    Diagram.rewire wJoin (juxt wen (oneStrand x p)) = oneStrand (Mark.wen :: x) p := by
  let g : Mark → List Mark
    | Mark.over 0 => x
    | Mark.wen => [Mark.wen]
    | _ => []
  have e : juxt wen (oneStrand x p) =
      (Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.wen], End.tangle 1),
        (End.tangle 2, [Mark.over 0], End.tangle 3)] []
          ([] : List Unit)).reword (fun w => w.flatMap g) (List.replicate p ()) := by
    change Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.wen], End.tangle 1),
      (End.tangle 2, x.map (Mark.map (· + 0)), End.tangle 3)] []
        ([] ++ List.replicate p ()) = _
    rw [map_mark_add_zero, List.nil_append]
    unfold reword
    simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  have hd : Diagram.rewire wJoin (Diagram.mk 4 [] 0
      [(End.tangle 0, [Mark.wen], End.tangle 1), (End.tangle 2, [Mark.over 0], End.tangle 3)]
        [] ([] : List Unit)) =
      Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.wen, Mark.over 0], End.tangle 1)] [] [] := by
    decide
  rw [e, rewire_reword _ _ rfl (fun u v => List.flatMap_append) wJoin, hd]
  unfold reword oneStrand
  simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

end WenPlace

namespace ArrowSpace

open WenPlace

variable {K : Type*} [Field K]

/-- The wen is an arrow diagram without arrows on its own skeleton, among the arrow diagrams
for the foams with wens. -/
theorem onPart_wen : OnPart K false wen 0 :=
  ⟨(wTF.gen (Sum.inr ())).1, mk_skeleton_eq_mk (M := WRel) (u := foamAux) wen (by decide),
    Submodule.mem_map_of_mem (gen_mem_combOn K _ _ _ _ _ (Sum.inr ()))⟩

/-- The diagram on one strand with a given word, in which every end of each of `n` arrows
occurs exactly once, is a valid diagram of edges between tangle ends. -/
theorem isStrands_oneStrand {w : List Mark} {n : ℕ}
    (h : [w].flatten.Perm ((List.range n).flatMap fun c => [Mark.over c, Mark.under c])) :
    IsStrands (oneStrand w n) [w] n := by
  refine ⟨⟨?_, ?_⟩, rfl, rfl, rfl, List.length_replicate, List.Perm.refl _⟩
  · change [End.tangle 0, End.tangle 1].Perm [End.tangle 0, End.tangle 1]
    exact List.Perm.refl _
  · change (([w].flatten).filter fun x => decide (x ≠ Mark.wen)).Perm
      ((List.range (List.replicate n ()).length).flatMap fun c => [Mark.over c, Mark.under c])
    rw [List.length_replicate, List.filter_eq_self.2 fun x hx => ?_]
    · exact h
    · obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 (h.subset hx)
      rcases List.mem_cons.1 hc with rfl | hc'
      · rfl
      · rw [List.mem_singleton.1 hc']
        rfl

variable (K) in
/-- **Every arrow diagram on one strand, placed on the strand after the wen, is an arrow
diagram on the skeleton of the wen**: its class lies in the space of arrow diagrams on the
skeleton of the wen, in the degree given by its number of arrows. -/
theorem of_place_wen_mem (D : StrandDiagram 1) :
    of K false (StrandDiagram.place wen ![End.tangle 0] D) ∈
      part K false (wTF.gen (Sum.inr ())).1 D.degree := by
  have hplace : StrandDiagram.place wen ![End.tangle 0] D =
      oneStrand (Mark.wen :: (D.1 0).map (Sum.elim Mark.over Mark.under)) D.degree := by
    change Diagram.mk 2 [] 0
      [(End.tangle 0, [Mark.wen] ++ ((D.1 0).map (Sum.elim Mark.over Mark.under) ++ []),
        End.tangle 1)] [] (List.replicate D.degree ()) = _
    rw [List.append_nil]
    rfl
  have hwords : [(D.1 0).map (Sum.elim Mark.over Mark.under)].flatten.Perm
      ((List.range D.degree).flatMap fun c => [Mark.over c, Mark.under c]) := by
    have h1 := List.Perm.map (Sum.elim Mark.over Mark.under) D.2
    rw [List.map_flatMap] at h1
    refine List.Perm.trans (List.Perm.of_eq ?_) h1
    change _ = ((List.finRange 1).flatMap D.1).map _
    rw [show List.finRange 1 = [0] from rfl, List.flatMap_cons, List.flatMap_nil,
      List.map_append, List.flatten_cons, List.flatten_nil]
    rfl
  obtain ⟨d, hd, h⟩ := exists_isStrands_onPart (K := K) (o := false) D.degree _ hwords
  have h2 := isStrands_oneStrand hwords
  have h4 := (onPart_wen (K := K)).rewire_two wJoin (h.of_isStrands hd h2)
    (by decide : (wen : Diagram Unit).Valid) h2.1
  rw [rewire_wJoin, ← hplace, Nat.zero_add] at h4
  refine h4.mem_part ?_
  have hf : ((D.1 0).map (Sum.elim Mark.over Mark.under)).filter
      (fun x => decide (x = Mark.wen)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    intro h
    have h' : Sum.elim Mark.over Mark.under y = Mark.wen := of_decide_eq_true h
    cases y <;> cases h'
  have hsk : ((StrandDiagram.place wen ![End.tangle 0] D).skeleton : Diagram Bool) =
      (wen : Diagram Bool).skeleton := by
    rw [hplace]
    change Diagram.mk 2 [] 0 [(End.tangle 0, Mark.wen ::
      ((D.1 0).map (Sum.elim Mark.over Mark.under)).filter (fun x => decide (x = Mark.wen)),
        End.tangle 1)] [] [] = _
    rw [hf]
    rfl
  exact (congrArg (Quot.mk _) hsk).trans (mk_skeleton_eq_mk (M := WRel) (u := foamAux) wen
    (by decide))

end ArrowSpace

end WFoamB
