import Canon.Lemmas.WFoam.ArrowPlace
import Canon.Lemmas.WFoam.ArrowVertexPush
import Canon.Lemmas.WFoam.ArrowWenFree
import Canon.Lemmas.WFoam.SkeletonLoops
import Canon.Lemmas.WFoam.VertexPushMap

/-!
# The arrow diagrams on a vertex come from two strands

Lemma 4.6 of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*, identifies
the arrow diagrams on the skeleton of a vertex with the arrow diagrams on two strands, placed
on the two edges that merge at the vertex. That the placing is injective is
`WFoamB.ArrowSpace.exists_vertexPush`. This file shows that it is onto the spaces of arrow
diagrams on the skeleton of the vertex, for orientable foams: every element of the space of
arrow diagrams of degree `m` on this skeleton is the placing of an element of degree `m` of
the algebra of arrow diagrams on two strands (`WFoamB.ArrowSpace.part_vertex_le_map`). So every
family of maps on the foams has a value on the vertex in the completed algebra of arrow
diagrams on two strands (`WFoamB.ArrowSpace.exists_isVertexValue`). The foams with wens are
treated in `Canon.Lemmas.WFoam.VertexOntoWen`.

The proof has three steps. An element of the space is the class of a combination of valid
diagrams without wens whose skeleton is that of the vertex
(`WFoamB.ArrowSpace.exists_wenFree_of_mem_part_true`). Such a diagram has three tangle ends,
one vertex, no cap and no closed component, and its three edges are those of the vertex with
their reduced wen parities (`WFoamB.Skeleton.parityEq_of_mk_eq_orientable`,
`WFoamB.Skeleton.loops_length_eq_of_mk_eq_orientable`); without wens this makes it a diagram
on the vertex of the first type (`WFoamB.VertexPush.exists_onVertex_of_perm`). Finally the
relation VI moves its arrow ends off the stem, one at a time, and what remains is a sum of
placed diagrams on two strands (`WFoamB.VertexPush.of_diagram_eq`): the class of the diagram
is the placing of its image under the map that pushes the arrow ends off the stem.
-/

namespace WFoamB

open Diagram

namespace VertexPush

open ArrowWord StrandDiagram

variable {K : Type*} [Field K]

/-- An arrow end of a word is the end of one of its marks. -/
theorem ofEnd_mem_of_mem_arrows {w : List Mark} {y : ℕ ⊕ ℕ} (h : y ∈ arrows w) :
    ofEnd y ∈ w := by
  obtain ⟨m, hm, hy⟩ := List.mem_filterMap.1 h
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl := ArrowFlow.mark_cases m
  · cases hy
    exact hm
  · cases hy
    exact hm
  · cases hy

/-- A diagram on two strands placed on the two edges that merge at the vertex, as a diagram on
the vertex with no mark on the stem. -/
theorem place_vertex (D : StrandDiagram 2) :
    StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] D =
      VertexArrows.diagram true true false false [] ((D.1 1).map ofEnd) ((D.1 0).map ofEnd)
        D.degree := by
  change Diagram.mk 3 [true] 0 [(End.tangle 0, [] ++ ((D.1 0).map ofEnd ++ []), End.leg 0 2),
    (End.tangle 1, [] ++ ((D.1 1).map ofEnd ++ []), End.leg 0 1),
    (End.leg 0 0, [] ++ [], End.tangle 2)] [] (List.replicate D.degree ()) = _
  rw [List.nil_append, List.nil_append, List.append_nil, List.append_nil]
  rfl

variable {d : Diagram Unit} {wo wi ws : List Mark}

/-- The vertex diagram with given words is a diagram on the vertex. -/
theorem onVertex_diagram (ws wi wo : List Mark) (n : ℕ) :
    OnVertex (VertexArrows.diagram true true false false ws wi wo n) wo wi ws :=
  ⟨rfl, rfl, rfl, rfl, List.Perm.refl _⟩

/-- A diagram on the vertex is, as a diagram on a skeleton, the vertex diagram with its three
words. -/
theorem OnVertex.same_diagram (h : OnVertex d wo wi ws) :
    Same d (VertexArrows.diagram true true false false ws wi wo d.chords.length) := by
  obtain ⟨he, hv, hc, hl, hp⟩ := h
  refine ⟨he.symm, hv.symm, hc.symm, (List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩).symm,
    hp.symm, ?_⟩
  rw [hl]
  exact List.Perm.refl _

/-- The marks of a diagram on the vertex are those of its three words. -/
theorem OnVertex.marks_perm (h : OnVertex d wo wi ws) : d.marks.Perm (wo ++ (wi ++ ws)) := by
  have h1 : d.marks.Perm (wo ++ (wi ++ (ws ++ []))) := by
    rw [marks_eq, h.2.2.2.1]
    exact marksOf_perm h.2.2.2.2 []
  rwa [List.append_nil] at h1

variable (K) in
/-- **The relation VI pushes the arrow ends off the stem**: for a linear map `φ` that sends the
class of a diagram on two strands to the class of the diagram placed on the two edges that
merge at the vertex, the class of a valid vertex diagram without wens is the image under `φ`
of the sum, over all the ways to push each arrow end on the stem to the end of the outer or of
the inner edge, of the classes of the diagrams on two strands so obtained. -/
theorem of_diagram_eq {o : Bool} (φ : ArrowAlgebra K 2 →ₗ[K] ArrowSpace.Raw K o)
    (hφ : ∀ x : MonoidAlgebra K (StrandDiagram 2), φ (ArrowAlgebra.mk K 2 x) =
      ArrowSpace.mk K o (Finsupp.mapDomain
        (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]) x.coeff)) (n : ℕ) :
    ∀ ws wi wo : List Mark, Mark.wen ∉ ws → Mark.wen ∉ wi → Mark.wen ∉ wo →
      (VertexArrows.diagram true true false false ws wi wo n).Valid →
      ArrowSpace.of K o (VertexArrows.diagram true true false false ws wi wo n) =
        φ (pushSum K (arrows wo) (arrows wi) (arrows ws))
  | [], wi, wo, _, hi, ho, hd => by
    have hn : (VertexArrows.diagram true true false false [] wi wo n).chords.length = n :=
      List.length_replicate
    have hv : (arrows wo ++ arrows wi ++ []).Perm
        ((List.range n).flatMap fun k => [Sum.inl k, Sum.inr k]) := by
      have hv' := (onVertex_diagram [] wi wo n).perm_allEnds hd
      rwa [hn] at hv'
    have hS : pushSum K (arrows wo) (arrows wi) (arrows []) =
        ArrowAlgebra.of K (ofWord (pushWord ∅ (arrows wo) (arrows wi) [])) := by
      change ∑ S ∈ (∅ : Finset (ℕ ⊕ ℕ)).powerset,
        ArrowAlgebra.of K (ofWord (pushWord S (arrows wo) (arrows wi) [])) = _
      rw [Finset.powerset_empty, Finset.sum_singleton]
    have h0 : (pushWord ∅ (arrows wo) (arrows wi) [] 0).map ofEnd = wo := by
      change (arrows wo ++ []).map ofEnd = wo
      rw [List.append_nil, map_ofEnd_arrows ho]
    have h1 : (pushWord ∅ (arrows wo) (arrows wi) [] 1).map ofEnd = wi := by
      change (arrows wi ++ []).map ofEnd = wi
      rw [List.append_nil, map_ofEnd_arrows hi]
    rw [hS, ArrowSpace.placeMap_of K o _ _ φ hφ, place_vertex, degree_ofWord_pushWord hv ∅,
      ofWord_val (isValid_pushWord hv ∅).2, h0, h1]
  | m :: ws, wi, wo, hs, hi, ho, hd => by
    have hm : m ≠ Mark.wen := fun e => hs (e ▸ List.mem_cons_self)
    obtain ⟨x, rfl⟩ := exists_ofEnd_of_ne_wen hm
    have hs' : Mark.wen ∉ ws := fun h => hs (List.mem_cons_of_mem _ h)
    obtain ⟨hv1, hv2, h0⟩ := VertexArrows.vi_stem (K := K) o true true false false n
      (ofEnd x) ws wi wo hm hd
    have hx : x ∉ arrows ws := by
      intro hx
      have hc0 := VertexArrows.count_marks_diagram true true false false (ofEnd x :: ws) wi wo n
        (ofEnd x)
      have hmem : ofEnd x ∈ (VertexArrows.diagram true true false false (ofEnd x :: ws) wi wo
          n).marks := by
        refine List.count_pos_iff.1 ?_
        rw [hc0, List.count_cons_self]
        omega
      have hc := ArrowFlow.count_marks_of_valid hd hm hmem
      rw [hc0, List.count_cons_self] at hc
      have := List.count_pos_iff.2 (ofEnd_mem_of_mem_arrows hx)
      omega
    have e1 := of_diagram_eq φ hφ n ws (wi ++ [ofEnd x]) wo hs'
      (by simp [hi, (ofEnd_ne_wen x).symm]) ho hv1
    have e2 := of_diagram_eq φ hφ n ws wi (wo ++ [ofEnd x]) hs' hi
      (by simp [ho, (ofEnd_ne_wen x).symm]) hv2
    rw [arrows_concat] at e1 e2
    simp only [if_true, Bool.false_eq_true, if_false, Int.cast_neg, Int.cast_one, neg_smul,
      one_smul] at h0
    rw [arrows_cons_ofEnd, pushSum_cons hx, map_add, ← e1, ← e2, add_comm]
    exact neg_add_eq_zero.1 h0

/-- **Which diagrams lie on the skeleton of the vertex**: an arrow diagram without wens that
has the numbers of tangle ends, of vertices, of caps and of closed components of the vertex
at which two edges merge, and its edges with their reduced wen parities, is a diagram on this
vertex. -/
theorem exists_onVertex_of_perm (hw : Mark.wen ∉ d.marks)
    (hl : d.loops.length = (vertex true : Diagram Bool).loops.length)
    (he : d.ends = (vertex true : Diagram Bool).ends)
    (hv : d.vertices.length = (vertex true : Diagram Bool).vertices.length)
    (hc : d.caps = (vertex true : Diagram Bool).caps)
    (hp : d.edgeParities.Perm (vertex true : Diagram Bool).edgeParities) :
    ∃ wo wi ws, OnVertex d wo wi ws := by
  obtain ⟨t, ht⟩ : ∃ t, d.vertices = [t] := List.length_eq_one_iff.1 hv
  have hmem : (End.tangle 0, false, End.leg 0 2) ∈ d.edgeParities :=
    hp.symm.subset (List.mem_cons_self (l := _))
  obtain ⟨⟨a, w, b⟩, hs, hse⟩ := List.mem_map.1 hmem
  have hwc : wenCount w = 0 :=
    List.count_eq_zero.2 fun h => hw (mem_marks.2 (Or.inl ⟨_, hs, h⟩))
  simp only [Prod.mk.injEq] at hse
  obtain ⟨rfl, hpar, rfl⟩ := hse
  rw [ht, hwc] at hpar
  have ht' : t = true := by
    cases t
    · exact absurd hpar (by decide)
    · rfl
  rw [ht'] at ht
  have ha : (d.strands.map fun s => (s.1, s.2.2)).Perm
      [(End.tangle 0, End.leg 0 2), (End.tangle 1, End.leg 0 1),
        (End.leg 0 0, End.tangle 2)] := by
    have h := hp.map fun e : End × Bool × End => (e.1, e.2.2)
    rwa [← arcs_eq_map_edgeParities] at h
  exact Framed.exists_onVertex ⟨he, ht, hc, List.eq_nil_of_length_eq_zero hl, ha⟩

end VertexPush

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- **Lemma 4.6 of the source, onto: the arrow diagrams on the vertex come from two strands.**
For a linear map `φ` that sends the class of a combination of diagrams on two strands to the
class of the combination placed on the two edges that merge at the vertex, every element of
the space of arrow diagrams of degree `m` on the skeleton of this vertex, for orientable
foams, is the image under `φ` of an element of degree `m` of the algebra of arrow diagrams on
two strands. -/
theorem part_vertex_le_map (φ : ArrowAlgebra K 2 →ₗ[K] Raw K true)
    (hφ : ∀ x : MonoidAlgebra K (StrandDiagram 2), φ (ArrowAlgebra.mk K 2 x) =
      mk K true (Finsupp.mapDomain
        (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]) x.coeff)) (m : ℕ) :
    part K true (vertexGen true).1 m ≤ (ArrowAlgebra.degreePart K 2 m).map φ := by
  intro x hx
  obtain ⟨y, rfl, hy⟩ := exists_wenFree_of_mem_part_true K _ m hx
  have hsum : mk K true y = ∑ d ∈ y.support, y d • of K true d :=
    map_mk_eq_sum K true LinearMap.id y
  rw [hsum]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ ?_
  obtain ⟨hv, hm, hw, hs⟩ := hy d hd
  have hs' : (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton ORel ofoamAux) =
      Quot.mk _ (vertex true) := hs
  have hp := Skeleton.parityEq_of_mk_eq_orientable hs'
  obtain ⟨wo, wi, ws, hon⟩ := VertexPush.exists_onVertex_of_perm hw
    ((loops_length_skeleton d).symm.trans (Skeleton.loops_length_eq_of_mk_eq_orientable hs'))
    hp.1 hp.2.1 hp.2.2.1
    ((List.Perm.of_eq (wenSame_skeleton d).edgeParities_eq.symm).trans hp.2.2.2)
  have hmk := hon.marks_perm
  have hwo : Mark.wen ∉ wo := fun h => hw (hmk.symm.subset (List.mem_append_left _ h))
  have hwi : Mark.wen ∉ wi := fun h =>
    hw (hmk.symm.subset (List.mem_append_right _ (List.mem_append_left _ h)))
  have hws : Mark.wen ∉ ws := fun h =>
    hw (hmk.symm.subset (List.mem_append_right _ (List.mem_append_right _ h)))
  have hv' := hon.same_diagram.valid hv
  rw [of_eq_of_same K true hv hv' hon.same_diagram,
    VertexPush.of_diagram_eq K φ hφ _ ws wi wo hws hwi hwo hv']
  unfold VertexPush.pushSum
  refine Submodule.mem_map_of_mem (Submodule.sum_mem _ fun S _ =>
    Submodule.subset_span ⟨_, ?_, rfl⟩)
  rw [← hm]
  exact VertexPush.degree_ofWord_pushWord (hon.perm_allEnds hv) S

/-- A sequence of arrow diagrams on a skeleton that is, in every degree, the image of an element
of that degree of the algebra of arrow diagrams on strands, under a linear map that sends the
class of a combination of diagrams on strands to the class of the combination placed on the
skeleton `s`, is an element of the completed algebra of arrow diagrams on strands placed on
`s`. -/
theorem exists_isPlaced_of_mem_map {o : Bool} {n : ℕ} (s : Diagram Unit) (e : Fin n → End)
    (φ : ArrowAlgebra K n →ₗ[K] Raw K o)
    (hφ : ∀ x : MonoidAlgebra K (StrandDiagram n), φ (ArrowAlgebra.mk K n x) =
      mk K o (Finsupp.mapDomain (StrandDiagram.place s e) x.coeff))
    {k : (foamSig o).Kind} (y : ∀ m, ArrowSpace K o k m)
    (h : ∀ m, (y m).1 ∈ (ArrowAlgebra.degreePart K n m).map φ) :
    ∃ X : GradedCompletion (ArrowAlgebra.degreePart K n), IsPlaced K o s e X y := by
  have h' : ∀ m, ∃ a : ArrowAlgebra.degreePart K n m, φ a = (y m).1 := fun m => by
    obtain ⟨a, ha, e⟩ := Submodule.mem_map.1 (h m)
    exact ⟨⟨a, ha⟩, e⟩
  choose a ha using h'
  refine ⟨GradedCompletion.mk _ a, fun m => ?_⟩
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (a m : ArrowAlgebra K n)
  have hx' : ArrowAlgebra.mk K n x = a m := hx
  refine ⟨x, ?_, ?_⟩
  · rw [GradedCompletion.component_mk]
    exact hx'
  · rw [← hφ, hx']
    exact ha m

/-- A family of maps whose value on the vertex is, in every degree, the placing of an element
of that degree of the algebra of arrow diagrams on two strands has a value on the vertex in
the completed algebra of arrow diagrams on two strands. -/
theorem exists_isVertexValue_of_mem_map {o : Bool} (φ : ArrowAlgebra K 2 →ₗ[K] Raw K o)
    (hφ : ∀ x : MonoidAlgebra K (StrandDiagram 2), φ (ArrowAlgebra.mk K 2 x) =
      mk K o (Finsupp.mapDomain
        (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]) x.coeff))
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (h : ∀ m, (Z (vertexGen o).1 (vertexGen o).2 m).1 ∈
      (ArrowAlgebra.degreePart K 2 m).map φ) :
    ∃ V : GradedCompletion (ArrowAlgebra.degreePart K 2), IsVertexValue K o Z V :=
  exists_isPlaced_of_mem_map K (vertex true) ![End.tangle 0, End.tangle 1] φ hφ _ h

/-- **Every family of maps has a value on the vertex**, for orientable foams: for every family
`Z` of maps from the foams of each skeleton to the sequences of arrow diagrams on that skeleton
there is an element `V` of the completed algebra of arrow diagrams on two strands that is the
value of `Z` on the positive vertex. So `V = Z(vertex)` names an element for every `Z`. -/
theorem exists_isVertexValue
    (Z : ∀ α : (foamSig true).Kind, (foam true).Obj α → ∀ m, ArrowSpace K true α m) :
    ∃ V : GradedCompletion (ArrowAlgebra.degreePart K 2), IsVertexValue K true Z V := by
  obtain ⟨φ, hφ⟩ := exists_placeMap K true (vertex true) ![End.tangle 0, End.tangle 1]
    (by decide) (by decide) (by decide)
  exact exists_isVertexValue_of_mem_map K φ hφ Z fun m =>
    part_vertex_le_map K φ hφ m (Z (vertexGen true).1 (vertexGen true).2 m).2

end ArrowSpace

end WFoamB
