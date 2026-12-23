import Canon.Other.Proofs.KnotPolynomial.TaitGraph
import Canon.Other.Proofs.Lemmas.Combinatorics.GraphComponents
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Checkerboard

/-!
# State circles and the Tait graph

Let `S` be the set of crossings whose smoothing joins the shaded regions. For a planar code the
circles of that state number `κ + n`, where `κ` and `n` are the component number and the nullity
of the edge set `S` of the Tait graph. The proof needs no Jordan curve theorem: adding an edge to
`S` raises `circles - 2κ - |S|` by nothing, and Euler's formula makes the two extreme values
equal. Consequently a bridge or a loop of the Tait graph sits at a nugatory crossing.
-/

noncomputable section

open scoped Graph
open Canon.Multigraph

namespace Canon.UnorientedDiagram

variable {D : UnorientedDiagram} (s : D.Shading)

theorem faceStep_injective : Function.Injective fun x => D.turn (D.edge x) :=
  (turn_injective _).comp D.edge.injective

theorem mem_face_iff {x y : Fin D.numCrossings × Fin 4} :
    y ∈ D.face x ↔ generatedSetoid (fun z => D.turn (D.edge z)) id x y :=
  mem_closureUnder_iff faceStep_injective Function.injective_id

theorem face_eq_iff {x y : Fin D.numCrossings × Fin 4} :
    D.face x = D.face y ↔ generatedSetoid (fun z => D.turn (D.edge z)) id x y := by
  constructor
  · intro h
    rw [← mem_face_iff, h, mem_face_iff]
  · intro h
    ext z
    simp only [mem_face_iff]
    exact ⟨fun hz => .trans _ _ _ (.symm _ _ h) hz, fun hz => .trans _ _ _ h hz⟩

theorem face_faceStep (x : Fin D.numCrossings × Fin 4) : D.face (D.turn (D.edge x)) = D.face x :=
  face_eq_iff.2 (.symm _ _ (.rel _ _ (Or.inl rfl)))

/-- An alternating diagram has the shading of the even corners, all of whose edges are positive. -/
theorem IsAlternating.exists_positive_shading {D : UnorientedDiagram}
    (h : D.IsAlternating) : ∃ s : D.Shading, ∀ c, s.IsPositiveEdge c := by
  refine ⟨⟨fun x => decide ((x.2 : ℕ) % 2 = 0), fun x => ?_, fun x => ?_⟩, fun c => rfl⟩
  · rw [← decide_not, decide_eq_decide]
    have := h x
    omega
  · obtain ⟨c, i⟩ := x
    simp only [turn]
    clear h
    have : ∀ j : Fin 4, decide (((j + 1 : Fin 4) : ℕ) % 2 = 0) = !decide ((j : ℕ) % 2 = 0) := by
      decide
    exact this i

namespace Shading

variable {s}

/-- The other shading: shaded and unshaded regions change places. -/
def swap (s : D.Shading) : D.Shading where
  shaded x := !s.shaded x
  shaded_edge x := by rw [s.shaded_edge]
  shaded_turn x := by rw [s.shaded_turn]

theorem swap_swap (s : D.Shading) : s.swap.swap = s := by
  cases s; simp [swap]

theorem shaded_eq_xor (s : D.Shading) (c : Fin D.numCrossings) (i : Fin 4) :
    s.shaded (c, i) = xor (s.shaded (c, 0)) (![false, true, false, true] i) := by
  have h : ∀ j : Fin 4, s.shaded (c, j + 1) = !s.shaded (c, j) := fun j => s.shaded_turn (c, j)
  have h1 := h 0
  have h2 := h 1
  have h3 := h 2
  simp only [zero_add, show (1 : Fin 4) + 1 = 2 from rfl, show (2 : Fin 4) + 1 = 3 from rfl]
    at h1 h2 h3
  fin_cases i <;> simp [h1, h2, h3]

/-- The shaded corner next to the edge at a slot, as a slot. -/
def shadedCorner (s : D.Shading) (x : Fin D.numCrossings × Fin 4) :
    Fin D.numCrossings × Fin 4 :=
  if s.shaded x then x else D.turn x

theorem shaded_shadedCorner (s : D.Shading) (x : Fin D.numCrossings × Fin 4) :
    s.shaded (s.shadedCorner x) = true := by
  unfold shadedCorner
  split_ifs with h
  · exact h
  · simpa [s.shaded_turn] using h

/-- The index of the shaded corner next to slot `i`, when `b` tells whether corner `0` is
shaded. -/
def cornerIndex (b : Bool) (i : Fin 4) : Fin 4 :=
  if xor b (![false, true, false, true] i) then i else i + 1

theorem shadedCorner_mk (s : D.Shading) (c : Fin D.numCrossings) (i : Fin 4) :
    s.shadedCorner (c, i) = (c, cornerIndex (s.shaded (c, 0)) i) := by
  simp only [shadedCorner, shaded_eq_xor s c i, cornerIndex, turn]
  split_ifs <;> rfl

/-- The vertex of the Tait graph on the shaded side of the edge at a slot. -/
def vertexAt (s : D.Shading) (x : Fin D.numCrossings × Fin 4) : V(D.taitGraph s) :=
  ⟨.inl (D.face (s.shadedCorner x)), .inl ⟨_, s.shaded_shadedCorner x, rfl⟩⟩

theorem vertexAt_of_shaded {x : Fin D.numCrossings × Fin 4} (h : s.shaded x = true) :
    (s.vertexAt x).1 = .inl (D.face x) := by
  simp [vertexAt, shadedCorner, h]

theorem vertexAt_edge (s : D.Shading) (x : Fin D.numCrossings × Fin 4) :
    s.vertexAt (D.edge x) = s.vertexAt x := by
  have hs := s.shaded_edge x
  apply Subtype.ext
  cases h : s.shaded x
  · have hx : D.face (D.edge x) = D.face (D.turn x) := by
      simpa [D.edge_edge] using (face_faceStep (D.edge x)).symm
    simpa [vertexAt, shadedCorner, hs, h] using hx
  · simpa [vertexAt, shadedCorner, hs, h] using face_faceStep x

theorem isLink_vertexAt (s : D.Shading) (c : Fin D.numCrossings) (i : Fin 4) :
    (D.taitGraph s).IsLink c (s.vertexAt (c, i)).1 (s.vertexAt (c, i + 2)).1 := by
  refine ⟨(s.shadedCorner (c, i)).2, ?_, ?_, ?_⟩
  · have := s.shaded_shadedCorner (c, i)
    rwa [shadedCorner_mk] at this ⊢
  · simp only [vertexAt, shadedCorner_mk]
  · have h2 := s.shaded_add_two c i
    cases h : s.shaded (c, i) <;> simp [vertexAt, shadedCorner, h2, h, turn, add_right_comm]

theorem isLink_vertexAt_all (s : D.Shading) {c : Fin D.numCrossings} {i j : Fin 4}
    (h : j ≠ i) (h' : s.vertexAt (c, j) ≠ s.vertexAt (c, i)) :
    (D.taitGraph s).IsLink c (s.vertexAt (c, i)).1 (s.vertexAt (c, j)).1 := by
  have idx : ∀ b : Bool, cornerIndex b j = cornerIndex b i ∨
      cornerIndex b j = cornerIndex b (i + 2) := by
    clear h'; revert i j; decide
  have key : s.vertexAt (c, j) = s.vertexAt (c, i) ∨
      s.vertexAt (c, j) = s.vertexAt (c, i + 2) := by
    rcases idx (s.shaded (c, 0)) with k | k
    · exact .inl (Subtype.ext (by simp only [vertexAt, shadedCorner_mk, k]))
    · exact .inr (Subtype.ext (by simp only [vertexAt, shadedCorner_mk, k]))
  rcases key with k | k
  · exact absurd k h'
  · exact k ▸ isLink_vertexAt s c i

/-- The crossings that get the `B`-smoothing in the state that joins the shaded regions exactly
at the crossings of `S`. -/
def joiningState (s : D.Shading) (S : Finset (Fin D.numCrossings)) :
    Finset (Fin D.numCrossings) :=
  Finset.univ.filter fun c => c ∈ S ↔ s.shaded (c, 0) = false

theorem joiningState_swap (s : D.Shading) (S : Finset (Fin D.numCrossings)) :
    s.swap.joiningState Sᶜ = s.joiningState S := by
  ext c
  simp only [joiningState, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, swap]
  cases s.shaded (c, 0) <;> simp

theorem vertexAt_smoothPartner (s : D.Shading) (S : Finset (Fin D.numCrossings))
    (c : Fin D.numCrossings) (i : Fin 4) :
    spanSetoid (D.taitGraph s) (S : Set (Fin D.numCrossings))
      (s.vertexAt (c, i)) (s.vertexAt (D.smoothPartner (s.joiningState S) (c, i))) := by
  set y := D.smoothPartner (s.joiningState S) (c, i)
  by_cases he : s.vertexAt y = s.vertexAt (c, i)
  · rw [he]
  · by_cases hc : c ∈ S
    · exact .rel _ _ ⟨c, hc, isLink_vertexAt_all s (j := y.2)
        (fun h => D.smoothPartner_ne _ (c, i) (Prod.ext rfl h)) he⟩
    · refine absurd (Subtype.ext ?_) he
      have idx : ∀ b : Bool, cornerIndex b
          (if b = true then ![3, 2, 1, 0] i else ![1, 0, 3, 2] i) = cornerIndex b i := by
        clear he y; revert i; decide
      have hy : y = (c, if s.shaded (c, 0) = true then ![3, 2, 1, 0] i else ![1, 0, 3, 2] i) := by
        simp [y, smoothPartner, joiningState, hc]
      simp only [hy, vertexAt, shadedCorner_mk, idx]

theorem spanSetoid_of_stateSetoid (s : D.Shading) (S : Finset (Fin D.numCrossings))
    {x y : Fin D.numCrossings × Fin 4} (h : D.stateSetoid (s.joiningState S) x y) :
    spanSetoid (D.taitGraph s) (S : Set (Fin D.numCrossings)) (s.vertexAt x) (s.vertexAt y) := by
  induction h with
  | rel a b h =>
    rcases h with rfl | rfl
    · rw [vertexAt_edge]
    · exact vertexAt_smoothPartner s S a.1 a.2
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- The quantity `circles - 2κ - |S|` of the state joining the shaded regions along `S`. -/
def excess (s : D.Shading) (S : Finset (Fin D.numCrossings)) : ℤ :=
  (D.stateCircles (s.joiningState S) : ℤ) -
    2 * Multigraph.numComponents ((D.taitGraph s).restrict (S : Set (Fin D.numCrossings))) - S.card

theorem excess_insert_le (s : D.Shading) (S : Finset (Fin D.numCrossings))
    {c : Fin D.numCrossings} (hc : c ∉ S) : s.excess (insert c S) ≤ s.excess S := by
  have hB : ∀ d, d ≠ c → (d ∈ s.joiningState S ↔ d ∈ s.joiningState (insert c S)) := by
    intro d hd; simp [joiningState, hd]
  have hB' : ¬ (c ∈ s.joiningState S ↔ c ∈ s.joiningState (insert c S)) := by
    simp [joiningState, hc]
  have hl : (D.taitGraph s).IsLink c (s.vertexAt (c, 0)).1 (s.vertexAt (c, 2)).1 :=
    isLink_vertexAt s c 0
  unfold excess
  rw [Finset.coe_insert, Finset.card_insert_of_notMem hc]
  by_cases hr : spanSetoid (D.taitGraph s) (S : Set (Fin D.numCrossings))
      (s.vertexAt (c, 0)) (s.vertexAt (c, 2))
  · rw [numComponents_insert_of_rel hl hr]
    have := D.stateCircles_le_add_one (B := s.joiningState (insert c S))
      (B' := s.joiningState S) fun d hd => (hB d hd).symm
    omega
  · have h₁ := numComponents_insert_of_not_rel hl hr
    have h₂ := D.stateCircles_add_one_eq (B := s.joiningState S)
      (B' := s.joiningState (insert c S)) hB hB'
      fun h => hr (spanSetoid_of_stateSetoid s S h)
    omega

theorem excess_le_of_subset (s : D.Shading) {S T : Finset (Fin D.numCrossings)} (h : S ⊆ T) :
    s.excess T ≤ s.excess S := by
  have : ∀ U : Finset (Fin D.numCrossings), Disjoint S U → s.excess (S ∪ U) ≤ s.excess S := by
    intro U
    induction U using Finset.induction with
    | empty => simp
    | @insert a U ha ih =>
      intro hd
      rw [Finset.disjoint_insert_right] at hd
      rw [Finset.union_insert]
      exact (s.excess_insert_le _ (by simp [ha, hd.1])).trans (ih hd.2)
  simpa [Finset.union_sdiff_of_subset h] using this (T \ S) Finset.disjoint_sdiff

/-- The shaded faces. -/
def shadedFaces (s : D.Shading) : Finset (Finset (Fin D.numCrossings × Fin 4)) :=
  (Finset.univ.filter fun x => s.shaded x = true).image D.face

theorem card_vertexSet (s : D.Shading) :
    Nat.card V(D.taitGraph s) = s.shadedFaces.card + D.numFreeCircles := by
  classical
  have hV : V(D.taitGraph s) = ↑(s.shadedFaces.disjSum (Finset.univ :
      Finset (Fin D.numFreeCircles))) := by
    ext v
    cases v with
    | inl F =>
      simp only [taitGraph, Set.mem_ofPred_eq, Finset.mem_coe, Finset.inl_mem_disjSum, shadedFaces,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Sum.inl.injEq, reduceCtorEq,
        exists_false, or_false]
      exact exists_congr fun x => and_congr_right fun _ => ⟨Eq.symm, Eq.symm⟩
    | inr j => simp [taitGraph]
  rw [hV, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_disjSum, Finset.card_univ,
    Fintype.card_fin]

theorem shaded_eq_of_gen (s : D.Shading) {x y : Fin D.numCrossings × Fin 4}
    (h : generatedSetoid (fun z => D.turn (D.edge z)) id x y) :
    s.shaded x = s.shaded y ∧
      (s.shaded x = true → D.stateSetoid (s.joiningState ∅) x y) := by
  induction h with
  | rel a b h =>
    rcases h with rfl | rfl
    · have hab : s.shaded (D.turn (D.edge a)) = s.shaded a := by
        rw [s.shaded_turn, s.shaded_edge, Bool.not_not]
      refine ⟨hab.symm, fun ha => .trans _ _ _ (.rel _ _ (Or.inl rfl)) (.rel _ _ (Or.inr ?_))⟩
      have hu : s.shaded (D.edge a) = false := by rw [s.shaded_edge, ha]; rfl
      show D.smoothPartner _ (D.edge a) = D.turn (D.edge a)
      generalize D.edge a = z at hu ⊢
      obtain ⟨c, i⟩ := z
      rw [shaded_eq_xor s c i] at hu
      simp only [smoothPartner, joiningState, turn, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, false_iff, Prod.mk.injEq]
      revert hu
      generalize s.shaded (c, 0) = b
      cases b <;> fin_cases i <;> simp
    · exact ⟨rfl, fun _ => .refl _⟩
  | refl a => exact ⟨rfl, fun _ => .refl _⟩
  | symm a b _ ih => exact ⟨ih.1.symm, fun hb => .symm _ _ (ih.2 (ih.1 ▸ hb))⟩
  | trans a b c _ _ ih1 ih2 =>
    exact ⟨ih1.1.trans ih2.1, fun ha => .trans _ _ _ (ih1.2 ha) (ih2.2 (ih1.1 ▸ ha))⟩

theorem stateSetoid_shadedCorner (s : D.Shading) (x : Fin D.numCrossings × Fin 4) :
    D.stateSetoid (s.joiningState ∅) x (s.shadedCorner x) := by
  unfold shadedCorner
  split_ifs with h
  · exact .refl _
  · refine .rel _ _ (Or.inr ?_)
    obtain ⟨c, i⟩ := x
    rw [shaded_eq_xor s c i] at h
    simp only [smoothPartner, joiningState, turn, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, false_iff, Prod.mk.injEq]
    revert h
    generalize s.shaded (c, 0) = b
    cases b <;> fin_cases i <;> simp

/-- The state that joins no shaded regions has one circle round each of them. -/
theorem stateCircles_joiningState_empty (s : D.Shading) :
    D.stateCircles (s.joiningState ∅) = Nat.card V(D.taitGraph s) := by
  classical
  rw [stateCircles_eq, card_vertexSet]
  congr 1
  let f : Quotient (D.stateSetoid (s.joiningState ∅)) → ↥s.shadedFaces :=
    Quotient.lift
      (fun x => ⟨D.face (s.shadedCorner x), Finset.mem_image.2
        ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, s.shaded_shadedCorner x⟩, rfl⟩⟩)
      fun a b hab => by
        have h := spanSetoid_of_stateSetoid s ∅ hab
        rw [Finset.coe_empty, spanSetoid_empty] at h
        have h' : s.vertexAt a = s.vertexAt b := h
        exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h'))
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_eq_of_bijective f ⟨?_, ?_⟩
  · intro p q h
    induction p using Quotient.inductionOn with | _ a => ?_
    induction q using Quotient.inductionOn with | _ b => ?_
    have hf := (s.shaded_eq_of_gen (face_eq_iff.1 (congrArg Subtype.val h))).2
      (s.shaded_shadedCorner a)
    exact Quotient.sound (.trans _ _ _ (s.stateSetoid_shadedCorner a)
      (.trans _ _ _ hf (.symm _ _ (s.stateSetoid_shadedCorner b))))
  · rintro ⟨F, hF⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hF
    have hx' : s.shaded x = true := (Finset.mem_filter.1 hx).2
    exact ⟨Quotient.mk _ x, Subtype.ext (show D.face (s.shadedCorner x) =
        D.face x by simp [shadedCorner, hx'])⟩

theorem numFaces_eq (s : D.Shading) :
    D.numFaces = s.shadedFaces.card + s.swap.shadedFaces.card := by
  classical
  rw [numFaces, numClassesUnder, ← Finset.card_union_of_disjoint]
  · congr 1
    ext F
    simp only [shadedFaces, swap, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, face]
    constructor
    · rintro ⟨x, rfl⟩
      cases h : s.shaded x
      · exact .inr ⟨x, by simp [h], rfl⟩
      · exact .inl ⟨x, h, rfl⟩
    · rintro (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) <;> exact ⟨x, rfl⟩
  · rw [Finset.disjoint_left]
    rintro F hF hF'
    simp only [shadedFaces, swap, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hF hF'
    obtain ⟨x, hx, rfl⟩ := hF
    obtain ⟨y, hy, hxy⟩ := hF'
    have h := (s.shaded_eq_of_gen (face_eq_iff.1 hxy)).1
    simp [h, hx] at hy

theorem spanSetoid_turn (s : D.Shading) (x : Fin D.numCrossings × Fin 4)
    {A : Set (Fin D.numCrossings)} (hA : x.1 ∈ A) :
    spanSetoid (D.taitGraph s) A (s.vertexAt x) (s.vertexAt (D.turn x)) := by
  by_cases he : s.vertexAt (D.turn x) = s.vertexAt x
  · rw [he]
  · refine .rel _ _ ⟨x.1, hA, isLink_vertexAt_all s (j := x.2 + 1) ?_ he⟩
    simp

theorem numComponents_le_numPieces (s : D.Shading) :
    Multigraph.numComponents (D.taitGraph s) ≤ D.numPieces := by
  classical
  rw [Multigraph.numComponents_eq, numPieces,
    numClassesUnder_eq_card_quotient D.edge.injective (turn_injective _)]
  refine le_of_le_of_eq ?_ (show Nat.card (Quotient (generatedSetoid D.edge D.turn) ⊕
    Fin D.numFreeCircles) = _ by rw [Nat.card_sum, Nat.card_fin])
  let f : Quotient (generatedSetoid D.edge D.turn) ⊕ Fin D.numFreeCircles →
      Quotient (spanSetoid (D.taitGraph s) E(D.taitGraph s)) :=
    Sum.elim
      (Quotient.lift (fun x => Quotient.mk _ (s.vertexAt x)) fun a b h => Quotient.sound <| by
        induction h with
        | rel a b h =>
          rcases h with rfl | rfl
          · rw [vertexAt_edge]
          · exact s.spanSetoid_turn a (Set.mem_univ _)
        | refl a => exact .refl _
        | symm a b _ ih => exact .symm _ _ ih
        | trans a b c _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2)
      fun j => Quotient.mk _ ⟨.inr j, .inr ⟨j, rfl⟩⟩
  refine Nat.card_le_card_of_surjective f fun q => ?_
  induction q using Quotient.inductionOn with | _ v => ?_
  obtain ⟨v, ⟨x, hx, rfl⟩ | ⟨j, rfl⟩⟩ := v
  · exact ⟨.inl (Quotient.mk _ x), congrArg (Quotient.mk _) (Subtype.ext (vertexAt_of_shaded hx))⟩
  · exact ⟨.inr j, rfl⟩

theorem edgeSet_taitGraph (s : D.Shading) : E(D.taitGraph s) = Set.univ := rfl

theorem restrict_univ (s : D.Shading) :
    (D.taitGraph s).restrict ((Finset.univ : Finset (Fin D.numCrossings)) : Set _) =
      (D.taitGraph s) := by
  rw [Finset.coe_univ, ← edgeSet_taitGraph s, Graph.restrict_self]

/-- In a planar code the state that joins the shaded regions along `S` has `κ + n` circles, here
written as `2κ + |S| = circles + |V|`. -/
theorem stateCircles_joiningState (s : D.Shading) (hD : D.IsPlanar)
    (S : Finset (Fin D.numCrossings)) :
    D.stateCircles (s.joiningState S) + Nat.card V(D.taitGraph s) =
      2 * Multigraph.numComponents ((D.taitGraph s).restrict (S : Set (Fin D.numCrossings))) +
        S.card := by
  classical
  have h₁ := s.excess_le_of_subset (Finset.empty_subset S)
  have h₂ := s.excess_le_of_subset (Finset.subset_univ S)
  have h₀ : s.excess ∅ = -(Nat.card V(D.taitGraph s) : ℤ) := by
    rw [excess, stateCircles_joiningState_empty, Finset.coe_empty, numComponents_restrict_empty]
    simp only [Finset.card_empty, Nat.cast_zero]
    omega
  have hE : -(Nat.card V(D.taitGraph s) : ℤ) ≤ s.excess Finset.univ := by
    have hc : D.stateCircles (s.joiningState Finset.univ) =
        s.swap.shadedFaces.card + D.numFreeCircles := by
      rw [← joiningState_swap, Finset.compl_univ, stateCircles_joiningState_empty, card_vertexSet]
    have hk := s.numComponents_le_numPieces
    have hf := s.numFaces_eq
    unfold IsPlanar at hD
    unfold numPieces at hk
    rw [excess, hc, restrict_univ, Finset.card_univ, Fintype.card_fin, card_vertexSet]
    omega
  have hS : s.excess S = -(Nat.card V(D.taitGraph s) : ℤ) := by omega
  unfold excess at hS
  omega

theorem numComponents_eq_numPieces (s : D.Shading) (hD : D.IsPlanar) :
    Multigraph.numComponents (D.taitGraph s) = D.numPieces := by
  classical
  have h := s.stateCircles_joiningState hD Finset.univ
  rw [restrict_univ, ← joiningState_swap, Finset.compl_univ, stateCircles_joiningState_empty,
    card_vertexSet, card_vertexSet, Finset.card_univ, Fintype.card_fin] at h
  have hf := s.numFaces_eq
  unfold IsPlanar at hD
  unfold numPieces
  omega

theorem isNugatory_of_isBridge (s : D.Shading) {c : Fin D.numCrossings}
    (h : IsBridge (D.taitGraph s) c) : D.IsNugatory c := by
  classical
  rw [isBridge_iff] at h
  obtain ⟨x, y, hl, hn⟩ := h
  have hsep : ¬ spanSetoid (D.taitGraph s) ({c}ᶜ : Set (Fin D.numCrossings))
      (s.vertexAt (c, 0)) (s.vertexAt (c, 2)) := by
    intro hc
    rcases (isLink_vertexAt s c 0).eq_and_eq_or_eq_and_eq hl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [show (0 : Fin 4) + 2 = 2 from rfl] at h₂
      rw [Subtype.ext h₁, Subtype.ext h₂] at hc
      exact hn hc
    · rw [show (0 : Fin 4) + 2 = 2 from rfl] at h₂
      rw [Subtype.ext h₁, Subtype.ext h₂] at hc
      exact hn (.symm _ _ hc)
  have hinj : Function.Injective (D.turnExcept c) := by
    intro a b hab
    have key : ∀ z, (D.turnExcept c z).1 = z.1 := fun z => by
      unfold turnExcept; split_ifs <;> rfl
    have h1 : a.1 = b.1 := by rw [← key a, hab, key b]
    unfold turnExcept at hab
    rw [h1] at hab
    split_ifs at hab
    · exact hab
    · exact (turn_injective _) hab
  rw [IsNugatory, numClassesUnder_eq_card_quotient D.edge.injective (turn_injective _),
    numClassesUnder_eq_card_quotient D.edge.injective hinj]
  refine Setoid.card_quotient_lt_of_rel (a := (c, 0)) (c := (c, 2)) ?_ ?_ ?_
  · refine Setoid.eqvGen_le ?_
    rintro a b (rfl | rfl)
    · exact .rel _ _ (Or.inl rfl)
    · unfold turnExcept
      split_ifs
      · exact .refl _
      · exact .rel _ _ (Or.inr rfl)
  · intro hr
    refine hsep ?_
    have : ∀ a b, generatedSetoid D.edge (D.turnExcept c) a b →
        spanSetoid (D.taitGraph s) ({c}ᶜ : Set (Fin D.numCrossings))
          (s.vertexAt a) (s.vertexAt b) := by
      intro a b hab
      induction hab with
      | rel a b h =>
        rcases h with rfl | rfl
        · rw [vertexAt_edge]
        · unfold turnExcept
          split_ifs with hac
          · exact .refl _
          · exact s.spanSetoid_turn a hac
      | refl a => exact .refl _
      | symm a b _ ih => exact .symm _ _ ih
      | trans a b c _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
    exact this _ _ hr
  · exact .trans _ (c, 1) _ (.rel _ _ (Or.inr rfl)) (.rel _ _ (Or.inr rfl))

theorem isBridge_swap_of_isLoopAt (s : D.Shading) (hD : D.IsPlanar) {c : Fin D.numCrossings}
    {v} (h : (D.taitGraph s).IsLoopAt c v) : IsBridge (D.taitGraph s.swap) c := by
  classical
  rw [isBridge_iff]
  refine ⟨_, _, isLink_vertexAt s.swap c 0, fun hr => ?_⟩
  have hloop : Multigraph.numComponents ((D.taitGraph s).restrict (({c} : Finset _) : Set _)) =
      Nat.card V(D.taitGraph s) := by
    rw [Finset.coe_singleton, ← numComponents_restrict_empty, ← insert_empty_eq]
    exact numComponents_insert_of_rel (x := ⟨v, h.left_mem⟩) (y := ⟨v, h.left_mem⟩) h (.refl _)
  have h₁ := s.stateCircles_joiningState hD {c}
  have h₂ := s.swap.stateCircles_joiningState hD ({c}ᶜ : Finset _)
  rw [hloop, Finset.card_singleton] at h₁
  rw [joiningState_swap, Finset.coe_compl, Finset.coe_singleton, Finset.card_compl,
    Fintype.card_fin, Finset.card_singleton] at h₂
  have h₃ := numComponents_insert_of_rel (isLink_vertexAt s.swap c 0) hr
  rw [Set.insert_eq, Set.union_compl_self, ← edgeSet_taitGraph s.swap, Graph.restrict_self,
    numComponents_eq_numPieces _ hD] at h₃
  rw [card_vertexSet] at h₁ h₂
  have hf := s.numFaces_eq
  unfold IsPlanar at hD
  unfold numPieces at h₃
  have := c.isLt
  omega

end Shading

end Canon.UnorientedDiagram
