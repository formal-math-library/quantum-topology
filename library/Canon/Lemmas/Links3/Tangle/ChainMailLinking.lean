import Canon.Lemmas.Links3.Tangle.AdditiveInvariant
import Canon.Published3.Tangle.ChainMail
import Canon.Published3.Tangle.LinkingMatrix

/-!
# Linking numbers in a chain mail

In a sliced chain mail of a closed triangulation the circles of the faces have framing zero and are
pairwise unlinked.  The circle of a face is linked with the circles of the edges of this face, once
for every side of the triangle.

## Main results

* `Published3.IsChainMail.linkingMatrix_face_face`: the circles of two faces.
* `Published3.IsChainMail.linkingMatrix_face_edge`: the circles of a face and an edge.
-/

universe u v

namespace Published3

open Diagram.Layered SlicedTangle QuantumTeichmuller ElementaryTangle

variable {I : Type u} {K : Type v}

namespace ChainMail

/-- A strand crosses the strands of a bundle. -/
theorem wordSum_pass (f : ElementaryTangle I K → ℤ) (a : TangleEnd I) (over : Bool)
    (p s : List (TangleEnd I)) :
    wordSum f (Layer.pass a over p s) = (s.map fun b => f (Piece.cross a b over)).sum := by
  induction s generalizing p with
  | nil => rfl
  | cons b s ih => exact congrArg (_ + ·) (ih _)

variable [DecidableEq I] {i j : I}

/-- The strands of the colour `j` in a row of ends, the downward ones counted negatively. -/
def flux (j : I) (s : List (TangleEnd I)) : ℤ :=
  (s.map fun b => if b.1 = j then if b.2 then 1 else -1 else 0).sum

/-- Crossings at which no strand of the colour `i` passes over do not count for the linking numbers
of `i`. -/
theorem wordSum_crossingWord {over : Bool} {s t : List (TangleEnd I)}
    (h : ∀ a ∈ if over then s else t, a.1 ≠ i) :
    wordSum (linkingSign i j) (crossingWord over s t : List (SimpleTangle I K)) = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have h' : ∀ a ∈ if over then s else t, a.1 ≠ i := fun b hb => h b (by
      cases over
      exacts [hb, List.mem_cons_of_mem _ hb])
    rw [crossingWord, wordSum_append, wordSum_whisker, wordSum_whisker, wordSum_pass, ih h',
      zero_add]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    refine if_neg fun hi => ?_
    cases over
    exacts [h b hb hi.1, h a List.mem_cons_self hi.1]

/-- The circle round a bundle is linked with the strands of the bundle. -/
theorem wordSum_encirclingWord {s : List (TangleEnd I)} (hs : ∀ a ∈ s, a.1 ≠ i) (c : I) :
    wordSum (linkingSign i j) (encirclingWord true s c : List (SimpleTangle I K)) =
      if c = i then flux j s else 0 := by
  have h0 : wordSum (linkingSign i j) (encirclingWord true s c : List (SimpleTangle I K)) =
      wordSum (linkingSign i j) (crossingWord true s [(c, true)] : List (SimpleTangle I K)) +
        wordSum (linkingSign i j) (crossingWord true [(c, true)] s : List (SimpleTangle I K)) := by
    rw [encirclingWord, ← List.singleton_append, wordSum_append, wordSum_append, wordSum_whisker,
      wordSum_append]
    simp [wordSum, linkingSign, Piece.cup, Piece.cap]
  have h1 (b : TangleEnd I) :
      linkingSign i j (Piece.cross (c, true) b true : ElementaryTangle I K) =
        if c = i then if b.1 = j then if b.2 then 1 else -1 else 0 else 0 := by
    obtain ⟨b, _ | _⟩ := b <;> simp [linkingSign, Piece.cross, sign, ite_and]
  rw [h0, wordSum_crossingWord hs, zero_add, crossingWord, wordSum_append, wordSum_whisker,
    wordSum_whisker, wordSum_pass, crossingWord]
  simp only [h1]
  split_ifs
  · exact zero_add _
  · simp [wordSum]

variable {X : OrderedTriangulation} {e : X.Edge → I} {d : X.Face → I}

omit [DecidableEq I] in
/-- The ends at a side have the colours of edges. -/
theorem exists_eq_of_mem_sideEnds {s : X.Tet × Fin 4} {a : TangleEnd I}
    (ha : a ∈ sideEnds X e s) : ∃ x, e x = a.1 := by
  rw [sideEnds] at ha
  split_ifs at ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]
  · simp only [dualEnds, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.mem_append, List.mem_singleton, List.not_mem_nil, false_or] at ha
    rcases ha with (rfl | rfl) | rfl
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]

/-- The tetrahedral tangles do not count for the linking numbers of a colour that no edge has. -/
theorem wordSum_tetrahedraWord (hi : ∀ x, e x ≠ i) (ts : List X.Tet) :
    wordSum (linkingSign i j) (tetrahedraWord X e ts : List (SimpleTangle I K)) = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h (p q r s t u : TangleEnd I) (ht : t.1 ≠ i) :
        wordSum (linkingSign i j) (tetrahedralWord p q r s t u : List (SimpleTangle I K)) = 0 := by
      rw [tetrahedralWord, wordSum_append, wordSum_whisker, wordSum_crossingWord
        (by simpa [TangleEnd.flip] using ht)]
      rfl
    rw [tetrahedraWord, wordSum_append, wordSum_whisker, ih, tetrahedronWord]
    split_ifs <;> rw [h _ _ _ _ _ _ (hi _)] <;> rfl

/-- Bundles that are carried past each other do not count for the linking numbers of a colour that
no edge has. -/
theorem wordSum_of_bundleStep (hi : ∀ x, e x ≠ i)
    {P Q : List (X.Tet × Fin 4) × List (SimpleTangle I K)}
    (h : Relation.ReflTransGen (BundleStep (sideEnds X e)) P Q) :
    wordSum (linkingSign i j) Q.2 = wordSum (linkingSign i j) P.2 := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨L, R, x, y, over, -, rfl⟩ := h
    rw [wordSum_append, wordSum_whisker, wordSum_crossingWord (fun a ha => ?_), add_zero, ih]
    obtain ⟨z, hz⟩ : ∃ z, e z = a.1 := by
      cases over
      exacts [exists_eq_of_mem_sideEnds ha, exists_eq_of_mem_sideEnds ha]
    exact hz ▸ hi z

/-- The circles of the faces are linked with the strands that pass through them. -/
theorem wordSum_facesWord (hi : ∀ x, e x ≠ i) (ss : List (X.Tet × Fin 4)) :
    wordSum (linkingSign i j) (facesWord X e d ss : List (SimpleTangle I K)) =
      (ss.map fun s => if d (X.face s.1 s.2) = i then flux j (sideEnds X e s) else 0).sum := by
  have hcaps (s : List (TangleEnd I)) :
      wordSum (linkingSign i j) (capsWord s : List (SimpleTangle I K)) = 0 := by
    induction s with
    | nil => rfl
    | cons a s ih => exact (zero_add _).trans ih
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have hs : ∀ a ∈ sideEnds X e s, a.1 ≠ i := fun a ha => by
      obtain ⟨z, hz⟩ := exists_eq_of_mem_sideEnds ha
      exact hz ▸ hi z
    rw [facesWord, wordSum_append, wordSum_whisker, ih, faceWord, wordSum_append, wordSum_whisker,
      hcaps, add_zero, wordSum_encirclingWord hs, List.map_cons, List.sum_cons]

end ChainMail

open ChainMail

variable [DecidableEq I] {bot top : K → List (TangleEnd I)} {X : OrderedTriangulation}
  {e : X.Edge → I} {d : X.Face → I} {D : SlicedTangle bot top [] []}

/-- The circle of a face is linked with the strands that pass through the face. -/
theorem IsChainMail.linkingMatrix_face (h : IsChainMail X e d D) (hX : X.IsClosed)
    (hd : Function.Injective d) (hde : ∀ x y, e x ≠ d y) {s : X.Tet × Fin 4}
    (hs : X.sideSign s = 1) (j : I) :
    D.linkingMatrix (d (X.face s.1 s.2)) j = flux j (sideEnds X e s) := by
  classical
  obtain ⟨ts, ss, w, hts, hts', hss, hss', hw, hD⟩ := h
  have hi x := hde x (X.face s.1 s.2)
  have hface (s' : X.Tet × Fin 4) (hs' : X.sideSign s' = 1) :
      d (X.face s'.1 s'.2) = d (X.face s.1 s.2) ↔ s' = s := by
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have h' := congrArg (Quot.lift (fun s => if X.sideSign s = 1 then s else X.partner s) (by
      rintro s _ rfl
      have h1 : X.sideSign (X.partner s) = -X.sideSign s := X.sign_partner s (hX s)
      rcases Int.units_eq_one_or (X.sideSign s) with h | h <;>
        simp [h1, h, X.partner_involutive s])) (hd h)
    simpa [OrderedTriangulation.face, hs, hs'] using h'
  change wordSum (linkingSign _ _) D.1 = _
  rw [hD, wordSum_append, wordSum_of_bundleStep hi hw, wordSum_tetrahedraWord hi, zero_add,
    wordSum_facesWord hi, ← List.sum_toFinset _ hss, Finset.sum_eq_single s]
  · exact if_pos rfl
  · exact fun s' h h' => if_neg (mt (hface s' ((hss' s').1 (List.mem_toFinset.1 h))).1 h')
  · exact fun h => absurd (List.mem_toFinset.2 ((hss' s).2 hs)) h

/-- **The circles of the faces** have framing zero, and no two of them are linked. -/
theorem IsChainMail.linkingMatrix_face_face (h : IsChainMail X e d D) (hX : X.IsClosed)
    (hd : Function.Injective d) (hde : ∀ x y, e x ≠ d y) (f g : X.Face) :
    D.linkingMatrix (d f) (d g) = 0 := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, X.sideSign s = 1 ∧ X.face s.1 s.2 = f := by
    obtain ⟨s⟩ := f
    rcases Int.units_eq_one_or (X.sideSign s) with hs | hs
    · exact ⟨s, hs, rfl⟩
    · refine ⟨X.partner s, (X.sign_partner s (hX s)).trans ?_,
        (Quot.sound (r := fun s s' => X.partner s = s') rfl).symm⟩
      rw [show (-1) ^ (s.2 : ℕ) * X.sign s.1 = -1 from hs, neg_neg]
  rw [h.linkingMatrix_face hX hd hde hs]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  obtain ⟨z, hz⟩ := exists_eq_of_mem_sideEnds ha
  exact if_neg (hz ▸ hde z g)

/-- **The circle of a face and the circle of an edge** are linked once for every side of the
triangle that is this edge: positively for the sides `01` and `12` of the triangle and negatively
for its side `02`. -/
theorem IsChainMail.linkingMatrix_face_edge [DecidableEq X.Edge] (h : IsChainMail X e d D)
    (hX : X.IsClosed) (he : Function.Injective e) (hd : Function.Injective d)
    (hde : ∀ x y, e x ≠ d y) {s : X.Tet × Fin 4} (hs : X.sideSign s = 1) (a : X.Edge) :
    let side (j k : Fin 3) (hjk : j ≠ k) : X.Edge := X.edge s.1 ⟨{s.2.succAbove j, s.2.succAbove k},
      Finset.card_pair (Fin.succAbove_right_injective.ne hjk)⟩
    D.linkingMatrix (d (X.face s.1 s.2)) (e a) =
      (if side 0 1 (by decide) = a then 1 else 0) + (if side 1 2 (by decide) = a then 1 else 0) -
        if side 0 2 (by decide) = a then 1 else 0 := by
  rw [h.linkingMatrix_face hX hd hde hs, sideEnds, if_pos hs]
  simp only [flux, edgeColour, he.eq_iff, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Bool.false_eq_true, if_true, if_false]
  split_ifs <;> rfl

end Published3
