/-
Markov's theorem for polygonal links: the calculus of sawteeth.
-/
import Canon.Lemmas.PLMarkov.Defs
import Canon.Lemmas.PLMarkov.Bridge
import Mathlib.GroupTheory.Perm.List

/-!
# The calculus of sawteeth

Basic properties of the moves of `Canon.Lemmas.PLMarkov.Defs`.

* `PolyLink.Rot` is an equivalence relation (`Rot.refl`, `Rot.symm`, `Rot.trans`); rotated links
  have the same edges and point set and are embedded, positive, in general position with respect
  to the axis together (`Rot.edges_eq`, `Rot.carrier_eq`, `Rot.embedded`, `Rot.positive`,
  `Rot.axisGeneric`).
* A vertex may be put into the middle of a vertex list (`Embedded.insert_mid_of_mem_openSegment`,
  `Embedded.insert_mid_of_triangle`, `edges_insert_mid`).
* `PolyLink.toothEdges`, `PolyLink.TeethFree`: the upper edges of a list of teeth; the conditions
  on a list of teeth with respect to a set.
* `IsSawtooth.embedded_update`, `IsSawtooth.edges_update`, `IsSawtooth.negEdges_update`: a
  sawtooth step keeps a link embedded; its edges are the upper edges of the teeth and the old
  edges other than the one that carries the sawtooth; exactly one negative edge disappears.
* `SawStep.embedded`, `SawStep.axisGeneric`, `SawStep.ncard_negEdges`, `Resolves.embedded`.
* `Rot.sawStep`, `Rot.resolves`: sawtooth steps and resolutions of rotated links.
* `rot_of_edges`: two embedded links with the same edges, whose components with the same index
  share a vertex, differ by a rotation of the vertex lists.
* `IsSawtooth.sawStep_comm`: sawtooth steps on different edges commute up to rotation, when the
  triangles of each sawtooth meet the upper edges of the other only in their own bases.
-/

open Set

namespace PolyLink

variable {n : ℕ}

/-- Rotated links have the same edges. -/
theorem Rot.edges_eq {P P' : PolyLink n} (h : P.Rot P') : P.edges = P'.edges :=
  edges_eq_of_isRotated h

/-- Rotated links have the same point set. -/
theorem Rot.carrier_eq {P P' : PolyLink n} (h : P.Rot P') : P.carrier = P'.carrier := by
  unfold carrier
  rw [h.edges_eq]

/-- A link rotated from an embedded link is embedded. -/
theorem Rot.embedded {P P' : PolyLink n} (h : P.Rot P') (hP : P.Embedded) : P'.Embedded :=
  hP.of_isRotated h

/-- Every link is rotated from itself. -/
theorem Rot.refl (P : PolyLink n) : P.Rot P := fun _ => List.IsRotated.refl _

/-- Rotation of the vertex lists is a symmetric relation. -/
theorem Rot.symm {P P' : PolyLink n} (h : P.Rot P') : P'.Rot P := fun i => (h i).symm

/-- Rotation of the vertex lists is a transitive relation. -/
theorem Rot.trans {P P' P'' : PolyLink n} (h : P.Rot P') (h' : P'.Rot P'') : P.Rot P'' :=
  fun i => (h i).trans (h' i)

/-- A link rotated from a positive link is positive. -/
theorem Rot.positive {P P' : PolyLink n} (h : P.Rot P') (hP : P.Positive) : P'.Positive := by
  intro e he
  rw [← h.edges_eq] at he
  exact hP e he

/-- A link rotated from a link in general position with respect to the axis is in general
position. -/
theorem Rot.axisGeneric {P P' : PolyLink n} (h : P.Rot P') (hP : P.AxisGeneric) :
    P'.AxisGeneric := by
  intro e he
  rw [← h.edges_eq] at he
  exact hP e he

/-- Replacing the same component of two rotated links by one list gives rotated links. -/
theorem Rot.update {P P' : PolyLink n} (h : P.Rot P') (i : Fin n) (L : List R3) :
    Rot (Function.update P i L) (Function.update P' i L) := by
  intro j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    exact h j

/-- A vertex list of a link, up to rotation, is a vertex list of every rotated link. -/
theorem Rot.isRotated {P P' : PolyLink n} (h : P.Rot P') {i : Fin n} {L : List R3}
    (hL : (P i).IsRotated L) : (P' i).IsRotated L :=
  (h i).symm.trans hL

/-- Replacing a component by a rotated list gives a rotated link. -/
theorem rot_update (P : PolyLink n) (i : Fin n) {L L' : List R3} (h : L.IsRotated L') :
    Rot (Function.update P i L) (Function.update P i L') := by
  intro j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Function.update_self]
    exact h
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]

section Mid

variable {P : PolyLink n} {i : Fin n} {A B C : R3} {pre post : List R3}

/-- An edge in the middle of a vertex list is the first edge of a rotated list. -/
theorem isRotated_mid (h : (P i).IsRotated (pre ++ A :: B :: post)) :
    (P i).IsRotated (A :: B :: (post ++ pre)) :=
  h.trans List.isRotated_append

/-- Putting a vertex into the first edge of the rotated list or into the edge in the middle of the
list gives rotated links. -/
theorem rot_update_mid (P : PolyLink n) (i : Fin n) (A C B : R3) (pre post : List R3) :
    Rot (Function.update P i (A :: C :: B :: (post ++ pre)))
      (Function.update P i (pre ++ A :: C :: B :: post)) :=
  rot_update P i (List.isRotated_append (l := A :: C :: B :: post) (l' := pre))

/-- Subdividing an edge in the middle of a vertex list keeps a link embedded. -/
theorem Embedded.insert_mid_of_mem_openSegment (hP : P.Embedded)
    (h : (P i).IsRotated (pre ++ A :: B :: post)) (hC : C ∈ openSegment ℝ A B) :
    Embedded (Function.update P i (pre ++ A :: C :: B :: post)) :=
  (rot_update_mid P i A C B pre post).embedded
    (hP.insert_of_mem_openSegment (isRotated_mid h) hC)

/-- A triangle move on an edge in the middle of a vertex list keeps a link embedded. -/
theorem Embedded.insert_mid_of_triangle (hP : P.Embedded)
    (h : (P i).IsRotated (pre ++ A :: B :: post)) (hC : ∀ t : ℝ, C ≠ A + t • (B - A))
    (hT : ∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B) :
    Embedded (Function.update P i (pre ++ A :: C :: B :: post)) :=
  (rot_update_mid P i A C B pre post).embedded (hP.insert_of_triangle (isRotated_mid h) hC hT)

/-- The edges after a vertex `C` is put into the edge `A B` in the middle of a vertex list. -/
theorem edges_insert_mid (hP : P.Embedded) (h : (P i).IsRotated (pre ++ A :: B :: post))
    (C : R3) :
    edges (Function.update P i (pre ++ A :: C :: B :: post)) =
      {(A, C), (C, B)} ∪ (P.edges \ {(A, B)}) := by
  rw [← (rot_update_mid P i A C B pre post).edges_eq]
  ext e
  rw [mem_edges_insert hP (isRotated_mid h) C]
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_sdiff]
  tauto

/-- Subdividing an edge in the middle of a vertex list does not change the point set. -/
theorem carrier_insert_mid_of_mem_segment (hP : P.Embedded)
    (h : (P i).IsRotated (pre ++ A :: B :: post)) (hC : C ∈ segment ℝ A B) :
    carrier (Function.update P i (pre ++ A :: C :: B :: post)) = P.carrier := by
  rw [← (rot_update_mid P i A C B pre post).carrier_eq]
  exact carrier_insert_of_mem_segment hP (isRotated_mid h) hC

/-- The point set after a vertex is put into an edge in the middle of a vertex list. -/
theorem carrier_insert_mid_subset (hP : P.Embedded)
    (h : (P i).IsRotated (pre ++ A :: B :: post)) (C : R3) :
    carrier (Function.update P i (pre ++ A :: C :: B :: post)) ⊆
      P.carrier ∪ (segment ℝ A C ∪ segment ℝ C B) := by
  rw [← (rot_update_mid P i A C B pre post).carrier_eq]
  exact carrier_insert_subset hP (isRotated_mid h) C

end Mid

/-- The point of the line through `A` and `B` with parameter `t`. -/
theorem lineMap_eq (A B : R3) (t : ℝ) : AffineMap.lineMap A B t = A + t • (B - A) := by
  rw [AffineMap.lineMap_apply_module']
  abel

/-- A point of the line through `A` and `B`, seen from another point of the line and `B`. -/
theorem lineMap_eq_add_smul_lineMap (A B : R3) {s t : ℝ} (hs : s ≠ 1) :
    AffineMap.lineMap A B t =
      AffineMap.lineMap A B s + ((t - s) / (1 - s)) • (B - AffineMap.lineMap A B s) := by
  have h1 : (1 : ℝ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  rw [lineMap_eq, lineMap_eq]
  have h2 : B - (A + s • (B - A)) = (1 - s) • (B - A) := by module
  rw [h2, smul_smul, div_mul_cancel₀ _ h1]
  module

/-- Points of the segment `A B` with parameters `s < t < 1`: the second lies strictly between
the first and `B`. -/
theorem lineMap_mem_openSegment (A B : R3) {s t : ℝ} (hst : s < t) (ht : t < 1) :
    AffineMap.lineMap A B t ∈ openSegment ℝ (AffineMap.lineMap A B s) B := by
  have h1 : (0 : ℝ) < 1 - s := by linarith
  rw [mem_openSegment_iff]
  exact ⟨(t - s) / (1 - s), div_pos (by linarith) h1, (div_lt_one h1).2 (by linarith),
    lineMap_eq_add_smul_lineMap A B (by linarith)⟩

/-- A piece of the segment `A B` turns about the axis in the same sense as the segment. -/
theorem cross2_lineMap_right (A B : R3) {s : ℝ} (t : ℝ) (hs : s ≠ 1) :
    cross2 (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) = (t - s) * cross2 A B := by
  have h1 : (1 : ℝ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  rw [lineMap_eq_add_smul_lineMap A B (t := t) hs, cross2_line_right, lineMap_eq,
    cross2_line_left]
  field_simp

/-- A final piece of the segment `A B` turns about the axis in the same sense as the segment. -/
theorem cross2_lineMap_left (A B : R3) (s : ℝ) :
    cross2 (AffineMap.lineMap A B s) B = (1 - s) * cross2 A B := by
  rw [lineMap_eq, cross2_line_left]

/-- A point does not turn about the axis with respect to itself. -/
theorem cross2_self (p : R3) : cross2 p p = 0 := by
  simp only [cross2]
  ring

/-- An apex of a tooth over a base that is not positive is off the line of the base. -/
theorem ne_line_of_cross2 {X Y D : R3} (hXY : cross2 X Y ≤ 0) (h1 : 0 < cross2 X D)
    (h2 : 0 < cross2 D Y) : ∀ t : ℝ, D ≠ X + t • (Y - X) := by
  rintro t rfl
  rw [cross2_line_right] at h1
  rw [cross2_line_left] at h2
  linarith [show t * cross2 X Y + (1 - t) * cross2 X Y = cross2 X Y by ring]

/-! ### Teeth -/

/-- The upper edges of a list of teeth. -/
def toothEdges (teeth : List (R3 × R3 × R3)) : Set (R3 × R3) :=
  {e | ∃ T ∈ teeth, e = (T.1, T.2.1) ∨ e = (T.2.1, T.2.2)}

/-- The upper edges of a list of teeth, one tooth at a time. -/
theorem toothEdges_cons (T : R3 × R3 × R3) (teeth : List (R3 × R3 × R3)) :
    toothEdges (T :: teeth) = {(T.1, T.2.1), (T.2.1, T.2.2)} ∪ toothEdges teeth := by
  ext e
  simp only [toothEdges, List.mem_cons, exists_eq_or_imp, mem_ofPred_eq, mem_union,
    mem_insert_iff, mem_singleton_iff]

/-- The empty list of teeth has no upper edges. -/
theorem toothEdges_nil : toothEdges [] = ∅ := by
  ext e
  simp [toothEdges]

/-- The conditions on a list of teeth with respect to a set `K`: positive upper edges, triangles
that meet `K` only in their bases and one another only in points of both bases. -/
structure TeethFree (K : Set R3) (teeth : List (R3 × R3 × R3)) : Prop where
  /-- The upper edges of the teeth are positive. -/
  pos : ∀ T ∈ teeth, 0 < cross2 T.1 T.2.1 ∧ 0 < cross2 T.2.1 T.2.2
  /-- The triangle of a tooth meets the set only in points of its base. -/
  free : ∀ T ∈ teeth, ∀ x ∈ triangle T.1 T.2.2 T.2.1, x ∈ K → x ∈ segment ℝ T.1 T.2.2
  /-- The triangles of two teeth meet only in points of both bases. -/
  disjoint : teeth.Pairwise fun T T' =>
    ∀ x ∈ triangle T.1 T.2.2 T.2.1, x ∈ triangle T'.1 T'.2.2 T'.2.1 →
      x ∈ segment ℝ T.1 T.2.2 ∧ x ∈ segment ℝ T'.1 T'.2.2

/-- The teeth of a sawtooth satisfy the conditions on teeth with respect to the link. -/
theorem IsSawtooth.teethFree {Q : PolyLink n} {A B : R3} {ts : List (R3 × ℝ)} {D : R3}
    (h : IsSawtooth Q A B ts D) : TeethFree Q.carrier (sawTeeth A B A ts D) :=
  ⟨h.pos, h.free, h.disjoint⟩

/-- The bookkeeping of edges in one step of `saw_aux`. -/
theorem saw_edges_aux {α : Type*} {S T : Set α} {a b c d g : α} (h1 : ∀ e ∈ S, e ≠ c ∧ e ≠ d)
    (h2 : a ≠ d) (h3 : b ≠ d) (h4 : d ≠ c) :
    T ∪ (({a, b} ∪ (({c, d} ∪ (S \ {g})) \ {c})) \ {d}) = ({a, b} ∪ T) ∪ (S \ {g}) := by
  ext e
  have h5 := h1 e
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_sdiff]
  by_cases e1 : e = a <;> by_cases e2 : e = b <;> by_cases e3 : e = c <;>
    by_cases e4 : e = d <;> by_cases e5 : e ∈ S <;> by_cases e6 : e ∈ T <;> simp_all

/-- The teeth of a sawtooth are put in one after the other: the link stays embedded, and its edges
are the upper edges of the teeth and the old edges other than the edge that is replaced. -/
theorem saw_aux {i : Fin n} {A B : R3} {l : List R3} (D : R3) (hAB : cross2 A B < 0) :
    ∀ (ts : List (R3 × ℝ)) (Q : PolyLink n) (pre : List R3) (X : R3) (t₀ : ℝ),
      Q.Embedded → (Q i).IsRotated (pre ++ X :: B :: l) →
      t₀ < 1 → X = AffineMap.lineMap A B t₀ → (∀ p ∈ ts, t₀ < p.2) → (∀ p ∈ ts, p.2 < 1) →
      (ts.map Prod.snd).Pairwise (· < ·) → TeethFree Q.carrier (sawTeeth A B X ts D) →
      Embedded (Function.update Q i (pre ++ X :: (sawInner A B ts D ++ B :: l))) ∧
      edges (Function.update Q i (pre ++ X :: (sawInner A B ts D ++ B :: l))) =
        toothEdges (sawTeeth A B X ts D) ∪ (Q.edges \ {(X, B)}) := by
  intro ts
  induction ts with
  | nil =>
    intro Q pre X t₀ hQ hrot ht₀ hX _ _ _ hF
    have hXB : cross2 X B < 0 := by
      rw [hX, cross2_lineMap_left]
      exact mul_neg_of_pos_of_neg (by linarith) hAB
    have hpos := hF.pos (X, D, B) (by simp [sawTeeth])
    have hline := ne_line_of_cross2 hXB.le hpos.1 hpos.2
    have hfree : ∀ x ∈ triangle X B D, x ∈ Q.carrier → x ∈ segment ℝ X B :=
      hF.free (X, D, B) (by simp [sawTeeth])
    refine ⟨hQ.insert_mid_of_triangle hrot hline hfree, ?_⟩
    show edges (Function.update Q i (pre ++ X :: D :: B :: l)) = _
    rw [edges_insert_mid hQ hrot D]
    simp [sawTeeth, toothEdges_cons, toothEdges_nil]
  | cons p ts ih =>
    intro Q pre X t₀ hQ hrot ht₀ hX hlt hlt1 hsorted hF
    obtain ⟨D₁, t₁⟩ := p
    have ht₀₁ : t₀ < t₁ := hlt (D₁, t₁) (by simp)
    have ht₁ : t₁ < 1 := hlt1 (D₁, t₁) (by simp)
    set x₁ : R3 := AffineMap.lineMap A B t₁ with hx₁
    have hx₁seg : x₁ ∈ openSegment ℝ X B := by
      rw [hX]
      exact lineMap_mem_openSegment A B ht₀₁ ht₁
    have hXx₁ : cross2 X x₁ < 0 := by
      rw [hX, hx₁, cross2_lineMap_right A B t₁ (by linarith)]
      exact mul_neg_of_pos_of_neg (by linarith) hAB
    -- subdivide
    set Q₁ : PolyLink n := Function.update Q i (pre ++ X :: x₁ :: B :: l) with hQ₁
    have hQ₁e : Q₁.Embedded := hQ.insert_mid_of_mem_openSegment hrot hx₁seg
    have hQ₁c : Q₁.carrier = Q.carrier :=
      carrier_insert_mid_of_mem_segment hQ hrot (openSegment_subset_segment ℝ X B hx₁seg)
    have hQ₁edges : Q₁.edges = {(X, x₁), (x₁, B)} ∪ (Q.edges \ {(X, B)}) :=
      edges_insert_mid hQ hrot x₁
    have hrot₁ : (Q₁ i).IsRotated (pre ++ X :: x₁ :: (B :: l)) := by
      rw [hQ₁, Function.update_self]
    -- the first tooth
    have hmem : (X, D₁, x₁) ∈ sawTeeth A B X ((D₁, t₁) :: ts) D := by simp [sawTeeth, hx₁]
    have hpos := hF.pos (X, D₁, x₁) hmem
    have hline := ne_line_of_cross2 hXx₁.le hpos.1 hpos.2
    have hfree : ∀ x ∈ triangle X x₁ D₁, x ∈ Q₁.carrier → x ∈ segment ℝ X x₁ := by
      rw [hQ₁c]
      exact hF.free (X, D₁, x₁) hmem
    set Q₂ : PolyLink n := Function.update Q i (pre ++ X :: D₁ :: x₁ :: B :: l) with hQ₂
    have hQ₂' : Q₂ = Function.update Q₁ i (pre ++ X :: D₁ :: x₁ :: (B :: l)) := by
      rw [hQ₂, hQ₁, Function.update_idem]
    have hQ₂e : Q₂.Embedded := by
      rw [hQ₂']
      exact hQ₁e.insert_mid_of_triangle hrot₁ hline hfree
    have hQ₂edges : Q₂.edges = {(X, D₁), (D₁, x₁)} ∪ (Q₁.edges \ {(X, x₁)}) := by
      rw [hQ₂']
      exact edges_insert_mid hQ₁e hrot₁ D₁
    have hQ₂c : Q₂.carrier ⊆ Q.carrier ∪ (segment ℝ X D₁ ∪ segment ℝ D₁ x₁) := by
      rw [hQ₂', ← hQ₁c]
      exact carrier_insert_mid_subset hQ₁e hrot₁ D₁
    have hrot₂ : (Q₂ i).IsRotated ((pre ++ [X, D₁]) ++ x₁ :: B :: l) := by
      rw [hQ₂, Function.update_self, List.append_assoc]
      exact List.IsRotated.refl _
    -- the other teeth
    have hteeth : sawTeeth A B X ((D₁, t₁) :: ts) D = (X, D₁, x₁) :: sawTeeth A B x₁ ts D := rfl
    have hF₂ : TeethFree Q₂.carrier (sawTeeth A B x₁ ts D) := by
      refine ⟨fun T hT => hF.pos T (by rw [hteeth]; exact List.mem_cons_of_mem _ hT),
        fun T hT x hx hxQ => ?_, ?_⟩
      · rcases hQ₂c hxQ with hxQ | hxQ
        · exact hF.free T (by rw [hteeth]; exact List.mem_cons_of_mem _ hT) x hx hxQ
        · have hx' : x ∈ triangle X x₁ D₁ := by
            rcases hxQ with hxQ | hxQ
            · exact segment_left_subset_triangle X x₁ D₁ hxQ
            · exact segment_right_subset_triangle X x₁ D₁ hxQ
          have := hF.disjoint
          rw [hteeth, List.pairwise_cons] at this
          exact (this.1 T hT x hx' hx).2
      · have := hF.disjoint
        rw [hteeth, List.pairwise_cons] at this
        exact this.2
    have hsorted' : (ts.map Prod.snd).Pairwise (· < ·) := by
      rw [List.map_cons, List.pairwise_cons] at hsorted
      exact hsorted.2
    have hlt' : ∀ p ∈ ts, t₁ < p.2 := by
      intro p hp
      rw [List.map_cons, List.pairwise_cons] at hsorted
      exact hsorted.1 p.2 (List.mem_map_of_mem hp)
    obtain ⟨hE, hedges⟩ := ih Q₂ (pre ++ [X, D₁]) x₁ t₁ hQ₂e hrot₂ ht₁ hx₁ hlt'
      (fun p hp => hlt1 p (List.mem_cons_of_mem _ hp)) hsorted' hF₂
    have hlist : Function.update Q₂ i ((pre ++ [X, D₁]) ++ x₁ :: (sawInner A B ts D ++ B :: l))
        = Function.update Q i (pre ++ X :: (sawInner A B ((D₁, t₁) :: ts) D ++ B :: l)) := by
      rw [hQ₂, Function.update_idem]
      simp [sawInner, hx₁]
    rw [hlist] at hE hedges
    refine ⟨hE, ?_⟩
    rw [hedges, hteeth, toothEdges_cons, hQ₂edges, hQ₁edges]
    -- the new vertex `x₁` is not a vertex of `Q`
    have hXB : (X, B) ∈ Q.edges := mem_edges_of_isRotated (isRotated_mid hrot)
    have hx₁X : x₁ ≠ X := by
      intro h
      rw [h, cross2_self] at hXx₁
      exact lt_irrefl _ hXx₁
    have hx₁B : x₁ ≠ B := by
      intro h
      have h3 : cross2 x₁ B < 0 := by
        rw [hx₁, cross2_lineMap_left]
        exact mul_neg_of_pos_of_neg (by linarith) hAB
      rw [h, cross2_self] at h3
      exact lt_irrefl _ h3
    have hD₁x₁ : D₁ ≠ x₁ := by
      intro h
      have := hpos.2
      simp only [h, cross2_self] at this
      exact lt_irrefl _ this
    have hnv : ∀ e ∈ Q.edges, e ≠ (X, x₁) ∧ e ≠ (x₁, B) := by
      intro e he
      obtain ⟨j, hj⟩ := he
      have hx : ∀ v ∈ Q j, v ≠ x₁ := by
        rintro v hv rfl
        rcases hQ.eq_of_mem_segment hv hXB (openSegment_subset_segment ℝ X B hx₁seg) with h1 | h1
        · exact hx₁X h1
        · exact hx₁B h1
      constructor
      · rintro rfl
        exact hx _ (snd_mem_of_mem_edgeList hj) rfl
      · rintro rfl
        exact hx _ (fst_mem_of_mem_edgeList hj) rfl
    have h2 : ((X, D₁) : R3 × R3) ≠ (x₁, B) := fun h => hx₁X (congrArg Prod.fst h).symm
    have h3 : ((D₁, x₁) : R3 × R3) ≠ (x₁, B) := fun h => hD₁x₁ (congrArg Prod.fst h)
    have h4 : ((x₁, B) : R3 × R3) ≠ (X, x₁) := fun h => hx₁X (congrArg Prod.fst h)
    exact saw_edges_aux hnv h2 h3 h4

/-! ### The link after a sawtooth step -/

section Step

variable {Q : PolyLink n} {i : Fin n} {A B : R3} {l : List R3} {ts : List (R3 × ℝ)} {D : R3}

/-- A sawtooth step keeps a link embedded. -/
theorem IsSawtooth.embedded_update (hs : IsSawtooth Q A B ts D) (hQ : Q.Embedded)
    (hrot : (Q i).IsRotated (A :: B :: l)) (hAB : cross2 A B < 0) :
    Embedded (Function.update Q i (A :: (sawInner A B ts D ++ B :: l))) :=
  (saw_aux D hAB ts Q [] A 0 hQ hrot zero_lt_one (AffineMap.lineMap_apply_zero A B).symm
    (fun p hp => (hs.mem_Ioo p hp).1) (fun p hp => (hs.mem_Ioo p hp).2) hs.sorted hs.teethFree).1

/-- The edges after a sawtooth step: the upper edges of the teeth and the edges of the link
other than the edge that carries the sawtooth. -/
theorem IsSawtooth.edges_update (hs : IsSawtooth Q A B ts D) (hQ : Q.Embedded)
    (hrot : (Q i).IsRotated (A :: B :: l)) (hAB : cross2 A B < 0) :
    edges (Function.update Q i (A :: (sawInner A B ts D ++ B :: l))) =
      toothEdges (sawTeeth A B A ts D) ∪ (Q.edges \ {(A, B)}) :=
  (saw_aux D hAB ts Q [] A 0 hQ hrot zero_lt_one (AffineMap.lineMap_apply_zero A B).symm
    (fun p hp => (hs.mem_Ioo p hp).1) (fun p hp => (hs.mem_Ioo p hp).2) hs.sorted hs.teethFree).2

/-- The upper edges of teeth are positive. -/
theorem TeethFree.pos_of_mem_toothEdges {K : Set R3} {teeth : List (R3 × R3 × R3)}
    (h : TeethFree K teeth) {e : R3 × R3} (he : e ∈ toothEdges teeth) : 0 < cross2 e.1 e.2 := by
  obtain ⟨T, hT, rfl | rfl⟩ := he
  · exact (h.pos T hT).1
  · exact (h.pos T hT).2

/-- The point set after a sawtooth step lies in the old point set and the upper edges of the
teeth. -/
theorem IsSawtooth.carrier_update_subset (hs : IsSawtooth Q A B ts D) (hQ : Q.Embedded)
    (hrot : (Q i).IsRotated (A :: B :: l)) (hAB : cross2 A B < 0) {x : R3}
    (hx : x ∈ carrier (Function.update Q i (A :: (sawInner A B ts D ++ B :: l)))) :
    x ∈ Q.carrier ∨
      ∃ T ∈ sawTeeth A B A ts D, x ∈ segment ℝ T.1 T.2.1 ∨ x ∈ segment ℝ T.2.1 T.2.2 := by
  obtain ⟨e, he, hxe⟩ := hx
  rw [hs.edges_update hQ hrot hAB] at he
  rcases he with ⟨T, hT, rfl | rfl⟩ | he
  · exact Or.inr ⟨T, hT, Or.inl hxe⟩
  · exact Or.inr ⟨T, hT, Or.inr hxe⟩
  · exact Or.inl ⟨e, he.1, hxe⟩

/-- The negative edges of a link. -/
def negEdges (Q : PolyLink n) : Set (R3 × R3) := {e | e ∈ Q.edges ∧ cross2 e.1 e.2 < 0}

/-- A link has finitely many negative edges. -/
theorem finite_negEdges (Q : PolyLink n) : Q.negEdges.Finite :=
  Q.finite_edges.subset fun _ he => he.1

/-- A link in general position with respect to the axis is positive exactly when it has no
negative edge. -/
theorem negEdges_eq_empty_iff {Q : PolyLink n} (hQ : Q.AxisGeneric) :
    Q.negEdges = ∅ ↔ Q.Positive := by
  constructor
  · intro h e he
    rcases lt_or_gt_of_ne (hQ e he) with h1 | h1
    · exact absurd (show e ∈ Q.negEdges from ⟨he, h1⟩) (by rw [h]; exact notMem_empty e)
    · exact h1
  · intro h
    ext e
    simp only [negEdges, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun he => (h e he).le

/-- A sawtooth step removes one negative edge and makes no new one. -/
theorem IsSawtooth.negEdges_update (hs : IsSawtooth Q A B ts D) (hQ : Q.Embedded)
    (hrot : (Q i).IsRotated (A :: B :: l)) (hAB : cross2 A B < 0) :
    negEdges (Function.update Q i (A :: (sawInner A B ts D ++ B :: l))) =
      Q.negEdges \ {(A, B)} := by
  ext e
  simp only [negEdges, mem_ofPred_eq, hs.edges_update hQ hrot hAB, mem_union, mem_sdiff,
    mem_singleton_iff]
  constructor
  · rintro ⟨he | he, hneg⟩
    · exact absurd (hs.teethFree.pos_of_mem_toothEdges he) (not_lt.2 hneg.le)
    · exact ⟨⟨he.1, hneg⟩, he.2⟩
  · rintro ⟨⟨he, hneg⟩, hne⟩
    exact ⟨Or.inr ⟨he, hne⟩, hneg⟩

/-- A sawtooth on an edge of a link is a sawtooth for every link with the same point set. -/
theorem IsSawtooth.congr_carrier {Q' : PolyLink n} (hs : IsSawtooth Q A B ts D)
    (h : Q'.carrier = Q.carrier) : IsSawtooth Q' A B ts D :=
  ⟨hs.sorted, hs.mem_Ioo, hs.pos, by rw [h]; exact hs.free, hs.disjoint⟩

end Step

/-- A sawtooth step keeps a link embedded. -/
theorem SawStep.embedded {Q Q' : PolyLink n} (h : Q.SawStep Q') (hQ : Q.Embedded) :
    Q'.Embedded := by
  obtain ⟨i, A, B, l, ts, D, hrot, hAB, hs, rfl⟩ := h
  exact hs.embedded_update hQ hrot hAB

/-- A sawtooth step removes one negative edge. -/
theorem SawStep.ncard_negEdges {Q Q' : PolyLink n} (h : Q.SawStep Q') (hQ : Q.Embedded) :
    Q'.negEdges.ncard + 1 = Q.negEdges.ncard := by
  obtain ⟨i, A, B, l, ts, D, hrot, hAB, hs, rfl⟩ := h
  rw [hs.negEdges_update hQ hrot hAB]
  exact ncard_sdiff_singleton_add_one ⟨mem_edges_of_isRotated hrot, hAB⟩ Q.finite_negEdges

/-- A sawtooth step keeps a link in general position with respect to the axis. -/
theorem SawStep.axisGeneric {Q Q' : PolyLink n} (h : Q.SawStep Q') (hQ : Q.Embedded)
    (hg : Q.AxisGeneric) : Q'.AxisGeneric := by
  obtain ⟨i, A, B, l, ts, D, hrot, hAB, hs, rfl⟩ := h
  intro e he
  rw [hs.edges_update hQ hrot hAB] at he
  rcases he with he | he
  · exact (hs.teethFree.pos_of_mem_toothEdges he).ne'
  · exact hg e he.1

/-- Sawtooth steps keep a link embedded. -/
theorem embedded_of_reflTransGen_sawStep {Q R : PolyLink n}
    (h : Relation.ReflTransGen SawStep Q R) (hQ : Q.Embedded) : R.Embedded := by
  induction h with
  | refl => exact hQ
  | tail _ hstep ih => exact hstep.embedded ih

/-- A resolution of an embedded link is embedded. -/
theorem Resolves.embedded {Q R : PolyLink n} (h : Q.Resolves R) (hQ : Q.Embedded) : R.Embedded :=
  embedded_of_reflTransGen_sawStep h.1 hQ

/-- A sawtooth step on a link can be done on every rotated link, with a rotated result. -/
theorem Rot.sawStep {Q Q₀ Q' : PolyLink n} (h : Q.Rot Q₀) (hs : Q.SawStep Q') :
    ∃ Q₀', Q₀.SawStep Q₀' ∧ Q'.Rot Q₀' := by
  obtain ⟨i, A, B, l, ts, D, hrot, hAB, hs, rfl⟩ := hs
  exact ⟨_, ⟨i, A, B, l, ts, D, h.isRotated hrot, hAB, hs.congr_carrier h.carrier_eq.symm, rfl⟩,
    h.update i _⟩

/-- Sawtooth steps on a link can be done on every rotated link, with a rotated result. -/
theorem Rot.reflTransGen_sawStep {Q Q₀ R : PolyLink n} (h : Q.Rot Q₀)
    (hr : Relation.ReflTransGen SawStep Q R) :
    ∃ R₀, Relation.ReflTransGen SawStep Q₀ R₀ ∧ R.Rot R₀ := by
  induction hr with
  | refl => exact ⟨Q₀, Relation.ReflTransGen.refl, h⟩
  | tail _ hstep ih =>
    obtain ⟨R₁, h1, h2⟩ := ih
    obtain ⟨R₂, h3, h4⟩ := h2.sawStep hstep
    exact ⟨R₂, h1.tail h3, h4⟩

/-- A resolution of a link gives a rotated resolution of every rotated link. -/
theorem Rot.resolves {Q Q₀ R : PolyLink n} (h : Q.Rot Q₀) (hr : Q.Resolves R) :
    ∃ R₀, Q₀.Resolves R₀ ∧ R.Rot R₀ := by
  obtain ⟨R₀, h1, h2⟩ := h.reflTransGen_sawStep hr.1
  exact ⟨R₀, ⟨h1, h2.positive hr.2⟩, h2⟩

/-! ### Rotations from edges, and sawtooth steps on different edges -/

open Classical in
/-- The edges of a closed polygon without repeated vertices are the pairs of a vertex and its
successor. -/
theorem mem_edgeList_iff_formPerm {L : List R3} (hL : L.Nodup) {x y : R3} :
    (x, y) ∈ edgeList L ↔ x ∈ L ∧ L.formPerm x = y := by
  unfold edgeList
  constructor
  · intro h
    obtain ⟨k, hk, hk'⟩ := List.mem_iff_getElem.1 h
    simp only [List.getElem_zip, Prod.mk.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    have hk'' : k < L.length := by simpa using hk
    refine ⟨List.getElem_mem _, ?_⟩
    rw [List.formPerm_apply_getElem _ hL, List.getElem_rotate]
  · rintro ⟨hx, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    rw [List.formPerm_apply_getElem _ hL]
    refine List.mem_iff_getElem.2 ⟨k, by simpa using hk, ?_⟩
    simp [List.getElem_rotate]

open Classical in
/-- Two embedded links with the same edges, whose components with the same index have a common
vertex, have the same components up to rotation of the vertex lists. -/
theorem rot_of_edges {Q Q' : PolyLink n} (hQ : Q.Embedded) (hQ' : Q'.Embedded)
    (he : Q.edges = Q'.edges) (hv : ∀ i, ∃ v, v ∈ Q i ∧ v ∈ Q' i) : Q.Rot Q' := by
  -- the common vertices of two components are closed under the successor map
  have key : ∀ {P P' : PolyLink n}, P.Embedded → P'.Embedded → P.edges = P'.edges →
      ∀ i x, x ∈ P i → x ∈ P' i →
        (P i).formPerm x ∈ P' i ∧ (P' i).formPerm x = (P i).formPerm x := by
    intro P P' hP hP' hee i x hx hx'
    have h1 : (x, (P i).formPerm x) ∈ P.edges :=
      ⟨i, (mem_edgeList_iff_formPerm (hP.nodup i)).2 ⟨hx, rfl⟩⟩
    rw [hee] at h1
    obtain ⟨k, hk⟩ := h1
    have hki : k = i := by
      by_contra hne
      exact hP'.disjoint k i hne x (fst_mem_of_mem_edgeList hk) hx'
    subst hki
    exact ⟨snd_mem_of_mem_edgeList hk, ((mem_edgeList_iff_formPerm (hP'.nodup k)).1 hk).2⟩
  have sub : ∀ {P P' : PolyLink n}, P.Embedded → P'.Embedded → P.edges = P'.edges →
      ∀ i v, v ∈ P i → v ∈ P' i → ∀ y ∈ P i, y ∈ P' i := by
    intro P P' hP hP' hee i v hv hv' y hy
    have hpow : ∀ m : ℕ, ((P i).formPerm ^ m) v ∈ P i ∧ ((P i).formPerm ^ m) v ∈ P' i := by
      intro m
      induction m with
      | zero => exact ⟨hv, hv'⟩
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ⟨List.formPerm_apply_mem_of_mem ih.1, (key hP hP' hee i _ ih.1 ih.2).1⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hv
    obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.1 hy
    have h2 := (hpow (b + (P i).length - a)).2
    rw [List.formPerm_pow_apply_getElem _ (hP.nodup i)] at h2
    have h3 : (a + (b + (P i).length - a)) % (P i).length = b := by
      have : a + (b + (P i).length - a) = b + (P i).length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    simpa [h3] using h2
  intro i
  obtain ⟨v, hvQ, hvQ'⟩ := hv i
  have hsub : ∀ y, y ∈ Q i ↔ y ∈ Q' i := fun y =>
    ⟨sub hQ hQ' he i v hvQ hvQ' y, sub hQ' hQ he.symm i v hvQ' hvQ y⟩
  have hperm : (Q i).formPerm = (Q' i).formPerm := by
    refine Equiv.ext fun x => ?_
    by_cases hx : x ∈ Q i
    · exact (key hQ hQ' he i x hx ((hsub x).1 hx)).2.symm
    · rw [List.formPerm_apply_of_notMem hx,
        List.formPerm_apply_of_notMem (fun h => hx ((hsub x).2 h))]
  have h3 := hQ.three_le i
  have h3' := hQ'.three_le i
  have hn := hQ.nodup i
  have hn' := hQ'.nodup i
  match hm : Q i, hm' : Q' i, h3, h3' with
  | x :: y :: l, x' :: y' :: l', _, _ =>
    rw [hm] at hn hperm
    rw [hm'] at hn' hperm
    exact (List.formPerm_ext_iff hn hn').1 hperm

/-- In an embedded link, a vertex determines its component and the rotation of the vertex list
of the component that starts at it. -/
theorem Embedded.eq_of_isRotated_cons {Q : PolyLink n} (hQ : Q.Embedded) {i i' : Fin n} {A : R3}
    {l l' : List R3} (h : (Q i).IsRotated (A :: l)) (h' : (Q i').IsRotated (A :: l')) :
    i = i' ∧ l = l' := by
  have hi : i = i' := by
    by_contra hne
    exact hQ.disjoint i i' hne A (h.mem_iff.2 (by simp)) (h'.mem_iff.2 (by simp))
  subst hi
  refine ⟨rfl, ?_⟩
  have hn : (A :: l).Nodup := h.nodup_iff.1 (hQ.nodup i)
  obtain ⟨k, hk⟩ := h.symm.trans h'
  have h0 : (A :: l)[k % (A :: l).length]'(Nat.mod_lt _ (by simp)) = (A :: l)[0] := by
    have h1 : ((A :: l).rotate k)[0]'(by simp) = (A :: l')[0] := by simp [hk]
    rw [List.getElem_rotate] at h1
    simpa using h1
  have h2 : k % (A :: l).length = 0 := (List.Nodup.getElem_inj_iff hn).1 h0
  rw [← List.rotate_mod, h2, List.rotate_zero] at hk
  simpa using hk

section Commute

variable {Q : PolyLink n} {i : Fin n} {A B : R3} {l : List R3} {ts : List (R3 × ℝ)} {D : R3}

/-- Putting new vertices in between the end points of an edge keeps all vertices. -/
theorem mem_update_mid (hrot : (Q i).IsRotated (A :: B :: l)) (mid : List R3) {k : Fin n}
    {v : R3} (hv : v ∈ Q k) : v ∈ Function.update Q i (A :: (mid ++ B :: l)) k := by
  by_cases hk : k = i
  · subst hk
    rw [Function.update_self]
    have := hrot.mem_iff.1 hv
    simp only [List.mem_cons, List.mem_append] at this ⊢
    tauto
  · rwa [Function.update_of_ne hk]

/-- The base points of the teeth of a sawtooth that starts at a point of the edge: each tooth
stands on a part of the edge, with increasing parameters. -/
theorem exists_lineMap_of_mem_sawTeeth (A B D : R3) :
    ∀ (ts : List (R3 × ℝ)) (t₀ : ℝ), (∀ p ∈ ts, t₀ < p.2) → (∀ p ∈ ts, p.2 < 1) → t₀ < 1 →
      (ts.map Prod.snd).Pairwise (· < ·) →
      ∀ T ∈ sawTeeth A B (AffineMap.lineMap A B t₀) ts D, ∃ s t : ℝ, t₀ ≤ s ∧ s < t ∧ t ≤ 1 ∧
        T.1 = AffineMap.lineMap A B s ∧ T.2.2 = AffineMap.lineMap A B t := by
  intro ts
  induction ts with
  | nil =>
    intro t₀ _ _ h0 _ T hT
    simp only [sawTeeth, List.mem_singleton] at hT
    subst hT
    exact ⟨t₀, 1, le_rfl, h0, le_rfl, rfl, by simp⟩
  | cons p ts ih =>
    intro t₀ h1 h2 h0 hsort T hT
    simp only [sawTeeth, List.mem_cons] at hT
    rcases hT with rfl | hT
    · exact ⟨t₀, p.2, le_rfl, h1 p (by simp), (h2 p (by simp)).le, rfl, rfl⟩
    · simp only [List.map_cons, List.pairwise_cons, List.mem_map, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂] at hsort
      obtain ⟨s, t, hs, hst, ht, e1, e2⟩ := ih p.2 (fun q hq => hsort.1 q hq)
        (fun q hq => h2 q (by simp [hq])) (h2 p (by simp)) hsort.2 T hT
      exact ⟨s, t, (h1 p (by simp)).le.trans hs, hst, ht, e1, e2⟩

/-- Every tooth of a sawtooth stands on a part of the edge, with increasing parameters. -/
theorem IsSawtooth.exists_lineMap (hs : IsSawtooth Q A B ts D) {T : R3 × R3 × R3}
    (hT : T ∈ sawTeeth A B A ts D) : ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧
      T.1 = AffineMap.lineMap A B s ∧ T.2.2 = AffineMap.lineMap A B t := by
  have h := exists_lineMap_of_mem_sawTeeth A B D ts 0 (fun p hp => (hs.mem_Ioo p hp).1)
    (fun p hp => (hs.mem_Ioo p hp).2) one_pos hs.sorted T (by simpa using hT)
  exact h

/-- The base of every tooth of a sawtooth on a negative edge lies on the edge and is negative. -/
theorem IsSawtooth.base_mem (hs : IsSawtooth Q A B ts D) (hAB : cross2 A B < 0)
    {T : R3 × R3 × R3} (hT : T ∈ sawTeeth A B A ts D) :
    T.1 ∈ segment ℝ A B ∧ T.2.2 ∈ segment ℝ A B ∧ cross2 T.1 T.2.2 < 0 := by
  obtain ⟨s, t, hs0, hst, ht1, e1, e2⟩ := hs.exists_lineMap hT
  have hmem : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → AffineMap.lineMap A B r ∈ segment ℝ A B := by
    intro r h0 h1
    rw [segment_eq_image_lineMap]
    exact ⟨r, ⟨h0, h1⟩, rfl⟩
  refine ⟨e1 ▸ hmem s hs0 (hst.le.trans ht1), e2 ▸ hmem t (hs0.trans hst.le) ht1, ?_⟩
  rw [e1, e2, cross2_lineMap_right A B t (by linarith)]
  exact mul_neg_of_pos_of_neg (by linarith) hAB

/-- A sawtooth on an edge of a link is a sawtooth of the link after a sawtooth step on another
edge, when its triangles meet the upper edges of the teeth of the step only in their own
bases. -/
theorem IsSawtooth.update (hs : IsSawtooth Q A B ts D) (hQ : Q.Embedded)
    (hrot : (Q i).IsRotated (A :: B :: l)) (hAB : cross2 A B < 0) {A' B' : R3}
    {ts' : List (R3 × ℝ)} {D' : R3} (hs' : IsSawtooth Q A' B' ts' D')
    (h : ∀ U ∈ sawTeeth A' B' A' ts' D', ∀ T ∈ sawTeeth A B A ts D,
      ∀ x ∈ triangle U.1 U.2.2 U.2.1, x ∈ segment ℝ T.1 T.2.1 ∨ x ∈ segment ℝ T.2.1 T.2.2 →
        x ∈ segment ℝ U.1 U.2.2) :
    IsSawtooth (Function.update Q i (A :: (sawInner A B ts D ++ B :: l))) A' B' ts' D' :=
  ⟨hs'.sorted, hs'.mem_Ioo, hs'.pos, fun U hU x hx hxc => by
    rcases hs.carrier_update_subset hQ hrot hAB hxc with h0 | ⟨T, hT, hT'⟩
    · exact hs'.free U hU x hx h0
    · exact h U hU T hT x hx hT', hs'.disjoint⟩

/-- A sawtooth on a negative edge of an embedded link gives a sawtooth step; the step keeps all
vertices and replaces the edge by the upper edges of the teeth. -/
theorem IsSawtooth.exists_sawStep (hs : IsSawtooth Q A B ts D) (hQ : Q.Embedded)
    (he : (A, B) ∈ Q.edges) (hAB : cross2 A B < 0) :
    ∃ P, Q.SawStep P ∧ P.edges = toothEdges (sawTeeth A B A ts D) ∪ (Q.edges \ {(A, B)}) ∧
      ∀ k, ∀ v ∈ Q k, v ∈ P k := by
  obtain ⟨i, l, hrot⟩ := hQ.exists_isRotated he
  exact ⟨_, ⟨i, A, B, l, ts, D, hrot, hAB, hs, rfl⟩, hs.edges_update hQ hrot hAB,
    fun k v hv => mem_update_mid hrot _ hv⟩

/-- **Sawtooth steps on different edges commute.**  Two sawteeth on different negative edges of
an embedded link, such that the triangles of each meet the upper edges of the other only in
points of their own bases, can be put in in either order, and the two results differ by a
rotation of the vertex lists. -/
theorem IsSawtooth.sawStep_comm (hs : IsSawtooth Q A B ts D) (hQ : Q.Embedded)
    (hrot : (Q i).IsRotated (A :: B :: l)) (hAB : cross2 A B < 0) {j : Fin n} {A' B' : R3}
    {l' : List R3} {ts' : List (R3 × ℝ)} {D' : R3} (hs' : IsSawtooth Q A' B' ts' D')
    (hrot' : (Q j).IsRotated (A' :: B' :: l')) (hAB' : cross2 A' B' < 0)
    (hne : (A, B) ≠ (A', B'))
    (h1 : ∀ T ∈ sawTeeth A B A ts D, ∀ U ∈ sawTeeth A' B' A' ts' D',
      ∀ x ∈ triangle T.1 T.2.2 T.2.1, x ∈ segment ℝ U.1 U.2.1 ∨ x ∈ segment ℝ U.2.1 U.2.2 →
        x ∈ segment ℝ T.1 T.2.2)
    (h2 : ∀ T ∈ sawTeeth A B A ts D, ∀ U ∈ sawTeeth A' B' A' ts' D',
      ∀ x ∈ triangle U.1 U.2.2 U.2.1, x ∈ segment ℝ T.1 T.2.1 ∨ x ∈ segment ℝ T.2.1 T.2.2 →
        x ∈ segment ℝ U.1 U.2.2) :
    ∃ P P', SawStep (Function.update Q i (A :: (sawInner A B ts D ++ B :: l))) P ∧
      SawStep (Function.update Q j (A' :: (sawInner A' B' ts' D' ++ B' :: l'))) P' ∧
      P.Rot P' := by
  have hQ₁ := hs.embedded_update hQ hrot hAB
  have hQ₂ := hs'.embedded_update hQ hrot' hAB'
  have he₁ := hs.edges_update hQ hrot hAB
  have he₂ := hs'.edges_update hQ hrot' hAB'
  have hs₁ : IsSawtooth (Function.update Q i (A :: (sawInner A B ts D ++ B :: l))) A' B' ts' D' :=
    hs.update hQ hrot hAB hs' fun U hU T hT => h2 T hT U hU
  have hs₂ : IsSawtooth (Function.update Q j (A' :: (sawInner A' B' ts' D' ++ B' :: l'))) A B
      ts D :=
    hs'.update hQ hrot' hAB' hs fun T hT U hU => h1 T hT U hU
  obtain ⟨P, hP, hPe, hPv⟩ := hs₁.exists_sawStep hQ₁
    (by rw [he₁]; exact Or.inr ⟨mem_edges_of_isRotated hrot', fun h => hne h.symm⟩) hAB'
  obtain ⟨P', hP', hPe', hPv'⟩ := hs₂.exists_sawStep hQ₂
    (by rw [he₂]; exact Or.inr ⟨mem_edges_of_isRotated hrot, hne⟩) hAB
  refine ⟨P, P', hP, hP', rot_of_edges (hP.embedded hQ₁) (hP'.embedded hQ₂) ?_ fun k => ?_⟩
  · rw [hPe, hPe', he₁, he₂]
    have hn : ∀ e ∈ toothEdges (sawTeeth A B A ts D), e ≠ (A', B') := by
      rintro e he rfl
      exact absurd (hs.teethFree.pos_of_mem_toothEdges he) (not_lt.2 hAB'.le)
    have hn' : ∀ e ∈ toothEdges (sawTeeth A' B' A' ts' D'), e ≠ (A, B) := by
      rintro e he rfl
      exact absurd (hs'.teethFree.pos_of_mem_toothEdges he) (not_lt.2 hAB.le)
    ext e
    have := hn e
    have := hn' e
    simp only [mem_union, mem_sdiff, mem_singleton_iff]
    tauto
  · have h3 := hQ.three_le k
    match hm : Q k, h3 with
    | v :: _, _ =>
      have hv : v ∈ Q k := by rw [hm]; simp
      exact ⟨v, hPv k v (mem_update_mid hrot _ hv), hPv' k v (mem_update_mid hrot' _ hv)⟩

end Commute

end PolyLink
