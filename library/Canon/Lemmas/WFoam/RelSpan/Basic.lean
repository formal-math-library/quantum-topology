import Canon.Lemmas.WFoam.ArrowCoproductRel
import Canon.Lemmas.WFoam.ArrowCapWen

/-!
# The span of the relations of arrow diagrams: generators

The relations of arrow diagrams on foam skeleta (`WFoamB.ArrowRel`) as elements of their linear
span, one lemma for each form of relation, and the principle that a property holds for every
relation as soon as it holds for each form (`WFoamB.ArrowSpace.forall_mem_arrowRel`). Two
valid diagrams that differ by cancelling neighbouring wens anywhere differ by an element of the
span (`WFoamB.ArrowSpace.single_sub_single_mem_span_of_cancelWens_eq`).

The unzip of arrow diagrams is cut into three partial operations, each made total by
returning the diagram unchanged where it does not apply: the unzip of an edge between two
vertices (`WFoamB.ArrowOp.edgeTerms`), of a capped edge that starts at the vertex
(`WFoamB.ArrowOp.discTerms`) and of a capped edge that stops at the vertex
(`WFoamB.ArrowOp.revDiscTerms`).
-/

namespace WFoamB

open Diagram

namespace ArrowOp

/-- The unzip of the edge from the stem of the vertex `v` to the stem of the vertex `v'`, on an
arrow diagram in which this edge can be unzipped: the sum over all ways to move each arrow end
on the edge to one of its two copies. Otherwise the diagram is returned unchanged. -/
def edgeTerms (v v' : ℕ) (d : Diagram Unit) : List (ℤ × Diagram Unit) :=
  match d.strandFrom (End.leg v 0) with
  | some s =>
    if s.2.2 = End.leg v' 0 ∧ EdgeUnzippable v v' d then
      (splitWord s.2.1).map fun p => (1, edgeUnzipWith v v' p.fst p.snd d)
    else [(1, d)]
  | none => [(1, d)]

/-- The unzip of the capped edge from the stem of the vertex `v` to the cap `c`, on an arrow
diagram in which this edge can be unzipped: the sum over all ways to move each arrow end on
the edge to one of its two copies. Otherwise the diagram is returned unchanged. -/
def discTerms (v c : ℕ) (d : Diagram Unit) : List (ℤ × Diagram Unit) :=
  match d.strandFrom (End.leg v 0) with
  | some s =>
    if s.2.2 = End.cap c ∧ DiscUnzippable v c d then
      (splitWord s.2.1).map fun p => (1, discUnzipWith v c p.fst p.snd d)
    else [(1, d)]
  | none => [(1, d)]

/-- The three edges at the vertex `v` reversed, without signs. -/
def switchLegs (v : ℕ) (d : Diagram Unit) : Diagram Unit :=
  ((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id (End.leg v 2)

/-- The unzip of the capped edge from the cap `c` to the stem of the vertex `v`, on an arrow
diagram in which no edge starts at the stem of `v` and the edge can be unzipped once the three
edges at `v` are reversed: the three edges are reversed, the edge is unzipped and the two
capped edges are reversed back. Otherwise the diagram is returned unchanged. -/
def revDiscTerms (v c : ℕ) (d : Diagram Unit) : List (ℤ × Diagram Unit) :=
  match d.strandFrom (End.leg v 0), d.strandInto (End.leg v 0) with
  | none, some s =>
    if s.1 = End.cap c ∧ DiscUnzippable v c (switchLegs v d) then
      (unzipFrom v (switchLegs v d)).map
        fun t => (t.1, (t.2.switch id (End.cap c)).switch id (End.cap d.caps))
    else [(1, d)]
  | _, _ => [(1, d)]

end ArrowOp

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- An operation on arrow diagrams, given by its signed terms, on formal combinations of arrow
diagrams: a valid diagram is sent to the signed sum of its terms, when these are valid, and to
itself otherwise; a diagram that is not valid is sent to zero. -/
noncomputable def opLin (T : Diagram Unit → List (ℤ × Diagram Unit)) :
    (Diagram Unit →₀ K) →ₗ[K] (Diagram Unit →₀ K) :=
  Finsupp.linearCombination K fun d => ArrowRel.formalSum K (guard d (T d))

/-- The auxiliary operations on formal combinations are the operations given by their terms. -/
theorem auxLin_eq_opLin (i : (End ⊕ End ⊕ End) ⊕ Unit) : auxLin K i = opLin K (ArrowOp.aux i) :=
  rfl

/-- An operation given by its terms, on a diagram with a coefficient. -/
theorem opLin_single (T : Diagram Unit → List (ℤ × Diagram Unit)) (d : Diagram Unit) (c : K) :
    opLin K T (Finsupp.single d c) = c • ArrowRel.formalSum K (guard d (T d)) := by
  unfold opLin
  rw [Finsupp.linearCombination_single]

/-- Two operations given by terms that agree on the valid diagrams of the support of a
combination agree on it. -/
theorem opLin_congr {T T' : Diagram Unit → List (ℤ × Diagram Unit)} {x : Diagram Unit →₀ K}
    (h : ∀ d ∈ x.support, d.Valid → T d = T' d) : opLin K T x = opLin K T' x := by
  unfold opLin
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun d hd => ?_
  by_cases hv : d.Valid
  · rw [h d hd hv]
  · unfold guard
    rw [if_neg hv, if_neg hv]

/-! ### The relations as elements of their span -/

/-- A linear map that sends every relation into the span of the relations preserves the
span. -/
theorem map_mem_span_arrowRel {f : (Diagram Unit →₀ K) →ₗ[K] (Diagram Unit →₀ K)}
    (h : ∀ r ∈ ArrowRel K o, f r ∈ Submodule.span K (ArrowRel K o)) {x : Diagram Unit →₀ K}
    (hx : x ∈ Submodule.span K (ArrowRel K o)) : f x ∈ Submodule.span K (ArrowRel K o) := by
  have h' : Submodule.span K (ArrowRel K o) ≤ (Submodule.span K (ArrowRel K o)).comap f :=
    Submodule.span_le.2 fun r hr => h r hr
  exact h' hx

/-- Two valid diagrams that are equal as diagrams on a skeleton differ by an element of the
span of the relations. -/
theorem single_sub_single_mem_span_of_same {d d' : Diagram Unit} (hd : d.Valid) (hd' : d'.Valid)
    (h : Same d d') :
    Finsupp.single d (1 : K) - Finsupp.single d' 1 ∈ Submodule.span K (ArrowRel K o) :=
  Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    ⟨d, d', hd, hd', Or.inl h, rfl⟩))))))

/-- A valid diagram and a valid diagram obtained from it by renumbering its arrows differ by an
element of the span of the relations. -/
theorem single_sub_single_mem_span_of_rename {d : Diagram Unit} (hd : d.Valid) (σ : ℕ → ℕ)
    (hd' : (d.mapMarks (Mark.map σ)).Valid) :
    Finsupp.single d (1 : K) - Finsupp.single (d.mapMarks (Mark.map σ)) 1 ∈
      Submodule.span K (ArrowRel K o) :=
  Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    ⟨d, _, hd, hd', Or.inr ⟨σ, rfl⟩, rfl⟩))))))

/-- The relation TC lies in the span of the relations. -/
theorem formalSum_tcTerms_mem_span {d : Diagram Unit} {a b : ℕ} (hd : d.Valid)
    (ha : a < d.chords.length) (hb : b < d.chords.length) (hab : a ≠ b) :
    ArrowRel.formalSum K (ArrowRel.tcTerms d a b) ∈ Submodule.span K (ArrowRel K o) :=
  Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
    ⟨d, a, b, hd, Finset.mem_range.2 ha, Finset.mem_range.2 hb, hab, Or.inl rfl⟩))))))

/-- The relation 4T lies in the span of the relations. -/
theorem formalSum_fourTTerms_mem_span {d : Diagram Unit} {a b : ℕ} (hd : d.Valid)
    (ha : a < d.chords.length) (hb : b < d.chords.length) (hab : a ≠ b) :
    ArrowRel.formalSum K (ArrowRel.fourTTerms d a b) ∈ Submodule.span K (ArrowRel K o) :=
  Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
    ⟨d, a, b, hd, Finset.mem_range.2 ha, Finset.mem_range.2 hb, hab, Or.inr rfl⟩))))))

/-- The relation RI lies in the span of the relations. -/
theorem formalSum_riTerms_mem_span {d : Diagram Unit} {a : ℕ} (hd : d.Valid)
    (ha : a < d.chords.length) :
    ArrowRel.formalSum K (ArrowRel.riTerms d a) ∈ Submodule.span K (ArrowRel K o) :=
  Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
    ⟨rfl, d, a, hd, Finset.mem_range.2 ha, rfl⟩)))))

/-- The relation VI lies in the span of the relations. -/
theorem formalSum_viTerms_mem_span {d : Diagram Unit} {v : ℕ} {m : Mark} (hd : d.Valid)
    (hv : v < d.vertices.length) (hm : m ∈ d.marks) (hw : m ≠ Mark.wen) :
    ArrowRel.formalSum K (ArrowRel.viTerms d v m) ∈ Submodule.span K (ArrowRel K o) :=
  Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inr
    ⟨d, v, m, hd, Finset.mem_range.2 hv, hm, hw, rfl⟩))))

/-- The relation CP lies in the span of the relations. -/
theorem single_cpTerm_mem_span {d : Diagram Unit} {k a : ℕ} (hd : d.Valid) (hk : k < d.caps)
    (ha : a < d.chords.length) :
    Finsupp.single (ArrowRel.cpTerm d k a) (1 : K) ∈ Submodule.span K (ArrowRel K o) :=
  Submodule.subset_span (Or.inl (Or.inl (Or.inr
    ⟨d, k, a, hd, Finset.mem_range.2 hk, Finset.mem_range.2 ha, rfl⟩)))

/-- Two valid diagrams that differ by a wen relation that keeps the sign differ by an element
of the span of the relations on skeleta with wens. -/
theorem single_sub_single_mem_span_of_mem_wenMoves {d d' : Diagram Unit} (hd : d.Valid)
    (hd' : d'.Valid) (h : d' ∈ ArrowRel.wenMoves d) :
    Finsupp.single d (1 : K) - Finsupp.single d' 1 ∈ Submodule.span K (ArrowRel K false) :=
  Submodule.subset_span (Or.inl (Or.inr ⟨rfl, d, d', hd, hd', h, rfl⟩))

/-- Two diagrams that differ by the relation FR for a tail add up to an element of the span of
the relations on skeleta with wens. -/
theorem single_add_single_mem_span_of_mem_wenTailMoves {d d' : Diagram Unit} (hd : d.Valid)
    (h : d' ∈ ArrowRel.wenTailMoves d) :
    Finsupp.single d (1 : K) + Finsupp.single d' 1 ∈ Submodule.span K (ArrowRel K false) :=
  Submodule.subset_span (Or.inr ⟨rfl, d, d', hd, h, rfl⟩)

/-! ### Every relation is of one of the forms -/

/-- A property of formal combinations of arrow diagrams holds for every relation as soon as it
holds for each form of relation: equal diagrams, renumbering, TC, 4T, RI, VI, CP and, on
skeleta with wens, FR for a head, W², CW, TV and FR for a tail. -/
theorem forall_mem_arrowRel {P : (Diagram Unit →₀ K) → Prop}
    (same : ∀ d d' : Diagram Unit, d.Valid → d'.Valid → Same d d' →
      P (Finsupp.single d 1 - Finsupp.single d' 1))
    (rename : ∀ (d : Diagram Unit) (σ : ℕ → ℕ), d.Valid → (d.mapMarks (Mark.map σ)).Valid →
      P (Finsupp.single d 1 - Finsupp.single (d.mapMarks (Mark.map σ)) 1))
    (tc : ∀ (d : Diagram Unit) (a b : ℕ), d.Valid → a < d.chords.length →
      b < d.chords.length → a ≠ b → P (ArrowRel.formalSum K (ArrowRel.tcTerms d a b)))
    (fourT : ∀ (d : Diagram Unit) (a b : ℕ), d.Valid → a < d.chords.length →
      b < d.chords.length → a ≠ b → P (ArrowRel.formalSum K (ArrowRel.fourTTerms d a b)))
    (ri : ∀ (d : Diagram Unit) (a : ℕ), d.Valid → a < d.chords.length →
      P (ArrowRel.formalSum K (ArrowRel.riTerms d a)))
    (vi : ∀ (d : Diagram Unit) (v : ℕ) (m : Mark), d.Valid → v < d.vertices.length →
      m ∈ d.marks → m ≠ Mark.wen → P (ArrowRel.formalSum K (ArrowRel.viTerms d v m)))
    (cp : ∀ (d : Diagram Unit) (k a : ℕ), d.Valid → k < d.caps → a < d.chords.length →
      P (Finsupp.single (ArrowRel.cpTerm d k a) 1))
    (frHead : o = false → ∀ (d : Diagram Unit) (c : ℕ), d.Valid → c < d.chords.length →
      (d.mapWords (swapAdj Mark.wen (Mark.under c))).Valid →
      P (Finsupp.single d 1 - Finsupp.single (d.mapWords (swapAdj Mark.wen (Mark.under c))) 1))
    (w2 : o = false → ∀ d : Diagram Unit, d.Valid → (d.mapWords dropWens).Valid →
      P (Finsupp.single d 1 - Finsupp.single (d.mapWords dropWens) 1))
    (cw : o = false → ∀ (d : Diagram Unit) (k : ℕ), d.Valid → k < d.caps →
      NextTo Mark.wen (End.cap k) d → (dropAt (End.cap k) d).Valid →
      P (Finsupp.single d 1 - Finsupp.single (dropAt (End.cap k) d) 1))
    (tv : o = false → ∀ (d : Diagram Unit) (v : ℕ), d.Valid → v < d.vertices.length →
      NextTo Mark.wen (End.leg v 0) d →
      NextTo Mark.wen (End.leg v 1) (dropAt (End.leg v 0) d) →
      NextTo Mark.wen (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)) →
      ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
        (d.vertices.modify v not)).Valid →
      P (Finsupp.single d 1 - Finsupp.single
        ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
          (d.vertices.modify v not)) 1))
    (frTail : o = false → ∀ (d : Diagram Unit) (c : ℕ), d.Valid → c < d.chords.length →
      Before Mark.wen (Mark.over c) d →
      P (Finsupp.single d 1 + Finsupp.single (d.mapWords (swapAdj Mark.wen (Mark.over c))) 1))
    {r : Diagram Unit →₀ K} (hr : r ∈ ArrowRel K o) : P r := by
  unfold ArrowRel at hr
  rcases hr with (((((hr | hr) | hr) | hr) | hr) | hr) | hr
  · obtain ⟨d, d', hd, hd', h, rfl⟩ := hr
    rcases h with h | ⟨σ, rfl⟩
    · exact same d d' hd hd' h
    · exact rename d σ hd hd'
  · obtain ⟨d, a, b, hd, ha, hb, hab, h⟩ := hr
    rcases h with rfl | rfl
    · exact tc d a b hd (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
    · exact fourT d a b hd (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
  · obtain ⟨-, d, a, hd, ha, rfl⟩ := hr
    exact ri d a hd (Finset.mem_range.1 ha)
  · obtain ⟨d, v, m, hd, hv, hmem, hm, rfl⟩ := hr
    exact vi d v m hd (Finset.mem_range.1 hv) hmem hm
  · obtain ⟨d, k, a, hd, hk, ha, rfl⟩ := hr
    exact cp d k a hd (Finset.mem_range.1 hk) (Finset.mem_range.1 ha)
  · obtain ⟨ho, d, d', hd, hd', h, rfl⟩ := hr
    unfold ArrowRel.wenMoves at h
    rw [List.mem_append, List.mem_append, List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      exact frHead ho d c hd (List.mem_range.1 hc) hd'
    · rw [List.mem_singleton] at h
      subst h
      exact w2 ho d hd hd'
    · obtain ⟨k, hk, hsome⟩ := List.mem_filterMap.1 h
      by_cases hnext : NextTo Mark.wen (End.cap k) d
      · rw [if_pos hnext] at hsome
        cases hsome
        exact cw ho d k hd (List.mem_range.1 hk) hnext hd'
      · rw [if_neg hnext] at hsome
        cases hsome
    · obtain ⟨v, hv, hsome⟩ := List.mem_filterMap.1 h
      by_cases hnext : NextTo Mark.wen (End.leg v 0) d ∧
          NextTo Mark.wen (End.leg v 1) (dropAt (End.leg v 0) d) ∧
          NextTo Mark.wen (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))
      · rw [if_pos hnext] at hsome
        cases hsome
        exact tv ho d v hd (List.mem_range.1 hv) hnext.1 hnext.2.1 hnext.2.2 hd'
      · rw [if_neg hnext] at hsome
        cases hsome
  · obtain ⟨ho, d, d', hd, h, rfl⟩ := hr
    unfold ArrowRel.wenTailMoves at h
    obtain ⟨c, hc, hsome⟩ := List.mem_filterMap.1 h
    by_cases hb : Before Mark.wen (Mark.over c) d
    · rw [if_pos hb] at hsome
      cases hsome
      exact frTail ho d c hd (List.mem_range.1 hc) hb
    · rw [if_neg hb] at hsome
      cases hsome

/-! ### The wen relations in the span, in the form in which they are used -/

/-- FR for a head: a wen moved past the head of an arrow, in the span of the relations. -/
theorem single_sub_single_swapAdj_under_mem_span {d : Diagram Unit} (hd : d.Valid) {c : ℕ}
    (hc : c < d.chords.length) :
    Finsupp.single d (1 : K) - Finsupp.single (d.mapWords (swapAdj Mark.wen (Mark.under c))) 1 ∈
      Submodule.span K (ArrowRel K false) :=
  single_sub_single_mem_span_of_mem_wenMoves K hd (ArrowFlow.valid_mapWords_swapAdj hd _ _)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩))))

/-- FR for a tail: a wen moved past the tail of an arrow changes the sign, in the span of the
relations. -/
theorem single_add_single_swapAdj_over_mem_span {d : Diagram Unit} (hd : d.Valid) {c : ℕ}
    (hc : c < d.chords.length) (hb : Before Mark.wen (Mark.over c) d) :
    Finsupp.single d (1 : K) + Finsupp.single (d.mapWords (swapAdj Mark.wen (Mark.over c))) 1 ∈
      Submodule.span K (ArrowRel K false) :=
  single_add_single_mem_span_of_mem_wenTailMoves K hd
    (List.mem_filterMap.2 ⟨c, List.mem_range.2 hc, if_pos hb⟩)

/-- W²: the first pair of neighbouring wens removed from every word, in the span of the
relations. -/
theorem single_sub_single_dropWens_mem_span {d : Diagram Unit} (hd : d.Valid) :
    Finsupp.single d (1 : K) - Finsupp.single (d.mapWords dropWens) 1 ∈
      Submodule.span K (ArrowRel K false) :=
  single_sub_single_mem_span_of_mem_wenMoves K hd
    (hd.mapWords fun w => List.Perm.of_eq (filter_dropWens w))
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_singleton.2 rfl))))

/-- CW: a wen next to a cap removed, in the span of the relations. -/
theorem single_sub_single_dropAt_cap_mem_span {d : Diagram Unit} (hd : d.Valid) {k : ℕ}
    (hk : k < d.caps) (h : NextTo Mark.wen (End.cap k) d) (hd' : (dropAt (End.cap k) d).Valid) :
    Finsupp.single d (1 : K) - Finsupp.single (dropAt (End.cap k) d) 1 ∈
      Submodule.span K (ArrowRel K false) :=
  single_sub_single_mem_span_of_mem_wenMoves K hd hd'
    (List.mem_append_left _ (List.mem_append_right _
      (List.mem_filterMap.2 ⟨k, List.mem_range.2 hk, if_pos h⟩)))

/-- TV: three wens around a vertex removed and the type of the vertex changed, in the span of
the relations. -/
theorem single_sub_single_dropAt_legs_mem_span {d : Diagram Unit} (hd : d.Valid) {v : ℕ}
    (hv : v < d.vertices.length) (h0 : NextTo Mark.wen (End.leg v 0) d)
    (h1 : NextTo Mark.wen (End.leg v 1) (dropAt (End.leg v 0) d))
    (h2 : NextTo Mark.wen (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)))
    (hd' : ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
      (d.vertices.modify v not)).Valid) :
    Finsupp.single d (1 : K) - Finsupp.single
      ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
        (d.vertices.modify v not)) 1 ∈ Submodule.span K (ArrowRel K false) :=
  single_sub_single_mem_span_of_mem_wenMoves K hd hd'
    (List.mem_append_right _ (List.mem_filterMap.2 ⟨v, List.mem_range.2 hv, if_pos ⟨h0, h1, h2⟩⟩))

/-! ### Cancelling neighbouring wens anywhere -/

/-- Removing two neighbouring wens again and again from the words of a valid diagram gives a
valid diagram that differs from it by an element of the span of the relations. -/
theorem single_sub_single_iterate_dropWens_mem_span {X : Diagram Unit} (hX : X.Valid) (k : ℕ) :
    (X.mapWords dropWens^[k]).Valid ∧
      Finsupp.single X (1 : K) - Finsupp.single (X.mapWords dropWens^[k]) 1 ∈
        Submodule.span K (ArrowRel K false) := by
  induction k with
  | zero =>
    have e : X.mapWords dropWens^[0] = X := mapWords_eq_self fun w _ => rfl
    rw [e, sub_self]
    exact ⟨hX, Submodule.zero_mem _⟩
  | succ k ih =>
    have e : X.mapWords dropWens^[k + 1] = (X.mapWords dropWens^[k]).mapWords dropWens := by
      rw [mapWords_mapWords, Function.iterate_succ']
    have hv : ((X.mapWords dropWens^[k]).mapWords dropWens).Valid :=
      ih.1.mapWords fun w => List.Perm.of_eq (filter_dropWens w)
    rw [e]
    refine ⟨hv, ?_⟩
    have h := Submodule.add_mem _ ih.2 (single_sub_single_dropWens_mem_span K ih.1)
    rwa [sub_add_sub_cancel] at h

/-- A valid diagram and the diagram with the wens of its words cancelled differ by an element
of the span of the relations. -/
theorem single_sub_single_cancelWens_mem_span {X : Diagram Unit} (hX : X.Valid) :
    (X.mapWords Mark.cancelWens).Valid ∧
      Finsupp.single X (1 : K) - Finsupp.single (X.mapWords Mark.cancelWens) 1 ∈
        Submodule.span K (ArrowRel K false) := by
  have e : X.mapWords Mark.cancelWens = X.mapWords dropWens^[X.marks.length] :=
    mapWords_congr fun w hw =>
      (Mark.iterate_dropWens _ w (List.sublist_flatten_of_mem hw).length_le).symm
  rw [e]
  exact single_sub_single_iterate_dropWens_mem_span K hX _

/-- Two valid diagrams that become equal when the wens of their words are cancelled differ by
an element of the span of the relations. -/
theorem single_sub_single_mem_span_of_cancelWens_eq {d d' : Diagram Unit} (hd : d.Valid)
    (hd' : d'.Valid) (h : d.mapWords Mark.cancelWens = d'.mapWords Mark.cancelWens) :
    Finsupp.single d (1 : K) - Finsupp.single d' 1 ∈ Submodule.span K (ArrowRel K false) := by
  have h1 := (single_sub_single_cancelWens_mem_span K hd).2
  have h2 := (single_sub_single_cancelWens_mem_span K hd').2
  rw [h] at h1
  have h3 := Submodule.sub_mem _ h1 h2
  rwa [sub_sub_sub_cancel_right] at h3

/-- Two valid diagrams that become equal as diagrams on a skeleton when the wens of their words
are cancelled differ by an element of the span of the relations. -/
theorem single_sub_single_mem_span_of_same_cancelWens {d d' : Diagram Unit} (hd : d.Valid)
    (hd' : d'.Valid) (h : Same (d.mapWords Mark.cancelWens) (d'.mapWords Mark.cancelWens)) :
    Finsupp.single d (1 : K) - Finsupp.single d' 1 ∈ Submodule.span K (ArrowRel K false) := by
  obtain ⟨hv, h1⟩ := single_sub_single_cancelWens_mem_span K hd
  obtain ⟨hv', h2⟩ := single_sub_single_cancelWens_mem_span K hd'
  have h3 := Submodule.sub_mem _
    (Submodule.add_mem _ h1 (single_sub_single_mem_span_of_same K false hv hv' h)) h2
  rwa [sub_add_sub_cancel, sub_sub_sub_cancel_right] at h3

end ArrowSpace

end WFoamB
