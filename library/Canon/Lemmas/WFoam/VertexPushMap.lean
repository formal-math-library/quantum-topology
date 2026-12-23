import Canon.Lemmas.WFoam.RelSpan.Basic

/-!
# Arrow ends pushed off the stem of a vertex: the map to two strands

On the skeleton of the vertex at which two edges merge, the vertex invariance relation VI moves
an arrow end from the stem to the two other edges. Here this is made into a linear map
(`WFoamB.VertexPush.pushLin`) from the formal combinations of arrow diagrams to the algebra of
arrow diagrams on two strands: a valid diagram on this skeleton is sent to the sum, over all
the ways to push each arrow end on the stem to the end of the outer edge or of the inner edge,
of the classes of the diagrams on two strands so obtained; every other diagram is sent to zero.

The map vanishes on the relations of arrow diagrams on orientable skeleta, and it sends a
combination of diagrams on two strands placed on the two merging edges to its class
(`WFoamB.ArrowSpace.exists_vertexPush`). So it is a left inverse of the placing of Lemma 4.6 of
Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*: on the vertex there
are no further relations between the arrow diagrams on two strands.

## Main definitions and results

* `WFoamB.VertexPush.pushWord`, `WFoamB.VertexPush.pushSum`: the words on two strands for one
  way to push the ends off the stem, and the sum over all ways.
* `WFoamB.VertexPush.exists_pushSum_move`: the sum after an arrow end is moved next to another
  one, which gives TC, RI and 4T; `WFoamB.VertexPush.pushSum_cons` gives VI and
  `WFoamB.VertexPush.pushSum_map` the renumbering of the arrows.
* `WFoamB.ArrowSpace.exists_vertexPush`: the map and its two properties.
-/

namespace WFoamB

open Diagram

namespace VertexPush

open ArrowWord StrandDiagram

variable {a b c : List (ℕ ⊕ ℕ)} {x x' : ℕ ⊕ ℕ}

/-! ### Words pushed off the stem -/

/-- The words on two strands obtained from the words `a` of the outer edge, `b` of the inner
edge and `c` of the stem of a vertex at which two edges merge: the ends on the stem that
belong to `S` are pushed to the end of the outer edge, the others to the end of the inner
edge, each group in its order. -/
def pushWord (S : Finset (ℕ ⊕ ℕ)) (a b c : List (ℕ ⊕ ℕ)) : Fin 2 → List (ℕ ⊕ ℕ) :=
  ![a ++ c.filter (fun e => decide (e ∈ S)), b ++ c.filter (fun e => decide (e ∉ S))]

/-- The letters of the pushed words are those of the three words. -/
theorem ends_pushWord_perm (S : Finset (ℕ ⊕ ℕ)) (a b c : List (ℕ ⊕ ℕ)) :
    (ends (pushWord S a b c)).Perm (a ++ b ++ c) := by
  have h : ends (pushWord S a b c) = (a ++ c.filter (fun e => decide (e ∈ S))) ++
      ((b ++ c.filter (fun e => decide (e ∉ S))) ++ []) := rfl
  have h2 : (c.filter (fun e => decide (e ∈ S)) ++ c.filter (fun e => decide (e ∉ S))).Perm c := by
    have h3 := List.filter_append_perm (fun e => decide (e ∈ S)) c
    simpa only [decide_not] using h3
  rw [h, List.append_nil]
  refine List.Perm.trans ?_ (List.Perm.append_left (a ++ b) h2)
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]
  ac_rfl

/-- The pushed words of three words that carry the ends of `n` arrows are the words of a
diagram with `n` arrows. -/
theorem isValid_pushWord {n : ℕ}
    (h : (a ++ b ++ c).Perm ((List.range n).flatMap fun k => [Sum.inl k, Sum.inr k]))
    (S : Finset (ℕ ⊕ ℕ)) : degree (pushWord S a b c) = n ∧ IsValid (pushWord S a b c) :=
  isValid_of_perm ((ends_pushWord_perm S a b c).trans h)

/-! ### Moving an end in pushed words -/

/-- The moved end is removed from its place. -/
theorem move_self (x x' : ℕ ⊕ ℕ) (β : Bool) : move x x' β x = [] :=
  if_pos rfl

/-- The end next to which an end is moved is replaced by the two ends. -/
theorem move_target (h : x ≠ x') (β : Bool) :
    move x x' β x' = if β then [x, x'] else [x', x] := by
  unfold move
  rw [if_neg (Ne.symm h), if_pos rfl]

/-- The other ends stay. -/
theorem move_other {e : ℕ ⊕ ℕ} (h1 : e ≠ x) (h2 : e ≠ x') (β : Bool) : move x x' β e = [e] := by
  unfold move
  rw [if_neg h1, if_neg h2]

/-- Moving an end commutes with keeping the ends of a set, when the moved end and the end next
to which it is moved are both kept or both left out. -/
theorem filter_flatMap_move (p : ℕ ⊕ ℕ → Bool) (β : Bool) (w : List (ℕ ⊕ ℕ))
    (h : x' ∈ w → p x = p x') :
    (w.flatMap (move x x' β)).filter p = (w.filter p).flatMap (move x x' β) := by
  induction w with
  | nil => rfl
  | cons e t ih =>
    rw [List.flatMap_cons, List.filter_append, ih fun ht => h (List.mem_cons_of_mem _ ht)]
    by_cases h1 : e = x
    · subst h1
      rw [move_self, List.filter_nil, List.nil_append]
      by_cases hp : p e = true
      · rw [List.filter_cons_of_pos hp, List.flatMap_cons, move_self, List.nil_append]
      · rw [List.filter_cons_of_neg hp]
    · by_cases h2 : e = x'
      · subst h2
        have hxe : p x = p e := h List.mem_cons_self
        rw [move_target (Ne.symm h1)]
        by_cases hp : p e = true
        · rw [List.filter_cons_of_pos hp, List.flatMap_cons, move_target (Ne.symm h1)]
          congr 1
          cases β <;> simp [hp, hxe]
        · rw [List.filter_cons_of_neg hp]
          have : (if β = true then [x, e] else [e, x]).filter p = [] := by
            cases β <;> simp [hp, hxe]
          rw [this, List.nil_append]
      · rw [move_other h1 h2]
        by_cases hp : p e = true
        · rw [List.filter_cons_of_pos hp, List.filter_nil, List.filter_cons_of_pos hp,
            List.flatMap_cons, move_other h1 h2]
        · rw [List.filter_cons_of_neg hp, List.filter_nil, List.filter_cons_of_neg hp,
            List.nil_append]

/-- The pushed words of three words in which an end is moved next to another end are the pushed
words with the same move, when the two ends are pushed to the same edge or the second one is
not on the stem. -/
theorem pushWord_move (S : Finset (ℕ ⊕ ℕ)) (β : Bool) (h : x' ∈ c → (x ∈ S ↔ x' ∈ S))
    (i : Fin 2) :
    pushWord S (a.flatMap (move x x' β)) (b.flatMap (move x x' β)) (c.flatMap (move x x' β)) i =
      (pushWord S a b c i).flatMap (move x x' β) := by
  fin_cases i
  · change a.flatMap _ ++ (c.flatMap _).filter _ = (a ++ c.filter _).flatMap _
    rw [List.flatMap_append, filter_flatMap_move _ β c fun hc => by
      rw [decide_eq_decide]; exact h hc]
  · change b.flatMap _ ++ (c.flatMap _).filter _ = (b ++ c.filter _).flatMap _
    rw [List.flatMap_append, filter_flatMap_move _ β c fun hc => by
      rw [decide_eq_decide]; exact not_congr (h hc)]

/-- The two ways to move an end next to an end that is not in a word give the same word. -/
theorem flatMap_move_congr {w : List (ℕ ⊕ ℕ)} (h : x' ∉ w) (β β' : Bool) :
    w.flatMap (move x x' β) = w.flatMap (move x x' β') := by
  refine List.flatMap_congr fun e he => ?_
  have h2 : e ≠ x' := fun h' => h (h' ▸ he)
  unfold move
  rw [if_neg h2, if_neg h2]

/-- The two ways to move an end next to another end give the same word once the ends of a set
that holds exactly one of the two ends are kept. -/
theorem filter_flatMap_move_congr (p : ℕ ⊕ ℕ → Bool) (h : p x ≠ p x') (w : List (ℕ ⊕ ℕ))
    (β β' : Bool) :
    (w.flatMap (move x x' β)).filter p = (w.flatMap (move x x' β')).filter p := by
  rw [List.filter_flatMap, List.filter_flatMap]
  refine List.flatMap_congr fun e _ => ?_
  by_cases h1 : e = x
  · rw [h1, move_self, move_self]
  · by_cases h2 : e = x'
    · subst h2
      rw [move_target (Ne.symm h1), move_target (Ne.symm h1)]
      by_cases hp : p e = true
      · have hx : p x = false := by
          cases hpx : p x
          · rfl
          · exact absurd (hpx.trans hp.symm) h
        cases β <;> cases β' <;> simp [hp, hx]
      · have hx : p x = true := by
          cases hpx : p x
          · exact absurd (hpx.trans (Bool.not_eq_true _ ▸ hp).symm) h
          · rfl
        cases β <;> cases β' <;> simp [hp, hx]
    · rw [move_other h1 h2, move_other h1 h2]

/-- The pushed words of three words in which an end is moved next to an end on the stem do
not depend on the side on which it is put, when the two ends are pushed to different edges. -/
theorem pushWord_move_congr (hnd : (a ++ b ++ c).Nodup) (hc : x' ∈ c) (S : Finset (ℕ ⊕ ℕ))
    (hS : ¬(x ∈ S ↔ x' ∈ S)) (β β' : Bool) :
    pushWord S (a.flatMap (move x x' β)) (b.flatMap (move x x' β)) (c.flatMap (move x x' β)) =
      pushWord S (a.flatMap (move x x' β')) (b.flatMap (move x x' β'))
        (c.flatMap (move x x' β')) := by
  have hnd' := List.nodup_append.1 hnd
  have ha : x' ∉ a := fun h => hnd'.2.2 x' (List.mem_append_left _ h) x' hc rfl
  have hb : x' ∉ b := fun h => hnd'.2.2 x' (List.mem_append_right _ h) x' hc rfl
  unfold pushWord
  rw [flatMap_move_congr ha β β', flatMap_move_congr hb β β',
    filter_flatMap_move_congr (fun e => decide (e ∈ S)) (fun h => hS (decide_eq_decide.1 h)) c β β',
    filter_flatMap_move_congr (fun e => decide (e ∉ S))
      (fun h => hS (not_iff_not.1 (decide_eq_decide.1 h))) c β β']

/-! ### The sum over the ways to push the ends off the stem -/

variable (K : Type*) [Field K]

/-- The sum, in the algebra of arrow diagrams on two strands, of the diagrams obtained from the
words `a` of the outer edge, `b` of the inner edge and `c` of the stem by pushing each end on
the stem to the end of one of the two other edges, over all the ways to do so. -/
noncomputable def pushSum (a b c : List (ℕ ⊕ ℕ)) : ArrowAlgebra K 2 :=
  ∑ S ∈ c.toFinset.powerset, ArrowAlgebra.of K (ofWord (pushWord S a b c))

variable {K}

/-- The ends of a word in which an end is moved next to another end. -/
theorem mem_flatMap_move (h : x ≠ x') (β : Bool) {w : List (ℕ ⊕ ℕ)} {e : ℕ ⊕ ℕ} :
    e ∈ w.flatMap (move x x' β) ↔ (e = x ∧ x' ∈ w) ∨ (e ≠ x ∧ e ∈ w) := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨y, hy, he⟩
    by_cases h1 : y = x
    · rw [h1, move_self] at he
      exact absurd he List.not_mem_nil
    · by_cases h2 : y = x'
      · subst h2
        rw [move_target h] at he
        have he' : e = x ∨ e = y := by
          cases β <;> simp at he <;> tauto
        rcases he' with rfl | rfl
        · exact Or.inl ⟨rfl, hy⟩
        · exact Or.inr ⟨h1, hy⟩
      · rw [move_other h1 h2, List.mem_singleton] at he
        subst he
        exact Or.inr ⟨h1, hy⟩
  · rintro (⟨rfl, hw⟩ | ⟨h1, hw⟩)
    · refine ⟨x', hw, ?_⟩
      rw [move_target h]
      cases β <;> simp
    · refine ⟨e, hw, ?_⟩
      by_cases h2 : e = x'
      · subst h2
        rw [move_target h]
        cases β <;> simp
      · rw [move_other h1 h2]
        exact List.mem_singleton_self e

/-- The set of ends of the stem after an end is moved next to an end on the stem. -/
theorem toFinset_flatMap_move_of_mem (h : x ≠ x') (hc : x' ∈ c) (β : Bool) :
    (c.flatMap (move x x' β)).toFinset = insert x (c.toFinset.erase x) := by
  ext e
  rw [List.mem_toFinset, mem_flatMap_move h, Finset.mem_insert, Finset.mem_erase,
    List.mem_toFinset]
  exact ⟨fun h' => h'.imp And.left id, fun h' => h'.imp (fun h'' => ⟨h'', hc⟩) id⟩

/-- The set of ends of the stem after an end is moved next to an end that is not on the stem. -/
theorem toFinset_flatMap_move_of_notMem (h : x ≠ x') (hc : x' ∉ c) (β : Bool) :
    (c.flatMap (move x x' β)).toFinset = c.toFinset.erase x := by
  ext e
  rw [List.mem_toFinset, mem_flatMap_move h, Finset.mem_erase, List.mem_toFinset]
  exact ⟨fun h' => h'.resolve_left fun h'' => hc h''.2, Or.inr⟩

/-- An end that is moved may be removed first. -/
theorem flatMap_move_filter (x x' : ℕ ⊕ ℕ) (β : Bool) (w : List (ℕ ⊕ ℕ)) :
    (w.filter fun e => decide (e ≠ x)).flatMap (move x x' β) = w.flatMap (move x x' β) := by
  induction w with
  | nil => rfl
  | cons e t ih =>
    by_cases h1 : e = x
    · rw [List.filter_cons_of_neg (by simpa using h1), List.flatMap_cons, h1, move_self,
        List.nil_append, ih]
    · rw [List.filter_cons_of_pos (by simpa using h1), List.flatMap_cons, List.flatMap_cons, ih]

/-- Where the moved end is pushed before the move does not matter. -/
theorem flatMap_move_pushWord_insert (S : Finset (ℕ ⊕ ℕ)) (a b c : List (ℕ ⊕ ℕ)) (x x' : ℕ ⊕ ℕ)
    (β : Bool) (i : Fin 2) :
    (pushWord (insert x S) a b c i).flatMap (move x x' β) =
      (pushWord S a b c i).flatMap (move x x' β) := by
  rw [← flatMap_move_filter x x' β (pushWord (insert x S) a b c i),
    ← flatMap_move_filter x x' β (pushWord S a b c i)]
  congr 1
  fin_cases i
  · change (a ++ c.filter _).filter _ = (a ++ c.filter _).filter _
    rw [List.filter_append, List.filter_append, List.filter_filter, List.filter_filter]
    congr 1
    refine List.filter_congr fun e _ => ?_
    by_cases h1 : e = x <;> simp [h1]
  · change (b ++ c.filter _).filter _ = (b ++ c.filter _).filter _
    rw [List.filter_append, List.filter_append, List.filter_filter, List.filter_filter]
    congr 1
    refine List.filter_congr fun e _ => ?_
    by_cases h1 : e = x <;> simp [h1]

/-- The sum over the ways to push the ends off the stem, after an end is moved next to another
end on either side: up to a term that does not depend on the side, it is the sum of the classes
of the diagrams obtained by the same move from the diagrams in which the other ends on the stem
are pushed in all the ways (the moved end, where it is on the stem, to the inner edge). -/
theorem exists_pushSum_move {n : ℕ}
    (hv : (a ++ b ++ c).Perm ((List.range n).flatMap fun k => [Sum.inl k, Sum.inr k]))
    (h : x ≠ x') :
    ∃ R : ArrowAlgebra K 2, ∀ β : Bool,
      pushSum K (a.flatMap (move x x' β)) (b.flatMap (move x x' β)) (c.flatMap (move x x' β)) =
        R + ∑ S ∈ (c.toFinset.erase x).powerset,
          ArrowAlgebra.of K ((ofWord (pushWord S a b c)).reattach x x' β) := by
  have hnd : (a ++ b ++ c).Nodup := hv.nodup_iff.2 (nodup_allEnds n)
  have hre : ∀ (S : Finset (ℕ ⊕ ℕ)) (β : Bool), (ofWord (pushWord S a b c)).reattach x x' β =
      ofWord fun i => (pushWord S a b c i).flatMap (move x x' β) := by
    intro S β
    change (ofWord fun i => ((ofWord (pushWord S a b c)).1 i).flatMap (move x x' β)) = _
    rw [ofWord_val (isValid_pushWord hv S).2]
  by_cases hc : x' ∈ c
  · refine ⟨∑ S ∈ (c.toFinset.erase x).powerset, ArrowAlgebra.of K (ofWord
      (pushWord (if x' ∈ S then S else insert x S) (a.flatMap (move x x' true))
        (b.flatMap (move x x' true)) (c.flatMap (move x x' true)))), fun β => ?_⟩
    unfold pushSum
    rw [toFinset_flatMap_move_of_mem h hc β,
      Finset.sum_powerset_insert (Finset.notMem_erase x _), ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hxS : x ∉ S := fun h' => Finset.notMem_erase x _ (Finset.mem_powerset.1 hS h')
    rw [hre]
    by_cases hS' : x' ∈ S
    · rw [if_pos hS']
      congr 1
      · rw [pushWord_move_congr hnd hc S (fun h' => hxS (h'.2 hS')) β true]
      · congr 2
        funext i
        rw [pushWord_move (insert x S) β (fun _ => by
          rw [Finset.mem_insert, Finset.mem_insert]
          exact ⟨fun _ => Or.inr hS', fun _ => Or.inl rfl⟩) i, flatMap_move_pushWord_insert]
    · rw [if_neg hS', add_comm]
      congr 1
      · rw [pushWord_move_congr hnd hc (insert x S) (fun h' => hS' (by
          have h2 := h'.1 (Finset.mem_insert_self x S)
          rw [Finset.mem_insert] at h2
          exact h2.resolve_left (Ne.symm h))) β true]
      · congr 2
        funext i
        rw [pushWord_move S β (fun _ => ⟨fun h' => absurd h' hxS, fun h' => absurd h' hS'⟩) i]
  · refine ⟨0, fun β => ?_⟩
    unfold pushSum
    rw [toFinset_flatMap_move_of_notMem h hc β, zero_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hre]
    congr 2
    funext i
    rw [pushWord_move S β (fun h' => absurd h' hc) i]

/-- The number of arrows of a pushed diagram. -/
theorem degree_ofWord_pushWord {n : ℕ}
    (hv : (a ++ b ++ c).Perm ((List.range n).flatMap fun k => [Sum.inl k, Sum.inr k]))
    (S : Finset (ℕ ⊕ ℕ)) : (ofWord (pushWord S a b c)).degree = n := by
  unfold StrandDiagram.degree
  rw [ofWord_val (isValid_pushWord hv S).2]
  exact (isValid_pushWord hv S).1

/-- An end on the stem next to the vertex is pushed to the outer edge or to the inner edge. -/
theorem pushSum_cons (hx : x ∉ c) :
    pushSum K a b (x :: c) = pushSum K (a ++ [x]) b c + pushSum K a (b ++ [x]) c := by
  have hc : ∀ (S : Finset (ℕ ⊕ ℕ)) (p : ℕ ⊕ ℕ → Bool), (∀ e ∈ c, p e = decide (e ∈ S)) →
      c.filter p = c.filter fun e => decide (e ∈ S) := fun S p hp =>
    List.filter_congr hp
  have hc' : ∀ (S : Finset (ℕ ⊕ ℕ)) (p : ℕ ⊕ ℕ → Bool), (∀ e ∈ c, p e = decide (e ∉ S)) →
      c.filter p = c.filter fun e => decide (e ∉ S) := fun S p hp =>
    List.filter_congr hp
  unfold pushSum
  rw [List.toFinset_cons, Finset.sum_powerset_insert (by rwa [List.mem_toFinset]), add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hxS : x ∉ S := fun h => hx (List.mem_toFinset.1 (Finset.mem_powerset.1 hS h))
    congr 2
    unfold pushWord
    rw [List.filter_cons_of_pos (by simp), List.filter_cons_of_neg (by simp),
      hc S (fun e => decide (e ∈ insert x S)) fun e he => by
        have : e ≠ x := fun h => hx (h ▸ he)
        simp [this],
      hc' S (fun e => decide (e ∉ insert x S)) fun e he => by
        have : e ≠ x := fun h => hx (h ▸ he)
        simp [this],
      List.append_assoc, List.singleton_append]
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hxS : x ∉ S := fun h => hx (List.mem_toFinset.1 (Finset.mem_powerset.1 hS h))
    congr 2
    unfold pushWord
    rw [List.filter_cons_of_neg (by simpa using hxS), List.filter_cons_of_pos (by simpa using hxS),
      List.append_assoc, List.singleton_append]

/-! ### The relations of arrow diagrams on strands -/

/-- A relation of arrow diagrams on strands vanishes in the algebra of arrow diagrams. -/
theorem mk_eq_zero_of_mem {n : ℕ} {r : MonoidAlgebra K (StrandDiagram n)}
    (h : r ∈ arrowRelations K n) : ArrowAlgebra.mk K n r = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.subset_span h)

/-- The class of a formal sum of diagrams on strands. -/
theorem mk_formalSum {n : ℕ} (ts : List (ℤ × StrandDiagram n)) :
    ArrowAlgebra.mk K n (formalSum K ts) =
      (ts.map fun t => (t.1 : K) • ArrowAlgebra.of K t.2).sum := by
  unfold formalSum ArrowAlgebra.of
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  rw [← map_smul, MonoidAlgebra.smul_single', mul_one]

/-- Diagrams on strands that differ by a renumbering of their arrows have the same class. -/
theorem of_eq_of_rename {n : ℕ} (D D' : StrandDiagram n) (σ : ℕ → ℕ)
    (h : D'.1 = ArrowWord.rename σ D.1) : ArrowAlgebra.of K D = ArrowAlgebra.of K D' := by
  have h0 := mk_eq_zero_of_mem (K := K)
    (r := MonoidAlgebra.single D 1 - MonoidAlgebra.single D' 1)
    (Or.inl (Or.inl ⟨D, D', σ, h, rfl⟩))
  rw [map_sub] at h0
  exact sub_eq_zero.1 h0

/-- TC in the algebra of arrow diagrams on strands. -/
theorem of_reattach_tc {n : ℕ} (D : StrandDiagram n) {i j : ℕ} (hi : i < D.degree)
    (hj : j < D.degree) (hij : i ≠ j) :
    ArrowAlgebra.of K (D.reattach (Sum.inl i) (Sum.inl j) true) -
      ArrowAlgebra.of K (D.reattach (Sum.inl i) (Sum.inl j) false) = 0 := by
  have h := mk_eq_zero_of_mem (K := K) (Or.inl (Or.inr ⟨D, i, j, Finset.mem_range.2 hi,
    Finset.mem_range.2 hj, hij, Or.inl rfl⟩))
  rw [mk_formalSum] at h
  simpa [StrandDiagram.tcTerms, sub_eq_add_neg] using h

/-- RI in the algebra of arrow diagrams on strands. -/
theorem of_reattach_ri {n : ℕ} (D : StrandDiagram n) {i : ℕ} (hi : i < D.degree) :
    ArrowAlgebra.of K (D.reattach (Sum.inr i) (Sum.inl i) true) -
      ArrowAlgebra.of K (D.reattach (Sum.inr i) (Sum.inl i) false) = 0 := by
  have h := mk_eq_zero_of_mem (K := K) (Or.inr ⟨D, i, Finset.mem_range.2 hi, rfl⟩)
  rw [mk_formalSum] at h
  simpa [StrandDiagram.riTerms, sub_eq_add_neg] using h

/-- 4T in the algebra of arrow diagrams on strands. -/
theorem of_reattach_fourT {n : ℕ} (D : StrandDiagram n) {i j : ℕ} (hi : i < D.degree)
    (hj : j < D.degree) (hij : i ≠ j) :
    ArrowAlgebra.of K (D.reattach (Sum.inr i) (Sum.inl j) true) -
      ArrowAlgebra.of K (D.reattach (Sum.inr i) (Sum.inl j) false) +
      (ArrowAlgebra.of K (D.reattach (Sum.inr i) (Sum.inr j) true) -
        ArrowAlgebra.of K (D.reattach (Sum.inr i) (Sum.inr j) false)) = 0 := by
  have h := mk_eq_zero_of_mem (K := K) (Or.inl (Or.inr ⟨D, i, j, Finset.mem_range.2 hi,
    Finset.mem_range.2 hj, hij, Or.inr rfl⟩))
  rw [mk_formalSum] at h
  simpa [StrandDiagram.fourTTerms, sub_eq_add_neg, add_assoc] using h

/-- Renumbering the arrows does not change the sum over the ways to push the ends off the
stem. -/
theorem pushSum_map {n : ℕ} (σ : ℕ → ℕ)
    (hv : (a ++ b ++ c).Perm ((List.range n).flatMap fun k => [Sum.inl k, Sum.inr k]))
    (hv' : ((a ++ b ++ c).map (Sum.map σ σ)).Perm
      ((List.range n).flatMap fun k => [Sum.inl k, Sum.inr k])) :
    pushSum K (a.map (Sum.map σ σ)) (b.map (Sum.map σ σ)) (c.map (Sum.map σ σ)) =
      pushSum K a b c := by
  have hinj : ∀ e ∈ c, ∀ e' ∈ c, Sum.map σ σ e = Sum.map σ σ e' → e = e' :=
    fun e he e' he' h => List.inj_on_of_nodup_map (hv'.nodup_iff.2 (nodup_allEnds n))
      (List.mem_append_right _ he) (List.mem_append_right _ he') h
  have hvm : (a.map (Sum.map σ σ) ++ b.map (Sum.map σ σ) ++ c.map (Sum.map σ σ)).Perm
      ((List.range n).flatMap fun k => [Sum.inl k, Sum.inr k]) := by
    rw [← List.map_append, ← List.map_append]
    exact hv'
  have hmem : ∀ S ∈ c.toFinset.powerset, ∀ e ∈ c,
      (Sum.map σ σ e ∈ S.image (Sum.map σ σ) ↔ e ∈ S) := by
    intro S hS e he
    rw [Finset.mem_image]
    constructor
    · rintro ⟨e', he', h⟩
      rw [← hinj e' (List.mem_toFinset.1 (Finset.mem_powerset.1 hS he')) e he h]
      exact he'
    · exact fun h => ⟨e, h, rfl⟩
  have hfin : (c.map (Sum.map σ σ)).toFinset = c.toFinset.image (Sum.map σ σ) := by
    ext y
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  unfold pushSum
  rw [hfin]
  symm
  refine Finset.sum_nbij' (fun S => S.image (Sum.map σ σ))
    (fun S' => c.toFinset.filter fun e => Sum.map σ σ e ∈ S') ?_ ?_ ?_ ?_ ?_
  · intro S hS
    exact Finset.mem_powerset.2 (Finset.image_subset_image (Finset.mem_powerset.1 hS))
  · intro S' _
    exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
  · intro S hS
    ext e
    rw [Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨he, h⟩
      exact (hmem S hS e he).1 h
    · intro h
      have he := List.mem_toFinset.1 (Finset.mem_powerset.1 hS h)
      exact ⟨he, (hmem S hS e he).2 h⟩
  · intro S' hS'
    ext y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact (Finset.mem_filter.1 he).2
    · intro hy
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (Finset.mem_powerset.1 hS' hy)
      exact ⟨e, Finset.mem_filter.2 ⟨he, hy⟩, rfl⟩
  · intro S hS
    refine of_eq_of_rename _ _ σ ?_
    rw [ofWord_val (isValid_pushWord hvm _).2, ofWord_val (isValid_pushWord hv S).2]
    funext i
    unfold ArrowWord.rename
    fin_cases i
    · change a.map _ ++ (c.map _).filter _ = (a ++ c.filter _).map _
      rw [List.map_append, List.filter_map]
      congr 2
      refine List.filter_congr fun e he => ?_
      exact decide_eq_decide.2 (hmem S hS e he)
    · change b.map _ ++ (c.map _).filter _ = (b ++ c.filter _).map _
      rw [List.map_append, List.filter_map]
      congr 2
      refine List.filter_congr fun e he => ?_
      exact decide_eq_decide.2 (not_congr (hmem S hS e he))

/-! ### The arrow ends of a word of marks -/

/-- The mark of an arrow end: the tail or the head of an arrow. -/
def ofEnd : ℕ ⊕ ℕ → Mark :=
  Sum.elim Mark.over Mark.under

/-- The arrow end that a mark stands for, if the mark is not a wen. -/
def toEnd? : Mark → Option (ℕ ⊕ ℕ)
  | Mark.over k => some (Sum.inl k)
  | Mark.under k => some (Sum.inr k)
  | Mark.wen => none

/-- The mark of an arrow end stands for this end. -/
theorem toEnd?_ofEnd (y : ℕ ⊕ ℕ) : toEnd? (ofEnd y) = some y := by
  cases y <;> rfl

/-- Different arrow ends have different marks. -/
theorem ofEnd_injective : Function.Injective ofEnd := fun y y' h =>
  Option.some.inj (by rw [← toEnd?_ofEnd y, h, toEnd?_ofEnd])

/-- The mark of an arrow end is not a wen. -/
theorem ofEnd_ne_wen (y : ℕ ⊕ ℕ) : ofEnd y ≠ Mark.wen := fun h => by
  have h' := congrArg toEnd? h
  rw [toEnd?_ofEnd] at h'
  cases h'

/-- A mark that is not a wen is the mark of an arrow end. -/
theorem exists_ofEnd_of_ne_wen {m : Mark} (h : m ≠ Mark.wen) : ∃ y, m = ofEnd y := by
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl := ArrowFlow.mark_cases m
  · exact ⟨Sum.inl k, rfl⟩
  · exact ⟨Sum.inr k, rfl⟩
  · exact absurd rfl h

/-- The arrow ends of a word of marks, in their order: the wens are left out. -/
def arrows (w : List Mark) : List (ℕ ⊕ ℕ) :=
  w.filterMap toEnd?

/-- The arrow ends of two words that follow each other. -/
theorem arrows_append (w w' : List Mark) : arrows (w ++ w') = arrows w ++ arrows w' :=
  List.filterMap_append

/-- The arrow ends of a word that starts with an arrow end. -/
theorem arrows_cons_ofEnd (y : ℕ ⊕ ℕ) (w : List Mark) :
    arrows (ofEnd y :: w) = y :: arrows w :=
  List.filterMap_cons_some (toEnd?_ofEnd y)

/-- The arrow ends of a word that starts with a wen. -/
theorem arrows_cons_wen (w : List Mark) : arrows (Mark.wen :: w) = arrows w :=
  rfl

/-- The arrow ends of a word in which an arrow end is moved next to another arrow end. -/
theorem arrows_flatMap_reF (x x' : ℕ ⊕ ℕ) (β : Bool) (w : List Mark) :
    arrows (w.flatMap (ArrowFlow.reF (ofEnd x) (ofEnd x') β)) =
      (arrows w).flatMap (move x x' β) := by
  induction w with
  | nil => rfl
  | cons e t ih =>
    rw [List.flatMap_cons, arrows_append, ih]
    by_cases he : e = Mark.wen
    · subst he
      have h : ArrowFlow.reF (ofEnd x) (ofEnd x') β Mark.wen = [Mark.wen] := by
        unfold ArrowFlow.reF
        rw [if_neg (ofEnd_ne_wen x).symm, if_neg (ofEnd_ne_wen x').symm]
      rw [h, arrows_cons_wen]
      rfl
    · obtain ⟨y, rfl⟩ := exists_ofEnd_of_ne_wen he
      rw [arrows_cons_ofEnd, List.flatMap_cons]
      congr 1
      unfold ArrowFlow.reF move
      by_cases h1 : y = x
      · rw [if_pos h1, if_pos (congrArg ofEnd h1)]
        rfl
      · rw [if_neg h1, if_neg fun h => h1 (ofEnd_injective h)]
        by_cases h2 : y = x'
        · rw [if_pos h2, if_pos (congrArg ofEnd h2)]
          cases β
          · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, arrows_cons_ofEnd,
              arrows_cons_ofEnd]
            rfl
          · rw [if_pos rfl, if_pos rfl, arrows_cons_ofEnd, arrows_cons_ofEnd]
            rfl
        · rw [if_neg h2, if_neg fun h => h2 (ofEnd_injective h), arrows_cons_ofEnd]
          rfl

/-- The arrow ends of a word from which an arrow end is removed. -/
theorem arrows_flatMap_rmF (x : ℕ ⊕ ℕ) (w : List Mark) :
    arrows (w.flatMap (ArrowFlow.rmF (ofEnd x))) = (arrows w).filter fun e => decide (e ≠ x) := by
  induction w with
  | nil => rfl
  | cons e t ih =>
    rw [List.flatMap_cons, arrows_append, ih]
    by_cases he : e = Mark.wen
    · subst he
      have h : ArrowFlow.rmF (ofEnd x) Mark.wen = [Mark.wen] := by
        unfold ArrowFlow.rmF
        rw [if_neg (ofEnd_ne_wen x).symm]
      rw [h, arrows_cons_wen]
      rfl
    · obtain ⟨y, rfl⟩ := exists_ofEnd_of_ne_wen he
      rw [arrows_cons_ofEnd]
      unfold ArrowFlow.rmF
      by_cases h1 : y = x
      · rw [if_pos (congrArg ofEnd h1), List.filter_cons_of_neg (by simpa using h1)]
        rfl
      · rw [if_neg fun h => h1 (ofEnd_injective h), List.filter_cons_of_pos (by simpa using h1),
          arrows_cons_ofEnd]
        rfl

/-- The arrow ends of a word whose arrows are renumbered. -/
theorem arrows_map (σ : ℕ → ℕ) (w : List Mark) :
    arrows (w.map (Mark.map σ)) = (arrows w).map (Sum.map σ σ) := by
  induction w with
  | nil => rfl
  | cons e t ih =>
    rw [List.map_cons]
    obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl := ArrowFlow.mark_cases e
    · change Sum.inl (σ k) :: arrows (t.map (Mark.map σ)) = _
      rw [ih]
      rfl
    · change Sum.inr (σ k) :: arrows (t.map (Mark.map σ)) = _
      rw [ih]
      rfl
    · change arrows (t.map (Mark.map σ)) = _
      rw [ih]
      rfl

/-- The arrow ends of the word of the marks of a word of arrow ends. -/
theorem arrows_map_ofEnd (w : List (ℕ ⊕ ℕ)) : arrows (w.map ofEnd) = w := by
  induction w with
  | nil => rfl
  | cons e t ih => rw [List.map_cons, arrows_cons_ofEnd, ih]

/-- A word without wens is the word of the marks of its arrow ends. -/
theorem map_ofEnd_arrows {w : List Mark} (h : Mark.wen ∉ w) : (arrows w).map ofEnd = w := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    obtain ⟨y, rfl⟩ := exists_ofEnd_of_ne_wen fun e => h (e ▸ List.mem_cons_self)
    rw [arrows_cons_ofEnd, List.map_cons, ih fun hw => h (List.mem_cons_of_mem _ hw)]

/-- Leaving out the wens does not change the arrow ends of a word. -/
theorem arrows_filter (w : List Mark) : arrows (w.filter fun e => e ≠ Mark.wen) = arrows w := by
  induction w with
  | nil => rfl
  | cons e t ih =>
    by_cases he : e = Mark.wen
    · rw [List.filter_cons_of_neg (by simpa using he), ih, he, arrows_cons_wen]
    · obtain ⟨y, rfl⟩ := exists_ofEnd_of_ne_wen he
      rw [List.filter_cons_of_pos (by simpa using he), arrows_cons_ofEnd, arrows_cons_ofEnd, ih]

/-- The arrow ends of the list of the tails and heads of the arrows with given numbers. -/
theorem arrows_passages (L : List ℕ) :
    arrows (L.flatMap fun k => [Mark.over k, Mark.under k]) =
      L.flatMap fun k => [Sum.inl k, Sum.inr k] := by
  induction L with
  | nil => rfl
  | cons k t ih =>
    rw [List.flatMap_cons, arrows_append, ih]
    rfl

/-- The arrow ends of a word that stops with an arrow end. -/
theorem arrows_concat (w : List Mark) (y : ℕ ⊕ ℕ) : arrows (w ++ [ofEnd y]) = arrows w ++ [y] := by
  rw [arrows_append, arrows_cons_ofEnd]
  rfl

/-! ### Arrow diagrams on the vertex at which two edges merge -/

/-- The three edges of the vertex at which two edges merge, with given words of marks: the
outer edge from the tangle end `0`, the inner edge from the tangle end `1` and the stem to the
tangle end `2`. -/
def edges (wo wi ws : List Mark) : List Strand :=
  [(End.tangle 0, wo, End.leg 0 2), (End.tangle 1, wi, End.leg 0 1),
    (End.leg 0 0, ws, End.tangle 2)]

/-- The diagram `d` is a diagram on the skeleton of the vertex at which two edges merge, with
the words `wo` on the outer edge, `wi` on the inner edge and `ws` on the stem. -/
def OnVertex (d : Diagram Unit) (wo wi ws : List Mark) : Prop :=
  d.ends = 3 ∧ d.vertices = [true] ∧ d.caps = 0 ∧ d.loops = [] ∧ d.strands.Perm (edges wo wi ws)

/-- The skeleton of the diagram `d` is the vertex at which two edges merge: `d` has three
tangle ends, one vertex of the first type, no cap, no closed component, and its edges run from
the tangle end `0` to the outer leg, from the tangle end `1` to the inner leg and from the
stem to the tangle end `2`. -/
def Framed (d : Diagram Unit) : Prop :=
  d.ends = 3 ∧ d.vertices = [true] ∧ d.caps = 0 ∧ d.loops = [] ∧
    (d.strands.map fun s => (s.1, s.2.2)).Perm
      [(End.tangle 0, End.leg 0 2), (End.tangle 1, End.leg 0 1), (End.leg 0 0, End.tangle 2)]

/-- Whether a diagram has the skeleton of the vertex can be decided. -/
instance (d : Diagram Unit) : Decidable (Framed d) := by
  unfold Framed
  infer_instance

/-- The word of the edge of `d` that starts at the end `ε`, and the empty word if there is no
such edge. -/
def wordFrom (d : Diagram Unit) (ε : End) : List Mark :=
  match d.strandFrom ε with
  | some s => s.2.1
  | none => []

variable {d d' : Diagram Unit} {wo wi ws : List Mark}

/-- A diagram on the vertex has the skeleton of the vertex. -/
theorem OnVertex.framed (h : OnVertex d wo wi ws) : Framed d :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.map _⟩

/-- A diagram with the skeleton of the vertex is a diagram on the vertex. -/
theorem Framed.exists_onVertex (h : Framed d) : ∃ wo wi ws, OnVertex d wo wi ws := by
  obtain ⟨he, hv, hc, hl, hp⟩ := h
  obtain ⟨s0, hs0, e0⟩ := List.mem_map.1 (hp.symm.subset List.mem_cons_self)
  obtain ⟨s1, hs1, e1⟩ := List.mem_map.1
    (hp.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨s2, hs2, e2⟩ := List.mem_map.1
    (hp.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨a0, w0, b0⟩ := s0
  obtain ⟨a1, w1, b1⟩ := s1
  obtain ⟨a2, w2, b2⟩ := s2
  simp only [Prod.mk.injEq] at e0 e1 e2
  obtain ⟨rfl, rfl⟩ := e0
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨rfl, rfl⟩ := e2
  have hnd : (edges w0 w1 w2).Nodup := by
    have h01 : End.tangle 0 ≠ End.tangle 1 := by decide
    have h02 : End.tangle 0 ≠ End.leg 0 0 := by decide
    have h12 : End.tangle 1 ≠ End.leg 0 0 := by decide
    simp [edges, h01, h02, h12]
  have hsub : (edges w0 w1 w2).Subperm d.strands := List.subperm_of_subset hnd (by
    intro t ht
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact hs0
    · exact hs1
    · exact hs2)
  have hlen : d.strands.length = 3 := by
    have h3 := hp.length_eq
    rwa [List.length_map] at h3
  exact ⟨w0, w1, w2, he, hv, hc, hl, (hsub.perm_of_length_le (by rw [hlen]; rfl)).symm⟩

/-- The edge of a diagram that starts at a given end, found in a list of its edges in which
only one edge starts at this end. -/
theorem strandFrom_eq_of_perm {L : List Strand} (h : d.strands.Perm L) {s : Strand} (hs : s ∈ L)
    (hu : ∀ t ∈ L, t.1 = s.1 → t = s) : d.strandFrom s.1 = some s := by
  unfold strandFrom
  cases hf : d.strands.find? (fun t => t.1 = s.1) with
  | none =>
    have h1 := List.find?_eq_none.1 hf s (h.symm.subset hs)
    simp at h1
  | some t =>
    have h1 : t.1 = s.1 := by simpa using List.find?_some hf
    rw [hu t (h.subset (List.mem_of_find?_eq_some hf)) h1]

/-- The words of the three edges of a diagram on the vertex. -/
theorem wordFrom_of_onVertex (h : OnVertex d wo wi ws) :
    wordFrom d (End.tangle 0) = wo ∧ wordFrom d (End.tangle 1) = wi ∧
      wordFrom d (End.leg 0 0) = ws := by
  have hp := h.2.2.2.2
  have h01 : End.tangle 1 ≠ End.tangle 0 := by decide
  have h02 : End.leg 0 0 ≠ End.tangle 0 := by decide
  have h12 : End.leg 0 0 ≠ End.tangle 1 := by decide
  have k0 : d.strandFrom (End.tangle 0) = some (End.tangle 0, wo, End.leg 0 2) :=
    strandFrom_eq_of_perm hp (s := (End.tangle 0, wo, End.leg 0 2)) List.mem_cons_self (by
      intro t ht
      simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact fun _ => rfl
      · exact fun h' => absurd h' h01
      · exact fun h' => absurd h' h02)
  have k1 : d.strandFrom (End.tangle 1) = some (End.tangle 1, wi, End.leg 0 1) :=
    strandFrom_eq_of_perm hp (s := (End.tangle 1, wi, End.leg 0 1))
      (List.mem_cons_of_mem _ List.mem_cons_self) (by
      intro t ht
      simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact fun h' => absurd h'.symm h01
      · exact fun _ => rfl
      · exact fun h' => absurd h' h12)
  have k2 : d.strandFrom (End.leg 0 0) = some (End.leg 0 0, ws, End.tangle 2) :=
    strandFrom_eq_of_perm hp (s := (End.leg 0 0, ws, End.tangle 2))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by
      intro t ht
      simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact fun h' => absurd h'.symm h02
      · exact fun h' => absurd h'.symm h12
      · exact fun _ => rfl)
  unfold wordFrom
  rw [k0, k1, k2]
  exact ⟨rfl, rfl, rfl⟩

/-- The arrow ends on the three edges of a valid diagram on the vertex are the ends of its
arrows. -/
theorem OnVertex.perm_allEnds (h : OnVertex d wo wi ws) (hd : d.Valid) :
    (arrows wo ++ arrows wi ++ arrows ws).Perm
      ((List.range d.chords.length).flatMap fun k => [Sum.inl k, Sum.inr k]) := by
  have h1 : d.marks.Perm (wo ++ (wi ++ (ws ++ []))) := by
    rw [marks_eq, h.2.2.2.1]
    exact marksOf_perm h.2.2.2.2 []
  have h2 := hd.2.filterMap toEnd?
  change (arrows _).Perm (arrows _) at h2
  rw [arrows_filter, arrows_passages] at h2
  have h3 : (arrows d.marks).Perm (arrows (wo ++ (wi ++ (ws ++ [])))) := h1.filterMap toEnd?
  rw [List.append_nil, ← List.append_assoc, arrows_append, arrows_append] at h3
  exact h3.symm.trans h2

/-- Replacing every mark of a diagram on the vertex by a word. -/
theorem OnVertex.bindMarks (h : OnVertex d wo wi ws) (f : Mark → List Mark) :
    OnVertex (d.bindMarks f) (wo.flatMap f) (wi.flatMap f) (ws.flatMap f) := by
  obtain ⟨he, hv, hc, hl, hp⟩ := h
  refine ⟨he, hv, hc, ?_, hp.map fun s : Strand => (s.1, s.2.1.flatMap f, s.2.2)⟩
  change d.loops.map _ = []
  rw [hl]
  rfl

/-- Applying a function to every mark of a diagram on the vertex. -/
theorem OnVertex.mapMarks (h : OnVertex d wo wi ws) (f : Mark → Mark) :
    OnVertex (d.mapMarks f) (wo.map f) (wi.map f) (ws.map f) := by
  obtain ⟨he, hv, hc, hl, hp⟩ := h
  refine ⟨he, hv, hc, ?_, hp.map fun s : Strand => (s.1, s.2.1.map f, s.2.2)⟩
  change d.loops.map _ = []
  rw [hl]
  rfl

/-- A mark put on the stem of a diagram on the vertex, next to the vertex. -/
theorem OnVertex.insertAt_stem (h : OnVertex d wo wi ws) (m : Mark) :
    OnVertex (insertAt (End.leg 0 0) m d) wo wi (m :: ws) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.map (ArrowFlow.insS (End.leg 0 0) m)⟩

/-- A mark put on the inner edge of a diagram on the vertex, next to the vertex. -/
theorem OnVertex.insertAt_inner (h : OnVertex d wo wi ws) (m : Mark) :
    OnVertex (insertAt (End.leg 0 1) m d) wo (wi ++ [m]) ws :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.map (ArrowFlow.insS (End.leg 0 1) m)⟩

/-- A mark put on the outer edge of a diagram on the vertex, next to the vertex. -/
theorem OnVertex.insertAt_outer (h : OnVertex d wo wi ws) (m : Mark) :
    OnVertex (insertAt (End.leg 0 2) m d) (wo ++ [m]) wi ws :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.map (ArrowFlow.insS (End.leg 0 2) m)⟩

/-- Having the skeleton of the vertex depends only on the tangle ends, the vertices, the caps,
the absence of closed components and the ends of the edges. -/
theorem framed_congr (he : d'.ends = d.ends) (hv : d'.vertices = d.vertices)
    (hc : d'.caps = d.caps) (hl : d'.loops = [] ↔ d.loops = [])
    (hs : (d'.strands.map fun s => (s.1, s.2.2)).Perm (d.strands.map fun s => (s.1, s.2.2))) :
    Framed d' ↔ Framed d := by
  unfold Framed
  rw [he, hv, hc, hl]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ⟨fun h => hs.symm.trans h, fun h => hs.trans h⟩

/-- A diagram whose edges are those of `d` with other words, and which has no closed component
exactly when `d` has none, has the skeleton of the vertex exactly when `d` has it. -/
theorem framed_of_strands {g : Strand → Strand} (he : d'.ends = d.ends)
    (hv : d'.vertices = d.vertices) (hc : d'.caps = d.caps) (hl : d'.loops = [] ↔ d.loops = [])
    (hs : d'.strands = d.strands.map g) (hg : ∀ s, (g s).1 = s.1 ∧ (g s).2.2 = s.2.2) :
    Framed d' ↔ Framed d := by
  refine framed_congr he hv hc hl (List.Perm.of_eq ?_)
  rw [hs, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  change ((g s).1, (g s).2.2) = _
  rw [(hg s).1, (hg s).2]

/-- Replacing every mark by a word keeps the skeleton. -/
theorem framed_bindMarks (f : Mark → List Mark) (d : Diagram Unit) :
    Framed (d.bindMarks f) ↔ Framed d :=
  framed_of_strands (g := fun s => (s.1, s.2.1.flatMap f, s.2.2)) rfl rfl rfl
    (List.map_eq_nil_iff (f := fun w : List Mark => w.flatMap f)) rfl fun _ => ⟨rfl, rfl⟩

/-- Applying a function to every mark keeps the skeleton. -/
theorem framed_mapMarks (f : Mark → Mark) (d : Diagram Unit) :
    Framed (d.mapMarks f) ↔ Framed d :=
  framed_of_strands (g := fun s => (s.1, s.2.1.map f, s.2.2)) rfl rfl rfl
    (List.map_eq_nil_iff (f := fun w : List Mark => w.map f)) rfl fun _ => ⟨rfl, rfl⟩

/-- Putting a mark next to an end keeps the skeleton. -/
theorem framed_insertAt (ε : End) (m : Mark) (d : Diagram Unit) :
    Framed (insertAt ε m d) ↔ Framed d :=
  framed_of_strands rfl rfl rfl Iff.rfl (ArrowFlow.strands_insertAt ε m d) fun s =>
    ⟨ArrowFlow.insS_fst ε m s, ArrowFlow.insS_snd ε m s⟩

/-- Diagrams that are equal as diagrams on a skeleton both have closed components, or neither
has. -/
theorem loops_eq_nil_iff_of_same (h : Same d d') : d'.loops = [] ↔ d.loops = [] := by
  have hl := h.2.2.2.2.2.length_eq
  simp only [List.pure_def, List.bind_eq_flatMap, List.map_id_fun', id_eq, List.length_flatMap,
    List.length_cons, List.length_nil, zero_add, List.map_const', List.sum_replicate,
    smul_eq_mul, mul_one] at hl
  rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, hl]

/-- Diagrams that are equal as diagrams on a skeleton both have the skeleton of the vertex, or
neither has. -/
theorem framed_of_same (h : Same d d') : Framed d' ↔ Framed d :=
  framed_congr h.1 h.2.1 h.2.2.1 (loops_eq_nil_iff_of_same h) (h.2.2.2.2.1.map _)

/-- A diagram that is equal, as a diagram on a skeleton, to a diagram on the vertex is a diagram
on the vertex with the same words. -/
theorem OnVertex.of_same (h : OnVertex d wo wi ws) (hs : Same d d') : OnVertex d' wo wi ws :=
  ⟨hs.1.trans h.1, hs.2.1.trans h.2.1, hs.2.2.1.trans h.2.2.1,
    (loops_eq_nil_iff_of_same hs).2 h.2.2.2.1, hs.2.2.2.2.1.trans h.2.2.2.2⟩

/-! ### The map that pushes the arrow ends off the stem -/

variable (K)

/-- The image of a diagram under the map that pushes the arrow ends off the stem: a valid
diagram on the skeleton of the vertex at which two edges merge is sent to the sum, in the
algebra of arrow diagrams on two strands, over the ways to push each arrow end on the stem to
the end of the outer or of the inner edge; its wens are left out. Every other diagram is sent
to zero. -/
noncomputable def pushTerm (d : Diagram Unit) : ArrowAlgebra K 2 :=
  if d.Valid ∧ Framed d then
    pushSum K (arrows (wordFrom d (End.tangle 0))) (arrows (wordFrom d (End.tangle 1)))
      (arrows (wordFrom d (End.leg 0 0)))
  else 0

/-- The linear map from the formal combinations of arrow diagrams to the algebra of arrow
diagrams on two strands that pushes the arrow ends off the stem of the vertex at which two
edges merge. -/
noncomputable def pushLin : (Diagram Unit →₀ K) →ₗ[K] ArrowAlgebra K 2 :=
  Finsupp.linearCombination K (pushTerm K)

variable {K}

/-- The image of a valid diagram on the vertex. -/
theorem pushTerm_of_onVertex (hd : d.Valid) (h : OnVertex d wo wi ws) :
    pushTerm K d = pushSum K (arrows wo) (arrows wi) (arrows ws) := by
  obtain ⟨h0, h1, h2⟩ := wordFrom_of_onVertex h
  unfold pushTerm
  rw [if_pos ⟨hd, h.framed⟩, h0, h1, h2]

/-- A diagram that does not have the skeleton of the vertex is sent to zero. -/
theorem pushTerm_of_not_framed (h : ¬Framed d) : pushTerm K d = 0 :=
  if_neg fun h' => h h'.2

/-- The image of a multiple of a diagram. -/
theorem pushLin_single (d : Diagram Unit) (r : K) :
    pushLin K (Finsupp.single d r) = r • pushTerm K d :=
  Finsupp.linearCombination_single K r d

/-- The image of a formal sum of diagrams with integer coefficients. -/
theorem pushLin_formalSum (ts : List (ℤ × Diagram Unit)) :
    pushLin K (ArrowRel.formalSum K ts) = (ts.map fun t => (t.1 : K) • pushTerm K t.2).sum := by
  unfold ArrowRel.formalSum
  rw [map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => pushLin_single t.2 _

/-- Diagrams that are equal as diagrams on a skeleton have the same image. -/
theorem pushTerm_eq_of_same (hd : d.Valid) (hd' : d'.Valid) (h : Same d d') :
    pushTerm K d = pushTerm K d' := by
  by_cases hF : Framed d
  · obtain ⟨wo, wi, ws, hon⟩ := hF.exists_onVertex
    rw [pushTerm_of_onVertex hd hon, pushTerm_of_onVertex hd' (hon.of_same h)]
  · rw [pushTerm_of_not_framed hF, pushTerm_of_not_framed fun h' => hF ((framed_of_same h).1 h')]

/-- Renumbering the arrows of a diagram does not change its image. -/
theorem pushTerm_mapMarks (hd : d.Valid) (σ : ℕ → ℕ) (hd' : (d.mapMarks (Mark.map σ)).Valid) :
    pushTerm K (d.mapMarks (Mark.map σ)) = pushTerm K d := by
  by_cases hF : Framed d
  · obtain ⟨wo, wi, ws, hon⟩ := hF.exists_onVertex
    have hon' := hon.mapMarks (Mark.map σ)
    have hv' := hon'.perm_allEnds hd'
    rw [arrows_map, arrows_map, arrows_map, ← List.map_append, ← List.map_append] at hv'
    rw [pushTerm_of_onVertex hd hon, pushTerm_of_onVertex hd' hon', arrows_map, arrows_map,
      arrows_map]
    exact pushSum_map σ (hon.perm_allEnds hd) hv'
  · rw [pushTerm_of_not_framed hF,
      pushTerm_of_not_framed fun h' => hF ((framed_mapMarks _ d).1 h')]

/-- The images of the diagrams in which an arrow end of a valid diagram is moved next to
another arrow end, on either side: up to a term that does not depend on the side, the sum of
the classes of the diagrams on two strands obtained by the same move from a family of diagrams
that does not depend on the second end. -/
theorem exists_pushTerm_reattach (K : Type*) [Field K] (hd : d.Valid) {x : ℕ ⊕ ℕ}
    (hx : ofEnd x ∈ d.marks) :
    ∃ (T : Finset (Finset (ℕ ⊕ ℕ))) (D : Finset (ℕ ⊕ ℕ) → StrandDiagram 2),
      (∀ S ∈ T, (D S).degree = d.chords.length) ∧
      ∀ x' : ℕ ⊕ ℕ, x ≠ x' → ofEnd x' ∈ d.marks →
        ∃ R : ArrowAlgebra K 2, ∀ β : Bool,
          pushTerm K (ArrowRel.reattach d (ofEnd x) (ofEnd x') β) =
            R + ∑ S ∈ T, ArrowAlgebra.of K ((D S).reattach x x' β) := by
  by_cases hF : Framed d
  · obtain ⟨wo, wi, ws, hon⟩ := hF.exists_onVertex
    have hv := hon.perm_allEnds hd
    refine ⟨((arrows ws).toFinset.erase x).powerset,
      fun S => ofWord (pushWord S (arrows wo) (arrows wi) (arrows ws)),
      fun S _ => degree_ofWord_pushWord hv S, fun x' hne hx' => ?_⟩
    obtain ⟨R, hR⟩ := exists_pushSum_move (K := K) hv hne
    refine ⟨R, fun β => ?_⟩
    have hval := ArrowFlow.valid_reattach hd (fun h => hne (ofEnd_injective h)) (ofEnd_ne_wen x)
      (ofEnd_ne_wen x') hx hx' β
    rw [ArrowFlow.reattach_eq] at hval ⊢
    rw [pushTerm_of_onVertex hval (hon.bindMarks _), arrows_flatMap_reF, arrows_flatMap_reF,
      arrows_flatMap_reF]
    exact hR β
  · refine ⟨∅, fun _ => StrandDiagram.empty 2, fun S hS => absurd hS (Finset.notMem_empty S),
      fun x' _ _ => ⟨0, fun β => ?_⟩⟩
    rw [Finset.sum_empty, add_zero, ArrowFlow.reattach_eq,
      pushTerm_of_not_framed fun h' => hF ((framed_bindMarks _ d).1 h')]

/-- The map kills the relation TC. -/
theorem pushLin_tc (hd : d.Valid) {i j : ℕ} (hi : i < d.chords.length)
    (hj : j < d.chords.length) (hij : i ≠ j) :
    pushLin K (ArrowRel.formalSum K (ArrowRel.tcTerms d i j)) = 0 := by
  obtain ⟨T, D, hdeg, h⟩ := exists_pushTerm_reattach K hd (x := Sum.inl i)
    (ArrowFlow.over_mem_marks hd hi)
  obtain ⟨R, hR⟩ := h (Sum.inl j) (fun h' => hij (Sum.inl.inj h'))
    (ArrowFlow.over_mem_marks hd hj)
  have h1 : pushTerm K (ArrowRel.reattach d (Mark.over i) (Mark.over j) true) = _ := hR true
  have h2 : pushTerm K (ArrowRel.reattach d (Mark.over i) (Mark.over j) false) = _ := hR false
  rw [pushLin_formalSum]
  unfold ArrowRel.tcTerms
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul, add_zero]
  rw [h1, h2, ← sub_eq_add_neg, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun S hS =>
    of_reattach_tc (D S) (by rw [hdeg S hS]; exact hi) (by rw [hdeg S hS]; exact hj) hij

/-- The map kills the relation RI. -/
theorem pushLin_ri (hd : d.Valid) {i : ℕ} (hi : i < d.chords.length) :
    pushLin K (ArrowRel.formalSum K (ArrowRel.riTerms d i)) = 0 := by
  obtain ⟨T, D, hdeg, h⟩ := exists_pushTerm_reattach K hd (x := Sum.inr i)
    (ArrowFlow.under_mem_marks hd hi)
  obtain ⟨R, hR⟩ := h (Sum.inl i) Sum.inr_ne_inl (ArrowFlow.over_mem_marks hd hi)
  have h1 : pushTerm K (ArrowRel.reattach d (Mark.under i) (Mark.over i) true) = _ := hR true
  have h2 : pushTerm K (ArrowRel.reattach d (Mark.under i) (Mark.over i) false) = _ := hR false
  rw [pushLin_formalSum]
  unfold ArrowRel.riTerms
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul, add_zero]
  rw [h1, h2, ← sub_eq_add_neg, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun S hS => of_reattach_ri (D S) (by rw [hdeg S hS]; exact hi)

/-- The map kills the relation 4T. -/
theorem pushLin_fourT (hd : d.Valid) {i j : ℕ} (hi : i < d.chords.length)
    (hj : j < d.chords.length) (hij : i ≠ j) :
    pushLin K (ArrowRel.formalSum K (ArrowRel.fourTTerms d i j)) = 0 := by
  obtain ⟨T, D, hdeg, h⟩ := exists_pushTerm_reattach K hd (x := Sum.inr i)
    (ArrowFlow.under_mem_marks hd hi)
  obtain ⟨R, hR⟩ := h (Sum.inl j) Sum.inr_ne_inl (ArrowFlow.over_mem_marks hd hj)
  obtain ⟨R', hR'⟩ := h (Sum.inr j) (fun h' => hij (Sum.inr.inj h'))
    (ArrowFlow.under_mem_marks hd hj)
  have h1 : pushTerm K (ArrowRel.reattach d (Mark.under i) (Mark.over j) true) = _ := hR true
  have h2 : pushTerm K (ArrowRel.reattach d (Mark.under i) (Mark.over j) false) = _ := hR false
  have h3 : pushTerm K (ArrowRel.reattach d (Mark.under i) (Mark.under j) true) = _ := hR' true
  have h4 : pushTerm K (ArrowRel.reattach d (Mark.under i) (Mark.under j) false) = _ :=
    hR' false
  rw [pushLin_formalSum]
  unfold ArrowRel.fourTTerms
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul, add_zero]
  have e : ∀ p q r s u v : ArrowAlgebra K 2,
      u + p + (-(u + q) + (v + r + -(v + s))) = p - q + (r - s) := by
    intros
    abel
  rw [h1, h2, h3, h4, e, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun S hS =>
    of_reattach_fourT (D S) (by rw [hdeg S hS]; exact hi) (by rw [hdeg S hS]; exact hj) hij

/-- The map kills the relation VI. -/
theorem pushLin_vi (hd : d.Valid) {v : ℕ} (hv : v < d.vertices.length) {m : Mark}
    (hm : m ∈ d.marks) (hw : m ≠ Mark.wen) :
    pushLin K (ArrowRel.formalSum K (ArrowRel.viTerms d v m)) = 0 := by
  rw [pushLin_formalSum]
  by_cases hF : Framed d
  · obtain ⟨wo, wi, ws, hon⟩ := hF.exists_onVertex
    obtain ⟨x, rfl⟩ := exists_ofEnd_of_ne_wen hw
    have hv0 : v = 0 := by
      rw [hon.2.1] at hv
      exact Nat.lt_one_iff.1 hv
    subst hv0
    have hon' := hon.bindMarks (ArrowFlow.rmF (ofEnd x))
    have hval : ∀ l : Fin 3,
        (insertAt (End.leg 0 l) (ofEnd x) (d.bindMarks (ArrowFlow.rmF (ofEnd x)))).Valid :=
      fun l => ArrowFlow.valid_insertAt_rmF hd hw hm (hd.exists_strand_leg hv l)
    have e0 := pushTerm_of_onVertex (K := K) (hval 0) (hon'.insertAt_stem (ofEnd x))
    have e1 := pushTerm_of_onVertex (K := K) (hval 1) (hon'.insertAt_inner (ofEnd x))
    have e2 := pushTerm_of_onVertex (K := K) (hval 2) (hon'.insertAt_outer (ofEnd x))
    rw [arrows_cons_ofEnd, arrows_flatMap_rmF, arrows_flatMap_rmF, arrows_flatMap_rmF,
      pushSum_cons (by simp)] at e0
    rw [arrows_concat, arrows_flatMap_rmF, arrows_flatMap_rmF, arrows_flatMap_rmF] at e1 e2
    have hstops : d.stops.Perm [End.leg 0 2, End.leg 0 1, End.tangle 2] :=
      hon.2.2.2.2.map fun s : Strand => s.2.2
    have s0 : d.isOut (End.leg 0 0) = false := by
      rw [Bool.eq_false_iff]
      exact fun h => absurd (hstops.subset (isOut_iff.1 h)) (by decide)
    have s1 : d.isOut (End.leg 0 1) = true :=
      isOut_iff.2 (hstops.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
    have s2 : d.isOut (End.leg 0 2) = true := isOut_iff.2 (hstops.symm.subset List.mem_cons_self)
    have hvi : ArrowRel.viTerms d 0 (ofEnd x) =
        [(if d.isOut (End.leg 0 0) then 1 else -1,
            insertAt (End.leg 0 0) (ofEnd x) (d.bindMarks (ArrowFlow.rmF (ofEnd x)))),
          (if d.isOut (End.leg 0 1) then 1 else -1,
            insertAt (End.leg 0 1) (ofEnd x) (d.bindMarks (ArrowFlow.rmF (ofEnd x)))),
          (if d.isOut (End.leg 0 2) then 1 else -1,
            insertAt (End.leg 0 2) (ofEnd x) (d.bindMarks (ArrowFlow.rmF (ofEnd x))))] := rfl
    rw [hvi, s0, s1, s2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, if_true,
      Bool.false_eq_true, if_false, Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero]
    rw [e0, e1, e2]
    abel
  · have h0 : ∀ t ∈ ArrowRel.viTerms d v m, pushTerm K t.2 = 0 := by
      intro t ht
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
      exact pushTerm_of_not_framed fun h' =>
        hF ((framed_bindMarks _ d).1 ((framed_insertAt _ _ _).1 h'))
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    rw [h0 t ht, smul_zero]

/-- The map kills the relation CP. -/
theorem pushLin_cp {k : ℕ} (hk : k < d.caps) (i : ℕ) :
    pushLin K (Finsupp.single (ArrowRel.cpTerm d k i) 1) = 0 := by
  rw [pushLin_single, pushTerm_of_not_framed, smul_zero]
  intro hF
  have hc : (ArrowRel.cpTerm d k i).caps = d.caps := rfl
  rw [hF.2.2.1] at hc
  omega

/-- A diagram on two strands placed on the two edges that merge at the vertex is sent to its
class. -/
theorem pushTerm_place (D : StrandDiagram 2) :
    pushTerm K (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] D) =
      ArrowAlgebra.of K D := by
  have hon : OnVertex (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] D)
      ((D.1 0).map ofEnd) ((D.1 1).map ofEnd) [] := by
    refine ⟨rfl, rfl, rfl, rfl, List.Perm.of_eq ?_⟩
    change [(End.tangle 0, [] ++ ((D.1 0).map ofEnd ++ []), End.leg 0 2),
      (End.tangle 1, [] ++ ((D.1 1).map ofEnd ++ []), End.leg 0 1),
      (End.leg 0 0, [] ++ [], End.tangle 2)] = _
    rw [List.nil_append, List.nil_append, List.append_nil, List.append_nil]
    rfl
  have hval := StrandDiagram.valid_place (vertex true) ![End.tangle 0, End.tangle 1] D
    (by decide) (by decide) (by
      intro i
      fin_cases i
      · exact ⟨(End.tangle 0, [], End.leg 0 2), List.mem_cons_self, rfl⟩
      · exact ⟨(End.tangle 1, [], End.leg 0 1), List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
  have hw : pushWord ∅ (D.1 0) (D.1 1) [] = D.1 := by
    funext i
    fin_cases i
    · exact List.append_nil _
    · exact List.append_nil _
  rw [pushTerm_of_onVertex hval hon, arrows_map_ofEnd, arrows_map_ofEnd]
  change ∑ S ∈ (∅ : Finset (ℕ ⊕ ℕ)).powerset,
    ArrowAlgebra.of K (ofWord (pushWord S (D.1 0) (D.1 1) [])) = _
  rw [Finset.powerset_empty, Finset.sum_singleton, hw]
  exact congrArg (ArrowAlgebra.of K) (dif_pos D.2)

end VertexPush

namespace ArrowSpace

/-- The injectivity in Lemma 4.6 of Bar-Natan and Dancso, *Finite type invariants of w-knotted
objects II*, for the relations of arrow diagrams on orientable skeleta: there is a linear map
from the formal combinations of arrow diagrams to the algebra of arrow diagrams on two strands
that vanishes on these relations and sends every combination of diagrams on two strands, placed
on the two edges that merge at a vertex, to its class. The map pushes the arrow ends off the
stem of the vertex, as the relation VI does. So placing on these two edges adds no relation
between arrow diagrams on two strands. -/
theorem exists_vertexPush (K : Type*) [Field K] :
    ∃ Φ : (Diagram Unit →₀ K) →ₗ[K] ArrowAlgebra K 2,
      (∀ r ∈ ArrowRel K true, Φ r = 0) ∧
      ∀ x : MonoidAlgebra K (StrandDiagram 2),
        Φ (Finsupp.mapDomain
          (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]) x.coeff) =
            ArrowAlgebra.mk K 2 x := by
  refine ⟨VertexPush.pushLin K, fun r hr => ?_, fun x => ?_⟩
  · refine forall_mem_arrowRel K true (P := fun r => VertexPush.pushLin K r = 0)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr
    · intro d d' hd hd' h
      rw [map_sub, VertexPush.pushLin_single, VertexPush.pushLin_single,
        VertexPush.pushTerm_eq_of_same hd hd' h, sub_self]
    · intro d σ hd hd'
      rw [map_sub, VertexPush.pushLin_single, VertexPush.pushLin_single,
        VertexPush.pushTerm_mapMarks hd σ hd', sub_self]
    · exact fun d a b hd ha hb hab => VertexPush.pushLin_tc hd ha hb hab
    · exact fun d a b hd ha hb hab => VertexPush.pushLin_fourT hd ha hb hab
    · exact fun d a hd ha => VertexPush.pushLin_ri hd ha
    · exact fun d v m hd hv hm hw => VertexPush.pushLin_vi hd hv hm hw
    · exact fun d k a _ hk _ => VertexPush.pushLin_cp hk a
    · exact fun h => absurd h (by decide)
    · exact fun h => absurd h (by decide)
    · exact fun h => absurd h (by decide)
    · exact fun h => absurd h (by decide)
    · exact fun h => absurd h (by decide)
  · refine MonoidAlgebra.induction_linear x ?_ ?_ ?_
    · change VertexPush.pushLin K (Finsupp.mapDomain _ 0) = _
      rw [Finsupp.mapDomain_zero, map_zero, map_zero]
    · intro y z hy hz
      change VertexPush.pushLin K (Finsupp.mapDomain _ (y.coeff + z.coeff)) = _
      rw [Finsupp.mapDomain_add, map_add, map_add, hy, hz]
    · intro D r
      rw [MonoidAlgebra.coeff_single, Finsupp.mapDomain_single, VertexPush.pushLin_single,
        VertexPush.pushTerm_place]
      unfold ArrowAlgebra.of
      rw [← map_smul, MonoidAlgebra.smul_single', mul_one]

end ArrowSpace

end WFoamB
