/-
Splitting a vertex and sliding an edge over the next one.
-/
import Canon.Lemmas.Surface.FatGraph.Collapse
import Canon.Lemmas.Surface.FatGraph.CyclicOrder
import Canon.Lemmas.Surface.FatGraph.Order
import Canon.Lemmas.Surface.FatGraph.RealisedComp

/-!
# Splitting a vertex, sliding an edge

Let `a` be a dart and `b` the next one at its vertex.  Splitting the vertex gives a new edge with
`a` and `b` at its far end; the new edge and the edge of `a` can both be collapsed.  Collapsing
the first gives the graph back, collapsing the second gives the graph in which `b` starts at
the head of `a`.

* `Surface.FatGraph.splitVertexGraph`, `Surface.FatGraph.slideGraph`: the two graphs.
* `Surface.FatGraph.WalkMap.next_eq_of_chain`: a criterion for collapses.
* `Surface.FatGraph.CanSlide.isEdgeCollapse_collapseOld`, `CanSlide.isEdgeCollapse_collapseNew`: the
  two collapses.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-- The boundary cycles are kept as soon as every dart is followed, after darts with empty images,
by one over the next dart. -/
theorem WalkMap.next_eq_of_chain {w : WalkMap G H}
    (h : ∀ a a', w.word a = [a'] → ∃ n, 0 < n ∧
      (∀ i, 0 < i → i < n → w.word (G.next^[i] a) = []) ∧
      w.word (G.next^[n] a) = [H.next a'])
    (a : G.Dart) (a' : H.Dart) (n : ℕ) (ha : w.word a = [a']) (hn : 0 < n)
    (hnil : ∀ i, 0 < i → i < n → w.word (G.next^[i] a) = []) (b' : H.Dart)
    (hb : w.word (G.next^[n] a) = [b']) : H.next a' = b' := by
  obtain ⟨m, hm, hmnil, hmb⟩ := h a a' ha
  rcases lt_trichotomy n m with l | rfl | l
  · exact absurd ((hmnil n hn l).symm.trans hb) (List.cons_ne_nil _ _).symm
  · exact (List.singleton_inj.1 (hmb.symm.trans hb))
  · exact absurd ((hnil m hm l).symm.trans hmb) (List.cons_ne_nil _ _).symm

variable (a : G.Dart)

/-- The graph in which the vertex of `a` is split by a new edge, the darts `a` and `G.σ a` at its
far end. -/
@[reducible] def splitVertexGraph (G : FatGraph) (a : G.Dart) : FatGraph where
  Dart := G.Dart ⊕ Bool
  σ := Equiv.sumCongr G.σ (Equiv.refl Bool) * Equiv.swap (.inl (G.σ⁻¹ a)) (.inr true) *
    Equiv.swap (.inl (G.σ a)) (.inr false) * Equiv.swap (.inr true) (.inr false)
  τ := Sum.map G.τ not
  τ_τ := by rintro (d | b) <;> simp [G.τ_τ]
  τ_ne := by rintro (d | b) <;> simp [G.τ_ne]
  marked := ∅
  σ_mem_marked := fun _ => Iff.rfl

/-- The graph in which the dart after `a` is slid to the head of `a`. -/
@[reducible] def slideGraph (G : FatGraph) (a : G.Dart) : FatGraph where
  Dart := G.Dart
  σ := G.σ * Equiv.swap a (G.σ a) * Equiv.swap (G.σ⁻¹ (G.τ a)) (G.σ a)
  τ := G.τ
  τ_τ := G.τ_τ
  τ_ne := G.τ_ne
  marked := ∅
  σ_mem_marked := fun _ => Iff.rfl

/-- An edge which is no loop has another dart at its tail, the next one, when it is not alone
there. -/
structure CanSlide (G : FatGraph) (a : G.Dart) : Prop where
  /-- The next dart is another one. -/
  σ_ne : G.σ a ≠ a
  /-- The edge is no loop. -/
  not_loop : ¬ G.SameVertex a (G.τ a)
  /-- The next edge is no loop. -/
  not_loop_next : ¬ G.SameVertex (G.σ a) (G.τ (G.σ a))

namespace CanSlide

variable {a} (ha : G.CanSlide a)

include ha

/-- The tail dart is not the second head. -/
theorem ne_τ_next : a ≠ G.τ (G.σ a) := fun e =>
  ha.not_loop_next ((sameVertex_σ a).symm.trans (e ▸ SameVertex.refl G a))

/-- The first head is not the second tail dart. -/
theorem τ_ne_next : G.τ a ≠ G.σ a := fun e => ha.not_loop (e ▸ sameVertex_σ a)

/-- The dart before is another one. -/
theorem pred_ne : G.σ⁻¹ a ≠ a := fun e =>
  ha.σ_ne (Equiv.Perm.inv_eq_iff_eq.1 e).symm

/-- The dart before the head is not at the tail. -/
theorem pred_head_notMem : ¬ G.SameVertex a (G.σ⁻¹ (G.τ a)) := fun k => ha.not_loop
  (k.trans (by simpa using sameVertex_σ (G.σ⁻¹ (G.τ a))))

/-- The dart before the head is neither of the two darts. -/
theorem pred_head_ne : G.σ⁻¹ (G.τ a) ≠ a ∧ G.σ⁻¹ (G.τ a) ≠ G.σ a :=
  ⟨fun e => ha.pred_head_notMem (by rw [e]),
    fun e => ha.pred_head_notMem (by rw [e]; exact sameVertex_σ a)⟩

/-! ### The rotations -/

/-- After the slide the dart is followed by the one after the next. -/
theorem slide_σ_self : (slideGraph G a).σ a = G.σ (G.σ a) := by
  show G.σ (Equiv.swap a (G.σ a) (Equiv.swap (G.σ⁻¹ (G.τ a)) (G.σ a) a)) = _
  rw [Equiv.swap_apply_of_ne_of_ne ha.pred_head_ne.1.symm ha.σ_ne.symm, Equiv.swap_apply_left]

omit ha in
/-- After the slide the dart before the head is followed by the slid dart. -/
theorem slide_σ_pred : (slideGraph G a).σ (G.σ⁻¹ (G.τ a)) = G.σ a := by
  show G.σ (Equiv.swap a (G.σ a) (Equiv.swap (G.σ⁻¹ (G.τ a)) (G.σ a) _)) = _
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- After the slide the slid dart is followed by the head. -/
theorem slide_σ_next : (slideGraph G a).σ (G.σ a) = G.τ a := by
  show G.σ (Equiv.swap a (G.σ a) (Equiv.swap (G.σ⁻¹ (G.τ a)) (G.σ a) (G.σ a))) = _
  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha.pred_head_ne.1 ha.pred_head_ne.2]
  exact G.σ.apply_symm_apply _

omit ha in
/-- Elsewhere the slide keeps the rotation. -/
theorem slide_σ_other {d : G.Dart} (h₁ : d ≠ a) (h₂ : d ≠ G.σ a)
    (h₃ : d ≠ G.σ⁻¹ (G.τ a)) : (slideGraph G a).σ d = G.σ d := by
  show G.σ (Equiv.swap a (G.σ a) (Equiv.swap (G.σ⁻¹ (G.τ a)) (G.σ a) d)) = _
  rw [Equiv.swap_apply_of_ne_of_ne h₃ h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

omit ha in
/-- The rotation of the split graph, step by step. -/
theorem split_σ_apply (x : G.Dart ⊕ Bool) : (splitVertexGraph G a).σ x =
    Sum.map G.σ id (Equiv.swap (.inl (G.σ⁻¹ a)) (.inr true)
      (Equiv.swap (.inl (G.σ a)) (.inr false) (Equiv.swap (.inr true) (.inr false) x))) :=
  rfl

omit ha in
/-- The next dart is followed by the far end of the new edge. -/
theorem split_σ_next : (splitVertexGraph G a).σ (.inl (G.σ a)) = .inr false := by
  rw [split_σ_apply, Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr,
    Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (by simp)]
  rfl

omit ha in
/-- The dart before is followed by the near end of the new edge. -/
theorem split_σ_pred (h : G.σ⁻¹ a ≠ G.σ a) :
    (splitVertexGraph G a).σ (.inl (G.σ⁻¹ a)) = .inr true := by
  rw [split_σ_apply, Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr,
    Equiv.swap_apply_of_ne_of_ne (fun e => h (Sum.inl.inj e)) Sum.inl_ne_inr,
    Equiv.swap_apply_left]
  rfl

omit ha in
/-- The far end is followed by the dart. -/
theorem split_σ_far : (splitVertexGraph G a).σ (.inr false) = .inl a := by
  rw [split_σ_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (by simp),
    Equiv.swap_apply_right]
  exact congrArg Sum.inl (G.σ.apply_symm_apply a)

omit ha in
/-- The near end is followed by the dart after the next, if there is one. -/
theorem split_σ_near : (splitVertexGraph G a).σ (.inr true) =
    if G.σ⁻¹ a = G.σ a then .inr true else .inl (G.σ (G.σ a)) := by
  rw [split_σ_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  split_ifs with h
  · rw [h, Equiv.swap_apply_left]
    rfl
  · rw [Equiv.swap_apply_of_ne_of_ne (fun e => h (Sum.inl.inj e).symm) Sum.inl_ne_inr]
    rfl

omit ha in
/-- Elsewhere the splitting keeps the rotation. -/
theorem split_σ_other {d : G.Dart} (h₁ : d ≠ G.σ⁻¹ a) (h₂ : d ≠ G.σ a) :
    (splitVertexGraph G a).σ (.inl d) = .inl (G.σ d) := by
  rw [split_σ_apply, Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr,
    Equiv.swap_apply_of_ne_of_ne (fun e => h₂ (Sum.inl.inj e)) Sum.inl_ne_inr,
    Equiv.swap_apply_of_ne_of_ne (fun e => h₁ (Sum.inl.inj e)) Sum.inl_ne_inr]
  rfl

/-- The far end of the new edge has the two darts and no others. -/
theorem split_sameVertex_far {x : (splitVertexGraph G a).Dart}
    (h : (splitVertexGraph G a).SameVertex (.inr false) x) :
    x = .inr false ∨ x = .inl a ∨ x = .inl (G.σ a) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih with e | e | e <;> rw [e]
    · exact Or.inr (Or.inl split_σ_far)
    · refine Or.inr (Or.inr (split_σ_other (fun k => ha.pred_ne k.symm) ha.σ_ne.symm))
    · exact Or.inl split_σ_next

/-! ### The maps of graphs -/

/-- The split vertex collapsed again. -/
def collapseNew (G : FatGraph) (a : G.Dart) : WalkMap (splitVertexGraph G a) G where
  base := Sum.elim id fun _ => a
  word := Sum.elim (fun d => [d]) fun _ => []
  base_σ := by
    have key : ∀ x, G.SameVertex (Sum.elim id (fun _ => a) x)
        (Sum.elim id (fun _ => a) ((splitVertexGraph G a).σ x)) := by
      rintro (d | _ | _)
      · by_cases h₁ : d = G.σ a
        · rw [h₁, split_σ_next]
          exact (sameVertex_σ a).symm
        by_cases h₂ : d = G.σ⁻¹ a
        · rw [h₂, split_σ_pred fun e => h₁ (h₂.trans e)]
          simpa using sameVertex_σ (G.σ⁻¹ a)
        · rw [split_σ_other h₂ h₁]
          exact sameVertex_σ d
      · rw [split_σ_far]
        exact SameVertex.refl G a
      · rw [split_σ_near]
        split_ifs
        · exact SameVertex.refl G a
        · exact (sameVertex_σ a).trans (sameVertex_σ _)
    exact key
  word_τ := by rintro (d | b) <;> rfl
  isWalk := by
    rintro (d | b)
    · exact isWalk_singleton d
    · exact SameVertex.refl G a

/-- The image in the slid graph of a dart of the split graph. -/
def slideWord (G : FatGraph) (a : G.Dart) : G.Dart ⊕ Bool → List G.Dart
  | .inl d => if d = a ∨ d = G.τ a then [] else [d]
  | .inr b => if b then [a] else [G.τ a]

/-- The image of the vertex of a dart of the split graph. -/
def slideBase (G : FatGraph) (a : G.Dart) : G.Dart ⊕ Bool → G.Dart
  | .inl d => if d = a then G.τ a else d
  | .inr b => if b then a else G.τ a

/-- The split vertex collapsed along the edge of `a`. -/
def collapseOld : WalkMap (splitVertexGraph G a) (slideGraph G a) where
  base := slideBase G a
  word := slideWord G a
  base_σ := by
    have hW : ∀ x y : G.Dart, (slideGraph G a).σ x = y → (slideGraph G a).SameVertex x y :=
      fun x y e => e ▸ sameVertex_σ (G := slideGraph G a) x
    have hb : ∀ {d : G.Dart}, d ≠ a → slideBase G a (.inl d) = d := fun h => if_neg h
    have ha' : slideBase G a (.inl a) = G.τ a := if_pos rfl
    have key : ∀ x, (slideGraph G a).SameVertex (slideBase G a x)
        (slideBase G a ((splitVertexGraph G a).σ x)) := by
      rintro (d | _ | _)
      · by_cases h₁ : d = G.σ a
        · rw [h₁, split_σ_next, hb ha.σ_ne]
          exact hW _ _ ha.slide_σ_next
        by_cases h₂ : d = G.σ⁻¹ a
        · rw [h₂, split_σ_pred fun e => h₁ (h₂.trans e), hb ha.pred_ne]
          refine hW _ _ ((slide_σ_other ha.pred_ne (fun e => h₁ (h₂.trans e)) fun e => ?_).trans
            (G.σ.apply_symm_apply a))
          exact G.τ_ne a (G.σ⁻¹.injective e.symm)
        rw [split_σ_other h₂ h₁]
        by_cases h₃ : d = a
        · rw [h₃, ha', hb ha.σ_ne]
          exact (hW _ _ ha.slide_σ_next).symm
        have h₄ : G.σ d ≠ a := fun e => h₂ (by rw [← e]; simp)
        rw [hb h₃, hb h₄]
        by_cases h₅ : d = G.σ⁻¹ (G.τ a)
        · refine (hW _ _ (h₅ ▸ slide_σ_pred : (slideGraph G a).σ d = G.σ a)).trans ?_
          exact (hW _ _ ha.slide_σ_next).trans (by rw [h₅]; simp [SameVertex.refl])
        · exact hW _ _ (slide_σ_other h₃ h₁ h₅)
      · rw [split_σ_far, ha']
        exact SameVertex.refl _ _
      · rw [split_σ_near]
        split_ifs with h
        · exact SameVertex.refl _ _
        · have h₄ : G.σ (G.σ a) ≠ a := fun e => h (Equiv.Perm.inv_eq_iff_eq.2 e.symm)
          rw [hb h₄]
          exact hW _ _ ha.slide_σ_self
    exact key
  word_τ := by
    rintro (d | b)
    · show slideWord G a (.inl (G.τ d)) = G.revWalk (slideWord G a (.inl d))
      by_cases h : d = a ∨ d = G.τ a
      · rw [slideWord, slideWord, if_pos h, if_pos ?_]
        · rfl
        · rcases h with rfl | rfl
          exacts [Or.inr rfl, Or.inl (G.τ_τ a)]
      · rw [slideWord, slideWord, if_neg h, if_neg ?_]
        · rfl
        · rintro (e | e)
          · exact h (Or.inr (by rw [← e, G.τ_τ]))
          · exact h (Or.inl (by rw [← G.τ_τ d, e, G.τ_τ]))
    · cases b
      · show [a] = [G.τ (G.τ a)]
        rw [G.τ_τ]
      · rfl
  isWalk := by
    rintro (d | b)
    · show (slideGraph G a).IsWalk (slideBase G a (.inl d)) (slideWord G a (.inl d))
        (slideBase G a (.inl (G.τ d)))
      by_cases h : d = a ∨ d = G.τ a
      · rw [slideWord, if_pos h]
        rcases h with rfl | rfl
        · simp [slideBase, G.τ_ne, SameVertex.refl]
        · simp [slideBase, G.τ_ne, G.τ_τ, SameVertex.refl]
      · rw [slideWord, if_neg h, slideBase, if_neg fun e => h (Or.inl e), slideBase,
          if_neg fun e => h (Or.inr (by rw [← e, G.τ_τ]))]
        exact isWalk_singleton (G := slideGraph G a) d
    · cases b
      · show (slideGraph G a).IsWalk (G.τ a) [G.τ a] a
        have := isWalk_singleton (G := slideGraph G a) (G.τ a)
        rwa [show (slideGraph G a).τ (G.τ a) = a from G.τ_τ a] at this
      · exact isWalk_singleton (G := slideGraph G a) a

/-- A dart at the far end of the new edge, or not. -/
def farPath (G : FatGraph) (a d : G.Dart) : List (G.Dart ⊕ Bool) :=
  if d = a ∨ d = G.σ a then [.inr true] else []

/-- The dart of the split graph at the image of the vertex of a dart. -/
def splitBase (G : FatGraph) (a d : G.Dart) : G.Dart ⊕ Bool :=
  if d = a ∨ d = G.σ a then .inr true else .inl d

/-- The inverse of the collapse of the new edge. -/
def expandNew : WalkMap G (splitVertexGraph G a) where
  base := splitBase G a
  word d := farPath G a d ++ [.inl d] ++ (splitVertexGraph G a).revWalk (farPath G a (G.τ d))
  base_σ d := by
    have hZ : ∀ x y, (splitVertexGraph G a).σ x = y → (splitVertexGraph G a).SameVertex x y :=
      fun x y e => e ▸ sameVertex_σ (G := splitVertexGraph G a) x
    by_cases h₁ : d = G.σ a
    · subst h₁
      by_cases h₂ : G.σ (G.σ a) = a
      · rw [h₂, splitBase, splitBase, if_pos (Or.inr rfl), if_pos (Or.inl rfl)]
      · rw [splitBase, splitBase, if_pos (Or.inr rfl), if_neg ?_]
        · refine hZ _ _ ?_
          rw [split_σ_near, if_neg fun e => h₂ (Equiv.Perm.inv_eq_iff_eq.1 e).symm]
        · exact fun e => e.elim h₂ fun e => ha.σ_ne (G.σ.injective e)
    by_cases h₂ : d = G.σ⁻¹ a
    · subst h₂
      rw [splitBase, splitBase, if_neg (not_or.2 ⟨ha.pred_ne, h₁⟩),
        if_pos (Or.inl (show G.σ (G.σ⁻¹ a) = a by simp))]
      exact hZ _ _ (split_σ_pred h₁)
    by_cases h₃ : d = a
    · subst h₃
      rw [splitBase, splitBase, if_pos (Or.inl rfl), if_pos (Or.inr rfl)]
    rw [splitBase, splitBase, if_neg (not_or.2 ⟨h₃, h₁⟩), if_neg ?_]
    · exact hZ _ _ (split_σ_other h₂ h₁)
    · exact fun e => e.elim (fun e => h₂ (by rw [← e]; simp)) fun e => h₃ (G.σ.injective e)
  word_τ d := by
    show farPath G a (G.τ d) ++ [Sum.inl (G.τ d)] ++
        (splitVertexGraph G a).revWalk (farPath G a (G.τ (G.τ d))) =
      (splitVertexGraph G a).revWalk (farPath G a d ++ [Sum.inl d] ++
        (splitVertexGraph G a).revWalk (farPath G a (G.τ d)))
    rw [G.τ_τ, revWalk_append (G := splitVertexGraph G a),
      revWalk_append (G := splitVertexGraph G a), revWalk_revWalk (G := splitVertexGraph G a),
      List.append_assoc]
    rfl
  isWalk d := by
    have hw : ∀ x, (splitVertexGraph G a).IsWalk (splitBase G a x) (farPath G a x) (.inl x) := by
      intro x
      unfold splitBase farPath
      split_ifs with h
      · refine ⟨SameVertex.refl _ _, ?_⟩
        show (splitVertexGraph G a).SameVertex (.inr false) (.inl x)
        have h₁ := sameVertex_σ (G := splitVertexGraph G a) (.inr false)
        rw [split_σ_far] at h₁
        rcases h with rfl | rfl
        · exact h₁
        · have h₂ := sameVertex_σ (G := splitVertexGraph G a) (.inl (G.σ a))
          rw [split_σ_next] at h₂
          exact h₂.symm
      · exact isWalk_refl _
    exact ((hw d).append (isWalk_singleton (G := splitVertexGraph G a) (.inl d))).append
      (hw (G.τ d)).revWalk

/-! ### They are induced -/

/-- The new edge is collapsed. -/
theorem isEdgeCollapse_collapseNew :
    (collapseNew G a).IsEdgeCollapse (.inr true : (splitVertexGraph G a).Dart) := by
  have hnot : ¬ (splitVertexGraph G a).SameVertex (.inr true) (.inr false) := fun k => by
    rcases ha.split_sameVertex_far k.symm with e | e | e <;> simp at e
  refine ⟨hnot, Or.inr ?_, ?_, ?_, fun d => ⟨.inl d, rfl⟩, ?_,
    WalkMap.next_eq_of_chain ?_⟩
  · show (splitVertexGraph G a).σ (.inr false) ≠ .inr false
    rw [split_σ_far]
    exact Sum.inl_ne_inr
  · rintro (d | _ | _) <;> simp [collapseNew]
  · rintro (d | b) <;> simp [collapseNew]
  · rintro (d | b) (e | c) a' h h' <;> simp [collapseNew] at h h'
    rw [h, h']
  rintro (d | b) a' h <;> simp [collapseNew] at h
  subst h
  have step : ∀ n x y, (splitVertexGraph G a).next^[n] (.inl d) = x →
      (splitVertexGraph G a).σ ((splitVertexGraph G a).τ x) = y →
        (splitVertexGraph G a).next^[n + 1] (.inl d) = y := fun n x y e e' => by
    rw [Function.iterate_succ_apply', e]
    exact e'
  by_cases h₁ : G.τ d = G.σ a
  · have e₁ := step 0 _ _ rfl ((congrArg (fun x => (splitVertexGraph G a).σ (.inl x)) h₁).trans
      split_σ_next)
    by_cases h : G.σ⁻¹ a = G.σ a
    · have e₂ := step 1 _ (.inr true) e₁ (by
        show (splitVertexGraph G a).σ (.inr true) = _
        rw [split_σ_near, if_pos h])
      have e₃ := step 2 _ (.inl a) e₂ split_σ_far
      refine ⟨3, by omega, fun i h0 hi => ?_, ?_⟩
      · interval_cases i
        · rw [e₁]; rfl
        · rw [e₂]; rfl
      · rw [e₃]
        show [a] = [G.σ (G.τ d)]
        rw [h₁, ← h, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    · have e₂ := step 1 _ (.inl (G.σ (G.σ a))) e₁ (by
        show (splitVertexGraph G a).σ (.inr true) = _
        rw [split_σ_near, if_neg h])
      refine ⟨2, by omega, fun i h0 hi => ?_, ?_⟩
      · interval_cases i
        rw [e₁]; rfl
      · rw [e₂]
        show [G.σ (G.σ a)] = [G.σ (G.τ d)]
        rw [h₁]
  by_cases h₂ : G.τ d = G.σ⁻¹ a
  · have e₁ := step 0 _ _ rfl ((congrArg (fun x => (splitVertexGraph G a).σ (.inl x)) h₂).trans
      (split_σ_pred fun e => h₁ (h₂.trans e)))
    have e₂ := step 1 _ (.inl a) e₁ split_σ_far
    refine ⟨2, by omega, fun i h0 hi => ?_, ?_⟩
    · interval_cases i
      rw [e₁]; rfl
    · rw [e₂]
      show [a] = [G.σ (G.τ d)]
      rw [h₂, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  · refine ⟨1, by omega, fun i h0 hi => by omega, ?_⟩
    rw [step 0 _ _ rfl (split_σ_other h₂ h₁)]
    rfl

/-- The old edge is collapsed. -/
theorem isEdgeCollapse_collapseOld :
    ha.collapseOld.IsEdgeCollapse (.inl a : (splitVertexGraph G a).Dart) := by
  have hnot : ¬ (splitVertexGraph G a).SameVertex (.inl a) (.inl (G.τ a)) := fun k => by
    have h₁ := sameVertex_σ (G := splitVertexGraph G a) (.inr false)
    rw [split_σ_far] at h₁
    rcases ha.split_sameVertex_far (h₁.trans k) with e | e | e <;> simp at e
    exacts [G.τ_ne a e, ha.τ_ne_next e]
  have hσa : (splitVertexGraph G a).σ (.inl a) = .inl (G.σ a) :=
    split_σ_other (fun k => ha.pred_ne k.symm) ha.σ_ne.symm
  have hnil : ∀ {d : G.Dart}, d = a ∨ d = G.τ a → slideWord G a (.inl d) = [] := fun h => if_pos h
  have hone : ∀ {d : G.Dart}, ¬ (d = a ∨ d = G.τ a) → slideWord G a (.inl d) = [d] :=
    fun h => if_neg h
  refine ⟨hnot, Or.inl ?_, ?_, ?_, ?_, ?_, WalkMap.next_eq_of_chain ?_⟩
  · rw [hσa]
    exact fun e => ha.σ_ne (Sum.inl.inj e)
  · rintro (d | b)
    · show slideWord G a (.inl d) = [] ↔ Sum.inl d = (Sum.inl a : G.Dart ⊕ Bool) ∨
        Sum.inl d = (Sum.inl (G.τ a) : G.Dart ⊕ Bool)
      simp only [Sum.inl.injEq]
      by_cases h : d = a ∨ d = G.τ a
      · exact iff_of_true (hnil h) h
      · exact iff_of_false (by rw [hone h]; exact List.cons_ne_nil _ _) h
    · cases b <;> simp [collapseOld, slideWord]
  · rintro (d | _ | _) <;> simp [collapseOld, slideWord]
    split_ifs <;> simp
  · intro d
    by_cases h : d = a
    · exact ⟨.inr true, congrArg (fun x => [x]) h.symm⟩
    by_cases h' : d = G.τ a
    · exact ⟨.inr false, congrArg (fun x => [x]) h'.symm⟩
    · exact ⟨.inl d, hone (not_or.2 ⟨h, h'⟩)⟩
  · -- the images of the kept darts
    have key : ∀ (x : (splitVertexGraph G a).Dart) a', slideWord G a x = [a'] →
        (x = .inr true ∧ a' = a) ∨ (x = .inr false ∧ a' = G.τ a) ∨
          (x = .inl a' ∧ a' ≠ a ∧ a' ≠ G.τ a) := by
      rintro (d | _ | _) a' h
      · by_cases hd : d = a ∨ d = G.τ a
        · rw [hnil hd] at h
          cases h
        · obtain rfl := List.singleton_inj.1 ((hone hd).symm.trans h)
          exact Or.inr (Or.inr ⟨rfl, not_or.1 hd⟩)
      · exact Or.inr (Or.inl ⟨rfl, (List.singleton_inj.1 h).symm⟩)
      · exact Or.inl ⟨rfl, (List.singleton_inj.1 h).symm⟩
    intro x y a' h h'
    have := G.τ_ne a
    rcases key x a' h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩ <;>
      rcases key y a' h' with ⟨k₁, k₂⟩ | ⟨k₁, k₂⟩ | ⟨k₁, k₂, k₃⟩ <;>
      first
        | exact h₁.trans k₁.symm
        | exact absurd h₂ k₂
        | exact absurd h₂ k₃
        | exact absurd k₂ h₂
        | exact absurd k₂ h₃
        | exact absurd (h₂.symm.trans k₂) (G.τ_ne a).symm
        | exact absurd (h₂.symm.trans k₂) (G.τ_ne a)
  rintro x a' hx
  have step : ∀ n y z, (splitVertexGraph G a).next^[n] x = y →
      (splitVertexGraph G a).σ ((splitVertexGraph G a).τ y) = z →
        (splitVertexGraph G a).next^[n + 1] x = z := fun n y z e e' => by
    rw [Function.iterate_succ_apply', e]
    exact e'
  have hb : ¬ (G.σ a = a ∨ G.σ a = G.τ a) := not_or.2 ⟨ha.σ_ne, ha.τ_ne_next.symm⟩
  rcases x with d | b
  · simp only [collapseOld, slideWord] at hx
    split_ifs at hx with hd
    obtain rfl : d = a' := List.singleton_inj.1 hx
    show ∃ n, 0 < n ∧ _ ∧ slideWord G a _ = [(slideGraph G a).σ (G.τ d)]
    by_cases h₁ : G.τ d = G.σ a
    · refine ⟨1, by omega, fun i h0 hi => by omega, ?_⟩
      rw [step 0 _ _ rfl ((congrArg (fun x => (splitVertexGraph G a).σ (.inl x)) h₁).trans
        split_σ_next), h₁, ha.slide_σ_next]
      rfl
    by_cases h₂ : G.τ d = G.σ⁻¹ a
    · refine ⟨1, by omega, fun i h0 hi => by omega, ?_⟩
      rw [step 0 _ _ rfl ((congrArg (fun x => (splitVertexGraph G a).σ (.inl x)) h₂).trans
        (split_σ_pred fun e => h₁ (h₂.trans e))), h₂, slide_σ_other ha.pred_ne
        (fun e => h₁ (h₂.trans e)) fun e => G.τ_ne a (G.σ⁻¹.injective e.symm)]
      exact (congrArg (fun x => [x]) (G.σ.apply_symm_apply a)).symm
    have h₃ : G.τ d ≠ a := fun e => hd (Or.inr (by rw [← e, G.τ_τ]))
    have e₁ := step 0 _ _ rfl (split_σ_other h₂ h₁ :
      (splitVertexGraph G a).σ (.inl (G.τ d)) = _)
    by_cases h₄ : G.τ d = G.σ⁻¹ (G.τ a)
    · rw [h₄, Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at e₁
      have e₂ := step 1 _ (.inl (G.σ a)) e₁ (by
        show (splitVertexGraph G a).σ (.inl (G.τ (G.τ a))) = _
        rw [G.τ_τ, hσa])
      refine ⟨2, by omega, fun i h0 hi => ?_, ?_⟩
      · interval_cases i
        rw [e₁]
        exact hnil (Or.inr rfl)
      · rw [e₂, h₄, slide_σ_pred]
        exact hone hb
    · refine ⟨1, by omega, fun i h0 hi => by omega, ?_⟩
      rw [e₁, slide_σ_other h₃ h₁ h₄]
      exact hone (not_or.2 ⟨fun e => h₂ (by rw [← e]; simp), fun e => h₄ (by rw [← e]; simp)⟩)
  cases b
  · obtain rfl : G.τ a = a' := List.singleton_inj.1 hx
    refine ⟨1, by omega, fun i h0 hi => by omega, ?_⟩
    show slideWord G a _ = [(slideGraph G a).σ (G.τ (G.τ a))]
    rw [G.τ_τ, ha.slide_σ_self,
      step 0 _ _ rfl (split_σ_near : (splitVertexGraph G a).σ (.inr true) = _)]
    split_ifs with h
    · exact congrArg (fun x => [x]) ((Equiv.Perm.inv_eq_iff_eq.1 h))
    · exact hone (not_or.2 ⟨fun e => h (Equiv.Perm.inv_eq_iff_eq.2 e.symm), fun e =>
        ha.not_loop ((sameVertex_σ a).trans (e ▸ sameVertex_σ (G.σ a)))⟩)
  · obtain rfl : a = a' := List.singleton_inj.1 hx
    show ∃ n, 0 < n ∧ _ ∧ slideWord G a _ = [(slideGraph G a).σ (G.τ a)]
    have e₁ := step 0 _ _ rfl (split_σ_far : (splitVertexGraph G a).σ (.inr false) = _)
    have hp : G.τ a ≠ G.σ⁻¹ a := fun e => ha.not_loop (by
      rw [e]
      exact (by simpa using sameVertex_σ (G.σ⁻¹ a) : G.SameVertex (G.σ⁻¹ a) a).symm)
    have e₂ := step 1 _ _ e₁ (split_σ_other hp ha.τ_ne_next :
      (splitVertexGraph G a).σ (.inl (G.τ a)) = _)
    by_cases h₄ : G.τ a = G.σ⁻¹ (G.τ a)
    · have h₅ : G.σ (G.τ a) = G.τ a := (Equiv.Perm.inv_eq_iff_eq.1 h₄.symm).symm
      rw [h₅] at e₂
      have e₃ := step 2 _ (.inl (G.σ a)) e₂ (by
        show (splitVertexGraph G a).σ (.inl (G.τ (G.τ a))) = _
        rw [G.τ_τ, hσa])
      refine ⟨3, by omega, fun i h0 hi => ?_, ?_⟩
      · interval_cases i
        · rw [e₁]
          exact hnil (Or.inl rfl)
        · rw [e₂]
          exact hnil (Or.inr rfl)
      · rw [e₃, h₄, slide_σ_pred]
        exact hone hb
    · refine ⟨2, by omega, fun i h0 hi => ?_, ?_⟩
      · interval_cases i
        rw [e₁]
        exact hnil (Or.inl rfl)
      · rw [e₂, slide_σ_other (G.τ_ne a) ha.τ_ne_next h₄]
        refine hone (not_or.2 ⟨fun e => ?_, fun e => h₄ (Equiv.Perm.inv_eq_iff_eq.2 e.symm).symm⟩)
        exact ha.not_loop (e ▸ (sameVertex_σ (G.τ a))).symm

/-- The collapse of the new edge and its inverse compose to the identity up to homotopy. -/
theorem isInducedBy_expandNew : ∃ Φ, ha.expandNew.IsInducedBy Φ := by
  obtain ⟨Φ, hΦ⟩ := ha.isEdgeCollapse_collapseNew.exists_isInducedBy
  obtain ⟨F, hF⟩ := (collapseNew G a).exists_isSpaceMap
  obtain ⟨F', hF'⟩ := ha.expandNew.exists_isSpaceMap
  obtain ⟨M, hM⟩ := (ha.expandNew.comp (collapseNew G a)).exists_isSpaceMap
  refine ⟨Φ.symm, hΦ.symm hF hF' ?_⟩
  refine ((WalkMap.homotopic_comp (g := (collapseNew G a)) (g' := ha.expandNew)
    (w := ha.expandNew.comp (collapseNew G a)) (fun _ => SameVertex.refl _ _)
    (fun _ => PathEquiv.refl _) hF hF' hM).symm).trans ?_
  refine WalkMap.Homotopic.isSpaceMap ?_ hM (WalkMap.isSpaceMap_id _)
  let c : (splitVertexGraph G a).Dart → List (splitVertexGraph G a).Dart :=
    Sum.elim (farPath G a) fun b => if b then [] else [.inr true]
  refine ⟨c, ?_, ?_, ?_⟩
  · have hk := isWalk_singleton (G := splitVertexGraph G a) (.inr true)
    have h₁ := sameVertex_σ (G := splitVertexGraph G a) (.inr false)
    have h₂ := sameVertex_σ (G := splitVertexGraph G a) (.inl (G.σ a))
    rw [split_σ_far] at h₁
    rw [split_σ_next] at h₂
    rintro (d | _ | _)
    · show (splitVertexGraph G a).IsWalk (splitBase G a d) (farPath G a d) (.inl d)
      unfold splitBase farPath
      split_ifs with h
      · rcases h with rfl | rfl
        exacts [hk.congr_end h₁, hk.congr_end h₂.symm]
      · exact isWalk_refl _
    · show (splitVertexGraph G a).IsWalk (splitBase G a a) [.inr true] (.inr false)
      rw [splitBase, if_pos (Or.inl rfl)]
      exact hk
    · show (splitVertexGraph G a).IsWalk (splitBase G a a) [] (.inr true)
      rw [splitBase, if_pos (Or.inl rfl)]
      exact isWalk_refl _
  · rintro (d | _ | _)
    · by_cases h₁ : d = G.σ a
      · subst h₁
        rw [split_σ_next]
        simp [c, farPath]
      by_cases h₂ : d = G.σ⁻¹ a
      · subst h₂
        rw [split_σ_pred h₁]
        simp only [c, Sum.elim_inr, Sum.elim_inl, farPath, ↓reduceIte]
        rw [if_neg (not_or.2 ⟨ha.pred_ne, h₁⟩)]
      rw [split_σ_other h₂ h₁]
      show farPath G a (G.σ d) = farPath G a d
      unfold farPath
      refine if_congr ?_ rfl rfl
      constructor
      · rintro (e | e)
        · exact absurd (by rw [← e]; simp) h₂
        · exact Or.inl (G.σ.injective e)
      · rintro (e | e)
        · exact Or.inr (congrArg G.σ e)
        · exact absurd e h₁
    · rw [split_σ_far]
      simp [c, farPath]
    · rw [split_σ_near]
      split_ifs with h
      · rfl
      · have : ¬ (G.σ (G.σ a) = a ∨ G.σ (G.σ a) = G.σ a) := not_or.2
          ⟨fun e => h (Equiv.Perm.inv_eq_iff_eq.2 e.symm), fun e => ha.σ_ne (G.σ.injective e)⟩
        simp only [c, Sum.elim_inl, Sum.elim_inr, farPath]
        rw [if_neg this]
        rfl
  · intro x
    show (splitVertexGraph G a).PathEquiv [x] _
    rcases x with d | _ | _
    · show (splitVertexGraph G a).PathEquiv [Sum.inl d]
        ((splitVertexGraph G a).revWalk (farPath G a d) ++
          ha.expandNew.wordImage [d] ++ farPath G a (G.τ d))
      rw [WalkMap.wordImage_cons, WalkMap.wordImage_nil, List.append_nil]
      show (splitVertexGraph G a).PathEquiv [Sum.inl d]
        ((splitVertexGraph G a).revWalk (farPath G a d) ++ (farPath G a d ++ [Sum.inl d] ++
          (splitVertexGraph G a).revWalk (farPath G a (G.τ d))) ++ farPath G a (G.τ d))
      simp only [List.append_assoc]
      refine ((pathEquiv_revWalk_self (G := splitVertexGraph G a) (farPath G a d)).append
        ((PathEquiv.refl [Sum.inl d]).append
          (pathEquiv_revWalk_self (G := splitVertexGraph G a) (farPath G a (G.τ d))))).symm.trans ?_
      exact PathEquiv.of_eq (by simp [List.append_assoc])
    · exact PathEquiv.of_eq rfl
    · exact PathEquiv.of_eq rfl

end CanSlide

end FatGraph

end Surface

end
