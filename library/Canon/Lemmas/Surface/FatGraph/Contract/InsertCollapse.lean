/-
The blown up insertion of a collapsed edge, followed by the collapse of the edge, collapses a
forest.
-/
import Canon.Lemmas.Surface.FatGraph.Collapse.Forest
import Canon.Lemmas.Surface.FatGraph.Contract.InsertArcs

/-!
# The blown up insertion after the collapse

Collapse the edge in the blown up graph.  The blown up graph of the collapsed graph goes there by
keeping its darts and taking each piece of a circle to the pieces under it.  This collapses the
pieces under which there is none, which form a forest, and cuts the others.

* `Surface.FatGraph.IsCollapsibleEdge.blowUpEdge`: the edge can be collapsed in the blown up
  graph.
* `Surface.FatGraph.IsCollapsibleEdge.keptDart`, `Surface.FatGraph.IsCollapsibleEdge.pieceDart`:
  the darts of that collapsed graph.
* `Surface.FatGraph.IsCollapsibleEdge.isForestCollapse_insert`: a map with those words collapses
  a forest.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph} {e : G.Dart}

theorem blowUp_next_inr_true (u : {d // d ∈ G.marked}) :
    G.blowUp.next (.inr (u, true)) = .inl (G.σ u.1) :=
  rfl

theorem blowUp_next_inr_false {u v : {d // d ∈ G.marked}} (h : G.σ⁻¹ u.1 = v.1) :
    G.blowUp.next (.inr (u, false)) = .inr (v, false) :=
  congrArg Sum.inr (Prod.ext (Subtype.ext h) rfl)

namespace IsCollapsibleEdge

variable (he : G.IsCollapsibleEdge e)

include he

/-- The successor in the collapsed graph is the first iterate of the successor which stays. -/
theorem next_eq_of_iterate {z t : (G.collapseEdge he).Dart} {n : ℕ} (hn : 0 < n)
    (hi : ∀ i, 0 < i → i < n → G.OnEdge e (G.next^[i] z.1)) (ht : G.next^[n] z.1 = t.1) :
    (G.collapseEdge he).next z = t := by
  obtain ⟨m, hm, hm0, hmi⟩ := he.exists_next_iterate n z (ht.symm ▸ t.2)
  obtain rfl : m = 1 := by
    by_contra c
    obtain ⟨j, hj, hj', hje⟩ := hmi 1 Nat.one_pos (by have := hm0 hn; omega)
    exact ((G.collapseEdge he).next^[1] z).2 (hje ▸ hi j hj hj')
  exact Subtype.ext (hm.trans ht)

theorem next_eq₁ {z t : (G.collapseEdge he).Dart} (h : G.next z.1 = t.1) :
    (G.collapseEdge he).next z = t :=
  he.next_eq_of_iterate Nat.one_pos (fun i h₁ h₂ => by omega) h

theorem next_eq₂ {z t : (G.collapseEdge he).Dart} {a : G.Dart} (h₁ : G.next z.1 = a)
    (ha : G.OnEdge e a) (h₂ : G.next a = t.1) : (G.collapseEdge he).next z = t := by
  refine he.next_eq_of_iterate Nat.two_pos (fun i hi hi' => ?_) ?_
  · obtain rfl : i = 1 := by omega
    show G.OnEdge e (G.next z.1)
    rw [h₁]
    exact ha
  · show G.next (G.next z.1) = t.1
    rw [h₁, h₂]

theorem next_eq₃ {z t : (G.collapseEdge he).Dart} {a b : G.Dart} (h₁ : G.next z.1 = a)
    (ha : G.OnEdge e a) (h₂ : G.next a = b) (hb : G.OnEdge e b) (h₃ : G.next b = t.1) :
    (G.collapseEdge he).next z = t := by
  refine he.next_eq_of_iterate (show 0 < 3 by omega) (fun i hi hi' => ?_) ?_
  · rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · show G.OnEdge e (G.next z.1)
      rw [h₁]
      exact ha
    · show G.OnEdge e (G.next (G.next z.1))
      rw [h₁, h₂]
      exact hb
  · show G.next (G.next (G.next z.1)) = t.1
    rw [h₁, h₂, h₃]

/-- The edge can be collapsed in the blown up graph. -/
theorem blowUpEdge : G.blowUp.IsCollapsibleEdge (.inl e) := by
  refine ⟨fun k => he.not_loop (sameVertex_tailDart k), fun k => k, ?_⟩
  have hσE : G.blowUp.σ (.inl e) = .inl (G.σ e) := dif_neg he.notMem
  rcases he.exists_other with k | k
  · exact Or.inl fun c => k (Sum.inl.inj (hσE.symm.trans c))
  · refine Or.inr fun c => ?_
    by_cases hm : G.τ e ∈ G.marked
    · exact Sum.inr_ne_inl ((dif_pos hm).symm.trans c)
    · exact k (Sum.inl.inj ((dif_neg hm).symm.trans c))

omit he in
/-- The edge of the blown up graph. -/
theorem blowUp_onEdge_inl {d : G.Dart} :
    G.blowUp.OnEdge (.inl e) (.inl d) ↔ G.OnEdge e d :=
  ⟨fun k => k.imp (fun k => Sum.inl.inj k) fun k => Sum.inl.inj k,
    fun k => k.imp (fun k => congrArg Sum.inl k) fun k => congrArg Sum.inl k⟩

omit he in
/-- The pieces of the circles are not on the edge. -/
theorem blowUp_not_onEdge_inr (u : {d // d ∈ G.marked} × Bool) :
    ¬ G.blowUp.OnEdge (.inl e) (.inr u) :=
  fun k => k.elim Sum.inr_ne_inl Sum.inr_ne_inl

/-- A dart of the collapsed graph among those of the collapsed blown up graph. -/
def keptDart (x : (G.collapseEdge he).Dart) : (G.blowUp.collapseEdge he.blowUpEdge).Dart :=
  ⟨.inl x.1, fun k => x.2 (blowUp_onEdge_inl.1 k)⟩

/-- The piece in a place under a piece of a circle. -/
def pieceDart (u : {d // d ∈ (G.collapseEdge he).marked}) (i : ℕ) (b : Bool) :
    (G.blowUp.collapseEdge he.blowUpEdge).Dart :=
  ⟨.inr (⟨(G.σ ^ i) (G.insertBase e u.1.1), pow_mem_marked (he.insertBase_mem u.2) i⟩, b),
    blowUp_not_onEdge_inr _⟩

variable {r : WalkMap (G.collapseEdge he).blowUp (G.blowUp.collapseEdge he.blowUpEdge)}
  (hinl : ∀ x, r.word (.inl x) = [he.keptDart x])
  (hseg : ∀ u, r.word (.inr (u, true)) =
    (List.range (G.arcCount e u.1.1)).map fun i => he.pieceDart u i true)

include hseg

/-- The number of pieces under one. -/
theorem length_word_inr (u : {d // d ∈ (G.collapseEdge he).marked}) (b : Bool) :
    (r.word (.inr (u, b))).length = G.arcCount e u.1.1 := by
  have h : (r.word (.inr (u, true))).length = G.arcCount e u.1.1 := by
    rw [hseg, List.length_map, List.length_range]
  cases b
  · exact (congrArg List.length (r.word_τ (.inr (u, true)))).trans ((length_revWalk _).trans h)
  · exact h

/-- The pieces under one. -/
theorem getElem_word_inr (u : {d // d ∈ (G.collapseEdge he).marked}) (b : Bool) (i : ℕ)
    (hi : i < (r.word (.inr (u, b))).length) : (r.word (.inr (u, b)))[i] =
      he.pieceDart u (if b then i else G.arcCount e u.1.1 - 1 - i) b := by
  cases b
  · have e' : r.word (.inr (u, false)) = (G.blowUp.collapseEdge he.blowUpEdge).revWalk
        ((List.range (G.arcCount e u.1.1)).map fun i => he.pieceDart u i true) :=
      (r.word_τ (.inr (u, true))).trans (congrArg _ (hseg u))
    rw [List.getElem_of_eq e' hi]
    simp only [revWalk, List.getElem_map, List.getElem_reverse, List.length_map,
      List.length_range, List.getElem_range]
    rfl
  · rw [List.getElem_of_eq (hseg u) hi]
    simp only [List.getElem_map, List.getElem_range]
    rfl

include hinl

/-- Only pieces between two darts from the tail are collapsed. -/
theorem eq_inr_of_word_eq_nil {z : (G.collapseEdge he).blowUp.Dart} (hz : r.word z = []) :
    ∃ (u : {d // d ∈ (G.collapseEdge he).marked}) (b : Bool),
      z = .inr (u, b) ∧ G.SameVertex e u.1.1 ∧ G.σ u.1.1 ≠ e := by
  rcases z with x | ⟨u, b⟩
  · exact absurd ((hinl x).symm.trans hz) (List.cons_ne_nil _ _)
  · have h := he.length_word_inr hseg u b
    rw [hz, List.length_nil] at h
    exact ⟨u, b, rfl, arcCount_eq_zero.1 h.symm⟩

omit hinl in
/-- The first dart under a piece, backwards along a circle. -/
theorem exists_head_word_next_inr_false (k : ℕ) : ∀ u : {d // d ∈ (G.collapseEdge he).marked},
    (if G.SameVertex e u.1.1 then G.steps e u.1.1 else 0) = k → ∃ n, 0 < n ∧
      (∀ i, 0 < i → i < n →
        r.word ((G.collapseEdge he).blowUp.next^[i] (.inr (u, false))) = []) ∧
      ∃ t : (G.blowUp.collapseEdge he.blowUpEdge).Dart,
        (∃ h, t.1 = .inr (⟨G.σ⁻¹ (G.insertBase e u.1.1), h⟩, false)) ∧
        (r.word ((G.collapseEdge he).blowUp.next^[n] (.inr (u, false)))).head? = some t := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro u hk
  have hp : (G.collapseEdge he).σ⁻¹ u.1 ∈ (G.collapseEdge he).marked :=
    ((G.collapseEdge he).σ_mem_marked _).1
      ((Equiv.apply_symm_apply (G.collapseEdge he).σ u.1).symm ▸ u.2)
  let p : {d // d ∈ (G.collapseEdge he).marked} := ⟨(G.collapseEdge he).σ⁻¹ u.1, hp⟩
  have hσp : (G.collapseEdge he).σ p.1 = u.1 := Equiv.apply_symm_apply _ _
  have h₁ : (G.collapseEdge he).blowUp.next (.inr (u, false)) = .inr (p, false) :=
    blowUp_next_inr_false rfl
  have hpow : (G.σ ^ G.arcCount e p.1.1) (G.insertBase e p.1.1) = G.insertBase e u.1.1 :=
    (he.pow_arcCount p.1).trans (congrArg (G.insertBase e) (congrArg Subtype.val hσp))
  by_cases hz : G.arcCount e p.1.1 = 0
  · obtain ⟨hpl, hpσ⟩ := arcCount_eq_zero.1 hz
    have hu : u.1.1 = G.σ p.1.1 := by
      rcases he.collapse_σ_cases p.1 with c | c | c | c | c | c
      exacts [(congrArg Subtype.val hσp).symm.trans c.2.2, absurd c.2.1 hpσ, absurd c.2.1 hpσ,
        absurd hpl c.1, absurd hpl c.1, absurd hpl c.1]
    have hul : G.SameVertex e u.1.1 := hu.symm ▸ hpl.trans (sameVertex_σ _)
    have hs := steps_σ_right hpl
    rw [Nat.mod_eq_of_lt (steps_lt_self hpl fun c => p.1.2 (Or.inl c.symm)), ← hu] at hs
    rw [if_pos hul] at hk
    obtain ⟨n, hn, hni, t, ⟨hh, ht⟩, hhead⟩ := ih (G.steps e p.1.1) (by omega) p (if_pos hpl)
    rw [hz, pow_zero, Equiv.Perm.one_apply] at hpow
    refine ⟨n + 1, n.succ_pos, fun i hi hi' => ?_, t, ⟨hpow ▸ hh, ?_⟩, ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      refine (congrArg (fun z => r.word ((G.collapseEdge he).blowUp.next^[i] z)) h₁).trans ?_
      rcases i.eq_zero_or_pos with rfl | hi₀
      · exact List.length_eq_zero_iff.1 ((he.length_word_inr hseg p false).trans hz)
      · exact hni i hi₀ (by omega)
    · exact ht.trans (congrArg Sum.inr (Prod.ext (Subtype.ext (congrArg G.σ.symm hpow)) rfl))
    · exact (congrArg (fun z => (r.word ((G.collapseEdge he).blowUp.next^[n] z)).head?) h₁).trans
        hhead
  · have hlast : (G.σ ^ (G.arcCount e p.1.1 - 1)) (G.insertBase e p.1.1) =
        G.σ⁻¹ (G.insertBase e u.1.1) := by
      rw [Equiv.Perm.eq_inv_iff_eq, ← Equiv.Perm.mul_apply, ← pow_succ',
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hz), hpow]
    have hpos : 0 < (r.word (.inr (p, false))).length :=
      (Nat.pos_of_ne_zero hz).trans_eq (he.length_word_inr hseg p false).symm
    refine ⟨1, Nat.one_pos, fun i hi hi' => by omega,
      he.pieceDart p (G.arcCount e p.1.1 - 1) false,
      ⟨hlast ▸ pow_mem_marked (he.insertBase_mem p.2) _,
        congrArg Sum.inr (Prod.ext (Subtype.ext hlast) rfl)⟩, ?_⟩
    show (r.word ((G.collapseEdge he).blowUp.next (.inr (u, false)))).head? = _
    rw [h₁, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos,
      he.getElem_word_inr hseg]
    rfl

/-- Different places lie over different darts, and every dart lies under one. -/
theorem bijective_over :
    Function.Bijective
      (Strand.over : Strand r.word → (G.blowUp.collapseEdge he.blowUpEdge).Dart) := by
  have hx : ∀ x i, (hi : i < (r.word (.inl x)).length) →
      i = 0 ∧ (r.word (.inl x))[i] = he.keptDart x := fun x i hi => by
    have h1 : (r.word (.inl x)).length = 1 := congrArg List.length (hinl x)
    exact ⟨by omega, (List.getElem_of_eq (hinl x) hi).trans (List.getElem_singleton _)⟩
  constructor
  · rintro ⟨y, i, hi⟩ ⟨z, j, hj⟩ h
    change (r.word y)[i] = (r.word z)[j] at h
    rcases y with x | ⟨u, b⟩ <;> rcases z with x' | ⟨v, c⟩
    · obtain ⟨rfl, h₁⟩ := hx x i hi
      obtain ⟨rfl, h₂⟩ := hx x' j hj
      obtain rfl : x = x' :=
        Subtype.ext (Sum.inl.inj (congrArg Subtype.val (h₁.symm.trans (h.trans h₂))))
      rfl
    · exact absurd (congrArg Subtype.val
        ((hx x i hi).2.symm.trans (h.trans (he.getElem_word_inr hseg v c j hj)))) Sum.inl_ne_inr
    · exact absurd (congrArg Subtype.val
        ((he.getElem_word_inr hseg u b i hi).symm.trans (h.trans (hx x' j hj).2))) Sum.inr_ne_inl
    · have h' := Sum.inr.inj (congrArg Subtype.val
        ((he.getElem_word_inr hseg u b i hi).symm.trans
          (h.trans (he.getElem_word_inr hseg v c j hj))))
      obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 h'
      have hi' : i < G.arcCount e u.1.1 := he.length_word_inr hseg u b ▸ hi
      have hj' : j < G.arcCount e v.1.1 := he.length_word_inr hseg v b ▸ hj
      obtain ⟨huv, hij⟩ := he.arcCount_injective u.2 v.2
        (i := if b then i else G.arcCount e u.1.1 - 1 - i)
        (j := if b then j else G.arcCount e v.1.1 - 1 - j)
        (by split_ifs <;> omega) (by split_ifs <;> omega) (congrArg Subtype.val h₁)
      obtain rfl : u = v := Subtype.ext huv
      obtain rfl : i = j := by cases b <;> simp at hij <;> omega
      rfl
  · rintro ⟨d | ⟨d, b⟩, hd⟩
    · exact ⟨⟨.inl ⟨d, fun k => hd (blowUp_onEdge_inl.2 k)⟩, 0,
        (congrArg List.length (hinl _)).symm ▸ Nat.one_pos⟩,
        (hx _ 0 ((congrArg List.length (hinl _)).symm ▸ Nat.one_pos)).2⟩
    · obtain ⟨u, i, hu, hi, hid⟩ := he.exists_arcCount d.2
      have hlt : (if b then i else G.arcCount e u.1 - 1 - i) <
          (r.word (.inr (⟨u, hu⟩, b))).length := by
        rw [he.length_word_inr hseg]
        show _ < G.arcCount e u.1
        split_ifs <;> omega
      refine ⟨⟨.inr (⟨u, hu⟩, b), _, hlt⟩, (he.getElem_word_inr hseg _ b _ hlt).trans ?_⟩
      refine Subtype.ext (congrArg Sum.inr (Prod.ext (Subtype.ext ?_) rfl))
      cases b
      · show (G.σ ^ (G.arcCount e u.1 - 1 - (G.arcCount e u.1 - 1 - i))) _ = _
        rw [show G.arcCount e u.1 - 1 - (G.arcCount e u.1 - 1 - i) = i by omega]
        exact hid
      · exact hid

/-- The parts of a piece follow each other. -/
theorem next_getElem_word (z : (G.collapseEdge he).blowUp.Dart) (i : ℕ)
    (h : i + 1 < (r.word z).length) :
    (G.blowUp.collapseEdge he.blowUpEdge).next ((r.word z)[i]'(i.lt_succ_self.trans h)) =
      (r.word z)[i + 1] := by
  rcases z with x | ⟨u, b⟩
  · have h1 : (r.word (.inl x)).length = 1 := congrArg List.length (hinl x)
    omega
  have hi' : i + 1 < G.arcCount e u.1.1 := he.length_word_inr hseg u b ▸ h
  have h2 := arcCount_le (G := G) (e := e) u.1.1
  obtain rfl : i = 0 := by omega
  have hc : G.arcCount e u.1.1 = 2 := by omega
  rw [he.getElem_word_inr hseg, he.getElem_word_inr hseg, hc]
  obtain ⟨hul, huσ, hee⟩ : ¬ G.SameVertex e u.1.1 ∧ G.σ u.1.1 = G.τ e ∧ G.σ e = e := by
    unfold arcCount at hc
    split_ifs at hc with k k' k'
    all_goals first | omega | exact ⟨k, k'⟩
  have hum : G.τ e ∈ G.marked :=
    huσ ▸ (G.σ_mem_marked _).2 (he.mem_marked_of_not_sameVertex u.2 hul)
  have hb0 : G.insertBase e u.1.1 = u.1.1 := if_neg hul
  cases b
  · refine he.blowUpEdge.next_eq₁ (blowUp_next_inr_false ?_)
    show G.σ⁻¹ ((G.σ ^ 1) (G.insertBase e u.1.1)) = (G.σ ^ 0) (G.insertBase e u.1.1)
    rw [pow_one, pow_zero]
    exact Equiv.symm_apply_apply _ _
  · refine he.blowUpEdge.next_eq₃ (a := .inl (G.τ e)) (b := .inl e) ?_
      (blowUp_onEdge_inl.2 (Or.inr rfl)) ?_ (blowUp_onEdge_inl.2 (Or.inl rfl)) ?_
    · refine (blowUp_next_inr_true _).trans (congrArg Sum.inl ?_)
      show G.σ ((G.σ ^ 0) (G.insertBase e u.1.1)) = G.τ e
      rw [pow_zero, hb0]
      exact huσ
    · refine (blowUp_next_inl_of_notMem ?_).trans ?_
      · rw [G.τ_τ]
        exact he.notMem
      · exact congrArg Sum.inl ((congrArg G.σ (G.τ_τ e)).trans hee)
    · refine (blowUp_next_inl_of_mem hum).trans (congrArg Sum.inr (Prod.ext (Subtype.ext ?_) rfl))
      show G.τ e = (G.σ ^ 1) (G.insertBase e u.1.1)
      rw [hb0, pow_one, huσ]

/-- After a kept dart comes the first dart under the next piece or dart. -/
theorem exists_head_word_next_inl (x : (G.collapseEdge he).Dart) : ∃ n, 0 < n ∧
    (∀ i, 0 < i → i < n → r.word ((G.collapseEdge he).blowUp.next^[i] (.inl x)) = []) ∧
    (r.word ((G.collapseEdge he).blowUp.next^[n] (.inl x))).head? =
      some ((G.blowUp.collapseEdge he.blowUpEdge).next (he.keptDart x)) := by
  by_cases hm : G.τ x.1 ∈ G.marked
  · -- onto a circle
    have hm' : (G.collapseEdge he).τ x ∈ (G.collapseEdge he).marked := Or.inl hm
    have hul : ¬ G.SameVertex e (G.τ x.1) := fun c => he.notMem (c.mem_marked.2 hm)
    have hpos : 0 < (r.word (.inr (⟨(G.collapseEdge he).τ x, hm'⟩, true))).length := by
      rw [he.length_word_inr hseg]
      exact Nat.pos_of_ne_zero fun c => hul (arcCount_eq_zero.1 c).1
    refine ⟨1, Nat.one_pos, fun i h h' => by omega, ?_⟩
    show (r.word ((G.collapseEdge he).blowUp.next (.inl x))).head? = _
    rw [blowUp_next_inl_of_mem hm', List.head?_eq_getElem?, List.getElem?_eq_getElem hpos,
      he.getElem_word_inr hseg]
    refine congrArg some (Eq.symm (he.blowUpEdge.next_eq₁ ?_))
    refine (blowUp_next_inl_of_mem hm).trans (congrArg Sum.inr (Prod.ext (Subtype.ext ?_) rfl))
    show G.τ x.1 = (G.σ ^ 0) (G.insertBase e (G.τ x.1))
    rw [pow_zero, insertBase, if_neg hul]
    rfl
  by_cases hm' : (G.collapseEdge he).τ x ∈ (G.collapseEdge he).marked
  · -- onto the darts from the tail
    obtain ⟨hul, hem⟩ : G.SameVertex e (G.τ x.1) ∧ G.τ e ∈ G.marked :=
      (hm' : G.τ x.1 ∈ G.marked ∨ _).resolve_left hm
    by_cases hc : G.σ (G.τ x.1) = e
    · have hpos : 0 < (r.word (.inr (⟨(G.collapseEdge he).τ x, hm'⟩, true))).length := by
        rw [he.length_word_inr hseg]
        exact Nat.pos_of_ne_zero fun c => (arcCount_eq_zero.1 c).2 hc
      refine ⟨1, Nat.one_pos, fun i h h' => by omega, ?_⟩
      show (r.word ((G.collapseEdge he).blowUp.next (.inl x))).head? = _
      rw [blowUp_next_inl_of_mem hm', List.head?_eq_getElem?, List.getElem?_eq_getElem hpos,
        he.getElem_word_inr hseg]
      refine congrArg some (Eq.symm (he.blowUpEdge.next_eq₂
        ((blowUp_next_inl_of_notMem hm).trans (congrArg Sum.inl hc))
        (blowUp_onEdge_inl.2 (Or.inl rfl))
        ((blowUp_next_inl_of_mem hem).trans ?_)))
      refine congrArg Sum.inr (Prod.ext (Subtype.ext ?_) rfl)
      show G.τ e = (G.σ ^ 0) (G.insertBase e (G.τ x.1))
      rw [pow_zero, insertBase, if_pos hul]
      rfl
    · have hk : ¬ G.OnEdge e (G.σ (G.τ x.1)) := fun k => k.elim hc fun k =>
        he.not_loop ((hul.trans (sameVertex_σ _)).trans (k ▸ SameVertex.refl G _))
      have hv : ((G.collapseEdge he).σ ((G.collapseEdge he).τ x)).1 = G.σ (G.τ x.1) := if_neg hk
      refine ⟨2, by omega, fun i h h' => ?_, ?_⟩
      · obtain rfl : i = 1 := by omega
        show r.word ((G.collapseEdge he).blowUp.next (.inl x)) = []
        rw [blowUp_next_inl_of_mem hm']
        exact List.length_eq_zero_iff.1
          ((he.length_word_inr hseg _ _).trans (arcCount_eq_zero.2 ⟨hul, hc⟩))
      · show (r.word ((G.collapseEdge he).blowUp.next
          ((G.collapseEdge he).blowUp.next (.inl x)))).head? = _
        rw [blowUp_next_inl_of_mem hm', blowUp_next_inr_true, hinl]
        exact congrArg some (Eq.symm (he.blowUpEdge.next_eq₁
          ((blowUp_next_inl_of_notMem hm).trans (congrArg Sum.inl hv.symm))))
  · -- at an unmarked vertex
    refine ⟨1, Nat.one_pos, fun i h h' => by omega, ?_⟩
    show (r.word ((G.collapseEdge he).blowUp.next (.inl x))).head? = _
    rw [blowUp_next_inl_of_notMem hm', hinl]
    refine congrArg some (Eq.symm ?_)
    have hv : ((G.collapseEdge he).σ ((G.collapseEdge he).τ x)).1 =
        skipEdge G e G.σ (G.τ x.1) := rfl
    have f₁ := blowUp_next_inl_of_notMem hm
    unfold skipEdge at hv
    split_ifs at hv with k₁ k₂
    · have hemark : G.τ e ∉ G.marked := fun hem => by
        rcases k₁ with c | c
        · exact hm' (Or.inr ⟨(c ▸ sameVertex_σ (G.τ x.1) :).symm, hem⟩)
        · exact hm (((c ▸ sameVertex_σ (G.τ x.1) :) :
            G.SameVertex (G.τ x.1) _).mem_marked.2 hem)
      have hed : ∀ {d}, G.OnEdge e d → G.τ d ∉ G.marked := fun {d} k => by
        rcases k with rfl | rfl
        · exact hemark
        · rw [G.τ_τ]; exact he.notMem
      exact he.blowUpEdge.next_eq₃ f₁ (blowUp_onEdge_inl.2 k₁)
        (blowUp_next_inl_of_notMem (hed k₁)) (blowUp_onEdge_inl.2 k₂)
        ((blowUp_next_inl_of_notMem (hed k₂)).trans (congrArg Sum.inl hv.symm))
    · have hed : G.τ (G.σ (G.τ x.1)) ∉ G.marked := fun hem => by
        rcases k₁ with c | c
        · rw [c] at hem
          exact hm' (Or.inr ⟨(c ▸ sameVertex_σ (G.τ x.1) :).symm, hem⟩)
        · rw [c, G.τ_τ] at hem
          exact he.notMem hem
      exact he.blowUpEdge.next_eq₂ f₁ (blowUp_onEdge_inl.2 k₁)
        ((blowUp_next_inl_of_notMem hed).trans (congrArg Sum.inl hv.symm))
    · exact he.blowUpEdge.next_eq₁ (f₁.trans (congrArg Sum.inl hv.symm))

omit hinl hseg in
/-- After the last dart under a piece forwards comes the next dart. -/
theorem next_last_inr_true (u : {d // d ∈ (G.collapseEdge he).marked})
    (hpos : 0 < G.arcCount e u.1.1) :
    (G.blowUp.collapseEdge he.blowUpEdge).next
        (he.pieceDart u (G.arcCount e u.1.1 - 1) true) =
      he.keptDart ((G.collapseEdge he).σ u.1) := by
  have f₁ : G.blowUp.next (he.pieceDart u (G.arcCount e u.1.1 - 1) true).1 =
      .inl (G.insertBase e ((G.collapseEdge he).σ u.1).1) := by
    refine (blowUp_next_inr_true _).trans (congrArg Sum.inl ?_)
    show G.σ ((G.σ ^ (G.arcCount e u.1.1 - 1)) _) = _
    rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos, he.pow_arcCount]
  by_cases hvl : G.SameVertex e ((G.collapseEdge he).σ u.1).1
  · have hve : ((G.collapseEdge he).σ u.1).1 = G.σ e := by
      rcases he.collapse_σ_cases u.1 with c | c | c | c | c | c
      · exact absurd (arcCount_eq_zero.2 ⟨c.1, c.2.1⟩) hpos.ne'
      · exact absurd ((c.2.2.2 ▸ sameVertex_σ (G.τ e) :) : G.SameVertex (G.τ e) _)
          fun j => he.not_loop (hvl.trans j.symm)
      · exact c.2.2.2.2
      · exact absurd (hvl.trans (c.2.2 ▸ (sameVertex_σ u.1.1).symm :)) c.1
      · exact c.2.2.2
      · exact absurd ((c.2.2.2.2 ▸ sameVertex_σ (G.τ e) :) : G.SameVertex (G.τ e) _)
          fun j => he.not_loop (hvl.trans j.symm)
    have hib : G.insertBase e ((G.collapseEdge he).σ u.1).1 = G.τ e := if_pos hvl
    refine he.blowUpEdge.next_eq₂ (f₁.trans (congrArg Sum.inl hib))
      (blowUp_onEdge_inl.2 (Or.inr rfl)) ?_
    refine (blowUp_next_inl_of_notMem ?_).trans (congrArg Sum.inl ?_)
    · rw [G.τ_τ]
      exact he.notMem
    · exact (congrArg G.σ (G.τ_τ e)).trans hve.symm
  · exact he.blowUpEdge.next_eq₁ (f₁.trans (congrArg Sum.inl (if_neg hvl)))

/-- **Such a map collapses a forest.** -/
theorem isForestCollapse_insert : r.IsForestCollapse (G.tailHeight he) := by
  have hheight : ∀ (u : {d // d ∈ (G.collapseEdge he).marked}), G.SameVertex e u.1.1 →
      G.σ u.1.1 ≠ e →
      G.tailHeight he (.inr (u, true)) + 1 = G.tailHeight he (.inr (u, false)) := by
    intro u hu hσ
    have hv : ((G.collapseEdge he).σ u.1).1 = G.σ u.1.1 := by
      rcases he.collapse_σ_cases u.1 with c | c | c | c | c | c
      exacts [c.2.2, absurd c.2.1 hσ, absurd c.2.1 hσ, absurd hu c.1, absurd hu c.1,
        absurd hu c.1]
    have hm : (G.collapseEdge he).σ u.1 ∈ (G.collapseEdge he).marked :=
      ((G.collapseEdge he).σ_mem_marked _).2 u.2
    show (if u.1 ∈ (G.collapseEdge he).marked then
        (if G.SameVertex e u.1.1 then G.steps e u.1.1 else 0) else 0) + 1 =
      if (G.collapseEdge he).σ u.1 ∈ (G.collapseEdge he).marked then
        (if G.SameVertex e ((G.collapseEdge he).σ u.1).1 then
          G.steps e ((G.collapseEdge he).σ u.1).1 else 0) else 0
    rw [if_pos u.2, if_pos hu, if_pos hm, if_pos (hv ▸ hu.trans (sameVertex_σ _) :), hv,
      steps_σ_right hu, Nat.mod_eq_of_lt (steps_lt_self hu fun c => u.1.2 (Or.inl c.symm))]
  refine ⟨fun d k => k, fun {c d} k => he.tailHeight_eq k, fun z hz => ?_,
    fun c d hc hd k h₁ h₂ => ?_, he.bijective_over hinl hseg, he.next_getElem_word hinl hseg,
    fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨u, b, rfl, hu, hσ⟩ := he.eq_inr_of_word_eq_nil hinl hseg hz
    have := hheight u hu hσ
    cases b
    · show G.tailHeight he (.inr (u, false)) ≠ G.tailHeight he (.inr (u, true))
      omega
    · show G.tailHeight he (.inr (u, true)) ≠ G.tailHeight he (.inr (u, false))
      omega
  · have hup : ∀ z, r.word z = [] → G.tailHeight he z <
      G.tailHeight he ((G.collapseEdge he).blowUp.τ z) →
        ∃ u : {d // d ∈ (G.collapseEdge he).marked}, z = .inr (u, true) := by
      intro z hz hlt
      obtain ⟨u, b, rfl, hu, hσ⟩ := he.eq_inr_of_word_eq_nil hinl hseg hz
      have := hheight u hu hσ
      cases b
      · exfalso
        have hlt' : G.tailHeight he (.inr (u, false)) < G.tailHeight he (.inr (u, true)) := hlt
        omega
      · exact ⟨u, rfl⟩
    obtain ⟨u, rfl⟩ := hup c hc h₁
    obtain ⟨v, rfl⟩ := hup d hd h₂
    have huv : v.1 = u.1 := tailDart_eq_of_mem k u.2
    rw [Subtype.ext huv]
  · rcases z with x | ⟨u, _ | _⟩
    · have hlast : (r.word (.inl x)).getLast hz = he.keptDart x :=
        Option.some.inj ((List.getLast?_eq_some_getLast hz).symm.trans
          (congrArg List.getLast? (hinl x)))
      rw [hlast]
      exact he.exists_head_word_next_inl hinl hseg x
    · -- backwards along a circle
      obtain ⟨n, hn, hni, t, ⟨hh, ht⟩, hhead⟩ :=
        he.exists_head_word_next_inr_false hseg _ u rfl
      refine ⟨n, hn, hni, hhead.trans (congrArg some (Eq.symm ?_))⟩
      rw [List.getLast_eq_getElem, he.getElem_word_inr hseg]
      refine he.blowUpEdge.next_eq₁ ((blowUp_next_inr_false ?_).trans ht.symm)
      show G.σ⁻¹ ((G.σ ^ (G.arcCount e u.1.1 - 1 - ((r.word (.inr (u, false))).length - 1)))
        (G.insertBase e u.1.1)) = G.σ⁻¹ (G.insertBase e u.1.1)
      rw [he.length_word_inr hseg, Nat.sub_self, pow_zero]
      rfl
    · -- off a circle
      have hpos : 0 < G.arcCount e u.1.1 :=
        he.length_word_inr hseg u true ▸ List.length_pos_of_ne_nil hz
      refine ⟨1, Nat.one_pos, fun i h h' => by omega, ?_⟩
      show (r.word ((G.collapseEdge he).blowUp.next (.inr (u, true)))).head? = _
      rw [blowUp_next_inr_true, hinl, List.getLast_eq_getElem, he.getElem_word_inr hseg]
      refine congrArg some (Eq.symm ?_)
      rw [he.length_word_inr hseg]
      exact he.next_last_inr_true u hpos
  · -- every circle comes back to a kept dart
    obtain ⟨u, b, rfl, -, -⟩ := he.eq_inr_of_word_eq_nil hinl hseg hz
    cases b
    · obtain ⟨n, -, -, t, -, hhead⟩ := he.exists_head_word_next_inr_false hseg _ u rfl
      exact ⟨n, fun c => by rw [c] at hhead; cases hhead⟩
    · refine ⟨1, ?_⟩
      show r.word ((G.collapseEdge he).blowUp.next (.inr (u, true))) ≠ []
      rw [blowUp_next_inr_true, hinl]
      exact List.cons_ne_nil _ _

end IsCollapsibleEdge

end FatGraph

end Surface

end
