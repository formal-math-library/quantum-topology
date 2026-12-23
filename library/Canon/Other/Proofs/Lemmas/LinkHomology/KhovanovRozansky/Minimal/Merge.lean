import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.Refinement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Ends

/-!
# Taking away one mark

Where an arc joins two different marks, either of them can be taken away: the rest are the marks
of a coarser marking, of which the given one is a refinement. On a free circle the arc must not be
the first one, which is the one kept when all marks but one are excluded.

## Main definitions

* `LinkMarking.IsMerge`: a coarser marking and its refinement that sets the ends of one arc equal
  and adds one of them.

## Main results

* `LinkMarking.exists_merge`: either end of an arc can be taken away.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

/-- The list with one entry left out, mapped: the places of its entries in the old list. -/
lemma exists_skip_of_split {α β : Type*} {l : List α} {l' : List β} {P Q : List α} {r : α}
    (F : α → β) (hl : l = P ++ r :: Q) (hl' : l' = (P ++ Q).map F) :
    ∃ (g : Fin l'.length → Fin l.length) (j : Fin l.length), StrictMono g ∧ l.get j = r ∧
      (∀ i, F (l.get (g i)) = l'.get i) ∧ ∀ k, k ∉ Set.range g ↔ k = j := by
  subst hl hl'
  refine ⟨fun i => ⟨if (i : ℕ) < P.length then i else i + 1, ?_⟩, ⟨P.length, by simp⟩, ?_,
    by simp, fun i => ?_, fun k => ?_⟩
  · have := i.2
    simp only [List.length_map, List.length_append, List.length_cons] at this ⊢
    split_ifs <;> omega
  · intro a b h
    simp only [Fin.lt_def] at h ⊢
    split_ifs <;> omega
  · simp only [List.get_eq_getElem, List.getElem_map]
    congr 1
    split_ifs with h
    · rw [List.getElem_append_left h, List.getElem_append_left h]
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp [show (i : ℕ) + 1 - P.length = ((i : ℕ) - P.length) + 1 by omega]
  · have hk := k.2
    simp only [List.length_append, List.length_cons] at hk
    constructor
    · intro h
      by_contra hne
      have hne' : (k : ℕ) ≠ P.length := fun e => hne (Fin.ext e)
      refine h ⟨⟨if (k : ℕ) < P.length then k else k - 1, ?_⟩, Fin.ext ?_⟩
      · simp only [List.length_map, List.length_append]
        split_ifs <;> omega
      · simp only
        split_ifs <;> omega
    · rintro rfl ⟨i, hi⟩
      have := congrArg Fin.val hi
      simp only at this
      split_ifs at this <;> omega

/-- An entry of a list without repetition splits off, in a flattened list as well. -/
lemma exists_flatMap_split_at {α β γ : Type*} {l : List α} (hl : l.Nodup) {a : α} (ha : a ∈ l)
    (g : α → List β) (g' : α → List γ) (F : β → γ) (h : ∀ z ≠ a, (g z).map F = g' z)
    {A B : List β} {r : β} (hga : g a = A ++ r :: B) (hga' : g' a = (A ++ B).map F) :
    ∃ P Q, l.flatMap g = P ++ r :: Q ∧ l.flatMap g' = (P ++ Q).map F := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  have hne : ∀ z, z ∈ l₁ ∨ z ∈ l₂ → z ≠ a := by
    rintro z hz rfl
    simp only [List.nodup_append, List.nodup_cons] at hl
    rcases hz with hz | hz
    · exact hl.2.2 z hz z List.mem_cons_self rfl
    · exact hl.2.1.1 hz
  have hmap : ∀ m : List α, (∀ z ∈ m, z ≠ a) → (m.flatMap g).map F = m.flatMap g' := fun m hm => by
    rw [List.map_flatMap]
    exact List.flatMap_congr fun z hz => h z (hm z hz)
  refine ⟨l₁.flatMap g ++ A, B ++ l₂.flatMap g, by simp [hga], ?_⟩
  simp [hga', hmap l₁ fun z hz => hne z (.inl hz), hmap l₂ fun z hz => hne z (.inr hz),
    List.append_assoc]

namespace LinkMarking

variable {D : LinkDiagram} (ν : LinkMarking D)

/-- The marking `μ` is `ν` less the mark `d`: it refines to `ν` by setting the ends of the arc `j`
equal. -/
structure IsMerge (j : Fin ν.arcs.length) (d : ν.InternalMark) (μ : LinkMarking D)
    (R : μ.Refinement ν) : Prop where
  circleMarks_pos : ∀ k, 0 < μ.circleMarks k
  range_mark : ∀ m, m ∈ Set.range R.mark ↔ m ≠ d
  range_arc : ∀ i, i ∈ Set.range R.arc ↔ i ≠ j

variable {ν}

/-- A map of marks that sets the ends of one arc equal gives a refinement. -/
lemma exists_isMerge_of_map {μ : LinkMarking D} (hμ : ∀ k, 0 < μ.circleMarks k)
    (π : ν.InternalMark → μ.InternalMark) (hsurj : Function.Surjective π)
    (htoMark : ∀ i, μ.toMark (π i) = ν.toMark i)
    (hslot : ∀ y, rename π (ν.slotVariable y) = μ.slotVariable y)
    {P Q : List (ν.Ring × ν.Ring)} {a b : ν.InternalMark}
    (hfine : ν.arcs = P ++ (X b, X a) :: Q)
    (hcoarse : μ.arcs = (P ++ Q).map (Prod.map (rename π) (rename π)))
    (hinj : ∀ i i', π i = π i' → i = i' ∨ i = a ∧ i' = b ∨ i = b ∧ i' = a)
    (hab : π a = π b) (hne : a ≠ b) (hrow : ∀ k h, a ≠ .inr ⟨k, ⟨0, h⟩⟩)
    (hfirst : ∀ k h, π (.inr ⟨k, ⟨0, h⟩⟩) = .inr ⟨k, ⟨0, hμ k⟩⟩)
    {d : ν.InternalMark} (hd : d = a ∨ d = b) :
    ∃ (j : Fin ν.arcs.length) (R : μ.Refinement ν),
      ν.arcs.get j = (X b, X a) ∧ R.retract = π ∧ ν.IsMerge j d μ R := by
  classical
  obtain ⟨g, j, hg, hj, hget, hrange⟩ := exists_skip_of_split _ hfine hcoarse
  have hex : ∀ k, ∃ i, π i = k ∧ i ≠ d := fun k => by
    obtain ⟨i, rfl⟩ := hsurj k
    by_cases hi : i = d
    · subst hi
      rcases hd with rfl | rfl
      · exact ⟨b, hab.symm, hne.symm⟩
      · exact ⟨a, hab, hne⟩
    · exact ⟨i, rfl, hi⟩
  choose σ hσ hσd using hex
  let R : μ.Refinement ν :=
    { mark := σ
      retract := π
      retract_mark := hσ
      toMark_retract := htoMark
      arc := g
      strictMono_arc := hg
      slotVariable_retract := hslot
      arc_retract := fun i => ⟨congrArg Prod.fst (hget i), congrArg Prod.snd (hget i)⟩
      arc_retract_of_notMem := fun i hi => by
        rw [(hrange i).1 hi, hj, rename_X, rename_X, hab]
      arc_circleRow := fun hμ' hν k => by
        have hne' : ν.circleRow hν k ≠ j := fun e => hrow k (hν k) (by
          have h := (congrArg Prod.snd (ν.circleRow_get hν k))
          rw [e, hj] at h
          exact X_injective h)
        obtain ⟨i, hi⟩ := not_not.1 (mt (hrange _).1 hne')
        suffices μ.circleRow hμ' k = i by rw [this, hi]
        refine μ.arc_ext ?_
        rw [← congrArg Prod.snd (hget i), hi, μ.circleRow_get hμ' k, Prod.map_snd,
          ν.circleRow_get hν k]
        exact ((rename_X π _).trans (congrArg X (hfirst k (hν k)))).symm }
  refine ⟨j, R, hj, rfl, hμ, fun m => ⟨?_, fun hm => ?_⟩, fun i => ?_⟩
  · rintro ⟨k, rfl⟩
    exact hσd k
  · refine ⟨π m, ?_⟩
    rcases hinj _ _ (hσ (π m)) with h | h
    · exact h
    · rcases hd with rfl | rfl <;> rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact absurd h₁ (hσd _)
      · exact absurd h₂ hm
      · exact absurd h₂ hm
      · exact absurd h₁ (hσd _)
  · rw [← not_iff_not, hrange, not_not]

variable (ν)

/-- The ends of an arc on an edge merge. -/
lemma exists_merge_edge (hν : ∀ k, 0 < ν.circleMarks k)
    (x : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram D)) (q : Fin (ν.edgeMarks x))
    (hq : (q : ℕ) + 1 < ν.edgeMarks x) {d : ν.InternalMark}
    (hd : d = .inl ⟨x, q⟩ ∨ d = .inl ⟨x, ⟨q + 1, hq⟩⟩) :
    ∃ (μ : LinkMarking D) (j : Fin ν.arcs.length) (R : μ.Refinement ν),
      ν.arcs.get j = (X (.inl ⟨x, ⟨q + 1, hq⟩⟩), X (.inl ⟨x, q⟩)) ∧
        R.retract (.inl ⟨x, ⟨q + 1, hq⟩⟩) = R.retract (.inl ⟨x, q⟩) ∧ ν.IsMerge j d μ R := by
  classical
  let cnt : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram D) → ℕ := fun z =>
    if z = x then ν.edgeMarks z - 1 else ν.edgeMarks z
  let μ : LinkMarking D := ⟨cnt, ν.circleMarks, fun z y y' h h' => by
    have := ν.edgeMarks_pos z y y' h h'
    show 0 < if z = x then _ else _
    split_ifs with hz
    · subst hz; omega
    · omega⟩
  have hcnt : ∀ z, μ.edgeMarks z = if z = x then ν.edgeMarks z - 1 else ν.edgeMarks z :=
    fun _ => rfl
  let f : ∀ z, Fin (ν.edgeMarks z) → Fin (μ.edgeMarks z) := fun z i =>
    ⟨if z = x ∧ (q : ℕ) < i then i - 1 else i, by
      have := i.2
      rw [hcnt]
      by_cases hz : z = x
      · subst hz; simp only [true_and, if_true]; split_ifs <;> omega
      · simp [hz]⟩
  let π : ν.InternalMark → μ.InternalMark := Sum.map (fun p => ⟨p.1, f p.1 p.2⟩) id
  have hf : ∀ z i, (f z i : ℕ) = if z = x ∧ (q : ℕ) < i then (i : ℕ) - 1 else i := fun _ _ => rfl
  have hsurj : Function.Surjective π := by
    rintro (⟨z, k⟩ | m)
    · refine ⟨.inl ⟨z, ⟨if z = x ∧ (q : ℕ) < k then k + 1 else k, ?_⟩⟩,
        congrArg (fun i => Sum.inl (Sigma.mk z i)) (Fin.ext ?_)⟩
      · have := k.2
        have hk : (k : ℕ) < if z = x then ν.edgeMarks z - 1 else ν.edgeMarks z := hcnt z ▸ k.2
        by_cases hz : z = x
        · subst hz; simp only [true_and, if_true] at hk ⊢; split_ifs <;> omega
        · simpa [hz] using hk
      · rw [hf]
        dsimp only
        by_cases hz : z = x <;> simp [hz]
        split_ifs <;> omega
    · exact ⟨.inr m, rfl⟩
  have hslot : ∀ y, rename π (ν.slotVariable y) = μ.slotVariable y := by
    intro y
    by_cases h : isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true
    · rw [ν.slotVariable_of_isSource h, μ.slotVariable_of_isSource h, rename_X]
      refine congrArg X (congrArg (fun i => Sum.inl (Sigma.mk _ i)) (Fin.ext ?_))
      simp [hf]
    · obtain ⟨h', -⟩ := ν.exists_slotVariable_of_not_isSource h
      rw [ν.slotVariable_of_not_isSource h ⟨_, h'⟩ rfl,
        μ.slotVariable_of_not_isSource h ⟨_, h'⟩ rfl,
        rename_X]
      refine congrArg X (congrArg (fun i => Sum.inl (Sigma.mk _ i)) (Fin.ext ?_))
      have := ν.edgeMarks_pos_of_link ⟨_, h'⟩
      simp only [hf, hcnt]
      split_ifs with h₁ h₂ h₂ <;> try omega
      · exact absurd h₁.1 h₂
      · have : (q : ℕ) + 1 < ν.edgeMarks ⟨_, h'⟩ := by rw [h₂]; exact hq
        exact absurd ⟨h₂, by omega⟩ h₁
  -- the arcs of the edge
  let F := Prod.map (rename π : ν.Ring → μ.Ring) (rename π : ν.Ring → μ.Ring)
  have harc : ∀ z (i : Fin (ν.edgeMarks z)) (k : Fin (μ.edgeMarks z)),
      (i : ℕ) ≠ 0 → (if z = x ∧ (q : ℕ) < i then (i : ℕ) - 1 else i) = k →
      ¬(z = x ∧ (i : ℕ) = q + 1) → F (ν.arcOfMark (.inl ⟨z, i⟩)) = μ.arcOfMark (.inl ⟨z, k⟩) := by
    intro z i k hi hk hne
    simp only [F, arcOfMark, neighbour, Prod.map_apply, rename_X, π, Sum.map_inl]
    refine Prod.ext ?_ ?_ <;> refine congrArg X (congrArg (fun i => Sum.inl (Sigma.mk _ i))
      (Fin.ext ?_)) <;> simp only [hf] <;>
      by_cases hz : z = x <;> simp [hz] at hk hne ⊢ <;> (try split_ifs at hk ⊢) <;> omega
  have hold : ∀ z ≠ x, (ν.edgeArcs z).map F = μ.edgeArcs z := by
    intro z hz
    rw [ν.edgeArcs_eq, μ.edgeArcs_eq]
    refine List.ext_getElem (by simp [hcnt, hz]) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_ofFn]
    exact harc _ _ _ (Nat.succ_ne_zero i) (by simp [hz]) (by simp [hz])
  have hold' : ∀ k, (ν.circleArcs k).map F = μ.circleArcs k := by
    intro k
    rw [ν.circleArcs_eq, μ.circleArcs_eq, List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [F, Function.comp_apply, arcOfMark, neighbour, Prod.map_apply, rename_X, π,
      Sum.map_inr]
    rfl
  have hA : ν.edgeArcs x = (ν.edgeArcs x).take q ++
      (X (.inl ⟨x, ⟨q + 1, hq⟩⟩), X (.inl ⟨x, q⟩)) :: (ν.edgeArcs x).drop (q + 1) := by
    have hlen : (q : ℕ) < (ν.edgeArcs x).length := by rw [ν.edgeArcs_eq]; simp; omega
    conv_lhs => rw [← List.take_append_drop (q : ℕ) (ν.edgeArcs x),
      List.drop_eq_getElem_cons hlen]
    congr 2
    simp [ν.edgeArcs_eq, arcOfMark, neighbour]
  have hB : μ.edgeArcs x =
      ((ν.edgeArcs x).take q ++ (ν.edgeArcs x).drop (q + 1)).map F := by
    rw [ν.edgeArcs_eq, μ.edgeArcs_eq]
    refine List.ext_getElem (by simp [hcnt]; omega) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_append, List.getElem_take,
      List.getElem_drop, List.length_take, List.length_ofFn]
    have hi : i < ν.edgeMarks x - 1 - 1 := by simpa [hcnt] using h₁
    split_ifs with h
    · exact (harc _ _ _ (Nat.succ_ne_zero _)
        (by simp only [true_and]; split_ifs <;> omega) (by simp only [true_and]; omega)).symm
    · exact (harc _ _ _ (Nat.succ_ne_zero _)
        (by simp only [true_and]; split_ifs <;> omega) (by simp only [true_and]; omega)).symm
  obtain ⟨P, Q, hP, hQ⟩ := exists_flatMap_split_at Marking.nodup_edgeList (Marking.mem_edgeList x)
    ν.edgeArcs μ.edgeArcs F hold hA hB
  obtain ⟨j, R, hj, hR, hM⟩ := exists_isMerge_of_map (μ := μ) hν π hsurj
    (fun i => by rcases i with ⟨⟨y | e, he⟩, k⟩ | p <;> rfl) hslot
    (P := P) (Q := Q ++ (List.finRange _).flatMap ν.circleArcs) (a := .inl ⟨x, q⟩)
    (b := .inl ⟨x, ⟨q + 1, hq⟩⟩)
    (by simp [Marking.arcs, hP, List.append_assoc])
    (by simp [Marking.arcs, hQ, List.map_append, List.map_flatMap, hold', F, List.append_assoc])
    (fun i i' h => by
      rcases i with ⟨z, k⟩ | p <;> rcases i' with ⟨z', k'⟩ | p' <;>
        simp only [π, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
          id_eq] at h
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj h
        have h := congrArg Fin.val (eq_of_heq h)
        simp only [hf] at h
        by_cases hz : z = x
        · subst hz
          simp only [true_and] at h
          rcases eq_or_ne k k' with rfl | hk
          · exact .inl rfl
          have hk' : (k : ℕ) ≠ k' := fun e => hk (Fin.ext e)
          have : (k : ℕ) = q ∧ (k' : ℕ) = q + 1 ∨ (k : ℕ) = q + 1 ∧ (k' : ℕ) = q := by
            split_ifs at h <;> omega
          rcases this with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact .inr (.inl ⟨by rw [Fin.ext h₁],
              by rw [show k' = ⟨q + 1, hq⟩ from Fin.ext h₂]⟩)
          · exact .inr (.inr ⟨by rw [show k = ⟨q + 1, hq⟩ from Fin.ext h₁], by rw [Fin.ext h₂]⟩)
        · simp only [hz, false_and, if_false] at h
          exact .inl (by rw [Fin.ext h])
      · exact .inl (congrArg _ h))
    (congrArg (fun i => Sum.inl (Sigma.mk _ i)) (Fin.ext (by simp [hf])))
    (by simp [Fin.ext_iff]) (fun _ _ => Sum.inl_ne_inr) (fun _ _ => rfl) hd
  refine ⟨μ, j, R, hj, ?_, hM⟩
  rw [hR]
  exact congrArg (fun i => Sum.inl (Sigma.mk _ i)) (Fin.ext (by simp [hf]))

/-- The ends of an arc on a circle merge, unless it is the first arc. -/
lemma exists_merge_circle (hν : ∀ k, 0 < ν.circleMarks k)
    (f : Fin (VirtualTangleDiagram.ofLinkDiagram D).numFreeCircles)
    (q : Fin (ν.circleMarks f)) (hq : (q : ℕ) ≠ 0)
    {d : ν.InternalMark}
    (hd : d = .inr ⟨f, q⟩ ∨ d = ν.neighbour (.inr ⟨f, q⟩)) :
    ∃ (μ : LinkMarking D) (j : Fin ν.arcs.length) (R : μ.Refinement ν),
      ν.arcs.get j = ν.arcOfMark (.inr ⟨f, q⟩) ∧
        R.retract (ν.neighbour (.inr ⟨f, q⟩)) = R.retract (.inr ⟨f, q⟩) ∧
          ν.IsMerge j d μ R := by
  classical
  have hq' := q.2
  let cnt : Fin (VirtualTangleDiagram.ofLinkDiagram D).numFreeCircles → ℕ := fun k =>
    if k = f then ν.circleMarks k - 1 else ν.circleMarks k
  let μ : LinkMarking D := ⟨ν.edgeMarks, cnt, ν.edgeMarks_pos⟩
  have hcnt : ∀ k,
      μ.circleMarks k = if k = f then ν.circleMarks k - 1 else ν.circleMarks k :=
    fun _ => rfl
  have hμ : ∀ k, 0 < μ.circleMarks k := fun k => by
    have := hν k
    by_cases hk : k = f
    · subst hk; simp [hcnt]; omega
    · simp [hcnt, hk]; omega
  let g : ∀ k, Fin (ν.circleMarks k) → Fin (μ.circleMarks k) := fun k i =>
    ⟨(if k = f ∧ (q : ℕ) < i then (i : ℕ) - 1 else i) % μ.circleMarks k, Nat.mod_lt _ (hμ k)⟩
  let π : ν.InternalMark → μ.InternalMark := Sum.map id fun p => ⟨p.1, g p.1 p.2⟩
  have hg : ∀ k i, (g k i : ℕ) =
      (if k = f ∧ (q : ℕ) < i then (i : ℕ) - 1 else i) % μ.circleMarks k := fun _ _ => rfl
  -- the first and the last mark become the first, or stay
  have hval : ∀ k (i : Fin (ν.circleMarks k)), (g k i : ℕ) =
      if k = f ∧ (i : ℕ) = q ∧ (q : ℕ) + 1 = ν.circleMarks k then 0
      else if k = f ∧ (q : ℕ) < i then (i : ℕ) - 1 else i := by
    intro k i
    have hi := i.2
    rw [hg, hcnt]
    by_cases hk : k = f
    · subst hk
      simp only [true_and, if_true]
      by_cases h : (i : ℕ) = q ∧ (q : ℕ) + 1 = ν.circleMarks k
      · rw [if_pos h, if_neg (by omega), show (i : ℕ) = ν.circleMarks k - 1 by omega, Nat.mod_self]
      · rw [if_neg h]
        split_ifs <;> exact Nat.mod_eq_of_lt (by omega)
    · simp [hk, Nat.mod_eq_of_lt hi]
  have hsurj : Function.Surjective π := by
    rintro (m | ⟨k, i⟩)
    · exact ⟨.inl m, rfl⟩
    · have hi : (i : ℕ) < if k = f then ν.circleMarks k - 1 else ν.circleMarks k := hcnt k ▸ i.2
      refine ⟨.inr ⟨k, ⟨if k = f ∧ (q : ℕ) < i then i + 1 else i, ?_⟩⟩,
        congrArg (fun i => Sum.inr (Sigma.mk k i)) (Fin.ext ?_)⟩
      · by_cases hk : k = f
        · subst hk; simp only [true_and, if_true] at hi ⊢; split_ifs <;> omega
        · simpa [hk] using hi
      · rw [hval]
        dsimp only
        by_cases hk : k = f
        · subst hk; simp only [true_and, if_true] at hi ⊢; split_ifs <;> omega
        · simp [hk]
  let F := Prod.map (rename π : ν.Ring → μ.Ring) (rename π : ν.Ring → μ.Ring)
  have harc : ∀ k (i : Fin (ν.circleMarks k)) (l : Fin (μ.circleMarks k)),
      (g k i : ℕ) = l → ¬(k = f ∧ (i : ℕ) = q) →
        F (ν.arcOfMark (.inr ⟨k, i⟩)) = μ.arcOfMark (.inr ⟨k, l⟩) := by
    intro k i l hl hne
    obtain rfl : g k i = l := Fin.ext hl
    simp only [F, arcOfMark, neighbour, Prod.map_apply, rename_X, π, Sum.map_inr]
    refine Prod.ext ?_ rfl
    refine congrArg X (congrArg (fun i => Sum.inr (Sigma.mk _ i)) (Fin.ext ?_))
    show (g k _ : ℕ) = ((g k i : ℕ) + 1) % μ.circleMarks k
    have hi := i.2
    rw [hval, hval, hcnt]
    dsimp only
    by_cases hk : k = f
    · subst hk
      have hne' : (i : ℕ) ≠ q := fun e => hne ⟨rfl, e⟩
      simp only [true_and, if_true, hne', false_and, if_false]
      rcases lt_or_eq_of_le (show (i : ℕ) + 1 ≤ ν.circleMarks k by omega) with h | h
      · rw [Nat.mod_eq_of_lt h]
        by_cases h₀ : (i : ℕ) + 1 = q ∧ (q : ℕ) + 1 = ν.circleMarks k
        · rw [if_pos h₀, if_neg (by omega),
            show (i : ℕ) + 1 = ν.circleMarks k - 1 by omega, Nat.mod_self]
        · rw [if_neg h₀]
          split_ifs <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega
      · rw [h, Nat.mod_self, if_neg (by omega), if_neg (by omega),
          show (if (q : ℕ) < i then (i : ℕ) - 1 else i) = ν.circleMarks k - 2 by
            split_ifs <;> omega,
          show ν.circleMarks k - 2 + 1 = ν.circleMarks k - 1 by omega, Nat.mod_self]
    · simp [hk]
  have hold : ∀ k ≠ f, (ν.circleArcs k).map F = μ.circleArcs k := by
    intro k hk
    rw [ν.circleArcs_eq, μ.circleArcs_eq]
    refine List.ext_getElem (by simp [hcnt, hk]) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_ofFn]
    exact harc _ _ _ (by simp [hval, hk]) (by simp [hk])
  have hold' : ∀ z, (ν.edgeArcs z).map F = μ.edgeArcs z := by
    intro z
    rw [ν.edgeArcs_eq, μ.edgeArcs_eq, List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [F, Function.comp_apply, arcOfMark, neighbour, Prod.map_apply, rename_X, π,
      Sum.map_inl]
    rfl
  have hA : ν.circleArcs f = (ν.circleArcs f).take q ++
      ν.arcOfMark (.inr ⟨f, q⟩) :: (ν.circleArcs f).drop (q + 1) := by
    have hlen : (q : ℕ) < (ν.circleArcs f).length := by rw [ν.circleArcs_eq]; simp
    conv_lhs => rw [← List.take_append_drop (q : ℕ) (ν.circleArcs f),
      List.drop_eq_getElem_cons hlen]
    congr 2
    simp [ν.circleArcs_eq]
  have hB : μ.circleArcs f =
      ((ν.circleArcs f).take q ++ (ν.circleArcs f).drop (q + 1)).map F := by
    rw [ν.circleArcs_eq, μ.circleArcs_eq]
    refine List.ext_getElem (by simp [hcnt]; omega) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_append, List.getElem_take,
      List.getElem_drop, List.length_take, List.length_ofFn]
    have hi : i < ν.circleMarks f - 1 := by simpa [hcnt] using h₁
    split_ifs with h
    · refine (harc _ _ _ ?_ (by simp only [true_and]; omega)).symm
      rw [hval]
      simp only [true_and]
      split_ifs <;> omega
    · refine (harc _ _ _ ?_ (by simp only [true_and]; omega)).symm
      rw [hval]
      simp only [true_and]
      split_ifs <;> omega
  obtain ⟨P, Q, hP, hQ⟩ := exists_flatMap_split_at (List.nodup_finRange _) (List.mem_finRange f)
    ν.circleArcs μ.circleArcs F hold hA hB
  obtain ⟨j, R, hj, hR, hM⟩ := exists_isMerge_of_map (μ := μ) hμ π hsurj
    (fun i => by rcases i with ⟨⟨y | e, he⟩, k⟩ | p <;> rfl)
    (fun y => by
      obtain ⟨x, k, hk⟩ := ν.exists_slotVariable_eq y
      by_cases h : isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true
      · rw [ν.slotVariable_of_isSource h, μ.slotVariable_of_isSource h, rename_X]
        rfl
      · obtain ⟨h', -⟩ := ν.exists_slotVariable_of_not_isSource h
        rw [ν.slotVariable_of_not_isSource h ⟨_, h'⟩ rfl,
          μ.slotVariable_of_not_isSource h ⟨_, h'⟩ rfl, rename_X]
        rfl)
    (P := (Marking.edgeList _).flatMap ν.edgeArcs ++ P) (Q := Q) (a := .inr ⟨f, q⟩)
    (b := ν.neighbour (.inr ⟨f, q⟩))
    (by
      have e : ν.arcOfMark (.inr ⟨f, q⟩) = (X (ν.neighbour (.inr ⟨f, q⟩)), X (.inr ⟨f, q⟩)) := rfl
      rw [← e]
      simp [Marking.arcs, hP, List.append_assoc])
    (by simp [Marking.arcs, hQ, List.map_append, List.map_flatMap, hold', F, List.append_assoc])
    (fun i i' h => by
      rcases i with p | ⟨k, l⟩ <;> rcases i' with p' | ⟨k', l'⟩ <;>
        simp only [π, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
          id_eq] at h
      · exact .inl (congrArg _ h)
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj h
        have h := congrArg Fin.val (eq_of_heq h)
        simp only [hval] at h
        have hl := l.2
        have hl' := l'.2
        by_cases hk : k = f
        · subst hk
          simp only [true_and] at h
          rcases eq_or_ne l l' with rfl | hll
          · exact .inl rfl
          have hll' : (l : ℕ) ≠ l' := fun e => hll (Fin.ext e)
          have hn : ((q : ℕ) + 1) % ν.circleMarks k =
              if (q : ℕ) + 1 = ν.circleMarks k then 0 else (q : ℕ) + 1 := by
            split_ifs with e
            · rw [e, Nat.mod_self]
            · exact Nat.mod_eq_of_lt (by omega)
          have : (l : ℕ) = q ∧ (l' : ℕ) = ((q : ℕ) + 1) % ν.circleMarks k ∨
              (l : ℕ) = ((q : ℕ) + 1) % ν.circleMarks k ∧ (l' : ℕ) = q := by
            rw [hn]
            split_ifs at h ⊢ <;> omega
          rcases this with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · refine .inr (.inl ⟨by rw [Fin.ext h₁],
              congrArg (fun i => Sum.inr (Sigma.mk k i)) (Fin.ext h₂)⟩)
          · refine .inr (.inr ⟨congrArg (fun i => Sum.inr (Sigma.mk k i)) (Fin.ext h₁),
              by rw [Fin.ext h₂]⟩)
        · simp only [hk, false_and, if_false] at h
          exact .inl (by rw [Fin.ext h]))
    (congrArg (fun i => Sum.inr (Sigma.mk _ i)) (Fin.ext (by
      rw [hval, hval]
      simp only [true_and]
      rcases lt_or_eq_of_le (show (q : ℕ) + 1 ≤ ν.circleMarks f by omega) with h | h
      · rw [Nat.mod_eq_of_lt h]; split_ifs <;> omega
      · simp [h, show ¬(q : ℕ) < 0 by omega])))
    (fun e => by
      have h : (q : ℕ) = ((q : ℕ) + 1) % ν.circleMarks f :=
        congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj e)).2)
      rcases lt_or_eq_of_le (show (q : ℕ) + 1 ≤ ν.circleMarks f by omega) with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at h; omega
      · rw [h', Nat.mod_self] at h; exact hq h)
    (fun k h e => hq (by
      obtain ⟨rfl, e⟩ := Sigma.mk.inj (Sum.inr.inj e)
      exact congrArg Fin.val (eq_of_heq e)))
    (fun k h => congrArg (fun i => Sum.inr (Sigma.mk _ i)) (Fin.ext (by
      show (g k ⟨0, h⟩ : ℕ) = 0
      rw [hval]
      dsimp only
      rw [if_neg fun e => hq e.2.1.symm, if_neg fun e => absurd e.2 (Nat.not_lt_zero _)])))
    hd
  refine ⟨μ, j, R, hj, ?_, hM⟩
  rw [hR]
  refine congrArg (fun i => Sum.inr (Sigma.mk _ i)) (Fin.ext ?_)
  rw [hval, hval]
  simp only [true_and]
  rcases lt_or_eq_of_le (show (q : ℕ) + 1 ≤ ν.circleMarks f by omega) with h | h
  · rw [Nat.mod_eq_of_lt h]; split_ifs <;> omega
  · simp [h, show ¬(q : ℕ) < 0 by omega]

/-- Either end of an arc between different marks can be taken away, unless the arc is the first
of a circle. -/
theorem exists_merge (hν : ∀ k, 0 < ν.circleMarks k) {j : Fin ν.arcs.length}
    {a b : ν.InternalMark} (hj : ν.arcs.get j = (X b, X a)) (hne : a ≠ b)
    (hrow : ∀ k, j ≠ ν.circleRow hν k) {d : ν.InternalMark} (hd : d = a ∨ d = b) :
    ∃ (μ : LinkMarking D) (R : μ.Refinement ν),
      R.retract b = R.retract a ∧ ν.IsMerge j d μ R := by
  obtain ⟨l, hl, e⟩ := ν.mem_arcs.1 (List.get_mem ν.arcs j)
  rcases l with ⟨x, k⟩ | ⟨f, k⟩
  · have hk : (k : ℕ) ≠ 0 := hl
    have hq : ((⟨k - 1, by omega⟩ : Fin (ν.edgeMarks x)) : ℕ) + 1 < ν.edgeMarks x := by
      have := k.2
      simp only
      omega
    obtain rfl : b = .inl ⟨x, ⟨(k : ℕ) - 1 + 1, hq⟩⟩ :=
      (X_injective (congrArg Prod.fst (hj.symm.trans e))).trans
        (congrArg (fun i => Sum.inl (Sigma.mk x i)) (Fin.ext (by simp only; omega)))
    obtain rfl : a = .inl ⟨x, ⟨(k : ℕ) - 1, by omega⟩⟩ :=
      X_injective (congrArg Prod.snd (hj.symm.trans e))
    obtain ⟨μ, j', R, hj', hR, hM⟩ := ν.exists_merge_edge hν x _ hq hd
    obtain rfl := ν.nodup_arcs.injective_get (hj.trans hj'.symm)
    exact ⟨μ, R, hR, hM⟩
  · obtain rfl : b = ν.neighbour (.inr ⟨f, k⟩) :=
      X_injective (congrArg Prod.fst (hj.symm.trans e))
    obtain rfl : a = .inr ⟨f, k⟩ := X_injective (congrArg Prod.snd (hj.symm.trans e))
    have hk : (k : ℕ) ≠ 0 := fun h => hrow f (ν.nodup_arcs.injective_get (by
      rw [ν.circleRow_get hν f, e, show k = ⟨0, hν f⟩ from Fin.ext h]))
    obtain ⟨μ, j', R, hj', hR, hM⟩ := ν.exists_merge_circle hν f k hk hd
    obtain rfl := ν.nodup_arcs.injective_get (e.trans hj'.symm)
    exact ⟨μ, R, hR, hM⟩

end LinkMarking

end Canon.LinkHomology.KhovanovRozansky

end
