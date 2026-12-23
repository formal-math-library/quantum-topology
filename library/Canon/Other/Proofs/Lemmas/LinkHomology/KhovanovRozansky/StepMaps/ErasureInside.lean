import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerTangle
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.ErasureReplacement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.InnerEdgePoints

/-!
# The inside of the replacement of erased crossings

When a tangle code describes the erased crossings, its inner edges being the sides, and another
without crossings describes how the strands pass through them, these two, with one mark on each
inner edge, are the inside of the replacement of the erased crossings.

## Main results

* `Passing.nonempty_innerTangle`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

lemma Marking.evalMarks_C_X {D : LinkDiagram} {b : ℕ} {T : VirtualTangleDiagram b} {ν : Marking T}
    {μ : LinkMarking D} (mark : ν.InternalMark ⊕ Fin b → μ.InternalMark) (j : Fin b) :
    Marking.evalMarks mark (C (X j)) = X (mark (.inr j)) := by
  simp [Marking.evalMarks]

lemma Marking.evalMarks_X {D : LinkDiagram} {b : ℕ} {T : VirtualTangleDiagram b} {ν : Marking T}
    {μ : LinkMarking D} (mark : ν.InternalMark ⊕ Fin b → μ.InternalMark) (m : ν.InternalMark) :
    Marking.evalMarks mark (X m) = X (mark (.inl m)) := by
  simp [Marking.evalMarks]

/-- The name at a slot of a side is that of the end where the side leaves. -/
lemma slotName_of_side {D : LinkDiagram} (sides : List (Fin D.numCrossings × Fin 4))
    {y w : Fin D.numCrossings × Fin 4} (h : IsSideEnd sides y) (hw : y = w ∨ y = D.edge w)
    (ho : D.isOutgoing w = true) :
    (slotNames sides).slotName y = .inl ⟨w, fun _ => ho⟩ := by
  obtain ⟨z, hz, hy⟩ := exists_side_iff.2 h
  refine eq_of_owner_side sides hz (((slotNames sides).owner_slotName y).trans hy) ?_
  show markAt D w = pointMark D z
  rcases hw with rfl | rfl
  · exact hy
  · rwa [markAt_edge] at hy

namespace Passing

variable {D D' : LinkDiagram} {P : Passing D D'} {sides : List (Fin D'.numCrossings × Fin 4)}
  {hside : ∀ y, P.IsEnd y ↔ IsSideEnd sides y}
  {pt : Fin D.numFreeCircles → P.FreeSlot ⊕ Fin D'.numFreeCircles}
  {hbase : ∀ a, ∃! z, P.next.SameCycle (P.firstName pt z) a}

/-- Codes of the erased crossings and of the passage through them are the inside of the
replacement. -/
theorem nonempty_innerTangle {b : ℕ} (T T' : VirtualTangleDiagram b) (hT : T.numCrossings = 0)
    (hfree : T.numFreeCircles = 0) (hfree' : T'.numFreeCircles = 0)
    (hin : T.isInward = T'.isInward)
    (e : Fin T'.numCrossings ↪ Fin D'.numCrossings) (he : ∀ c, c ∈ P.erased ↔ ∃ x, e x = c)
    (hsign : ∀ x, D'.isPositive (e x) = T'.isPositive x)
    (slot : Fin b → Fin T'.numCrossings × Fin 4) (hslot : ∀ j, T'.edge (.inr j) = .inl (slot j))
    (hinner : ∀ a a', T'.edge (.inl a) = .inl a' →
      D'.edge (Prod.map e id a) = Prod.map e id a' ∧ P.IsEnd (Prod.map e id a))
    (houter : ∀ a j, T'.edge (.inl a) = .inr j → ¬ P.IsEnd (Prod.map e id a))
    (hpair : ∀ i j, T.edge (.inr i) = .inr j →
      D'.opposite (D'.edge (D'.opposite (Prod.map e id (slot i)))) = Prod.map e id (slot j)) :
    Nonempty (InnerTangle (P.replacement hside hbase).toLocal (Marking.onInnerEdges T)
      (Marking.onInnerEdges T')) := by
  classical
  let R := P.replacement hside hbase
  let ι : Fin T'.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4 := Prod.map e id
  have hι : Function.Injective ι := e.injective.prodMap Function.injective_id
  have hout : ∀ a, D'.isOutgoing (ι a) = isSource T' (.inl a) := fun a => by
    simp [ι, isSource, LinkDiagram.isOutgoing, hsign]
  have hend : ∀ j, T'.edge (.inl (slot j)) = .inr j := fun j => by rw [← hslot, T'.edge_edge]
  -- the names of the ends
  let endName : Fin b → P.FreeSlot := fun j => ⟨ι (slot j), houter _ j (hend j)⟩
  have hendInj : Function.Injective endName := fun i j h => by
    have h' := hι (congrArg Subtype.val h)
    exact Sum.inr.inj ((hend i).symm.trans (h' ▸ hend j))
  have hendMem : ∀ j, (endName j).1.1 ∈ P.erased := fun j => (he _).2 ⟨(slot j).1, rfl⟩
  have hendAll : ∀ y : P.FreeSlot, y.1.1 ∈ P.erased → ∃ j, endName j = y := fun y hy => by
    obtain ⟨x, hx⟩ := (he _).1 hy
    have hy' : ι (x, y.1.2) = y.1 := Prod.ext hx rfl
    rcases hz : T'.edge (.inl (x, y.1.2)) with a | j
    · exact absurd (hy' ▸ (hinner _ _ hz).2) y.2
    · refine ⟨j, Subtype.ext ((congrArg ι ?_).trans hy')⟩
      have := hslot j
      rw [← hz, T'.edge_edge] at this
      exact (Sum.inl.inj this).symm
  have hendIn : ∀ j, D'.isOutgoing (endName j).1 = !T'.isInward j := fun j => by
    have h := isSource_edge T' (.inr j)
    rw [hslot] at h
    exact (hout _).trans h
  have hbeyond : ∀ i j, T.edge (.inr i) = .inr j → P.beyond (endName i) = endName j :=
    fun i j h => Subtype.ext ((P.beyond_of_mem (hendMem i)).trans (hpair i j h))
  have hempty : IsEmpty (Marking.onInnerEdges T).InternalMark := ⟨fun m => by
    obtain ⟨-, -, y, -⟩ := Marking.exists_innerEdge hfree m
    exact (hT ▸ y.1).elim0⟩
  -- the marks
  let srcMark : (Marking.onInnerEdges T).InternalMark ⊕ Fin b ↪ R.names.marking.InternalMark :=
    ⟨Sum.elim (fun m => hempty.elim m) fun j => R.names.markEquiv (.inl (endName j)), by
      rintro (m | i) (m' | j) h
      · exact hempty.elim m
      · exact hempty.elim m
      · exact hempty.elim m'
      · exact congrArg Sum.inr (hendInj (Sum.inl.inj (R.names.markEquiv.injective h)))⟩
  have hmark : ∀ m : (Marking.onInnerEdges T').InternalMark, ∃ w : SlotName D' sides,
      ∀ x k y, m = .inl ⟨x, k⟩ → x.1 = .inl y →
        Sum.map Subtype.val id w = .inl (ι y) ∧ P.IsEnd (ι y) := fun m => by
    obtain ⟨x, k, y, z, rfl, hy, hz⟩ := Marking.exists_innerEdge hfree' m
    have ho : D'.isOutgoing (ι y) = true := by rw [hout, ← hy]; exact x.2
    refine ⟨.inl ⟨ι y, fun _ => ho⟩, fun x' k' y' h hy' => ?_⟩
    obtain rfl : x = x' := congrArg Sigma.fst (Sum.inl.inj h)
    obtain rfl : y = y' := Sum.inl.inj (hy.symm.trans hy')
    exact ⟨rfl, (hinner _ _ hz).2⟩
  choose markName hmarkName using hmark
  let tgtMark : (Marking.onInnerEdges T').InternalMark ⊕ Fin b ↪ R.names'.marking.InternalMark :=
    ⟨fun p => R.names'.markEquiv (Sum.elim markName (fun j =>
      .inl ⟨(endName j).1, fun h => absurd ((hside _).2 h) (endName j).2⟩) p), by
      intro p p' h
      have h' := R.names'.markEquiv.injective h
      rcases p with m | i <;> rcases p' with m' | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at h'
      · obtain ⟨x, k, y, z, rfl, hy, -⟩ := Marking.exists_innerEdge hfree' m
        obtain ⟨x', k', y', z', rfl, hy', -⟩ := Marking.exists_innerEdge hfree' m'
        have e₁ := (hmarkName _ x k y rfl hy).1
        rw [h', (hmarkName _ x' k' y' rfl hy').1] at e₁
        obtain rfl := hι (Sum.inl.inj e₁)
        obtain rfl : x = x' := Subtype.ext (hy.trans hy'.symm)
        have := Marking.edgeMarks_onInnerEdges_le x
        rw [show k = k' from Fin.ext (by omega)]
      · obtain ⟨x, k, y, z, rfl, hy, -⟩ := Marking.exists_innerEdge hfree' m
        obtain ⟨e₁, e₂⟩ := hmarkName _ x k y rfl hy
        rw [h'] at e₁
        simp only [Sum.map_inl, Sum.inl.injEq] at e₁
        exact absurd (e₁ ▸ e₂) (endName j).2
      · obtain ⟨x, k, y, z, rfl, hy, -⟩ := Marking.exists_innerEdge hfree' m'
        obtain ⟨e₁, e₂⟩ := hmarkName _ x k y rfl hy
        rw [← h'] at e₁
        simp only [Sum.map_inl, Sum.inl.injEq] at e₁
        exact absurd (e₁ ▸ e₂) (endName i).2
      · simp only [Sum.inl.injEq, Subtype.mk.injEq] at h'
        exact congrArg Sum.inr (hendInj (Subtype.ext h'))⟩
  -- the arcs
  have harc : ∀ r : Fin (Marking.onInnerEdges T).arcs.length, ∃ j i l, R.toLocal.arcs j = none ∧
      (Marking.onInnerEdges T).arcs.get r = (C (X l), C (X i)) ∧
      R.names.marking.arcs.get j =
        (R.names.variableOf (.inl (endName l)), R.names.variableOf (.inl (endName i))) :=
      fun r => by
    obtain ⟨i, l, hi, hl, he'⟩ := (Marking.mem_arcs_onInnerEdges hT hfree).1 (List.get_mem _ r)
    obtain ⟨j, hj, hjl⟩ := R.exists_index (a := .inl (P.beyond (endName i)))
      (b := .inl (endName i)) ((P.isInnerArc_iff).2 ⟨endName i, ⟨hendMem i, by
        rw [hendIn, ← hin, hi]; simp⟩, rfl, rfl⟩)
    rw [hbeyond i l hl] at hjl
    exact ⟨j, i, l, hj, he', hjl⟩
  choose arc arcTail arcHead harcNone harcGet harcEq using harc
  have harcInj : Function.Injective arc := fun r r' h => by
    refine (Marking.nodup_arcs_onInnerEdges hT hfree).injective_get ?_
    have h' := (harcEq r).symm.trans (h ▸ harcEq r')
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h'
    rw [harcGet r, harcGet r',
      hendInj (Sum.inl.inj (R.names.variableOf_injective h₁) : endName _ = endName _),
      hendInj (Sum.inl.inj (R.names.variableOf_injective h₂) : endName _ = endName _)]
  have hnone : IsEmpty (Fin (Marking.onInnerEdges T').arcs.length) := by
    rw [Marking.arcs_onInnerEdges (fun i => by rw [hslot]; rfl) hfree']
    exact inferInstanceAs (IsEmpty (Fin 0))
  refine ⟨{
    source := ⟨⟨fun x => (hT ▸ x : Fin 0).elim0, fun x => (hT ▸ x : Fin 0).elim0⟩,
      ⟨arc, harcInj⟩, srcMark, fun x => (hT ▸ x : Fin 0).elim0,
      fun x => (hT ▸ x : Fin 0).elim0, fun r => ?_⟩
    target := ⟨e, ⟨fun r => hnone.elim r, fun r => hnone.elim r⟩, tgtMark, hsign,
      fun x k => ?_, fun r => hnone.elim r⟩
    crossings_eq_none_iff := fun c =>
      iff_of_false (P.crossings_ne_none (hside := hside) (hbase := hbase) c) ?_
    crossings_symm_eq_none_iff := fun c =>
      (P.crossings_symm_eq_none_iff (hside := hside) (hbase := hbase)).trans (he c)
    arcs_eq_none_iff := fun r => ?_
    arcs_symm_eq_none_iff := fun r => ?_
    marks_eq_none_iff := fun m => ?_
    marks_symm_eq_none_iff := fun m => ?_
    boundary_mem := fun j => R.markMap_markEquiv.2 (P.mem_common.2 rfl) }⟩
  · rw [harcGet]
    refine (harcEq r).trans ?_
    simp only [Marking.evalMarks_C_X]
    rfl
  · refine (R.names'.slotVariable_eq _).trans ?_
    show X (R.names'.markEquiv ((slotNames sides).slotName (ι (x, k)))) = _
    rcases hz : T'.edge (.inl (x, k)) with z | j
    · obtain ⟨-, hE⟩ := hinner _ _ hz
      by_cases hs : isSource T' (.inl (x, k)) = true
      · have hk : 0 < (Marking.onInnerEdges T').edgeMarks ⟨.inl (x, k), hs⟩ :=
          (Marking.onInnerEdges T').edgeMarks_pos _ (x, k) z rfl hz
        rw [Marking.slotVariable_onInnerEdges_mark (x := ⟨.inl (x, k), hs⟩) rfl hz (.inl rfl)
          ⟨0, hk⟩, Marking.evalMarks_X]
        refine congrArg (fun a => X (R.names'.markEquiv a)) ?_
        rw [slotName_of_side sides ((hside _).1 hE) (.inl rfl) ((hout _).trans hs)]
        exact Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩
          (hmarkName _ _ _ (x, k) rfl rfl).1.symm
      · have hs' : isSource T' (.inl z) = true := by
          rw [← hz, isSource_edge]
          simpa using hs
        have hz' : T'.edge (.inl z) = .inl (x, k) := by rw [← hz, T'.edge_edge]
        have hk : 0 < (Marking.onInnerEdges T').edgeMarks ⟨.inl z, hs'⟩ :=
          (Marking.onInnerEdges T').edgeMarks_pos _ z (x, k) rfl hz'
        rw [Marking.slotVariable_onInnerEdges_mark (x := ⟨.inl z, hs'⟩) rfl hz' (.inr rfl)
          ⟨0, hk⟩, Marking.evalMarks_X]
        refine congrArg (fun a => X (R.names'.markEquiv a)) ?_
        rw [slotName_of_side sides ((hside _).1 hE) (.inr (hinner _ _ hz').1.symm)
          ((hout _).trans hs')]
        exact Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩
          (hmarkName _ _ _ z rfl rfl).1.symm
    · rw [Marking.slotVariable_onInnerEdges_end hz, Marking.evalMarks_C_X]
      refine congrArg (fun a => X (R.names'.markEquiv a)) ?_
      have hj : slot j = (x, k) := by
        have := hslot j
        rw [← hz, T'.edge_edge] at this
        exact (Sum.inl.inj this).symm
      rw [slotName_of_not_side sides (fun h => houter _ j hz ((hside _).2 h))]
      simp [endName, hj, ι]
  · rintro ⟨x, -⟩
    exact (hT ▸ x : Fin 0).elim0
  · constructor
    · intro h
      obtain ⟨a, b', hab, hget⟩ := R.exists_innerArc h
      obtain ⟨y, ⟨hy, ho⟩, rfl, rfl⟩ := (P.isInnerArc_iff).1 hab
      obtain ⟨i, rfl⟩ := hendAll y hy
      have hi : T.isInward i = true := by
        rw [hin]
        simpa [hendIn] using ho
      obtain ⟨l, hl⟩ := Marking.exists_inr_eq hT (T.edge (.inr i))
      obtain ⟨r', hr'⟩ := List.mem_iff_get.1
        ((Marking.mem_arcs_onInnerEdges hT hfree).2 ⟨i, l, hi, hl, rfl⟩)
      refine ⟨r', R.names.arc_index_unique ((harcEq r').trans (Eq.trans ?_ hget.symm))⟩
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ((harcGet r').symm.trans hr')
      rw [show arcHead r' = l from X_injective (C_injective _ _ h₁),
        show arcTail r' = i from X_injective (C_injective _ _ h₂), hbeyond i l hl]
    · rintro ⟨r', rfl⟩
      exact harcNone r'
  · refine iff_of_false (fun h => ?_) ?_
    · have key : ∀ {L L' : DiagramMatching D' D}, L = L' → (∀ r, L.arcs r ≠ none) →
          ∀ r, L'.arcs r ≠ none := fun e hL => e ▸ hL
      refine key R.toLocal_symm.symm (fun r' h' => ?_) r h
      obtain ⟨a, b', hab, -⟩ := R.symm.exists_innerArc h'
      exact P.not_isInnerArc_symm a b' hab
    · rintro ⟨r', -⟩
      exact hnone.elim r'
  · refine iff_of_false (fun h => P.common_ne_none _ ((R.markMap_eq_none m).1 h)) ?_
    rintro ⟨m', -⟩
    exact hempty.elim m'
  · obtain ⟨a', rfl⟩ := R.names'.markEquiv.surjective m
    have hkey : R.toLocal.marks.symm (R.names'.markEquiv a') = none ↔
        ¬ IsOuterName sides a' := by
      show R.markMap.symm _ = none ↔ _
      rw [R.markMap_symm]
      refine (R.symm.markMap_eq_none (R.names'.markEquiv a')).trans ?_
      show R.common.symm (R.names'.markEquiv.symm (R.names'.markEquiv a')) = none ↔ _
      rw [Equiv.symm_apply_apply]
      exact P.common_symm_eq_none_iff
    rw [hkey]
    constructor
    · intro h
      rcases a' with ⟨w, hw⟩ | f
      · have hE : IsSideEnd sides w := not_not.1 h
        obtain ⟨x, hx⟩ := (he _).1 (P.fst_mem w ((hside _).2 hE))
        have hw' : ι (x, w.2) = w := Prod.ext hx rfl
        rcases hz : T'.edge (.inl (x, w.2)) with z | j
        · have hs : isSource T' (.inl (x, w.2)) = true := by
            rw [← hout, hw']; exact hw hE
          refine ⟨.inl ⟨⟨.inl (x, w.2), hs⟩, ⟨0,
            (Marking.onInnerEdges T').edgeMarks_pos _ (x, w.2) z rfl hz⟩⟩,
            congrArg R.names'.markEquiv ?_⟩
          exact Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩
            ((hmarkName _ _ _ (x, w.2) rfl rfl).1.trans (congrArg Sum.inl hw'))
        · exact absurd (hw' ▸ houter _ j hz) (not_not.2 ((hside _).2 hE))
      · exact absurd trivial h
    · rintro ⟨m', hm'⟩
      obtain rfl : markName m' = a' := R.names'.markEquiv.injective hm'
      obtain ⟨x, k, y, z, rfl, hy, -⟩ := Marking.exists_innerEdge hfree' m'
      obtain ⟨e₁, e₂⟩ := hmarkName _ x k y rfl hy
      rcases hw : markName (.inl ⟨x, k⟩) with w | f <;> rw [hw] at e₁ <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, reduceCtorEq] at e₁
      exact not_not.2 ((hside _).1 (e₁ ▸ e₂))

end Passing

end Canon.LinkHomology.KhovanovRozansky
