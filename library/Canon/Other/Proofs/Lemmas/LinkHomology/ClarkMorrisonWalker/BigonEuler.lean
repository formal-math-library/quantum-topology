import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.BigonStrands
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StateCylinder

/-!
# The Euler characteristics of the surfaces of a second move

Into either state with one `1`-smoothing at the bigon the surface has Euler characteristic zero.
Where the new crossings are disoriented, or oriented so that the strands pass through, it is the
cylinder on the old strands, beside two half discs in the first case. Where they turn back, either
two regions become one with their curves, or the curves of one region split.

## Main results

* `ClarkMorrisonWalker.eulerChar_bigonSurface`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open LinkHomology Function Sum Relation

variable {D D' : LinkDiagram} (M : ReidemeisterTwoData D D') (B : Finset (Fin D.numCrossings))

namespace BigonPoints

/-- A point at a slot above. -/
abbrev up (u : Fin D'.numCrossings × Fin 4) : EndPoint D D' :=
  inr (inl u)

/-- The state above with the `1`-smoothing at `x`. -/
abbrev upperState (x : Fin D'.numCrossings) : Finset (Fin D'.numCrossings) :=
  insert x (B.image M.old)

/-- The boundary curves of the surface into the state with the `1`-smoothing at `x`. -/
abbrev curves (x : Fin D'.numCrossings) : Setoid (EndPoint D D') :=
  curvePoints B (upperState M B x) (bigonMate M B (upperState M B x))

variable {x : Fin D'.numCrossings} (hx : x = M.crossingA ∨ x = M.crossingB)

theorem markSlot_old {B' : Finset (Fin D'.numCrossings)} {c : Fin D.numCrossings}
    (hc : IsDisorientedAt D B c) (hc' : IsDisorientedAt D' B' (M.old c)) (i β : Bool) :
    markSlot D' B' (⟨M.old c, hc'⟩, i) β =
      Prod.map M.old id (markSlot D B (⟨c, hc⟩, i) β) := by
  simp [markSlot, isPositive_old]

theorem curve_upper {q q' : MarkedPoint D'.toUnorientedDiagram}
    (h : cutSetoid D' (IsDisorientedAt D' (upperState M B x)) q q') :
    curves M B x (inr q) (inr q') :=
  .rel _ _ (.inl h)

include hx

theorem curve_vertical {y : Fin D.numCrossings × Fin 4} (hy : IsDisorientedAt D B y.1) :
    curves M B x (inl (inl y)) (up (Prod.map M.old id y)) := by
  obtain ⟨⟨⟨⟨c, hc⟩, i⟩, β⟩, rfl⟩ := exists_markSlot hy
  have hc' := (isDisorientedAt_bigonState_old M hx c).2 hc
  rw [← markSlot_old M B hc hc']
  exact .rel _ _ ⟨(⟨c, hc⟩, i), (⟨_, hc'⟩, i), β, dif_pos hc', rfl, rfl⟩

theorem pieces_le_curves : pieces M B ≤ curves M B x := by
  refine pieces_le M B (fun u => ?_) (fun u => ?_)
  · rcases u with y | u
    · exact .rel _ _ (.inl (cutSetoid_edge y))
    · exact curve_upper M B (cutSetoid_edge u)
  rcases u with y | u
  · by_cases hy : IsDisorientedAt D B y.1
    · rw [show stopStep M B (inl y) = inr (Prod.map M.old id y) from
        (if_neg id).trans (if_pos hy)]
      exact curve_vertical M B hx hy
    · rw [show stopStep M B (inl y) = inl (orientedPartner D y) from
        (if_neg id).trans (if_neg hy)]
      exact .rel _ _ (.inl (cutSetoid_orientedPartner hy))
  rcases old_or_new M u with ⟨y, rfl⟩ | hnew
  · have hne : ¬IsEntrance M (Prod.map M.old id y) := fun h =>
      h.1.elim (M.old_ne_crossingA y.1) (M.old_ne_crossingB y.1)
    rw [show stopStep M B (inr _) = _ from (if_neg hne).trans (crossStep_old M B y)]
    split_ifs with hy
    · exact Setoid.symm' _ (curve_vertical M B hx hy)
    · rw [← orientedPartner_old]
      exact curve_upper M B (cutSetoid_orientedPartner
        (mt (isDisorientedAt_bigonState_old M hx y.1).1 hy))
  · by_cases hin : M.IsInner u
    · rw [show stopStep M B (inr u) = inr (D'.edge u) from
        ((if_neg fun h => h.2 hin).trans (crossStep_new M B hnew)).trans
          (congrArg inr (edge_of_isInner M hin).symm)]
      exact curve_upper M B (cutSetoid_edge u)
    · rw [show stopStep M B (inr u) = inr u from if_pos ⟨hnew, hin⟩]

/-- The boundary curves are the pieces and what the oriented arcs and the seams at the new
crossings join. -/
theorem curves_eq {S : Setoid (EndPoint D D')} (hS : pieces M B ≤ S) (hS' : S ≤ curves M B x)
    (harc : ∀ u : Fin D'.numCrossings × Fin 4, u.1 = M.crossingA ∨ u.1 = M.crossingB →
      ¬IsDisorientedAt D' (upperState M B x) u.1 → S (up u) (up (orientedPartner D' u)))
    (hseam : ∀ (m : StateMark D' (upperState M B x)) (β : Bool),
      m.1.1 = M.crossingA ∨ m.1.1 = M.crossingB →
        S (up (markSlot D' _ m β)) (up (across M (markSlot D' _ m β)))) :
    curves M B x = S := by
  refine le_antisymm (Setoid.eqvGen_le ?_) hS'
  have hnew : ∀ m : StateMark D' (upperState M B x),
      m.1.1 = M.crossingA ∨ m.1.1 = M.crossingB →
      ∃ h : IsDisorientedAt D' (upperState M B x) (Equiv.swap M.crossingA M.crossingB m.1.1),
        bigonMate M B (upperState M B x) (inr m) = inr (⟨_, h⟩, !m.2) := by
    rintro ⟨⟨c, hc⟩, i⟩ hn
    have h' : IsDisorientedAt D' (upperState M B x) (Equiv.swap M.crossingA M.crossingB c) :=
      (isDisorientedAt_bigonState_new M hx (by rcases hn with rfl | rfl <;> simp)).2
        ((isDisorientedAt_bigonState_new M hx hn).1 hc)
    exact ⟨h', (bigonMate_inr_new hc hn i).trans (dif_pos h')⟩
  rintro (P | P) (Q | Q) h
  · rcases h with h | ⟨⟨⟨c, hc⟩, i⟩, m', β, e, -⟩
    · exact hS (pieces_lower M B h)
    · rw [bigonMate, Sum.elim_inl, dif_pos ((isDisorientedAt_bigonState_old M hx c).2 hc)] at e
      exact absurd e inr_ne_inl
  · obtain ⟨⟨⟨c, hc⟩, i⟩, m', β, e, rfl, rfl⟩ := h
    rw [bigonMate, Sum.elim_inl, dif_pos ((isDisorientedAt_bigonState_old M hx c).2 hc)] at e
    obtain rfl := inr_injective e
    rw [markSlot_old M B hc]
    exact hS (pieces_vertical M B hc)
  · exact h.elim
  · rcases h with h | ⟨⟨⟨c, hc⟩, i⟩, m', β, e, rfl, rfl⟩
    · refine (show cutSetoid D' (IsDisorientedAt D' (upperState M B x)) ≤ S.comap inr from
        cutSetoid_le_iff.2 ⟨fun u => hS (pieces_edge M B (inr u)), fun u hu => ?_⟩) h
      rcases old_or_new M u with ⟨y, rfl⟩ | hn
      · show S (up _) (up _)
        rw [orientedPartner_old]
        exact hS (pieces_oldArc M B (mt (isDisorientedAt_bigonState_old M hx y.1).2 hu))
      · exact harc u hn hu
    · rcases eq_old_or_new M c with ⟨d, rfl⟩ | hn
      · rw [bigonMate_inr_old hc, dif_pos ((isDisorientedAt_bigonState_old M hx d).1 hc)] at e
        exact absurd e inl_ne_inr
      · obtain ⟨h', e'⟩ := hnew (⟨c, hc⟩, i) hn
        obtain rfl := inr_injective (e'.symm.trans e)
        show S (up _) (up _)
        rw [markSlot_swap M hc hn h']
        exact hseam _ β hn

omit hx

theorem regionKey_entrance {u : Fin D'.numCrossings × Fin 4} (h : IsEntrance M u) :
    regionKey M B (up u) = inl (strandBelow M B (inl u)) :=
  if_neg (mt (isInnerPoint_inl M).1 h.2)

theorem regionKey_side {i : Fin 4} (hi : i = 0 ∨ i = 3) :
    regionKey M B (up (aSlot M i)) = inr (decide (i = 0)) := by
  rw [regionKey, if_pos ((isInnerPoint_inl M).2 ((isInner_aSlot_iff M i).2 hi))]
  refine congrArg inr (decide_eq_decide.2 ?_)
  simp only [inl.injEq]
  constructor
  · rintro (h | h)
    · simpa using add_left_cancel (congrArg Prod.snd h)
    · exact absurd ((congrArg Prod.fst h).trans (Equiv.swap_apply_left _ _))
        M.crossingA_ne_crossingB
  · rintro rfl
    exact .inl rfl

theorem baseCurves_le_regionKey : baseCurves M B ≤ Setoid.ker (regionKey M B) :=
  fun _ _ h => regionKey_congr M B (baseCurves_le_ker M B h)

theorem baseCurves_sup_join :
    baseCurves M B ⊔ EqvGen.setoid (bigonJoin M) = Setoid.ker (regionKey M B) :=
  le_antisymm (sup_le (baseCurves_le_regionKey M B) (pieces_sup_join M B ▸ le_sup_right))
    ((pieces_sup_join M B).ge.trans (sup_le_sup_right (pieces_le_baseCurves M B) _))

theorem card_regionKey :
    Nat.card (Quotient (Setoid.ker (regionKey M B))) = Nat.card (Strand B) + 2 := by
  have hsurj : Surjective (regionKey M B) := by
    rintro (K | b)
    · obtain ⟨p, rfl⟩ := Quotient.exists_rep K
      exact ⟨inl p, rfl⟩
    · cases b
      exacts [⟨_, regionKey_side M B (.inr rfl)⟩, ⟨_, regionKey_side M B (.inl rfl)⟩]
  rw [Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ hsurj), Nat.card_sum,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

theorem card_curveKey :
    Nat.card (Quotient (Setoid.ker (curveKey M B))) =
      Nat.card (Strand B) + 2 + Nat.card {K : Strand B // ¬IsCutStrand B K} := by
  have hside : ∀ {i : Fin 4}, i = 0 ∨ i = 3 →
      curveKey M B (up (aSlot M i)) = inl (inr (decide (i = 0))) := fun {i} hi => by
    rw [curveKey, dif_neg, regionKey_side M B hi]
    exact fun h => h.1 ((isInnerPoint_inl M).2 ((isInner_aSlot_iff M i).2 hi))
  have hsurj : Surjective (curveKey M B) := by
    rintro ((K | b) | ⟨K, hK⟩)
    · obtain ⟨p, rfl⟩ := Quotient.exists_rep K
      exact ⟨inl p, rfl⟩
    · cases b
      exacts [⟨_, hside (.inr rfl)⟩, ⟨_, hside (.inl rfl)⟩]
    · obtain ⟨p, rfl⟩ := Quotient.exists_rep K
      have e : strandBelow M B (retract M (M.identify p)) = Quotient.mk _ p :=
        (strandBelow_congr M B (runClass_retract M _)).trans (strandBelow_identify M B p)
      refine ⟨inr (retract M (M.identify p)), ?_⟩
      rw [curveKey, dif_pos ⟨not_isInnerPoint_retract M _, e.symm ▸ hK⟩]
      exact congrArg inr (Subtype.ext e)
  rw [Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ hsurj), Nat.card_sum, Nat.card_sum,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

theorem card_uncut :
    Nat.card {K : Strand B // ¬IsCutStrand B K} +
      2 * Fintype.card {c // IsDisorientedAt D B c} = Nat.card (Strand B) := by
  set cut : Finset (Strand B) := Finset.univ.filter (IsCutStrand B) with hcutdef
  set Y := Finset.univ.filter fun y : Fin D.numCrossings × Fin 4 => IsDisorientedAt D B y.1
  have hY : Y.card = 4 * Fintype.card {c // IsDisorientedAt D B c} := by
    have : Y = (Finset.univ.filter fun c => IsDisorientedAt D B c) ×ˢ Finset.univ := by
      ext y; simp [Y]
    rw [this, Finset.card_product, Fintype.card_subtype, Finset.card_univ, Fintype.card_fin,
      mul_comm]
  have hfib : Y.card = 2 * cut.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun y => (Quotient.mk _ (inl y) : Strand B))
      (t := cut) fun y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, y,
        (Finset.mem_filter.1 hy).2, rfl⟩, Finset.sum_const_nat, mul_comm]
    intro K hK
    obtain ⟨v, hv, rfl⟩ := (Finset.mem_filter.1 hK).2
    rw [← card_cut_of_mem (x := v) hv (Setoid.refl' _ _)]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
    exact ⟨fun h => ⟨Setoid.symm' _ h.2, h.1⟩, fun h => ⟨h.2, Setoid.symm' _ h.1⟩⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ (α := Strand B))
    (IsCutStrand B)
  rw [Finset.card_univ] at hsplit
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← hcutdef] at hsplit
  omega

include hx in
theorem card_boundarySide :
    Fintype.card (BoundarySide (disorientedSmoothing D B)
        (disorientedSmoothing D' (upperState M B x))) =
      8 * Fintype.card {c // IsDisorientedAt D B c} +
        if D'.isPositive x = true then 8 else 0 := by
  have hset : (Finset.univ.filter fun c => IsDisorientedAt D' (upperState M B x) c) =
      (Finset.univ.filter fun c => IsDisorientedAt D B c).image M.old ∪
        if D'.isPositive x = true then {M.crossingA, M.crossingB} else ∅ := by
    ext c
    rcases eq_old_or_new M c with ⟨d, rfl⟩ | hn
    · simp [isDisorientedAt_bigonState_old M hx, M.old_injective.eq_iff,
        apply_ite (fun s : Finset _ => M.old d ∈ s), M.old_ne_crossingA, M.old_ne_crossingB]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, isDisorientedAt_bigonState_new M hx hn]
      rcases hn with rfl | rfl <;> split_ifs with h <;>
        simp [h, M.old_ne_crossingA, M.old_ne_crossingB]
  show Fintype.card ((StateMark D B ⊕ StateMark D' (upperState M B x)) × Bool) = _
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool,
    Fintype.card_subtype (fun c => IsDisorientedAt D' (upperState M B x) c)]
  rw [hset, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ M.old_injective,
    ← Fintype.card_subtype]
  · split_ifs
    · rw [Finset.card_pair M.crossingA_ne_crossingB]
      ring
    · rw [Finset.card_empty]
      ring
  · rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hc
    split_ifs at hc' <;> simp [M.old_ne_crossingA, M.old_ne_crossingB] at hc'

/-- The entrances are joined in pairs by the pieces, each to one of the other orientation. -/
theorem pieces_pairing (hA : D'.isPositive M.crossingA = false) :
    (pieces M B (up (aSlot M 1)) (up (aSlot M 2)) ∧
        pieces M B (up (across M (aSlot M 1))) (up (across M (aSlot M 2))) ∧
        ¬pieces M B (up (aSlot M 1)) (up (across M (aSlot M 1)))) ∨
      (pieces M B (up (aSlot M 1)) (up (across M (aSlot M 1))) ∧
        pieces M B (up (aSlot M 2)) (up (across M (aSlot M 2))) ∧
        ¬pieces M B (up (aSlot M 1)) (up (aSlot M 2))) := by
  set f : (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4) →
    (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4) := Sum.map D.edge D'.edge
  have hf : Involutive f := by
    rintro (y | u)
    exacts [congrArg inl (D.edge_edge y), congrArg inr (D'.edge_edge u)]
  have hf₀ : ∀ z, f z ≠ z := by
    rintro (y | u)
    exacts [inl_injective.ne (D.edge_ne y), inr_injective.ne (D'.edge_ne u)]
  have H := isStopAt_stopStep M B
  have hι : Injective fun u : {u // IsEntrance M u} =>
      (inr u.1 : (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4)) :=
    fun u v h => Subtype.ext (inr_injective h)
  have hcolf : ∀ z, Sum.elim D.isOutgoing (fun u => !D'.isOutgoing u) (f z) =
      !Sum.elim D.isOutgoing (fun u => !D'.isOutgoing u) z := by
    rintro (y | u) <;> simp [f, LinkDiagram.isOutgoing_edge]
  have exits := H.existsUnique_exit hι hf hf₀ (crossStep_involutive M B) (crossStep_ne M B)
  have colours := fun {u v : {u // IsEntrance M u}} => H.colour_exit hι hf hf₀
    (crossStep_involutive M B) (crossStep_ne M B) hcolf (colour_crossStep M B) (y := u) (z := v)
  have hiff : ∀ u v, pieces M B (up u) (up v) ↔
      generatedSetoid f (stopStep M B) (inr u) (inr v) := fun u v =>
    ⟨fun h => Quotient.exact (inl_injective h), fun h => congrArg inl (Quotient.sound h)⟩
  simp only [hiff]
  obtain ⟨ha₁, hb₁⟩ := isEntrance_aSlot M (i := 1) (.inl rfl)
  obtain ⟨ha₂, hb₂⟩ := isEntrance_aSlot M (i := 2) (.inr rfl)
  set a₁ : {u // IsEntrance M u} := ⟨_, ha₁⟩
  set a₂ : {u // IsEntrance M u} := ⟨_, ha₂⟩
  set b₁ : {u // IsEntrance M u} := ⟨_, hb₁⟩
  set b₂ : {u // IsEntrance M u} := ⟨_, hb₂⟩
  have cases₄ : ∀ u : {u // IsEntrance M u}, u = a₁ ∨ u = a₂ ∨ u = b₁ ∨ u = b₂ :=
      fun u => by
    rcases entrance_cases M u.2 with h | h | h | h
    exacts [.inl (Subtype.ext h), .inr (.inl (Subtype.ext h)),
      .inr (.inr (.inl (Subtype.ext h))), .inr (.inr (.inr (Subtype.ext h)))]
  have colour₂ : D'.isOutgoing (aSlot M 2) = !D'.isOutgoing (aSlot M 1) := by
    have h := isOutgoing_orientedPartner (aSlot M 1) (D := D')
    rwa [(orientedPartner_aSlot M hA 1).1] at h
  have hcol : ∀ {u v : {u // IsEntrance M u}}, v ≠ u →
      generatedSetoid f (stopStep M B) (inr u.1) (inr v.1) →
      D'.isOutgoing v.1 ≠ D'.isOutgoing u.1 := fun hne hr e => by
    have := colours hne hr
    simp [e] at this
  have hdist : a₁ ≠ a₂ ∧ a₁ ≠ b₁ ∧ a₂ ≠ b₁ ∧ b₁ ≠ b₂ := by
    have e₁ : ∀ {i j}, across M (aSlot M i) ≠ aSlot M j := fun {i j} e =>
      M.crossingA_ne_crossingB
        ((congrArg Prod.fst e).symm.trans (Equiv.swap_apply_left _ _))
    refine ⟨fun e => ?_, fun e => e₁ (congrArg Subtype.val e).symm,
      fun e => e₁ (congrArg Subtype.val e).symm, fun e => ?_⟩
    · simpa [a₁, a₂, aSlot] using congrArg Subtype.val e
    · have := (Function.LeftInverse.injective (across_across M)) (congrArg Subtype.val e)
      simp [aSlot] at this
  obtain ⟨w, ⟨hw, hwr⟩, huniq⟩ := exits a₁
  rcases cases₄ w with rfl | rfl | rfl | rfl
  · exact absurd rfl hw
  · refine .inl ⟨hwr, ?_, fun h => hdist.2.2.1 (huniq b₁ ⟨hdist.2.1.symm, h⟩).symm⟩
    obtain ⟨w', ⟨hw', hwr'⟩, -⟩ := exits b₁
    rcases cases₄ w' with rfl | rfl | rfl | rfl
    · exact absurd (huniq b₁ ⟨hdist.2.1.symm, Setoid.symm' _ hwr'⟩) hdist.2.2.1.symm
    · exact absurd (huniq b₁ ⟨hdist.2.1.symm, Setoid.trans' _ hwr (Setoid.symm' _ hwr')⟩)
        hdist.2.2.1.symm
    · exact absurd rfl hw'
    · exact hwr'
  · refine .inr ⟨hwr, ?_, fun h => hdist.2.2.1 (huniq a₂ ⟨hdist.1.symm, h⟩)⟩
    obtain ⟨w', ⟨hw', hwr'⟩, -⟩ := exits a₂
    rcases cases₄ w' with rfl | rfl | rfl | rfl
    · exact absurd (huniq a₂ ⟨hdist.1.symm, Setoid.symm' _ hwr'⟩) hdist.2.2.1
    · exact absurd rfl hw'
    · exact absurd (huniq a₂ ⟨hdist.1.symm, Setoid.trans' _ hwr (Setoid.symm' _ hwr')⟩)
        hdist.2.2.1
    · exact hwr'
  · refine absurd ?_ (hcol hw hwr)
    show D'.isOutgoing (across M (aSlot M 2)) = _
    rw [isOutgoing_across M (.inl rfl), colour₂, Bool.not_not]

/-- Twice the regions less the curves where the new crossings turn back. -/
theorem two_mul_card_turn (hA : D'.isPositive M.crossingA = false) :
    2 * Nat.card (Quotient (Setoid.ker (regionKey M B) ⊔ upPair (aSlot M 1) (aSlot M 2) ⊔
        upPair (across M (aSlot M 1)) (across M (aSlot M 2)) ⊔
        upPair (aSlot M 0) (aSlot M 3))) + 2 + Nat.card (Quotient (baseCurves M B)) =
      2 * Nat.card (Quotient (Setoid.ker (regionKey M B))) +
        Nat.card (Quotient (pieces M B ⊔ upPair (aSlot M 1) (aSlot M 2) ⊔
          upPair (across M (aSlot M 1)) (across M (aSlot M 2)) ⊔
          upPair (aSlot M 0) (aSlot M 3))) := by
  set p₁ : EndPoint D D' := up (aSlot M 1)
  set p₂ : EndPoint D D' := up (aSlot M 2)
  set q₁ : EndPoint D D' := up (across M (aSlot M 1))
  set q₂ : EndPoint D D' := up (across M (aSlot M 2))
  set R := Setoid.ker (regionKey M B)
  set C := pieces M B
  set T := baseCurves M B
  have hCR : C ≤ R := (pieces_le_baseCurves M B).trans (baseCurves_le_regionKey M B)
  have hT₁ : T p₁ q₁ := baseCurves_across M B (isEntrance_aSlot M (.inl rfl)).1
  have hT₂ : T p₂ q₂ := baseCurves_across M B (isEntrance_aSlot M (.inr rfl)).1
  have hpq₁ : R p₁ q₁ := baseCurves_le_regionKey M B hT₁
  have hpq₂ : R p₂ q₂ := baseCurves_le_regionKey M B hT₂
  -- the sides of the bigon are apart from all else
  have hsides : ∀ s, s ≤ R → ¬(s ⊔ upPair (aSlot M 1) (aSlot M 2) ⊔
      upPair (across M (aSlot M 1)) (across M (aSlot M 2))) (up (aSlot M 0)) (up (aSlot M 3)) := by
    intro s hs h
    have hle : s ⊔ upPair (aSlot M 1) (aSlot M 2) ⊔
        upPair (across M (aSlot M 1)) (across M (aSlot M 2)) ≤
        Setoid.ker fun z => (regionKey M B z).getRight? := by
      refine sup_le (sup_le (fun z z' e => congrArg Sum.getRight? (hs e))
        (pairSetoid_le_iff.2 ?_)) (pairSetoid_le_iff.2 ?_) <;>
        (show Sum.getRight? _ = Sum.getRight? _) <;>
        simp [regionKey_entrance M B, (isEntrance_aSlot M (.inl rfl : (1 : Fin 4) = 1 ∨ _)),
          (isEntrance_aSlot M (.inr rfl : (2 : Fin 4) = 1 ∨ _))]
    have := hle h
    simp [Setoid.ker_def, regionKey_side M B (.inl rfl : (0 : Fin 4) = 0 ∨ _),
      regionKey_side M B (.inr rfl : (3 : Fin 4) = 0 ∨ _)] at this
  have r₁ := natCard_quotient_sup_pairSetoid R p₁ p₂
  have r₂ := natCard_quotient_sup_pairSetoid (R ⊔ pairSetoid p₁ p₂) q₁ q₂
  have r₃ := natCard_quotient_sup_pairSetoid (R ⊔ pairSetoid p₁ p₂ ⊔ pairSetoid q₁ q₂)
    (up (aSlot M 0)) (up (aSlot M 3))
  have c₁ := natCard_quotient_sup_pairSetoid C p₁ p₂
  have c₂ := natCard_quotient_sup_pairSetoid (C ⊔ pairSetoid p₁ p₂) q₁ q₂
  have c₃ := natCard_quotient_sup_pairSetoid (C ⊔ pairSetoid p₁ p₂ ⊔ pairSetoid q₁ q₂)
    (up (aSlot M 0)) (up (aSlot M 3))
  have t₁ := natCard_quotient_sup_pairSetoid C p₁ q₁
  have t₂ := natCard_quotient_sup_pairSetoid (C ⊔ pairSetoid p₁ q₁) p₂ q₂
  have r₂' : (R ⊔ pairSetoid p₁ p₂) q₁ q₂ := sup_pairSetoid_iff.2
    (.inr (.inl ⟨R.symm hpq₁, hpq₂⟩))
  rw [if_neg (hsides R le_rfl)] at r₃
  rw [if_neg (hsides C hCR)] at c₃
  rw [if_pos r₂'] at r₂
  change 2 * Nat.card (Quotient (R ⊔ pairSetoid p₁ p₂ ⊔ pairSetoid q₁ q₂ ⊔
      pairSetoid (up (aSlot M 0)) (up (aSlot M 3)))) + 2 +
    Nat.card (Quotient (C ⊔ pairSetoid p₁ q₁ ⊔ pairSetoid p₂ q₂)) =
    2 * Nat.card (Quotient R) +
      Nat.card (Quotient (C ⊔ pairSetoid p₁ p₂ ⊔ pairSetoid q₁ q₂ ⊔
        pairSetoid (up (aSlot M 0)) (up (aSlot M 3))))
  rcases pieces_pairing M B hA with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · -- one region, of which the curves split
    rw [if_pos (hCR h₁)] at r₁
    rw [if_pos h₁] at c₁
    rw [if_pos ((le_sup_left : C ≤ C ⊔ pairSetoid p₁ p₂) h₂)] at c₂
    rw [if_neg h₃] at t₁
    rw [if_pos (sup_pairSetoid_iff.2 (.inr (.inl ⟨C.symm h₁, h₂⟩)))] at t₂
    omega
  · -- two regions with their curves become one
    have hne : ¬R p₁ p₂ := fun h => h₃ (by
      have e : curveKey M B p₁ = curveKey M B p₂ :=
        curveKey_up M B (mt (isInnerPoint_inl M).1 (isEntrance_aSlot M (.inl rfl)).1.2)
          (mt (isInnerPoint_inl M).1 (isEntrance_aSlot M (.inr rfl)).1.2) (by
            have h' := h
            simpa [R, p₁, p₂, Setoid.ker_def,
              regionKey_entrance M B (isEntrance_aSlot M (.inl rfl)).1,
              regionKey_entrance M B (isEntrance_aSlot M (.inr rfl)).1] using h')
      have hT : T p₁ p₂ := (baseCurves_eq M B).ge e
      change (C ⊔ pairSetoid p₁ q₁ ⊔ pairSetoid p₂ q₂) p₁ p₂ at hT
      exact (sup_le (sup_le le_rfl (pairSetoid_le_iff.2 h₁)) (pairSetoid_le_iff.2 h₂) :
        C ⊔ pairSetoid p₁ q₁ ⊔ pairSetoid p₂ q₂ ≤ C) hT)
    rw [if_neg hne] at r₁
    rw [if_neg h₃] at c₁
    rw [if_pos (sup_pairSetoid_iff.2 (.inr (.inl ⟨C.symm h₁, h₂⟩)))] at c₂
    rw [if_pos h₁] at t₁
    rw [if_pos ((le_sup_left : C ≤ C ⊔ pairSetoid p₁ q₁) h₂)] at t₂
    omega

end BigonPoints

open BigonPoints

/-- The surfaces of a second move have Euler characteristic zero. -/
theorem eulerChar_bigonSurface {x : Fin D'.numCrossings}
    (hx : x = M.crossingA ∨ x = M.crossingB) :
    (stateSurface (isSeamPairing_bigonMate M B (insert x (B.image M.old)))
      (bigonJoin M)).eulerChar = 0 := by
  set B' := insert x (B.image M.old)
  have four := four_mul_eulerChar_stateSurface_curves (isSeamPairing_bigonMate M B B')
    (bigonJoin M)
  rw [card_boundarySide M B hx] at four
  have hbase : Nat.card (Quotient (baseCurves M B)) =
      Nat.card (Strand B) + 2 + Nat.card {K : Strand B // ¬IsCutStrand B K} := by
    rw [baseCurves_eq, card_curveKey]
  have huncut := card_uncut B
  have hsup := baseCurves_sup_join M B
  have hpieces := pieces_le_curves M B hx
  have hE : ∀ {i : Fin 4}, i = 1 ∨ i = 2 →
      IsEntrance M (aSlot M i) ∧ IsEntrance M (across M (aSlot M i)) := isEntrance_aSlot M
  have hedge : ∀ {u}, M.IsInner u → pieces M B (up u) (up (across M u)) := fun {u} h =>
    edge_of_isInner M h ▸ pieces_edge M B (inr u)
  cases hp : D'.isPositive x
  · -- both new crossings are oriented
    have hdis : ∀ {c}, c = M.crossingA ∨ c = M.crossingB → ¬IsDisorientedAt D' B' c :=
      fun {c} hc h => by simp [isDisorientedAt_bigonState_new M hx hc, hp, B'] at h
    have hnoseam : ∀ (m : StateMark D' B') (β : Bool),
        m.1.1 = M.crossingA ∨ m.1.1 = M.crossingB → ∀ {S : Setoid (EndPoint D D')},
          S (up (markSlot D' _ m β)) (up (across M (markSlot D' _ m β))) :=
      fun m _ hm => absurd m.1.2 (hdis hm)
    have harc : ∀ {u}, u.1 = M.crossingA ∨ u.1 = M.crossingB →
        curvePoints B B' (bigonMate M B B') (up u) (up (orientedPartner D' u)) := fun hu =>
      curve_upper M B (cutSetoid_orientedPartner (hdis hu))
    rw [if_neg (by simp [hp])] at four
    cases hA : D'.isPositive M.crossingA
    · -- they turn back, and cut off a small circle
      set S := pieces M B ⊔ upPair (aSlot M 1) (aSlot M 2) ⊔
        upPair (across M (aSlot M 1)) (across M (aSlot M 2)) ⊔
        upPair (aSlot M 0) (aSlot M 3) with hSdef
      have hS₁ : S (up (aSlot M 1)) (up (aSlot M 2)) :=
        (le_sup_left.trans le_sup_left : _ ≤ S) (sup_pairSetoid_rel _ _ _)
      have hS₂ : S (up (across M (aSlot M 1))) (up (across M (aSlot M 2))) :=
        (le_sup_left : _ ≤ S) (sup_pairSetoid_rel _ _ _)
      have hS₀ : S (up (aSlot M 0)) (up (aSlot M 3)) := sup_pairSetoid_rel _ _ _
      have hCS : pieces M B ≤ S := le_sup_left.trans (le_sup_left.trans le_sup_left)
      have hC : curvePoints B B' (bigonMate M B B') = S := by
        refine curves_eq M B hx hCS (sup_le (sup_le (sup_le hpieces ?_) ?_) ?_)
          (fun u hu _ => ?_) (fun m β hm => hnoseam m β hm)
        · refine pairSetoid_le_iff.2 ?_
          simpa [(orientedPartner_aSlot M hA 1).1] using harc (u := aSlot M 1) (.inl rfl)
        · refine pairSetoid_le_iff.2 ?_
          simpa [(orientedPartner_aSlot M hA 1).2] using
            harc (u := across M (aSlot M 1)) (across_new M (.inl rfl))
        · refine pairSetoid_le_iff.2 ?_
          simpa [(orientedPartner_aSlot M hA 0).1] using harc (u := aSlot M 0) (.inl rfl)
        have h₃ : S (up (across M (aSlot M 0))) (up (across M (aSlot M 3))) :=
          Setoid.trans' _ (Setoid.symm' _ (hCS (hedge ((isInner_aSlot_iff M 0).2 (.inl rfl)))))
            (Setoid.trans' _ hS₀ (hCS (hedge ((isInner_aSlot_iff M 3).2 (.inr rfl)))))
        obtain ⟨i, rfl | rfl⟩ := exists_aSlot M hu
        · rw [(orientedPartner_aSlot M hA i).1]
          fin_cases i
          exacts [hS₀, hS₁, Setoid.symm' _ hS₁, Setoid.symm' _ hS₀]
        · rw [(orientedPartner_aSlot M hA i).2]
          fin_cases i
          exacts [h₃, hS₂, Setoid.symm' _ hS₂, Setoid.symm' _ h₃]
      have hR : S ⊔ EqvGen.setoid (bigonJoin M) = Setoid.ker (regionKey M B) ⊔
          upPair (aSlot M 1) (aSlot M 2) ⊔
          upPair (across M (aSlot M 1)) (across M (aSlot M 2)) ⊔
          upPair (aSlot M 0) (aSlot M 3) := by
        rw [← pieces_sup_join M B, hSdef]
        ac_rfl
      have key := two_mul_card_turn M B hA
      rw [card_regionKey, hbase, ← hR, ← hSdef] at key
      rw [hC] at four
      omega
    · -- the strands pass through
      set S := baseCurves M B ⊔ upPair (aSlot M 1) (aSlot M 0) ⊔
        upPair (aSlot M 2) (aSlot M 3) with hSdef
      have hS₁ : S (up (aSlot M 1)) (up (aSlot M 0)) :=
        (le_sup_left : _ ≤ S) (sup_pairSetoid_rel _ _ _)
      have hS₂ : S (up (aSlot M 2)) (up (aSlot M 3)) := sup_pairSetoid_rel _ _ _
      have hTS : baseCurves M B ≤ S := le_sup_left.trans le_sup_left
      have hCS := (pieces_le_baseCurves M B).trans hTS
      have hrun : ∀ {u}, u.1 = M.crossingA ∨ u.1 = M.crossingB →
          curvePoints B B' (bigonMate M B B') (up u) (up (M.runStep u)) := fun {u} hu =>
        orientedPartner_eq_runStep M hA hu ▸ harc hu
      have hpass : ∀ i, i = 1 ∨ i = 2 →
          curvePoints B B' (bigonMate M B B') (up (aSlot M i)) (up (across M (aSlot M i))) :=
        fun i hi => by
        have h₀ : M.IsInner (aSlot M (1 - i)) :=
          (isInner_aSlot_iff M _).2 (by rcases hi with rfl | rfl <;> decide)
        have e₁ := hrun (u := aSlot M i) (.inl rfl)
        have e₂ := hrun (u := across M (aSlot M (1 - i))) (across_new M (.inl rfl))
        rw [(runStep_aSlot M i).1] at e₁
        rw [(runStep_aSlot M (1 - i)).2, sub_sub_cancel] at e₂
        exact Setoid.trans' _ e₁ (Setoid.trans' _ (hpieces (hedge h₀)) e₂)
      have hC : curvePoints B B' (bigonMate M B B') = S := by
        refine curves_eq M B hx hCS (sup_le (sup_le (sup_le (sup_le hpieces ?_) ?_) ?_) ?_)
          (fun u hu _ => ?_) (fun m β hm => hnoseam m β hm)
        · exact pairSetoid_le_iff.2 (hpass 1 (.inl rfl))
        · exact pairSetoid_le_iff.2 (hpass 2 (.inr rfl))
        · refine pairSetoid_le_iff.2 ?_
          simpa [(runStep_aSlot M 1).1] using hrun (u := aSlot M 1) (.inl rfl)
        · refine pairSetoid_le_iff.2 ?_
          simpa [(runStep_aSlot M 2).1] using hrun (u := aSlot M 2) (.inl rfl)
        have hT : ∀ {i : Fin 4}, i = 1 ∨ i = 2 →
            S (up (aSlot M i)) (up (across M (aSlot M i))) := fun hi =>
          hTS (baseCurves_across M B (hE hi).1)
        have h₀ : S (up (across M (aSlot M 1))) (up (across M (aSlot M 0))) :=
          Setoid.trans' _ (Setoid.symm' _ (hT (.inl rfl))) (Setoid.trans' _ hS₁
            (hCS (hedge ((isInner_aSlot_iff M 0).2 (.inl rfl)))))
        have h₃ : S (up (across M (aSlot M 2))) (up (across M (aSlot M 3))) :=
          Setoid.trans' _ (Setoid.symm' _ (hT (.inr rfl))) (Setoid.trans' _ hS₂
            (hCS (hedge ((isInner_aSlot_iff M 3).2 (.inr rfl)))))
        rw [orientedPartner_eq_runStep M hA hu]
        obtain ⟨i, rfl | rfl⟩ := exists_aSlot M hu
        · rw [(runStep_aSlot M i).1]
          fin_cases i
          exacts [Setoid.symm' _ hS₁, hS₁, hS₂, Setoid.symm' _ hS₂]
        · rw [(runStep_aSlot M i).2]
          fin_cases i
          exacts [Setoid.symm' _ h₀, h₀, h₃, Setoid.symm' _ h₃]
      have hR : S ⊔ EqvGen.setoid (bigonJoin M) = Setoid.ker (regionKey M B) ⊔
          upPair (aSlot M 1) (aSlot M 0) ⊔ upPair (aSlot M 2) (aSlot M 3) := by
        rw [← hsup, hSdef]
        ac_rfl
      -- the sides join the passes
      have hsplit : ∀ s, s ≤ Setoid.ker (regionKey M B) →
          Nat.card (Quotient (s ⊔ upPair (aSlot M 1) (aSlot M 0) ⊔
            upPair (aSlot M 2) (aSlot M 3))) + 2 = Nat.card (Quotient s) := by
        intro s hs
        have k₁ := natCard_quotient_sup_pairSetoid s (up (aSlot M 1)) (up (aSlot M 0))
        have k₂ := natCard_quotient_sup_pairSetoid (s ⊔ upPair (aSlot M 1) (aSlot M 0))
          (up (aSlot M 2)) (up (aSlot M 3))
        have e₁ := regionKey_entrance M B (hE (.inl rfl)).1
        have e₂ := regionKey_entrance M B (hE (.inr rfl)).1
        have e₀ := regionKey_side M B (i := 0) (.inl rfl)
        have e₃ := regionKey_side M B (i := 3) (.inr rfl)
        rw [if_neg fun h => inl_ne_inr (e₁.symm.trans ((hs h).trans e₀))] at k₁
        have hne : ¬(s ⊔ upPair (aSlot M 1) (aSlot M 0)) (up (aSlot M 2)) (up (aSlot M 3)) := by
          intro h
          rcases sup_pairSetoid_iff.1 h with h | ⟨-, h⟩ | ⟨h, -⟩
          · exact inl_ne_inr (e₂.symm.trans ((hs h).trans e₃))
          · exact absurd (inr_injective (e₀.symm.trans ((hs h).trans e₃))) (by decide)
          · exact inl_ne_inr (e₂.symm.trans ((hs h).trans e₀))
        rw [if_neg hne] at k₂
        dsimp only [upPair, up] at *
        omega
      have k₁ := hsplit (baseCurves M B) (baseCurves_le_regionKey M B)
      have k₂ := hsplit (Setoid.ker (regionKey M B)) le_rfl
      rw [← hSdef, hbase] at k₁
      rw [← hR, card_regionKey] at k₂
      rw [hC] at four
      omega
  · -- both are disoriented, and their seams close the sides to half discs
    have hC : curvePoints B B' (bigonMate M B B') = baseCurves M B := by
      have hdis : ∀ {c}, c = M.crossingA ∨ c = M.crossingB → IsDisorientedAt D' B' c :=
        fun hc => (isDisorientedAt_bigonState_new M hx hc).2 hp
      have hseam : ∀ i, i = 1 ∨ i = 2 →
          curvePoints B B' (bigonMate M B B') (up (aSlot M i)) (up (across M (aSlot M i))) :=
        fun i hi => by
        obtain ⟨⟨⟨⟨c, hc⟩, t⟩, β⟩, hm⟩ :=
          exists_markSlot (x := aSlot M i) (hdis (.inl rfl))
        obtain rfl : c = M.crossingA := congrArg Prod.fst hm
        have h' : IsDisorientedAt D' B' (Equiv.swap M.crossingA M.crossingB M.crossingA) :=
          hdis (.inr (Equiv.swap_apply_left _ _))
        rw [← hm, ← markSlot_swap M hc (.inl rfl) h']
        exact .rel _ _ (.inr ⟨_, _, β,
          (bigonMate_inr_new hc (.inl rfl) t).trans (dif_pos h'), rfl, rfl⟩)
      refine curves_eq M B hx (pieces_le_baseCurves M B)
        (sup_le (sup_le hpieces (pairSetoid_le_iff.2 (hseam 1 (.inl rfl))))
          (pairSetoid_le_iff.2 (hseam 2 (.inr rfl))))
        (fun u hu h => absurd (hdis hu) h) fun m β hm => ?_
      by_cases hin : M.IsInner (markSlot D' _ m β)
      · exact pieces_le_baseCurves M B (hedge hin)
      · exact baseCurves_across M B ⟨hm, hin⟩
    rw [hC, hsup, card_regionKey, hbase, if_pos hp] at four
    omega

end Canon.ClarkMorrisonWalker

end
