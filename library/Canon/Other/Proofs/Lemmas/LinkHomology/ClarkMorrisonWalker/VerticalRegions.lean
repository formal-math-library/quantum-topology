import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.RegionCounts

/-!
# The regions of surfaces that are vertical at a crossing

Two surfaces between states that differ only at a crossing, resolved in the oriented way at both
ends of the first and in the disoriented way at both ends of the second, with vertical seams there
and the same seams elsewhere. The classes of the first are those of the second and the arcs at the
crossing. Cutting along the vertical seams never raises the degree of a union of classes, so if
the Euler characteristics agree so do the degrees of all classes.

## Main results

* `Canon.ClarkMorrisonWalker.IsVerticalChange.regionPoints_eq`,
  `Canon.ClarkMorrisonWalker.IsVerticalChange.classWeight_eq`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Function Sum Relation DisorientedSurface

variable {D D' : LinkDiagram}

/-- The crossing at which a mark lies, and whether it is a sink. -/
def markKey {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)} :
    StateMark D B ⊕ StateMark D' B' → (Fin D.numCrossings ⊕ Fin D'.numCrossings) × Bool :=
  Sum.elim (fun m => (inl m.1.1, m.2)) fun m => (inr m.1.1, m.2)

/-- Two surfaces between states that agree off a crossing, at which the first pair of states has
the oriented and the second the disoriented resolution, with vertical seams there. -/
structure IsVerticalChange (x : Fin D.numCrossings) (y : Fin D'.numCrossings)
    (join : EndPoint D D' → EndPoint D D' → Prop) {B₀ B₁ : Finset (Fin D.numCrossings)}
    {B₀' B₁' : Finset (Fin D'.numCrossings)}
    (mate₀ : StateMark D B₀ ⊕ StateMark D' B₀' → StateMark D B₀ ⊕ StateMark D' B₀')
    (mate₁ : StateMark D B₁ ⊕ StateMark D' B₁' → StateMark D B₁ ⊕ StateMark D' B₁') : Prop where
  /-- The seams of the first surface pair entries with exits. -/
  pairing₀ : IsSeamPairing (S := disorientedSmoothing D B₀) (T := disorientedSmoothing D' B₀') mate₀
  /-- The seams of the second surface pair entries with exits. -/
  pairing₁ : IsSeamPairing (S := disorientedSmoothing D B₁) (T := disorientedSmoothing D' B₁') mate₁
  /-- The sign is kept. -/
  isPositive_eq : D'.isPositive y = D.isPositive x
  /-- The lower end of the first surface is oriented at the crossing. -/
  not_lower : ¬IsDisorientedAt D B₀ x
  /-- So is its upper end. -/
  not_upper : ¬IsDisorientedAt D' B₀' y
  /-- The lower end of the second surface is disoriented at the crossing. -/
  lower : IsDisorientedAt D B₁ x
  /-- So is its upper end. -/
  upper : IsDisorientedAt D' B₁' y
  /-- The lower ends agree elsewhere. -/
  lower_iff : ∀ c, c ≠ x → (IsDisorientedAt D B₀ c ↔ IsDisorientedAt D B₁ c)
  /-- The upper ends agree elsewhere. -/
  upper_iff : ∀ c, c ≠ y → (IsDisorientedAt D' B₀' c ↔ IsDisorientedAt D' B₁' c)
  /-- The slots at the crossing go straight up. -/
  join_slot : ∀ k, join (inl (.inl (x, k))) (inr (.inl (y, k)))
  /-- The seams at the crossing go straight up. -/
  mate_vertical : ∀ t, mate₁ (inl (⟨x, lower⟩, t)) = inr (⟨y, upper⟩, t)
  /-- Elsewhere the seams are the same. -/
  mate_eq : ∀ o o₁, markKey o = markKey o₁ → markKey (mate₀ o) = markKey (mate₁ o₁)

theorem sidePoint_eq_of_markKey {B C : Finset (Fin D.numCrossings)}
    {B' C' : Finset (Fin D'.numCrossings)} {o : StateMark D B ⊕ StateMark D' B'}
    {o' : StateMark D C ⊕ StateMark D' C'} (h : markKey o = markKey o') (b : Bool) :
    sidePoint (B := B) (B' := B') (o, b) = sidePoint (B := C) (B' := C') (o', b) := by
  rcases o with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩ <;> rcases o' with ⟨⟨c', hc'⟩, t'⟩ | ⟨⟨c', hc'⟩, t'⟩ <;>
    simp only [markKey, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, false_and] at h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl⟩ := h; rfl

/-- The oriented arcs at a crossing pair its slots in two pairs. -/
theorem exists_orientedPairs {x : Fin D.numCrossings} {y : Fin D'.numCrossings}
    (hsign : D'.isPositive y = D.isPositive x) : ∃ i j l m : Fin 4,
      (orientedPartner D (x, i) = (x, j) ∧ orientedPartner D (x, l) = (x, m)) ∧
      (orientedPartner D (x, j) = (x, i) ∧ orientedPartner D (x, m) = (x, l)) ∧
      (∀ k, orientedPartner D' (y, k) = (y, (orientedPartner D (x, k)).2)) ∧
      (∀ k, k = i ∨ k = j ∨ k = l ∨ k = m) ∧
      ∀ f : Fin 4 → ℕ, ∑ k, f k = f i + f j + (f l + f m) := by
  cases h : D.isPositive x <;> rw [h] at hsign
  · refine ⟨0, 3, 1, 2, ?_, ?_, fun k => ?_, by decide, fun f => ?_⟩
    · simp [orientedPartner, UnorientedDiagram.smoothPartner, h]
    · simp [orientedPartner, UnorientedDiagram.smoothPartner, h]
    · simp [orientedPartner, UnorientedDiagram.smoothPartner, h, hsign]
    · rw [Fin.sum_univ_four]; ring
  · refine ⟨0, 1, 2, 3, ?_, ?_, fun k => ?_, by decide, fun f => ?_⟩
    · simp [orientedPartner, UnorientedDiagram.smoothPartner, h]
    · simp [orientedPartner, UnorientedDiagram.smoothPartner, h]
    · simp [orientedPartner, UnorientedDiagram.smoothPartner, h, hsign]
    · rw [Fin.sum_univ_four]; ring

variable {x : Fin D.numCrossings} {y : Fin D'.numCrossings}
  {join : EndPoint D D' → EndPoint D D' → Prop} {B₀ B₁ : Finset (Fin D.numCrossings)}
  {B₀' B₁' : Finset (Fin D'.numCrossings)}
  {mate₀ : StateMark D B₀ ⊕ StateMark D' B₀' → StateMark D B₀ ⊕ StateMark D' B₀'}
  {mate₁ : StateMark D B₁ ⊕ StateMark D' B₁' → StateMark D B₁ ⊕ StateMark D' B₁'}

/-- The slot at the crossing below. -/
private abbrev lowerSlot (x : Fin D.numCrossings) (k : Fin 4) : EndPoint D D' :=
  Sum.inl (Sum.inl (x, k))

/-- The slot at the crossing above. -/
private abbrev upperSlot (y : Fin D'.numCrossings) (k : Fin 4) : EndPoint D D' :=
  Sum.inr (Sum.inl (y, k))

namespace IsVerticalChange

variable (h : IsVerticalChange x y join mate₀ mate₁)
include h

theorem mono_lower {c} (hc : IsDisorientedAt D B₀ c) : IsDisorientedAt D B₁ c :=
  (em (c = x)).elim (fun e => e ▸ h.lower) fun hne => (h.lower_iff c hne).1 hc

theorem mono_upper {c} (hc : IsDisorientedAt D' B₀' c) : IsDisorientedAt D' B₁' c :=
  (em (c = y)).elim (fun e => e ▸ h.upper) fun hne => (h.upper_iff c hne).1 hc

theorem markSlot_vertical (t b : Bool) :
    markSlot D' B₁' (⟨y, h.upper⟩, t) b = (y, (markSlot D B₁ (⟨x, h.lower⟩, t) b).2) := by
  simp only [markSlot, h.isPositive_eq]

/-- A side of the second surface is one of the first, or at the crossing with its slot straight
above or below its partner. -/
theorem side_cases (s : BoundarySide (disorientedSmoothing D B₁) (disorientedSmoothing D' B₁')) :
    (∃ o, markKey o = markKey s.1 ∧
      sidePoint (B := B₀) (B' := B₀') (o, s.2) = sidePoint s ∧
      sidePoint (B := B₀) (B' := B₀') (mate₀ o, s.2) = sidePoint (mate₁ s.1, s.2)) ∨
    ∃ k, (sidePoint s = lowerSlot x k ∧ sidePoint (mate₁ s.1, s.2) = upperSlot y k) ∨
      (sidePoint s = upperSlot y k ∧ sidePoint (mate₁ s.1, s.2) = lowerSlot x k) := by
  obtain ⟨⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩, b⟩ := s
  · by_cases e : c = x
    · subst e
      refine .inr ⟨(markSlot D B₁ (⟨c, hc⟩, t) b).2, .inl ⟨rfl, ?_⟩⟩
      exact (congrArg (fun o => sidePoint (B := B₁) (B' := B₁') (o, b)) (h.mate_vertical t)).trans
        (congrArg (fun v => Sum.inr (Sum.inl v)) (h.markSlot_vertical t b))
    · exact .inl ⟨inl (⟨c, (h.lower_iff c e).2 hc⟩, t), rfl, rfl,
        sidePoint_eq_of_markKey (h.mate_eq _ _ rfl) b⟩
  · by_cases e : c = y
    · subst e
      refine .inr ⟨(markSlot D B₁ (⟨x, h.lower⟩, t) b).2, .inr ⟨?_, ?_⟩⟩
      · exact congrArg (fun v => Sum.inr (Sum.inl v)) (h.markSlot_vertical t b)
      · exact congrArg (fun o => sidePoint (B := B₁) (B' := B₁') (o, b))
          ((congrArg mate₁ (h.mate_vertical t)).symm.trans (h.pairing₁.1 _))
    · exact .inl ⟨inr (⟨c, (h.upper_iff c e).2 hc⟩, t), rfl, rfl,
        sidePoint_eq_of_markKey (h.mate_eq _ _ rfl) b⟩

/-- A side of the first surface is one of the second. -/
theorem side_eq (s : BoundarySide (disorientedSmoothing D B₀) (disorientedSmoothing D' B₀')) :
    ∃ o, sidePoint (B := B₁) (B' := B₁') (o, s.2) = sidePoint s ∧
      sidePoint (B := B₁) (B' := B₁') (mate₁ o, s.2) = sidePoint (mate₀ s.1, s.2) := by
  obtain ⟨⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩, b⟩ := s
  · exact ⟨inl (⟨c, h.mono_lower hc⟩, t), rfl,
      (sidePoint_eq_of_markKey (h.mate_eq (inl (⟨c, hc⟩, t)) _ rfl) b).symm⟩
  · exact ⟨inr (⟨c, h.mono_upper hc⟩, t), rfl,
      (sidePoint_eq_of_markKey (h.mate_eq (inr (⟨c, hc⟩, t)) _ rfl) b).symm⟩

theorem regionPoints_le :
    regionPoints B₁ B₁' (seamJoin mate₁ join) ≤ regionPoints B₀ B₀' (seamJoin mate₀ join) := by
  obtain ⟨⟨he, ho⟩, ⟨he', ho'⟩, hj⟩ :=
    regionPoints_le_iff.1 (le_refl (regionPoints B₀ B₀' (seamJoin mate₀ join)))
  refine regionPoints_le_iff.2 ⟨⟨he, fun u hu => ho u (mt h.mono_lower hu)⟩,
    ⟨he', fun u hu => ho' u (mt h.mono_upper hu)⟩, ?_⟩
  rintro z z' (hz | ⟨s, rfl, rfl⟩)
  · exact hj z z' (.inl hz)
  · rcases h.side_cases s with ⟨o, -, e, e'⟩ | ⟨k, ⟨e, e'⟩ | ⟨e, e'⟩⟩
    · exact e ▸ e' ▸ regionPoints_seam (o, s.2)
    · rw [e, e']
      exact hj _ _ (.inl (h.join_slot k))
    · rw [e, e']
      exact Setoid.symm' _ (hj _ _ (.inl (h.join_slot k)))

theorem regionPoints_lower_upper (k : Fin 4) :
    regionPoints B₁ B₁' (seamJoin mate₁ join) (lowerSlot x k) (upperSlot y k) :=
  (regionPoints_le_iff.1 le_rfl).2.2 _ _ (.inl (h.join_slot k))

/-- The classes of the first surface are those of the second and the arcs at the crossing
below, and as well above. -/
theorem regionPoints_eq :
    regionPoints B₀ B₀' (seamJoin mate₀ join) =
      regionPoints B₁ B₁' (seamJoin mate₁ join) ⊔
        EqvGen.setoid (fun z z' => ∃ k, z = lowerSlot x k ∧
          z' = lowerSlot x ((orientedPartner D (x, k)).2)) := by
  set J := regionPoints B₁ B₁' (seamJoin mate₁ join)
  obtain ⟨⟨he, ho⟩, ⟨he', ho'⟩, hj⟩ := regionPoints_le_iff.1 (le_refl J)
  refine le_antisymm (regionPoints_le_iff.2 ?_) (sup_le h.regionPoints_le fun u v huv => ?_)
  · set t := J ⊔ EqvGen.setoid (fun z z' => ∃ k, z = lowerSlot x k ∧
      z' = lowerSlot x ((orientedPartner D (x, k)).2))
    have hJ : J ≤ t := le_sup_left
    have hlow : ∀ k, t (lowerSlot x k) (lowerSlot x ((orientedPartner D (x, k)).2)) := fun k =>
      (le_sup_right : _ ≤ t) (.rel _ _ ⟨k, rfl, rfl⟩)
    refine ⟨⟨fun u => hJ (he u), fun u hu => ?_⟩, ⟨fun u => hJ (he' u), fun u hu => ?_⟩, ?_⟩
    · obtain ⟨c, k⟩ := u
      by_cases e : c = x
      · subst e
        exact hlow k
      · exact hJ (ho (c, k) (mt (h.lower_iff c e).2 hu))
    · obtain ⟨c, k⟩ := u
      by_cases e : c = y
      · subst e
        obtain ⟨-, -, -, -, -, -, hop, -⟩ := exists_orientedPairs h.isPositive_eq
        rw [hop]
        exact Setoid.trans' _ (Setoid.symm' _ (hJ (h.regionPoints_lower_upper k)))
          (Setoid.trans' _ (hlow k) (hJ (h.regionPoints_lower_upper _)))
      · exact hJ (ho' (c, k) (mt (h.upper_iff c e).2 hu))
    · rintro z z' (hz | ⟨s, rfl, rfl⟩)
      · exact hJ (hj z z' (.inl hz))
      · obtain ⟨o, e, e'⟩ := h.side_eq s
        exact hJ (e ▸ e' ▸ regionPoints_seam (o, s.2))
  · induction huv with
    | rel u v huv =>
      obtain ⟨k, rfl, rfl⟩ := huv
      exact (regionPoints_le_iff.1 le_rfl).1.2 (x, k) h.not_lower
    | refl u => exact Setoid.refl' _ u
    | symm u v _ ih => exact Setoid.symm' _ ih
    | trans u v w _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- An edge of either diagram. -/
private def edgeStep (u : EndPoint D D') : EndPoint D D' :=
  Sum.map (Sum.map D.edge id) (Sum.map D'.edge id) u

omit h in
/-- The oriented arcs off the crossing. -/
private def arcStep (x : Fin D.numCrossings) (y : Fin D'.numCrossings) (u : EndPoint D D') :
    EndPoint D D' :=
  Sum.map (Sum.map (fun z => if z.1 = x then z else orientedPartner D z) id)
    (Sum.map (fun z => if z.1 = y then z else orientedPartner D' z) id) u

omit h in
/-- The seams of the first surface and the oriented arcs off the crossing. -/
private def turnStep (x : Fin D.numCrossings) (y : Fin D'.numCrossings)
    (mate₀ : StateMark D B₀ ⊕ StateMark D' B₀' → StateMark D B₀ ⊕ StateMark D' B₀')
    (u : EndPoint D D') : EndPoint D D' :=
  if hu : ∃ s, sidePoint (B := B₀) (B' := B₀') s = u then
    sidePoint (mate₀ hu.choose.1, hu.choose.2) else arcStep x y u

omit h in
/-- The classes of edges, seams and oriented arcs off the crossing. -/
private def openCurves (x : Fin D.numCrossings) (y : Fin D'.numCrossings)
    (mate₀ : StateMark D B₀ ⊕ StateMark D' B₀' → StateMark D B₀ ⊕ StateMark D' B₀') :
    Setoid (EndPoint D D') :=
  EqvGen.setoid fun u v => v = edgeStep u ∨ v = turnStep x y mate₀ u

omit h in
private theorem turnStep_sidePoint
    (s : BoundarySide (disorientedSmoothing D B₀) (disorientedSmoothing D' B₀')) :
    turnStep x y mate₀ (sidePoint s) = sidePoint (mate₀ s.1, s.2) := by
  have hs : ∃ s', sidePoint (B := B₀) (B' := B₀') s' = sidePoint s := ⟨s, rfl⟩
  rw [turnStep, dif_pos hs, sidePoint_injective hs.choose_spec]

omit h in
private theorem turnStep_of_not {u : EndPoint D D'} (hu : ¬IsCutPoint B₀ B₀' u) :
    turnStep x y mate₀ u = arcStep x y u :=
  dif_neg (mt exists_sidePoint_iff.1 hu)

private theorem turnStep_crossing (k : Fin 4) :
    turnStep x y mate₀ (lowerSlot x k) = lowerSlot x k ∧
      turnStep x y mate₀ (upperSlot y k) = upperSlot y k :=
  ⟨(turnStep_of_not (u := lowerSlot x k) h.not_lower).trans (by simp [arcStep]),
    (turnStep_of_not (u := upperSlot y k) h.not_upper).trans (by simp [arcStep])⟩

private theorem turnStep_involutive : Involutive (turnStep x y mate₀) := by
  intro u
  by_cases hu : ∃ s, sidePoint (B := B₀) (B' := B₀') s = u
  · obtain ⟨s, rfl⟩ := hu
    rw [turnStep_sidePoint, turnStep_sidePoint]
    exact congrArg (fun o => sidePoint (o, s.2)) (h.pairing₀.1 s.1)
  · have hn := mt exists_sidePoint_iff.2 hu
    rw [turnStep_of_not hn]
    rcases u with (⟨c, k⟩ | i) | (⟨c, k⟩ | i)
    · by_cases e : c = x
      · subst e
        simp only [arcStep, Sum.map_inl]
        exact (h.turnStep_crossing k).1
      · rw [turnStep_of_not]
        · simp [arcStep, e, orientedPartner_involutive (c, k)]
        · simpa [arcStep, e, IsCutPoint] using hn
    · rw [turnStep_of_not]
      · rfl
      · exact hn
    · by_cases e : c = y
      · subst e
        simp only [arcStep, Sum.map_inl, Sum.map_inr]
        exact (h.turnStep_crossing k).2
      · rw [turnStep_of_not]
        · simp [arcStep, e, orientedPartner_involutive (c, k)]
        · simpa [arcStep, e, IsCutPoint] using hn
    · rw [turnStep_of_not]
      · rfl
      · exact hn

private theorem turnStep_eq_self_iff {u : EndPoint D D'} :
    turnStep x y mate₀ u = u ↔
      edgeStep u = u ∨ ∃ k, u = lowerSlot x k ∨ u = upperSlot y k := by
  have hedge : ∀ {u : EndPoint D D'},
      edgeStep u = u ↔ (∃ i, u = inl (.inr i)) ∨ ∃ i, u = inr (.inr i) := by
    intro u
    rcases u with (z | i) | (z | i) <;> simp [edgeStep, D.edge_ne, D'.edge_ne]
  refine ⟨fun hu => ?_, ?_⟩
  · by_cases hs : ∃ s, sidePoint (B := B₀) (B' := B₀') s = u
    · obtain ⟨s, rfl⟩ := hs
      rw [turnStep_sidePoint] at hu
      have := congrArg Prod.fst (sidePoint_injective hu)
      have h' := h.pairing₀.2 s.1
      rw [show mate₀ s.1 = s.1 from this] at h'
      simp at h'
    · rw [turnStep_of_not (mt exists_sidePoint_iff.2 hs)] at hu
      rcases u with (⟨c, k⟩ | i) | (⟨c, k⟩ | i)
      · by_cases e : c = x
        · exact .inr ⟨k, .inl (by rw [e])⟩
        · simp [arcStep, e, orientedPartner_ne] at hu
      · exact .inl rfl
      · by_cases e : c = y
        · exact .inr ⟨k, .inr (by rw [e])⟩
        · simp [arcStep, e, orientedPartner_ne] at hu
      · exact .inl rfl
  · rintro (hu | ⟨k, rfl | rfl⟩)
    · rcases hedge.1 hu with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        exact (turnStep_of_not (by simp [IsCutPoint])).trans rfl
    · exact (h.turnStep_crossing k).1
    · exact (h.turnStep_crossing k).2

/-- A class of curves off the crossing has an even number of the slots at the crossing. -/
private theorem even_crossing {C : Setoid (EndPoint D D')} (hC : openCurves x y mate₀ ≤ C)
    (z : EndPoint D D') :
    Even (∑ k, ((if C z (lowerSlot x k) then 1 else 0) +
      if C z (upperSlot y k) then 1 else 0)) := by
  set S := Finset.univ.filter fun u => C z u with hS
  have hmem : ∀ {u}, u ∈ S ↔ C z u := by simp [hS]
  have hev := even_card_fixed (S := S) (f := edgeStep) (g := turnStep x y mate₀)
    (fun u => by rcases u with (w | i) | (w | i) <;> simp [edgeStep, D.edge_edge, D'.edge_edge])
    h.turnStep_involutive
    (fun u hu => hmem.2 (Setoid.trans' _ (hmem.1 hu) (hC (.rel _ _ (.inl rfl)))))
    fun u hu => hmem.2 (Setoid.trans' _ (hmem.1 hu) (hC (.rel _ _ (.inr rfl))))
  let X : Finset (EndPoint D D') :=
    Finset.univ.image (fun k => lowerSlot x k) ∪ Finset.univ.image fun k => upperSlot y k
  have hsplit : S.filter (fun u => turnStep x y mate₀ u = u) =
      S.filter (fun u => edgeStep u = u) ∪ X.filter fun u => C z u := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_union, X, Finset.mem_image, Finset.mem_univ,
      true_and, h.turnStep_eq_self_iff, hmem, exists_or]
    tauto
  have hdisj : Disjoint (S.filter fun u => edgeStep u = u) (X.filter fun u => C z u) := by
    refine Finset.disjoint_left.2 fun u hu hu' => ?_
    have := (Finset.mem_filter.1 hu).2
    simp only [X, Finset.mem_filter, Finset.mem_union, Finset.mem_image] at hu'
    rcases hu'.1 with ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩ <;> simp [edgeStep, D.edge_ne, D'.edge_ne] at this
  have hX : (X.filter fun u => C z u).card =
      ∑ k, ((if C z (lowerSlot x k) then 1 else 0) + if C z (upperSlot y k) then 1 else 0) := by
    have hd : Disjoint (Finset.univ.image fun k => lowerSlot x k)
        (Finset.univ.image fun k => upperSlot y k) := by
      simp [Finset.disjoint_left]
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hd), Finset.sum_add_distrib, Finset.filter_image,
      Finset.filter_image, Finset.card_image_of_injective, Finset.card_image_of_injective,
      Finset.card_filter, Finset.card_filter]
    · exact fun a b e => by simpa using e
    · exact fun a b e => by simpa using e
  replace hev : Even ((S.filter fun u => edgeStep u = u).card +
      (S.filter fun u => turnStep x y mate₀ u = u).card) := by convert hev using 5
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hX, ← Nat.add_assoc, Nat.even_add] at hev
  exact hev.1 ⟨_, rfl⟩

/-- If the Euler characteristics agree, so do the degrees of all classes of the first surface. -/
theorem classWeight_eq
    (hchi : (stateSurface h.pairing₀ join).eulerChar = (stateSurface h.pairing₁ join).eulerChar)
    {w₀ w₁ : EndPoint D D' → ℤ}
    (hw₀ : ∀ K, classWeight (regionPoints B₀ B₀' (seamJoin mate₀ join)) w₀ K =
      regionDegree (mate := mate₀) (seamJoin mate₀ join) K)
    (hw₁ : ∀ K, classWeight (regionPoints B₁ B₁' (seamJoin mate₁ join)) w₁ K =
      regionDegree (mate := mate₁) (seamJoin mate₁ join) K)
    (K : Quotient (regionPoints B₀ B₀' (seamJoin mate₀ join))) :
    classWeight (regionPoints B₀ B₀' (seamJoin mate₀ join)) w₁ K =
      classWeight (regionPoints B₀ B₀' (seamJoin mate₀ join)) w₀ K := by
  revert K
  set J₀ := regionPoints B₀ B₀' (seamJoin mate₀ join) with hJ₀
  set J₁ := regionPoints B₁ B₁' (seamJoin mate₁ join) with hJ₁
  suffices hle : ∀ K, classWeight J₀ w₁ K ≤ classWeight J₀ w₀ K by
    intro K
    refine (Finset.sum_eq_sum_iff_of_le fun K' _ => hle K').1 ?_ K (Finset.mem_univ K)
    have total : ∀ w : EndPoint D D' → ℤ, ∑ K, classWeight J₀ w K = ∑ e, w e := fun w =>
      Finset.sum_fiberwise Finset.univ (Quotient.mk J₀) w
    rw [total, total,
      ← (isPointSurface_stateSurface_endPoint h.pairing₁ _ regionPoints_seam
        hw₁).four_mul_eulerChar,
      ← (isPointSurface_stateSurface_endPoint h.pairing₀ _ regionPoints_seam
        hw₀).four_mul_eulerChar,
      stateSurface_seamJoin, stateSurface_seamJoin, hchi]
  intro K
  obtain ⟨i, j, l, m, ⟨hij, hlm⟩, ⟨hji, hml⟩, hop, hall, hsum⟩ :=
    exists_orientedPairs h.isPositive_eq
  set C₀ := curvePoints B₀ B₀' mate₀
  set C₁ := curvePoints B₁ B₁' mate₁
  set Cm := openCurves x y mate₀
  set S := Finset.univ.filter fun e => Quotient.mk J₀ e = K with hSdef
  have hS₀ : ∀ u v, J₀ u v → u ∈ S → v ∈ S := fun u v huv hu => by
    rw [hSdef, Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ _, (Quotient.sound (Setoid.symm' _ huv)).trans hu.2⟩
  have hS₁ : ∀ u v, J₁ u v → u ∈ S → v ∈ S := fun u v huv => hS₀ u v (h.regionPoints_le huv)
  change ∑ e ∈ S, w₁ e ≤ ∑ e ∈ S, w₀ e
  rw [sum_weight_eq h.pairing₀ hw₀ hS₀, sum_weight_eq h.pairing₁ hw₁ hS₁]
  -- the pairs at the crossing
  have hlowJ : ∀ k, J₀ (lowerSlot x k) (lowerSlot x ((orientedPartner D (x, k)).2)) := fun k =>
    (regionPoints_le_iff.1 le_rfl).1.2 (x, k) h.not_lower
  have hupC : ∀ k, C₀ (upperSlot y k) (upperSlot y ((orientedPartner D (x, k)).2)) := fun k =>
    (congrArg (fun v => C₀ (upperSlot y k) (Sum.inr (Sum.inl v))) (hop k)).mp
      (((curvePoints_le_iff h.pairing₀).1 le_rfl).2.1.2 (y, k) h.not_upper)
  have hlowC : ∀ k, C₀ (lowerSlot x k) (lowerSlot x ((orientedPartner D (x, k)).2)) := fun k =>
    ((curvePoints_le_iff h.pairing₀).1 le_rfl).1.2 (x, k) h.not_lower
  have hvert : ∀ k, C₁ (lowerSlot x k) (upperSlot y k) := fun k => by
    obtain ⟨⟨⟨⟨c, hc⟩, t⟩, b⟩, e⟩ := exists_markSlot (B := B₁) (x := (x, k)) h.lower
    obtain ⟨rfl, ek⟩ := Prod.mk.inj e
    have := ((curvePoints_le_iff h.pairing₁).1 (le_refl C₁)).2.2 (inl (⟨c, hc⟩, t), b)
    replace this := (congrArg (fun o => C₁ (sidePoint (inl (⟨c, hc⟩, t), b)) (sidePoint (o, b)))
      (h.mate_vertical t)).mp this
    have e' : markSlot D' B₁' (⟨y, h.upper⟩, t) b = (y, k) :=
      (h.markSlot_vertical t b).trans (congrArg (Prod.mk y) ek)
    exact (congrArg₂ (fun u v => C₁ (Sum.inl (Sum.inl u)) (Sum.inr (Sum.inl v)))
      (Prod.ext rfl ek : markSlot D B₁ (⟨c, hc⟩, t) b = (c, k)) e').mp this
  have hij' : (orientedPartner D (x, i)).2 = j := by rw [hij]
  have hlm' : (orientedPartner D (x, l)).2 = m := by rw [hlm]
  -- the three families of classes
  set J := J₁ ⊔ pairSetoid (lowerSlot x i) (lowerSlot x j) with hJdef
  have hJeq : J₀ = J ⊔ pairSetoid (lowerSlot x l) (lowerSlot x m) := by
    refine le_antisymm (h.regionPoints_eq.le.trans (sup_le
      (le_sup_left.trans le_sup_left) fun u v huv => ?_))
      (sup_le (sup_le h.regionPoints_le (pairSetoid_le_iff.2 (hij' ▸ hlowJ i)))
        (pairSetoid_le_iff.2 (hlm' ▸ hlowJ l)))
    induction huv with
    | rel u v huv =>
      obtain ⟨k, rfl, rfl⟩ := huv
      have h₁ : (J ⊔ pairSetoid (lowerSlot x l) (lowerSlot x m)) (lowerSlot x i) (lowerSlot x j) :=
        (le_sup_left : J ≤ _) (sup_pairSetoid_rel _ _ _)
      have h₂ := sup_pairSetoid_rel J (lowerSlot x l) (lowerSlot x m)
      rcases hall k with rfl | rfl | rfl | rfl
      · rwa [hij]
      · rw [hji]; exact Setoid.symm' _ h₁
      · rwa [hlm]
      · rw [hml]; exact Setoid.symm' _ h₂
    | refl u => exact Setoid.refl' _ u
    | symm u v _ ih => exact Setoid.symm' _ ih
    | trans u v w _ _ ih ih' => exact Setoid.trans' _ ih ih'
  have hCm₀ : Cm ≤ C₀ := fun u v huv => by
    induction huv with
    | rel u v huv =>
      obtain ⟨⟨he, ho⟩, ⟨he', ho'⟩, hs⟩ := (curvePoints_le_iff h.pairing₀).1 (le_refl C₀)
      rcases huv with rfl | rfl
      · rcases u with (u | u) | (u | u)
        exacts [he u, Setoid.refl' _ _, he' u, Setoid.refl' _ _]
      · by_cases hu : ∃ s, sidePoint (B := B₀) (B' := B₀') s = u
        · obtain ⟨s, rfl⟩ := hu
          rw [turnStep_sidePoint]
          exact hs s
        · have hn := mt exists_sidePoint_iff.2 hu
          rw [turnStep_of_not hn]
          rcases u with (⟨c, k⟩ | u) | (⟨c, k⟩ | u)
          · simp only [arcStep, Sum.map_inl]
            split
            exacts [Setoid.refl' _ _, ho _ hn]
          · exact Setoid.refl' _ _
          · simp only [arcStep, Sum.map_inl, Sum.map_inr]
            split
            exacts [Setoid.refl' _ _, ho' _ hn]
          · exact Setoid.refl' _ _
    | refl u => exact Setoid.refl' _ u
    | symm u v _ ih => exact Setoid.symm' _ ih
    | trans u v w _ _ ih ih' => exact Setoid.trans' _ ih ih'
  have hCm₁ : Cm ≤ C₁ := fun u v huv => by
    induction huv with
    | rel u v huv =>
      obtain ⟨⟨he, ho⟩, ⟨he', ho'⟩, hs⟩ := (curvePoints_le_iff h.pairing₁).1 (le_refl C₁)
      rcases huv with rfl | rfl
      · rcases u with (u | u) | (u | u)
        exacts [he u, Setoid.refl' _ _, he' u, Setoid.refl' _ _]
      · by_cases hu : ∃ s, sidePoint (B := B₀) (B' := B₀') s = u
        · obtain ⟨s, rfl⟩ := hu
          rw [turnStep_sidePoint]
          obtain ⟨o, e, e'⟩ := h.side_eq s
          exact e ▸ e' ▸ hs (o, s.2)
        · have hn := mt exists_sidePoint_iff.2 hu
          rw [turnStep_of_not hn]
          rcases u with (⟨c, k⟩ | u) | (⟨c, k⟩ | u)
          · simp only [arcStep, Sum.map_inl]
            split
            exacts [Setoid.refl' _ _, ho _ (mt (h.lower_iff c ‹_›).2 hn)]
          · exact Setoid.refl' _ _
          · simp only [arcStep, Sum.map_inl, Sum.map_inr]
            split
            exacts [Setoid.refl' _ _, ho' _ (mt (h.upper_iff c ‹_›).2 hn)]
          · exact Setoid.refl' _ _
    | refl u => exact Setoid.refl' _ u
    | symm u v _ ih => exact Setoid.symm' _ ih
    | trans u v w _ _ ih ih' => exact Setoid.trans' _ ih ih'
  have hC₀ : C₀ = Cm ⊔ pairSetoid (lowerSlot x i) (lowerSlot x j) ⊔
      pairSetoid (upperSlot y i) (upperSlot y j) ⊔ pairSetoid (lowerSlot x l) (lowerSlot x m) ⊔
      pairSetoid (upperSlot y l) (upperSlot y m) := by
    refine le_antisymm ?_ (sup_le (sup_le (sup_le (sup_le hCm₀
      (pairSetoid_le_iff.2 (hij' ▸ hlowC i))) (pairSetoid_le_iff.2 (hij' ▸ hupC i)))
      (pairSetoid_le_iff.2 (hlm' ▸ hlowC l))) (pairSetoid_le_iff.2 (hlm' ▸ hupC l)))
    set t := Cm ⊔ pairSetoid (lowerSlot x i) (lowerSlot x j) ⊔
      pairSetoid (upperSlot y i) (upperSlot y j) ⊔ pairSetoid (lowerSlot x l) (lowerSlot x m) ⊔
      pairSetoid (upperSlot y l) (upperSlot y m)
    have hCt : Cm ≤ t := ((le_sup_left.trans le_sup_left).trans le_sup_left).trans le_sup_left
    have p₁ : t (lowerSlot x i) (lowerSlot x j) :=
      ((le_sup_left.trans le_sup_left).trans le_sup_left : _ ≤ t) (sup_pairSetoid_rel Cm _ _)
    have p₂ : t (upperSlot y i) (upperSlot y j) :=
      (le_sup_left.trans le_sup_left : _ ≤ t) (sup_pairSetoid_rel _ _ _)
    have p₃ : t (lowerSlot x l) (lowerSlot x m) := (le_sup_left : _ ≤ t) (sup_pairSetoid_rel _ _ _)
    have p₄ : t (upperSlot y l) (upperSlot y m) := sup_pairSetoid_rel _ _ _
    have htl : ∀ k, t (lowerSlot x k) (lowerSlot x ((orientedPartner D (x, k)).2)) := fun k => by
      rcases hall k with rfl | rfl | rfl | rfl
      · rwa [hij]
      · rw [hji]; exact Setoid.symm' _ p₁
      · rwa [hlm]
      · rw [hml]; exact Setoid.symm' _ p₃
    have htu : ∀ k, t (upperSlot y k) (upperSlot y ((orientedPartner D (x, k)).2)) := fun k => by
      rcases hall k with rfl | rfl | rfl | rfl
      · rwa [hij]
      · rw [hji]; exact Setoid.symm' _ p₂
      · rwa [hlm]
      · rw [hml]; exact Setoid.symm' _ p₄
    refine (curvePoints_le_iff h.pairing₀).2 ⟨⟨fun u => hCt (.rel _ _ (.inl rfl)), ?_⟩,
      ⟨fun u => hCt (.rel _ _ (.inl rfl)), ?_⟩, fun s =>
        hCt (.rel _ _ (.inr (turnStep_sidePoint s).symm))⟩
    · rintro ⟨c, k⟩ hc
      by_cases e : c = x
      · subst e
        exact htl k
      · refine hCt (.rel _ _ (.inr ?_))
        rw [turnStep_of_not (u := inl (.inl (c, k))) hc]
        simp [arcStep, e]
    · rintro ⟨c, k⟩ hc
      by_cases e : c = y
      · subst e
        rw [hop]
        exact htu k
      · refine hCt (.rel _ _ (.inr ?_))
        rw [turnStep_of_not (u := inr (.inl (c, k))) hc]
        simp [arcStep, e]
  have hC₁ : C₁ = Cm ⊔ pairSetoid (lowerSlot x i) (upperSlot y i) ⊔
      pairSetoid (lowerSlot x j) (upperSlot y j) ⊔ pairSetoid (lowerSlot x l) (upperSlot y l) ⊔
      pairSetoid (lowerSlot x m) (upperSlot y m) := by
    refine le_antisymm ?_ (sup_le (sup_le (sup_le (sup_le hCm₁
      (pairSetoid_le_iff.2 (hvert i))) (pairSetoid_le_iff.2 (hvert j)))
      (pairSetoid_le_iff.2 (hvert l))) (pairSetoid_le_iff.2 (hvert m)))
    set t := Cm ⊔ pairSetoid (lowerSlot x i) (upperSlot y i) ⊔
      pairSetoid (lowerSlot x j) (upperSlot y j) ⊔ pairSetoid (lowerSlot x l) (upperSlot y l) ⊔
      pairSetoid (lowerSlot x m) (upperSlot y m)
    have hCt : Cm ≤ t := ((le_sup_left.trans le_sup_left).trans le_sup_left).trans le_sup_left
    have htv : ∀ k, t (lowerSlot x k) (upperSlot y k) := fun k => by
      rcases hall k with rfl | rfl | rfl | rfl
      · exact ((le_sup_left.trans le_sup_left).trans le_sup_left : _ ≤ t)
          (sup_pairSetoid_rel Cm _ _)
      · exact (le_sup_left.trans le_sup_left : _ ≤ t) (sup_pairSetoid_rel _ _ _)
      · exact (le_sup_left : _ ≤ t) (sup_pairSetoid_rel _ _ _)
      · exact sup_pairSetoid_rel _ _ _
    refine (curvePoints_le_iff h.pairing₁).2 ⟨⟨fun u => hCt (.rel _ _ (.inl rfl)), ?_⟩,
      ⟨fun u => hCt (.rel _ _ (.inl rfl)), ?_⟩, fun s => ?_⟩
    · rintro ⟨c, k⟩ hc
      have e : c ≠ x := fun e => hc (e ▸ h.lower)
      refine hCt (.rel _ _ (.inr ?_))
      rw [turnStep_of_not (u := inl (.inl (c, k))) (mt h.mono_lower hc)]
      simp [arcStep, e]
    · rintro ⟨c, k⟩ hc
      have e : c ≠ y := fun e => hc (e ▸ h.upper)
      refine hCt (.rel _ _ (.inr ?_))
      rw [turnStep_of_not (u := inr (.inl (c, k))) (mt h.mono_upper hc)]
      simp [arcStep, e]
    · rcases h.side_cases s with ⟨o, -, e, e'⟩ | ⟨k, ⟨e, e'⟩ | ⟨e, e'⟩⟩
      · rw [← e, ← e', ← turnStep_sidePoint (o, s.2)]
        exact hCt (.rel _ _ (.inr rfl))
      · rw [e, e']; exact htv k
      · rw [e, e']; exact Setoid.symm' _ (htv k)
  -- the two switches
  set Cmid := Cm ⊔ pairSetoid (lowerSlot x l) (upperSlot y l) ⊔
    pairSetoid (lowerSlot x m) (upperSlot y m)
  set Ch := Cm ⊔ pairSetoid (lowerSlot x i) (lowerSlot x j) ⊔
    pairSetoid (upperSlot y i) (upperSlot y j)
  have hupJ : ∀ k, J₁ (lowerSlot x k) (upperSlot y k) := h.regionPoints_lower_upper
  have hC₁J : C₁ ≤ J₁ := curvePoints_le_regionPoints h.pairing₁
  have hCmidJ : Cmid ≤ J₁ := sup_le (sup_le (hCm₁.trans hC₁J)
    (pairSetoid_le_iff.2 (hupJ l))) (pairSetoid_le_iff.2 (hupJ m))
  have hChJ : Ch ≤ J := sup_le (sup_le ((hCm₁.trans hC₁J).trans le_sup_left)
    (pairSetoid_le_iff.2 (sup_pairSetoid_rel _ _ _))) (pairSetoid_le_iff.2
      (Setoid.trans' _ (Setoid.symm' _ ((le_sup_left : J₁ ≤ J) (hupJ i)))
        (Setoid.trans' _ (sup_pairSetoid_rel _ _ _) ((le_sup_left : J₁ ≤ J) (hupJ j)))))
  have hpar₁ : ¬J₁ (lowerSlot x i) (lowerSlot x j) →
      Cmid (lowerSlot x i) (upperSlot y i) ∧ Cmid (lowerSlot x j) (upperSlot y j) := fun hne => by
    have pl : Cmid (lowerSlot x l) (upperSlot y l) :=
      (le_sup_left : _ ≤ Cmid) (sup_pairSetoid_rel _ _ _)
    have pm : Cmid (lowerSlot x m) (upperSlot y m) := sup_pairSetoid_rel _ _ _
    have key : ∀ z z', (z = i ∧ z' = j ∨ z = j ∧ z' = i) →
        Cmid (lowerSlot x z) (upperSlot y z) := by
      intro z z' hz
      have hev := h.even_crossing (C := Cmid) (le_sup_left.trans le_sup_left) (lowerSlot x z)
      rw [hsum] at hev
      have el : Cmid (lowerSlot x z) (lowerSlot x l) ↔ Cmid (lowerSlot x z) (upperSlot y l) :=
        ⟨fun e => Setoid.trans' _ e pl, fun e => Setoid.trans' _ e (Setoid.symm' _ pl)⟩
      have em : Cmid (lowerSlot x z) (lowerSlot x m) ↔ Cmid (lowerSlot x z) (upperSlot y m) :=
        ⟨fun e => Setoid.trans' _ e pm, fun e => Setoid.trans' _ e (Setoid.symm' _ pm)⟩
      have hn : ¬J₁ (lowerSlot x z) (lowerSlot x z') := by
        rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hne, fun e => hne (J₁.symm e)]
      have n₁ : ¬Cmid (lowerSlot x z) (lowerSlot x z') := fun e => hn (hCmidJ e)
      have n₂ : ¬Cmid (lowerSlot x z) (upperSlot y z') := fun e =>
        hn (J₁.trans (hCmidJ e) (J₁.symm (hupJ z')))
      have hz₀ : Cmid (lowerSlot x z) (lowerSlot x z) := Setoid.refl' _ _
      by_contra hcon
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [el, em, n₁, n₂, hz₀, hcon, if_true, if_false, Nat.even_iff] at hev <;>
        split_ifs at hev
    exact ⟨key i j (.inl ⟨rfl, rfl⟩), key j i (.inr ⟨rfl, rfl⟩)⟩
  have hpar₂ : ¬J (lowerSlot x l) (lowerSlot x m) →
      Ch (lowerSlot x l) (upperSlot y l) ∧ Ch (lowerSlot x m) (upperSlot y m) := fun hne => by
    have pa : Ch (lowerSlot x i) (lowerSlot x j) :=
      (le_sup_left : _ ≤ Ch) (sup_pairSetoid_rel _ _ _)
    have pA : Ch (upperSlot y i) (upperSlot y j) := sup_pairSetoid_rel _ _ _
    have key : ∀ z z', (z = l ∧ z' = m ∨ z = m ∧ z' = l) → Ch (lowerSlot x z) (upperSlot y z) := by
      intro z z' hz
      have hev := h.even_crossing (C := Ch) (le_sup_left.trans le_sup_left) (lowerSlot x z)
      rw [hsum] at hev
      have ea : Ch (lowerSlot x z) (lowerSlot x i) ↔ Ch (lowerSlot x z) (lowerSlot x j) :=
        ⟨fun e => Setoid.trans' _ e pa, fun e => Setoid.trans' _ e (Setoid.symm' _ pa)⟩
      have eA : Ch (lowerSlot x z) (upperSlot y i) ↔ Ch (lowerSlot x z) (upperSlot y j) :=
        ⟨fun e => Setoid.trans' _ e pA, fun e => Setoid.trans' _ e (Setoid.symm' _ pA)⟩
      have hn : ¬J (lowerSlot x z) (lowerSlot x z') := by
        rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hne, fun e => hne (J.symm e)]
      have n₁ : ¬Ch (lowerSlot x z) (lowerSlot x z') := fun e => hn (hChJ e)
      have n₂ : ¬Ch (lowerSlot x z) (upperSlot y z') := fun e =>
        hn (J.trans (hChJ e) (J.symm ((le_sup_left : J₁ ≤ J) (hupJ z'))))
      have hz₀ : Ch (lowerSlot x z) (lowerSlot x z) := Setoid.refl' _ _
      by_contra hcon
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [ea, eA, n₁, n₂, hz₀, hcon, if_true, if_false, Nat.even_iff] at hev <;>
        split_ifs at hev
    exact ⟨key l m (.inl ⟨rfl, rfl⟩), key m l (.inr ⟨rfl, rfl⟩)⟩
  have hSJ : ∀ u v, (J₁ ⊔ pairSetoid (lowerSlot x i) (lowerSlot x j)) u v → u ∈ S → v ∈ S :=
    fun u v huv => hS₀ u v (hJeq ▸ (le_sup_left : J ≤ J ⊔ _) huv)
  have s₁ := two_mul_classCount_switch (C := Cmid) (A := upperSlot y i) (B := upperSlot y j) hSJ
    hCmidJ
    (hupJ i) (hupJ j) fun _ => hpar₁
  have s₂ := two_mul_classCount_switch (C := Ch) (A := upperSlot y l) (B := upperSlot y m)
    (fun u v huv => hS₀ u v (hJeq ▸ huv)) hChJ ((le_sup_left : J₁ ≤ J) (hupJ l))
    ((le_sup_left : J₁ ≤ J) (hupJ m)) fun _ => hpar₂
  have a₁ : Cmid ⊔ pairSetoid (lowerSlot x i) (lowerSlot x j) ⊔
      pairSetoid (upperSlot y i) (upperSlot y j) = Ch ⊔ pairSetoid (lowerSlot x l) (upperSlot y l) ⊔
        pairSetoid (lowerSlot x m) (upperSlot y m) := by
    simp only [Cmid, Ch]; ac_rfl
  have a₂ : Cmid ⊔ pairSetoid (lowerSlot x i) (upperSlot y i) ⊔
      pairSetoid (lowerSlot x j) (upperSlot y j) = C₁ := by
    rw [hC₁]; simp only [Cmid]; ac_rfl
  rw [a₁, a₂] at s₁
  rw [← hJeq, ← hC₀] at s₂
  -- the cut points
  have hcut : (S.filter (IsCutPoint B₁ B₁')).card = (S.filter (IsCutPoint B₀ B₀')).card +
      ∑ k, ((if lowerSlot x k ∈ S then 1 else 0) + if upperSlot y k ∈ S then 1 else 0) := by
    have hX : S.filter (IsCutPoint B₁ B₁') = S.filter (IsCutPoint B₀ B₀') ∪
        ((Finset.univ.image fun k => lowerSlot x k) ∪
          Finset.univ.image fun k => upperSlot y k).filter (· ∈ S) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rcases u with (⟨c, k⟩ | u) | (⟨c, k⟩ | u)
      · by_cases e : c = x
        · subst e; simp [IsCutPoint, h.lower, h.not_lower]
        · simp [IsCutPoint, h.lower_iff c e, Ne.symm e]
      · simp [IsCutPoint]
      · by_cases e : c = y
        · subst e; simp [IsCutPoint, h.upper, h.not_upper]
        · simp [IsCutPoint, h.upper_iff c e, Ne.symm e]
      · simp [IsCutPoint]
    rw [hX, Finset.card_union_of_disjoint, Finset.filter_union, Finset.card_union_of_disjoint,
      Finset.sum_add_distrib, Finset.filter_image, Finset.filter_image,
      Finset.card_image_of_injective, Finset.card_image_of_injective]
    · simp only [Finset.sum_boole, Nat.cast_id]
    · exact fun a b e => by simpa using e
    · exact fun a b e => by simpa using e
    · exact Finset.disjoint_filter_filter (by simp [Finset.disjoint_left])
    · refine Finset.disjoint_left.2 fun u hu hu' => ?_
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image] at hu hu'
      rcases hu'.1 with ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩
      exacts [h.not_lower hu.2, h.not_upper hu.2]
  have hvS : ∀ k, upperSlot y k ∈ S ↔ lowerSlot x k ∈ S := fun k =>
    ⟨hS₁ _ _ (J₁.symm (hupJ k)), hS₁ _ _ (hupJ k)⟩
  have hijS : lowerSlot x j ∈ S ↔ lowerSlot x i ∈ S :=
    ⟨hS₀ _ _ (J₀.symm (hij' ▸ hlowJ i)), hS₀ _ _ (hij' ▸ hlowJ i)⟩
  have hlmS : lowerSlot x m ∈ S ↔ lowerSlot x l ∈ S :=
    ⟨hS₀ _ _ (J₀.symm (hlm' ▸ hlowJ l)), hS₀ _ _ (hlm' ▸ hlowJ l)⟩
  rw [hsum] at hcut
  simp only [hvS, hijS, hlmS] at hcut
  simp only [J, J₀, J₁, C₀, C₁] at s₁ s₂ ⊢
  split_ifs at s₁ s₂ hcut <;> omega

end IsVerticalChange

end Canon.ClarkMorrisonWalker
