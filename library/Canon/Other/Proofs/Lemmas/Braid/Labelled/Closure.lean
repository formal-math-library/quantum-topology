import Canon.Other.Proofs.Braid.LabelledClosure
import Canon.Other.Proofs.Lemmas.Braid.Closure.Components
import Canon.Other.Proofs.Lemmas.Knot.BlackboardWrithe

/-!
# Labelled closures of braids

Every framed closure has a labelling, the labellings are constant exactly on the cycles of the
permutation of the braid and reach every component, and a position that the braid fixes lies on a
component with framing number zero.
-/

noncomputable section

namespace Canon

namespace BraidWord

open Equiv BraidGroup LinkDiagram LinkDiagram.IsProjectionOf

variable {n : ℕ} {w : BraidWord n} {L : Link}
  {strand : Fin w.closureDiagram.numCrossings × Bool → Fin L.numComponents × ℝ}
  {f : Fin n → Fin L.numComponents}

theorem not_isTouched_iff {p : Fin n} : ¬ IsTouched w p ↔ ∀ c, ¬ w.Touches c p :=
  not_exists

theorem card_free_positions :
    w.closureDiagram.numFreeCircles = Nat.card {p : Fin n // ¬ IsTouched w p} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [closureDiagram]
  exact congrArg Finset.card (Finset.filter_congr fun p _ => not_exists.symm)

theorem slotIsOut_inSlot (c : Fin w.length) (b : Bool) :
    w.slotIsOut (c, w.closureDiagram.inSlot c b) = false := by
  show ![false, (w.get c).2, true, !(w.get c).2]
    (if b then (if (w.get c).2 then 3 else 1) else 0) = false
  cases b <;> cases (w.get c).2 <;> rfl

theorem slotOf_slotPos_inSlot (c : Fin w.length) (b : Bool) :
    slotOf w c false (w.slotPos (c, w.closureDiagram.inSlot c b)) =
      (c, w.closureDiagram.inSlot c b) := by
  have h := slotOf_slotPos (w := w) (c, w.closureDiagram.inSlot c b)
  rwa [slotIsOut_inSlot] at h

theorem exists_inSlot (c : Fin w.length) {p : Fin n} (h : w.Touches c p) :
    ∃ b, w.slotPos (c, w.closureDiagram.inSlot c b) = p := by
  suffices ∃ b, w.closureDiagram.inSlot c b =
      slotAt (w.get c).2 false (decide (p = right (w.get c).1)) by
    obtain ⟨b, hb⟩ := this
    exact ⟨b, by rw [hb]; exact w.slotPos_mk h false⟩
  show ∃ b : Bool, (if b then (if (w.get c).2 then 3 else 1) else 0 : Fin 4) = _
  generalize (w.get c).2 = q
  generalize decide (p = right (w.get c).1) = r
  revert q r
  decide

theorem component_inSlot (c : Fin w.length) (b : Bool) :
    component strand ((c, w.closureDiagram.inSlot c b) : Fin w.length × Fin 4) =
      (strand (c, b)).1 := by
  exact congrArg (fun b' => (strand (c, b')).1) (isUpper_inSlot (D := w.closureDiagram) c b)

theorem slotTop_inSlot (c : Fin w.length) (b : Bool) :
    slotTop w (c, w.closureDiagram.inSlot c b) =
      topOf w c (w.slotPos (c, w.closureDiagram.inSlot c b)) := by
  have h := slotTop_slotOf (w.touches_slotPos (c, w.closureDiagram.inSlot c b)) false
  rw [slotOf_slotPos_inSlot] at h
  simpa using h

theorem LabelsPositions.apply_eq_component (hf : w.LabelsPositions L strand f)
    {c : Fin w.length} {p : Fin n} (h : IsFirst w c p) :
    f p = component strand (slotOf w c false p) := by
  obtain ⟨b, hb⟩ := exists_inSlot c h.1
  obtain rfl := hb.symm
  rw [slotOf_slotPos_inSlot, component_inSlot]
  exact hf.1 c b h.2

/-- Every placing of the crossings has a labelling of the positions. -/
theorem exists_labelsPositions (hs : w.closureDiagram.IsProjectionVia L strand) :
    ∃ f, w.LabelsPositions L strand f := by
  classical
  obtain ⟨e⟩ : Nonempty ({p : Fin n // ¬ IsTouched w p} ≃
      {i : Fin L.numComponents // ∀ x, (strand x).1 ≠ i}) := by
    refine ⟨Classical.choice (Finite.card_eq.1 ?_)⟩
    rw [← card_free_positions, hs.2.2.2.2]
  refine ⟨fun p => if h : IsTouched w p then
      component strand (slotOf w (exists_isFirst h).choose false p) else (e ⟨p, h⟩).1,
    fun c b hmin => ?_, fun p hp q hq hpq => ?_, fun p hp x => ?_⟩
  · have hF : IsFirst w c (w.slotPos (c, w.closureDiagram.inSlot c b)) :=
      ⟨w.touches_slotPos _, hmin⟩
    have ht : IsTouched w (w.slotPos (c, w.closureDiagram.inSlot c b)) := ⟨c, hF.1⟩
    simp only [dif_pos ht]
    rw [(exists_isFirst ht).choose_spec.unique hF, slotOf_slotPos_inSlot, component_inSlot]
  · have hp' : ¬ IsTouched w p := not_isTouched_iff.2 hp
    have hq' : ¬ IsTouched w q := not_isTouched_iff.2 hq
    simp only [dif_neg hp', dif_neg hq'] at hpq
    exact congrArg Subtype.val (e.injective (Subtype.ext hpq))
  · have hp' : ¬ IsTouched w p := not_isTouched_iff.2 hp
    simp only [dif_neg hp']
    exact (e ⟨p, hp'⟩).2 x

/-- A labelling takes two positions to one component exactly when they lie on one cycle. -/
theorem LabelsPositions.apply_eq_iff (hs : w.closureDiagram.IsProjectionVia L strand)
    (hf : w.LabelsPositions L strand f) (p q : Fin n) :
    f p = f q ↔ (toPerm (ofWord w)).SameCycle p q := by
  obtain ⟨hinj, hrange, -, hedge, -⟩ := hs
  have hfix : ∀ {p q : Fin n}, ¬ IsTouched w p → (toPerm (ofWord w)).SameCycle p q → p = q :=
    fun hp h => Equiv.Perm.SameCycle.eq_of_left h (toPerm_eq_self_of_untouched hp)
  have hmix : ∀ {p q : Fin n}, IsTouched w p → ¬ IsTouched w q → f p ≠ f q := by
    intro p q hp hq h
    obtain ⟨c, hc⟩ := exists_isFirst hp
    rw [hf.apply_eq_component hc] at h
    exact hf.2.2 q (not_isTouched_iff.1 hq) _ h
  by_cases hp : IsTouched w p <;> by_cases hq : IsTouched w q
  · obtain ⟨c, hc⟩ := exists_isFirst hp
    obtain ⟨d, hd⟩ := exists_isFirst hq
    rw [hf.apply_eq_component hc, hf.apply_eq_component hd]
    refine ⟨fun h => ?_, fun h => component_eq_of_rel (D := w.closureDiagram) (fun c b =>
      let ⟨c', b', he, he', _⟩ := hedge c b
      ⟨c', b', he, he'⟩) (rel_of_sameCycle hc hd h)⟩
    obtain ⟨b, hb⟩ := exists_inSlot c hc.1
    obtain rfl := hb.symm
    obtain ⟨b', hb'⟩ := exists_inSlot d hd.1
    obtain rfl := hb'.symm
    rw [slotOf_slotPos_inSlot, slotOf_slotPos_inSlot, component_inSlot, component_inSlot] at h
    have hin : ∀ x : Fin w.closureDiagram.numCrossings × Bool,
        generatedSetoid w.closureDiagram.edge w.closureDiagram.opposite
          (x.1, w.closureDiagram.inSlot x.1 x.2) (x.1, w.closureDiagram.outSlot x.1 x.2) :=
      fun x => .rel _ _ (Or.inr (opposite_inSlot x.1 x.2))
    have hr := sameCycle_slotTop_of_rel (.trans _ _ _ (hin (c, b)) (.trans _ _ _
      (rel_of_component_eq hinj hrange hedge (x := (c, b)) (y := (d, b')) h)
      (.symm _ _ (hin (d, b')))))
    exact (((slotTop_inSlot c b).trans hc.topOf_eq).symm.sameCycle _).trans <| hr.trans
      (((slotTop_inSlot d b').trans hd.topOf_eq).sameCycle _)
  · exact iff_of_false (hmix hp hq) fun h => hq (hfix hq h.symm ▸ hp)
  · exact iff_of_false (fun h => hmix hq hp h.symm) fun h => hp (hfix hp h ▸ hq)
  · exact ⟨fun h => hf.2.1 (not_isTouched_iff.1 hp) (not_isTouched_iff.1 hq) h ▸ .refl _ _,
      fun h => congrArg f (hfix hp h)⟩

/-- A labelling reaches every component. -/
theorem LabelsPositions.surjective (hs : w.closureDiagram.IsProjectionVia L strand)
    (hf : w.LabelsPositions L strand f) : Function.Surjective f := by
  classical
  intro i
  by_cases h : ∃ x, (strand x).1 = i
  · obtain ⟨⟨c, b⟩, rfl⟩ := h
    obtain ⟨d, q, hd, hr⟩ := exists_rel_first
      ((c, w.closureDiagram.inSlot c b) : Fin w.length × Fin 4)
    refine ⟨q, ?_⟩
    rw [hf.apply_eq_component hd, ← component_eq_of_rel (D := w.closureDiagram) (fun c b =>
      let ⟨c', b', he, he', _⟩ := hs.2.2.2.1 c b
      ⟨c', b', he, he'⟩) hr]
    exact component_inSlot c b
  · let g : {p : Fin n // ¬ IsTouched w p} → {i : Fin L.numComponents // ∀ x, (strand x).1 ≠ i} :=
      fun p => ⟨f p, hf.2.2 p (not_isTouched_iff.1 p.2)⟩
    have hg : Function.Bijective g := by
      refine Nat.bijective_iff_injective_and_card g |>.2 ⟨fun p q h => Subtype.ext ?_, ?_⟩
      · exact hf.2.1 (not_isTouched_iff.1 p.2) (not_isTouched_iff.1 q.2) (congrArg Subtype.val h)
      · rw [← card_free_positions, hs.2.2.2.2]
    obtain ⟨p, hp⟩ := hg.2 ⟨i, not_exists.1 h⟩
    exact ⟨p, congrArg Subtype.val hp⟩

theorem LabelsPositions.component_eq_slotTop (hs : w.closureDiagram.IsProjectionVia L strand)
    (hf : w.LabelsPositions L strand f) (x : Fin w.length × Fin 4) :
    component strand x = f (slotTop w x) := by
  obtain ⟨d, q, hd, hr⟩ := exists_rel_first x
  rw [component_eq_of_rel (D := w.closureDiagram) (fun c b =>
      let ⟨c', b', he, he', _⟩ := hs.2.2.2.1 c b
      ⟨c', b', he, he'⟩) hr, ← hf.apply_eq_component hd, hf.apply_eq_iff hs]
  have h := sameCycle_slotTop_of_rel hr
  rw [slotTop_slotOf hd.1] at h
  simpa [hd.topOf_eq] using h.symm

/-- The component through a position that the permutation fixes has no crossing with itself. -/
theorem LabelsPositions.not_selfCrossing (hs : w.closureDiagram.IsProjectionVia L strand)
    (hf : w.LabelsPositions L strand f) {p : Fin n} (hp : toPerm (ofWord w) p = p)
    (c : Fin w.length) : ¬ ((strand (c, true)).1 = f p ∧ (strand (c, false)).1 = f p) := by
  rintro ⟨h₁, h₂⟩
  have key : ∀ b, (strand (c, b)).1 = f p →
      topOf w c (w.slotPos (c, w.closureDiagram.inSlot c b)) = p := by
    intro b hb
    have e := hf.component_eq_slotTop hs (c, w.closureDiagram.inSlot c b)
    have e' := (hf.apply_eq_iff hs _ _).1 ((((component_inSlot c b).trans hb).symm).trans e)
    exact (slotTop_inSlot c b).symm.trans (Equiv.Perm.SameCycle.eq_of_left e' hp).symm
  have he : w.slotPos (c, w.closureDiagram.inSlot c true) =
      w.slotPos (c, w.closureDiagram.inSlot c false) :=
    (toPerm (ofWord (w.take c))).injective ((key _ h₁).trans (key _ h₂).symm)
  have h : ((c, w.closureDiagram.inSlot c false) : Fin w.length × Fin 4) =
      (c, w.closureDiagram.inSlot c true) :=
    (slotOf_slotPos_inSlot c false).symm.trans
      ((congrArg (slotOf w c false) he.symm).trans (slotOf_slotPos_inSlot c true))
  exact Bool.false_ne_true ((isUpper_inSlot (D := w.closureDiagram) c false).symm.trans
    ((congrArg (isUpper (D := w.closureDiagram)) h).trans
        (isUpper_inSlot (D := w.closureDiagram) c true)))

end BraidWord

namespace BraidGroup

variable {n : ℕ} {β : BraidGroup n} {F : SpatialFramedLink} {f : Fin n → Fin F.numComponents}

/-- The framed closures are the framed links that have a labelling as closures. -/
theorem isFramedClosure_iff_exists_isLabelledClosure :
    IsFramedClosure β F ↔ ∃ f, IsLabelledClosure β F f := by
  constructor
  · rintro ⟨w, hw, L, ⟨hg, strand, hs⟩, e, he⟩
    obtain ⟨f, hf⟩ := w.exists_labelsPositions hs
    refine ⟨e ∘ f, w, hw, L, hg, strand, e, hs, ?_, he⟩
    exact (funext fun p => (e.symm_apply_apply (f p)).symm : f = e.symm ∘ e ∘ f) ▸ hf
  · rintro ⟨f, w, hw, L, hg, strand, e, hs, -, he⟩
    exact ⟨w, hw, L, ⟨hg, strand, hs⟩, e, he⟩

theorem IsLabelledClosure.isFramedClosure (h : IsLabelledClosure β F f) : IsFramedClosure β F :=
  isFramedClosure_iff_exists_isLabelledClosure.2 ⟨f, h⟩

/-- The positions on one component are those on one cycle of the permutation. -/
theorem IsLabelledClosure.apply_eq_iff (h : IsLabelledClosure β F f) (p q : Fin n) :
    f p = f q ↔ (toPerm β).SameCycle p q := by
  obtain ⟨w, rfl, L, hg, strand, e, hs, hf, -⟩ := h
  rw [← hf.apply_eq_iff hs]
  exact e.symm.injective.eq_iff.symm

/-- Every component is the label of some position. -/
theorem IsLabelledClosure.surjective (h : IsLabelledClosure β F f) : Function.Surjective f := by
  obtain ⟨w, -, L, hg, strand, e, hs, hf, -⟩ := h
  exact fun i => (hf.surjective hs (e.symm i)).imp fun p hp => e.symm.injective hp

/-- A position that the braid fixes lies on a component with framing number zero. -/
theorem IsLabelledClosure.framingNumber_eq_zero (h : IsLabelledClosure β F f) {p : Fin n}
    (hp : toPerm β p = p) : F.framingNumber (f p) = 0 := by
  obtain ⟨w, rfl, L, hg, strand, e, hs, hf, ψ, g, H, K⟩ := h
  have := SpatialFramedLink.framingNumber_eq_of_isotopy e ψ g H K (e.symm (f p))
  let V : w.closureDiagram.Visits L := ⟨hg, strand, hs.1, hs.2.1, fun c => (hs.2.2.1 c).1,
    fun c => (hs.2.2.1 c).2.1, fun c => (hs.2.2.1 c).2.2, hs.2.2.2.1, hs.2.2.2.2⟩
  refine (congrArg F.framingNumber (e.apply_symm_apply (f p))).symm.trans <| this.trans
    ((V.framingNumber_blackboard _).trans ?_)
  exact Finset.sum_eq_zero fun c _ => if_neg (hf.not_selfCrossing hs hp c)

end BraidGroup

end Canon
