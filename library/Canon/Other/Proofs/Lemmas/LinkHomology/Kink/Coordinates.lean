import Canon.Other.Proofs.Lemmas.LinkHomology.Kink.Differential
import Canon.Other.Proofs.LinkHomology.Khovanov.ReidemeisterI

/-!
# Coordinates on the bracket of a diagram with a curl

A generator of the diagram with a curl is a generator of the diagram without it with either a
label for the small circle, in the `0`-smoothing of the curl, or none, in the `1`-smoothing. In
these coordinates the identifications of the parts are the inclusions of coordinates.
-/

namespace Canon

namespace UnorientedDiagram.IsSplitKink

open LinkHomology KhovanovGenerator Matrix

variable {D D' : UnorientedDiagram} {e : Fin D.numCrossings → Fin D'.numCrossings}
  {a : Fin D'.numCrossings} {s : Fin 4}

/-- The label on the small circle, or none where the curl has the `1`-smoothing. -/
def curlLabel (a : Fin D'.numCrossings) (s : Fin 4) (g' : KhovanovGenerator D') :
    Option KhovanovLabel :=
  if a ∈ g'.state then none else some (g'.label (D'.circleThrough g'.state (a, s)))

theorem curlLabel_eq_none {g' : KhovanovGenerator D'} :
    curlLabel a s g' = none ↔ a ∈ g'.state := by
  simp [curlLabel]

theorem curlLabel_eq_some {g' : KhovanovGenerator D'} {ℓ : KhovanovLabel} :
    curlLabel a s g' = some ℓ ↔
      a ∉ g'.state ∧ g'.label (D'.circleThrough g'.state (a, s)) = ℓ := by
  unfold curlLabel; split_ifs with h <;> simp [h]

theorem exists_unique_coordinates (h : D'.IsSplitKink D e a s)
    (p : KhovanovGenerator D × Option KhovanovLabel) :
    ∃! g', curlLabel a s g' = p.2 ∧ RestrictsTo e a s g' p.1 := by
  obtain ⟨g, _ | ℓ⟩ := p
  · obtain ⟨g', ⟨hb, hr, -⟩, hu⟩ := h.exists_unique_lift g true .one
    simp only [decide_eq_true_eq] at hb hu
    refine ⟨g', ⟨curlLabel_eq_none.2 hb, hr⟩, fun g'' ⟨h1, h2⟩ => ?_⟩
    exact hu _ ⟨curlLabel_eq_none.1 h1, h2, fun hn => absurd (curlLabel_eq_none.1 h1) hn⟩
  · obtain ⟨g', ⟨hb, hr, hl⟩, hu⟩ := h.exists_unique_lift g false ℓ
    simp only [decide_eq_false_iff_not] at hb hu
    refine ⟨g', ⟨curlLabel_eq_some.2 ⟨hb, hl hb⟩, hr⟩, fun g'' ⟨h1, h2⟩ => ?_⟩
    exact hu _ ⟨(curlLabel_eq_some.1 h1).1, h2, fun _ => (curlLabel_eq_some.1 h1).2⟩

/-- The generators of the diagram with a curl in coordinates. -/
noncomputable def coordinates (h : D'.IsSplitKink D e a s) :
    KhovanovGenerator D' ≃ KhovanovGenerator D × Option KhovanovLabel where
  toFun g' := ((h.exists_unique_restrictsTo g').choose, curlLabel a s g')
  invFun p := (h.exists_unique_coordinates p).choose
  left_inv g' := ((h.exists_unique_coordinates _).unique
    ⟨rfl, (h.exists_unique_restrictsTo g').choose_spec.1⟩
    (h.exists_unique_coordinates _).choose_spec.1).symm
  right_inv p := by
    obtain ⟨h1, h2⟩ := (h.exists_unique_coordinates p).choose_spec.1
    exact Prod.ext ((h.exists_unique_restrictsTo _).unique
      (h.exists_unique_restrictsTo _).choose_spec.1 h2) h1

/-- The generator with given coordinates. -/
noncomputable def lift (h : D'.IsSplitKink D e a s) (g : KhovanovGenerator D)
    (o : Option KhovanovLabel) : KhovanovGenerator D' :=
  h.coordinates.symm (g, o)

theorem lift_spec (h : D'.IsSplitKink D e a s) (g : KhovanovGenerator D)
    (o : Option KhovanovLabel) :
    curlLabel a s (h.lift g o) = o ∧ RestrictsTo e a s (h.lift g o) g :=
  (h.exists_unique_coordinates (g, o)).choose_spec.1

theorem lift_cases (h : D'.IsSplitKink D e a s) (g' : KhovanovGenerator D') :
    ∃ g o, h.lift g o = g' :=
  ⟨(h.coordinates g').1, (h.coordinates g').2, h.coordinates.symm_apply_apply g'⟩

theorem mem_state_lift_iff (h : D'.IsSplitKink D e a s) (g : KhovanovGenerator D)
    (o : Option KhovanovLabel) : a ∈ (h.lift g o).state ↔ o = none := by
  rw [← curlLabel_eq_none (s := s), (h.lift_spec g o).1]

theorem inter_singleton (h : D'.IsSplitKink D e a s) (g : KhovanovGenerator D)
    (o : Option KhovanovLabel) :
    (h.lift g o).state ∩ {a} = if o = none then {a} else ∅ := by
  split_ifs with ho
  · rw [Finset.inter_eq_right, Finset.singleton_subset_iff]
    exact (h.mem_state_lift_iff g o).2 ho
  · rw [Finset.inter_singleton_of_notMem]
    exact fun hm => ho ((h.mem_state_lift_iff g o).1 hm)

theorem sdiff_singleton (h : D'.IsSplitKink D e a s) {g : KhovanovGenerator D}
    {g' : KhovanovGenerator D'} (hr : RestrictsTo e a s g' g) :
    g'.state \ {a} = g.state.image e := by
  ext c
  by_cases hc : c = a
  · subst hc
    simp [h.e_ne]
  · obtain ⟨d, rfl⟩ := h.mem_range_iff.2 hc
    simp [hc, h.e_injective.eq_iff, hr.1 d]

/-- Restricting is agreeing at the image of every point. -/
theorem restrictsTo_iff_labels {g' : KhovanovGenerator D'} {g : KhovanovGenerator D}
    (hB : ∀ c, c ∈ g.state ↔ e c ∈ g'.state) :
    RestrictsTo e a s g' g ↔ ∀ p, g'.label (markedCircle (mapPoint e (kinkPoint a s) p) g'.state) =
      g.label (markedCircle p g.state) := by
  constructor
  · rintro ⟨-, hx, hi⟩ (x | i)
    · exact (hx x).symm
    · refine ((hi i).trans ?_).symm
      simp only [mapPoint, Sum.elim_inr, kinkPoint, opposite]
      split_ifs <;> rfl
  · intro H
    refine ⟨hB, fun x => (H (.inl x)).symm, fun i => (H (.inr i)).symm.trans ?_⟩
    simp only [mapPoint, Sum.elim_inr, kinkPoint, opposite]
    split_ifs <;> rfl

theorem transferCondition_iff (h : D'.IsSplitKink D e a s) (g₁ : KhovanovGenerator D)
    (o : Option KhovanovLabel) (g : KhovanovGenerator D) :
    (g.state ∩ ∅ = ∅ ∧ (h.lift g₁ o).state ∩ {a} = {a} ∧
      (h.lift g₁ o).state \ {a} = (g.state \ ∅).image e ∧
      ∀ p, (h.lift g₁ o).label (markedCircle (mapPoint e (kinkPoint a s) p) (h.lift g₁ o).state) =
        g.label (markedCircle p g.state)) ↔ o = none ∧ g = g₁ := by
  have hr := (h.lift_spec g₁ o).2
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    refine ⟨?_, ?_⟩
    · rw [h.inter_singleton] at h1
      by_contra ho
      rw [if_neg ho] at h1
      exact Finset.singleton_ne_empty a h1.symm
    · rw [h.sdiff_singleton hr, Finset.sdiff_empty] at h2
      have hs := Finset.image_injective h.e_injective h2
      refine (h.exists_unique_restrictsTo _).unique ((restrictsTo_iff_labels ?_).2 h3) hr
      exact fun c => hs ▸ hr.1 c
  · rintro ⟨rfl, rfl⟩
    exact ⟨by simp, by simp [h.inter_singleton], by rw [h.sdiff_singleton hr, Finset.sdiff_empty],
      (restrictsTo_iff_labels hr.1).1 hr⟩

theorem adjoinCondition_iff (h : D'.IsSplitKink D e a s) (g₁ g : KhovanovGenerator D)
    (o : Option KhovanovLabel) (ℓ : KhovanovLabel) :
    ((h.lift g none).state ∩ {a} = {a} ∧ (h.lift g₁ o).state ∩ {a} = ∅ ∧
      (h.lift g₁ o).state \ {a} = (h.lift g none).state \ {a} ∧
      (h.lift g₁ o).label (markedCircle (.inl (a, s)) (h.lift g₁ o).state) = ℓ ∧
      ∀ q, markedCircle q (h.lift g₁ o).state ≠
          markedCircle (.inl (a, s)) (h.lift g₁ o).state →
        (h.lift g₁ o).label (markedCircle q (h.lift g₁ o).state) =
          (h.lift g none).label (markedCircle q (h.lift g none).state)) ↔
      o = some ℓ ∧ g = g₁ := by
  obtain ⟨hl₁, hr₁⟩ := h.lift_spec g₁ o
  have hm := (h.lift_spec g none).2
  constructor
  · rintro ⟨-, h2, h3, h4, h5⟩
    have ho : a ∉ (h.lift g₁ o).state := fun ha => by
      rw [Finset.inter_eq_right.2 (Finset.singleton_subset_iff.2 ha)] at h2
      exact Finset.singleton_ne_empty a h2
    refine ⟨hl₁.symm.trans (curlLabel_eq_some.2 ⟨ho, h4⟩), ?_⟩
    rw [h.sdiff_singleton hr₁, h.sdiff_singleton hm] at h3
    have hs := Finset.image_injective h.e_injective h3
    refine ((h.exists_unique_restrictsTo _).unique hr₁ ?_).symm
    have hlab := (restrictsTo_iff_labels hm.1).1 hm
    refine (restrictsTo_iff_labels fun c => hs ▸ hr₁.1 c).2 fun p => (h5 _ ?_).trans (hlab p)
    rcases p with x | i
    · exact (h.small_ne_map hr₁.1 ho x).symm
    · simp only [mapPoint, Sum.elim_inr, kinkPoint, opposite]
      split_ifs
      · exact Sum.inr_ne_inl
      · exact (h.small_ne_arc hr₁.1 ho).symm
  · rintro ⟨rfl, rfl⟩
    obtain ⟨ha, hsm⟩ := curlLabel_eq_some.1 hl₁
    refine ⟨by simp [h.inter_singleton], by simp [h.inter_singleton],
      by rw [h.sdiff_singleton hr₁, h.sdiff_singleton hm], hsm, ?_⟩
    have h1 := (restrictsTo_iff_labels hr₁.1).1 hr₁
    have h2 := (restrictsTo_iff_labels hm.1).1 hm
    have hp := fun p => (h1 p).trans (h2 p).symm
    rintro (⟨c, u⟩ | i) hne
    swap
    · have hf := h.numFreeCircles_eq
      have hlt : (i : ℕ) < D.numFreeCircles := by have := i.isLt; split_ifs at hf <;> omega
      simpa [mapPoint, kinkPoint, opposite] using hp (.inr ⟨i, hlt⟩)
    by_cases hc : c = a
    swap
    · obtain ⟨x, hx⟩ := h.exists_map_eq (z := (c, u)) hc
      rw [← hx]
      exact hp (.inl x)
    subst hc
    have arc : (h.lift g (some ℓ)).label (D'.circleThrough _ (c, s + 2)) =
        (h.lift g none).label (D'.circleThrough _ (c, s + 2)) := by
      rcases h.edge_arc with hl | ⟨hP, -⟩
      · have hf := h.numFreeCircles_eq
        rw [if_pos hl] at hf
        have := hp (.inr ⟨D'.numFreeCircles, by omega⟩)
        simpa [mapPoint, kinkPoint, opposite, markedCircle] using this
      · obtain ⟨x, hx⟩ := h.exists_map_eq hP
        have e1 : ∀ B', D'.circleThrough B' (c, s + 2) = D'.circleThrough B' (slotMap e x) :=
            fun B' =>
          (D'.circleThrough_eq_iff B').2 (.rel _ _ (Or.inl hx.symm))
        rw [e1, e1]
        exact hp (.inl x)
    simp only [markedCircle, Sum.elim_inl] at hne ⊢
    rcases slot_cases s u with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd h.circleThrough_loop' hne
    · exact arc
    · rw [h.circleThrough_arc', h.circleThrough_arc']
      exact arc

variable {R : Type*} [CommRing R]

theorem kinkMerged_apply (h : D'.IsSplitKink D e a s) (v : KhovanovGenerator D → R)
    (g : KhovanovGenerator D) (o : Option KhovanovLabel) :
    kinkMerged R e a s v (h.lift g o) = if o = none then v g else 0 := by
  show Matrix.mulVec _ v (h.lift g o) = _
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, h.transferCondition_iff, ite_mul, one_mul,
    zero_mul]
  by_cases ho : o = none <;> simp [ho]

theorem kinkTensor_apply (h : D'.IsSplitKink D e a s) (ℓ : KhovanovLabel)
    (v : KhovanovGenerator D → R) (g : KhovanovGenerator D) (o : Option KhovanovLabel) :
    kinkTensor R e a s ℓ v (h.lift g o) = if o = some ℓ then v g else 0 := by
  show Matrix.mulVec _ (kinkMerged R e a s v) (h.lift g o) = _
  simp only [Matrix.mulVec, dotProduct]
  rw [← h.coordinates.symm.sum_comp]
  simp only [Matrix.of_apply, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun g₂ _ => Finset.sum_eq_single (none : Option KhovanovLabel)
    (fun o₂ _ ho₂ => ?_) (by simp)).trans ?_
  · change _ * kinkMerged R e a s v (h.lift g₂ o₂) = 0
    rw [h.kinkMerged_apply, if_neg ho₂, mul_zero]
  · change ∑ g₂, (if (h.lift g₂ none).state ∩ {a} = {a} ∧ _ then (1 : R) else 0) *
      kinkMerged R e a s v (h.lift g₂ none) = _
    refine (Finset.sum_congr rfl fun g₂ _ =>
      (?_ : _ = if o = some ℓ ∧ g₂ = g then v g₂ else 0)).trans ?_
    · refine (congrArg₂ (· * ·) (if_congr (h.adjoinCondition_iff g g₂ o ℓ) rfl rfl)
        (h.kinkMerged_apply v g₂ none)).trans ?_
      rw [if_pos rfl, ite_mul, one_mul, zero_mul]
    · by_cases ho : o = some ℓ <;> simp [ho]

end UnorientedDiagram.IsSplitKink

end Canon
