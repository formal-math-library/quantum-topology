import Canon.Other.Proofs.Lemmas.LinkHomology.DifferentialSquared
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Algebra
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Identify

/-!
# The differential at a second Reidemeister move

The edge from the resolution `00` to `10` is bijective onto the generators with `x` on the small
circle, the edge from `10` to `11` removes a small circle labelled `1`, and putting such a circle
on anticommutes with the other edges. Hence the bracket is a cancellable square.
-/

namespace Canon.LinkHomology.ReidemeisterTwoData

open KhovanovGenerator UnorientedDiagram

variable {R : Type*} [CommRing R] {η τ : R} {D D' : LinkDiagram} (M : ReidemeisterTwoData D D')

theorem frobeniusMul_one_zero (l m : KhovanovLabel) :
    frobeniusMul η τ .one l m = (if m = l then 1 else 0) ∧
      frobeniusMul η τ l .one m = (if m = l then 1 else 0) := by
  cases l <;> cases m <;> simp [frobeniusMul]

theorem frobeniusComul_zero_x (l m : KhovanovLabel) :
    frobeniusComul η τ l .x m = (if m = l then 1 else 0) ∧
      frobeniusComul η τ l m .x = (if m = l then 1 else 0) := by
  cases l <;> cases m <;> simp [frobeniusComul]

/-- Where a circle breaks off with the label `x`, the label of the other part must be the old
one. -/
theorem edgeCoeff_of_split {D : UnorientedDiagram} {a : Fin D.numCrossings} {u : Fin 4}
    (hu : (u : ℕ) % 2 = 0) {g k : KhovanovGenerator D}
    (hg : D.circleThrough g.state (a, u) = D.circleThrough g.state (a, u + 2))
    (hk : D.circleThrough k.state (a, u) ≠ D.circleThrough k.state (a, u + 2))
    (hx : k.label (D.circleThrough k.state (a, u)) = .x) :
    edgeCoeff η τ a g k =
      if AgreeAwayFrom a g k ∧ k.label (D.circleThrough k.state (a, u + 2)) =
        g.label (D.circleThrough g.state (a, u + 2)) then 1 else 0 := by
  rw [edgeCoeff]
  rcases even_slot_eq hu with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> rw [h2] at hg hk ⊢ <;>
    rw [h0] at hg hk hx
  · simp [hg, hk, hx, (frobeniusComul_zero_x _ _).1, ite_and]
  · simp [hg, hk.symm, hx, (frobeniusComul_zero_x _ _).2, ite_and]

/-- Where a circle with the label `1` is merged into another, that one must keep its label. -/
theorem edgeCoeff_of_merge {D : UnorientedDiagram} {b : Fin D.numCrossings} {u : Fin 4}
    (hu : (u : ℕ) % 2 = 0) {k m : KhovanovGenerator D}
    (hk : D.circleThrough k.state (b, u) ≠ D.circleThrough k.state (b, u + 2))
    (hm : D.circleThrough m.state (b, u) = D.circleThrough m.state (b, u + 2))
    (hone : k.label (D.circleThrough k.state (b, u)) = .one) :
    edgeCoeff η τ b k m =
      if AgreeAwayFrom b k m ∧ m.label (D.circleThrough m.state (b, u + 2)) =
        k.label (D.circleThrough k.state (b, u + 2)) then 1 else 0 := by
  rw [edgeCoeff]
  rcases even_slot_eq hu with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> rw [h2] at hm hk ⊢ <;>
    rw [h0] at hm hk hone
  · simp [hk, hm, hone, (frobeniusMul_one_zero _ _).1, ite_and]
  · simp [hk.symm, hone, (frobeniusMul_one_zero _ _).2, ite_and]

theorem crossing_eq_of_resolution_ne {g k : KhovanovGenerator D'.toUnorientedDiagram}
    {c : Fin D'.numCrossings} (hk : k.state = insert c g.state)
    (h : M.resolution g ≠ M.resolution k) : c = M.crossingA ∨ c = M.crossingB := by
  by_contra hc
  rw [not_or] at hc
  refine h ?_
  simp [resolution, hk, Ne.symm hc.1, Ne.symm hc.2]

theorem resolution_le_of_differentialCoeff_ne_zero {g k : KhovanovGenerator D'.toUnorientedDiagram}
    (h : differentialCoeff η τ g k ≠ 0) : M.resolution g ≤ M.resolution k := by
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨⟨-, hk⟩, -⟩ := ite_ne_right_iff.1 hc
  refine ⟨Bool.le_iff_imp.2 ?_, Bool.le_iff_imp.2 ?_⟩ <;>
    simp only [resolution, decide_eq_true_eq, hk] <;> exact Finset.mem_insert_of_mem

section Edges

variable (hD' : D'.IsPlanar)
include hD'

open Classical in
/-- The edge from `00` to the generators of `10` with `x` on the small circle is a bijection. -/
theorem differentialCoeff_lift_x {g h k : KhovanovGenerator D'.toUnorientedDiagram}
    (hg : M.resolution g = (false, false)) (hh : M.resolution h = (false, false))
    (hk : M.IsSmallLift .x h k) :
    differentialCoeff η τ g k = if g = h then 1 else 0 := by
  have hga : M.crossingA ∉ g.state ∧ M.crossingB ∉ g.state := by simpa [resolution] using hg
  by_cases hs : g.state = h.state
  swap
  · rw [if_neg fun e => hs (by rw [e])]
    refine differentialCoeff_eq_zero_of_forall fun c hc hkc => hs ?_
    have hcA : c = M.crossingA := (M.crossing_eq_of_resolution_ne hkc
      (by rw [hg, hk.resolution_eq]; simp)).resolve_right fun e =>
        hk.mem.2 (hkc ▸ e ▸ Finset.mem_insert_self c g.state)
    refine eq_of_inter_sdiff ((M.inter_eq_resolved_iff g _).2 hg) rfl
      ((M.inter_eq_resolved_iff h _).2 hh) ?_
    rw [← hk.sdiff_eq, hkc, hcA, Finset.insert_sdiff_of_mem _ (Finset.mem_insert_self _ _)]
  obtain ⟨Bh, lh⟩ := h
  obtain ⟨Bk, lk⟩ := k
  obtain rfl : Bh = g.state := hs.symm
  obtain rfl : Bk = insert M.crossingA g.state := by
    refine eq_of_inter_sdiff (M.inter_eq_singleton_iff.2 hk.mem) hk.sdiff_eq
      (M.inter_eq_singleton_iff.2
        ⟨Finset.mem_insert_self _ _, by simp [hga.2, M.crossingA_ne_crossingB.symm]⟩) ?_
    exact Finset.insert_sdiff_of_mem _ (Finset.mem_insert_self _ _)
  set h' : KhovanovGenerator D'.toUnorientedDiagram := ⟨g.state, lh⟩
  set k' : KhovanovGenerator D'.toUnorientedDiagram := ⟨insert M.crossingA g.state, lk⟩
  have hlg : M.IsLiftable g := Or.inl hg
  have hm := M.isMerge_crossingA hD' hga.1 hga.2
  have hgeq : D'.circleThrough g.state (M.crossingA, M.s) =
      D'.circleThrough g.state (M.crossingA, M.s + 2) := (D'.circleThrough_eq_iff _).2 hm.rel
  have hkne : D'.circleThrough k'.state (M.crossingA, M.s) ≠
      D'.circleThrough k'.state (M.crossingA, M.s + 2) := fun e =>
    hm.not_rel ((D'.circleThrough_eq_iff _).1 e)
  have ho : ¬ M.IsInnerPoint (.inl (M.crossingA, M.s + 2)) := by
    rintro ⟨x, hx, hi⟩
    exact M.not_isInner_a₂ (Sum.inl.inj hx ▸ hi)
  rw [differentialCoeff_of_insert hga.1 rfl]
  have hsign : (g.state.filter fun b => M.crossingA < b).card = 0 := by
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun b hb hlt => ?_)
    by_cases hbb : b = M.crossingB
    · exact hga.2 (hbb ▸ hb)
    · obtain ⟨b₀, rfl⟩ := M.exists_old_of_ne (fun e => hga.1 (e ▸ hb)) hbb
      exact lt_asymm hlt (M.old_lt_crossingA b₀)
  rw [hsign, pow_zero, one_mul, edgeCoeff_of_split M.s_even hgeq hkne hk.label_small]
  refine if_congr ⟨fun ⟨hag, hval⟩ => ?_, fun e => ?_⟩ rfl rfl
  · rw [agreeAwayFrom_iff] at hag
    refine generator_ext rfl fun q => ?_
    have hout := M.retract_not_inner g q
    rw [← M.markedCircle_retract hlg q]
    refine Eq.trans ?_ (hk.label_eq _ hout)
    by_cases hq : markedCircle (M.retract g q) g.state =
        markedCircle (.inl (M.crossingA, M.s + 2)) g.state
    · have hqk : markedCircle (M.retract g q) k'.state =
          markedCircle (.inl (M.crossingA, M.s + 2)) k'.state :=
        (M.markedCircle_iff₀₀ hD' hga.1 hga.2 hout ho).2 hq
      exact (congrArg g.label hq).trans (hval.symm.trans (congrArg k'.label hqk.symm))
    · refine hag _ ?_ ?_ <;> rcases even_slot_eq M.s_even with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;>
        rw [h2] at hgeq hq <;> rw [h0] at hgeq <;> intro e <;>
        first
        | exact hq e
        | exact hq (e.trans hgeq)
  · have hlabel : ∀ q, ¬ M.IsInnerPoint q →
        k'.label (markedCircle q k'.state) = g.label (markedCircle q g.state) := fun q hq => by
      rw [e]; exact hk.label_eq q hq
    refine ⟨(agreeAwayFrom_iff _ _ _).2 fun q h₀ h₂ => (hlabel q fun hq => ?_).symm,
      hlabel _ ho⟩
    obtain ⟨x, rfl, hx⟩ := hq
    have hsame : markedCircle (.inl x) g.state =
        markedCircle (.inl (M.crossingA, M.s)) g.state := by
      rw [← M.markedCircle_retractA hga.1 hga.2 (.inl x),
        ← M.markedCircle_retractA hga.1 hga.2 (.inl (M.crossingA, M.s))]
      rw [retractA, retractA, if_pos ⟨x, rfl, hx⟩, if_pos ⟨_, rfl, Or.inl rfl⟩]
    rcases even_slot_eq M.s_even with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0] at hsame
    exacts [h₀ hsame, h₂ hsame]

open Classical in
/-- The edge from `10` to `11` takes away a small circle labelled `1`. -/
theorem differentialCoeff_lift_one {h k m : KhovanovGenerator D'.toUnorientedDiagram}
    (hh : M.resolution h = (true, true)) (hk : M.IsSmallLift .one h k)
    (hm : M.resolution m = (true, true)) :
    differentialCoeff η τ k m = if m = h then 1 else 0 := by
  have hha : M.crossingA ∈ h.state ∧ M.crossingB ∈ h.state := by simpa [resolution] using hh
  have hh' : insert M.crossingB k.state = h.state := by
    refine eq_of_inter_sdiff ((M.inter_eq_resolved_iff ⟨insert M.crossingB k.state, fun _ => .one⟩
        (true, true)).2 (by simp [resolution, hk.mem.1]))
      ((Finset.insert_sdiff_of_mem _ (by simp)).trans hk.sdiff_eq)
      ((M.inter_eq_resolved_iff h _).2 hh) rfl
  by_cases hs : m.state = h.state
  swap
  · rw [if_neg fun e => hs (by rw [e])]
    refine differentialCoeff_eq_zero_of_forall fun c hc hkc => hs ?_
    have hcB : c = M.crossingB := (M.crossing_eq_of_resolution_ne hkc
      (by rw [hk.resolution_eq, hm]; simp)).resolve_left fun e => hc (e ▸ hk.mem.1)
    rw [hkc, hcB, hh']
  obtain ⟨Bm, lm⟩ := m
  obtain ⟨Bh, lh⟩ := h
  obtain rfl : Bm = Bh := hs
  obtain rfl : Bm = insert M.crossingB k.state := hh'.symm
  set m' : KhovanovGenerator D'.toUnorientedDiagram := ⟨insert M.crossingB k.state, lm⟩
  set h' : KhovanovGenerator D'.toUnorientedDiagram := ⟨insert M.crossingB k.state, lh⟩
  have hlm : M.IsLiftable m' := Or.inr hm
  have hmm := M.isMerge_crossingB hD' hk.mem.1 hk.mem.2
  have hmeq : D'.circleThrough m'.state (M.crossingB, M.t) =
      D'.circleThrough m'.state (M.crossingB, M.t + 2) := (D'.circleThrough_eq_iff _).2 hmm.rel
  have hkne : D'.circleThrough k.state (M.crossingB, M.t) ≠
      D'.circleThrough k.state (M.crossingB, M.t + 2) := fun e =>
    hmm.not_rel ((D'.circleThrough_eq_iff _).1 e)
  have ho : ¬ M.IsInnerPoint (.inl (M.crossingB, M.t + 2)) := by
    rintro ⟨x, hx, hi⟩
    exact M.not_isInner_b₂ (Sum.inl.inj hx ▸ hi)
  have hsmall : markedCircle (.inl (M.crossingB, M.t)) k.state =
      markedCircle (.inl (M.crossingA, M.s)) k.state :=
    (M.markedCircle_small hk.mem.1 hk.mem.2).2 ⟨_, rfl, by simp [IsInner]⟩
  rw [differentialCoeff_of_insert (k := m') hk.mem.2 rfl]
  have hsign : (k.state.filter fun b => M.crossingB < b).card = 0 := by
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun b hb hlt => ?_)
    by_cases hba : b = M.crossingA
    · exact lt_asymm hlt (hba ▸ M.crossingA_lt_crossingB)
    · obtain ⟨b₀, rfl⟩ := M.exists_old_of_ne hba fun e => hk.mem.2 (e ▸ hb)
      exact lt_asymm hlt ((M.old_lt_crossingA b₀).trans M.crossingA_lt_crossingB)
  rw [hsign, pow_zero, one_mul, edgeCoeff_of_merge M.t_even hkne hmeq
    ((congrArg k.label hsmall).trans hk.label_small)]
  refine if_congr ⟨fun ⟨hag, hval⟩ => ?_, fun e => ?_⟩ rfl rfl
  · rw [agreeAwayFrom_iff] at hag
    refine generator_ext rfl fun q => ?_
    have hout := M.retract_not_inner m' q
    rw [← M.markedCircle_retract hlm q]
    refine Eq.trans ?_ (hk.label_eq _ hout)
    have hqs : markedCircle (M.retract m' q) k.state ≠
        markedCircle (.inl (M.crossingB, M.t)) k.state := fun e =>
      hout ((M.markedCircle_small hk.mem.1 hk.mem.2).1 (e.trans hsmall))
    by_cases hq : markedCircle (M.retract m' q) k.state =
        markedCircle (.inl (M.crossingB, M.t + 2)) k.state
    · have hqm : markedCircle (M.retract m' q) m'.state =
          markedCircle (.inl (M.crossingB, M.t + 2)) m'.state :=
        (M.markedCircle_iff₁₁ hD' hk.mem.1 hk.mem.2 hout ho).1 hq
      exact (congrArg m'.label hqm).trans (hval.trans (congrArg k.label hq.symm))
    · refine (hag _ ?_ ?_).symm <;> rcases even_slot_eq M.t_even with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;>
        rw [h0] at hqs <;> rw [h2] at hq <;> intro e <;>
        first
        | exact hq e
        | exact hqs e
  · have hlabel : ∀ q, ¬ M.IsInnerPoint q →
        k.label (markedCircle q k.state) = m'.label (markedCircle q m'.state) := fun q hq => by
      rw [e]; exact hk.label_eq q hq
    refine ⟨(agreeAwayFrom_iff _ _ _).2 fun q h₀ h₂ => hlabel q fun hq => ?_, (hlabel _ ho).symm⟩
    have hqs := ((M.markedCircle_small hk.mem.1 hk.mem.2).2 hq).trans hsmall.symm
    rcases even_slot_eq M.t_even with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0] at hqs
    exacts [h₀ hqs, h₂ hqs]

/-- An edge at an old crossing out of a small circle labelled `1` is minus the same edge in
`11`. -/
theorem differentialCoeff_lift_lift {h k h₁ k₁ : KhovanovGenerator D'.toUnorientedDiagram}
    (hh : M.resolution h = (true, true)) (hk : M.IsSmallLift .one h k) {ℓ : KhovanovLabel}
    (hh₁ : M.resolution h₁ = (true, true)) (hk₁ : M.IsSmallLift ℓ h₁ k₁) :
    differentialCoeff η τ k k₁ =
      -(if ℓ = .one then differentialCoeff η τ h h₁ else 0) := by
  have hmem : ∀ (g : KhovanovGenerator D'.toUnorientedDiagram)
      (j : KhovanovGenerator D'.toUnorientedDiagram) (l : KhovanovLabel), M.IsSmallLift l g j →
      ∀ c₀, M.old c₀ ∈ j.state ↔ M.old c₀ ∈ g.state := fun g j l hj c₀ => by
    have := congrArg (M.old c₀ ∈ ·) hj.sdiff_eq
    simpa [M.old_ne_crossingA, M.old_ne_crossingB] using this
  have hha : M.crossingA ∈ h.state ∧ M.crossingB ∈ h.state := by simpa [resolution] using hh
  have hh₁a : M.crossingA ∈ h₁.state ∧ M.crossingB ∈ h₁.state := by simpa [resolution] using hh₁
  by_cases H : ∃ c₀, M.old c₀ ∉ h.state ∧ h₁.state = insert (M.old c₀) h.state
  · obtain ⟨c₀, hc, hc₁⟩ := H
    have hck : M.old c₀ ∉ k.state := fun h' => hc ((hmem h k _ hk c₀).1 h')
    have hk₁s : k₁.state = insert (M.old c₀) k.state := by
      ext d
      by_cases hdA : d = M.crossingA
      · subst hdA; simp [hk.mem.1, hk₁.mem.1]
      · by_cases hdB : d = M.crossingB
        · subst hdB; simp [hk.mem.2, hk₁.mem.2, (M.old_ne_crossingB c₀).symm]
        · obtain ⟨d₀, rfl⟩ := M.exists_old_of_ne hdA hdB
          rw [hmem h₁ k₁ _ hk₁ d₀, hc₁, Finset.mem_insert, Finset.mem_insert, hmem h k _ hk d₀]
    rw [differentialCoeff_of_insert hck hk₁s, differentialCoeff_of_insert hc hc₁]
    have hcard : (h.state.filter fun b => M.old c₀ < b).card =
        (k.state.filter fun b => M.old c₀ < b).card + 1 := by
      have hh' : h.state = insert M.crossingB k.state := by
        ext d
        by_cases hdA : d = M.crossingA
        · subst hdA; simp [hk.mem.1, hha.1]
        · by_cases hdB : d = M.crossingB
          · subst hdB; simp [hha.2]
          · obtain ⟨d₀, rfl⟩ := M.exists_old_of_ne hdA hdB
            rw [Finset.mem_insert, hmem h k _ hk d₀]
            simp [M.old_ne_crossingB]
      rw [hh', Finset.filter_insert,
        if_pos ((M.old_lt_crossingA c₀).trans M.crossingA_lt_crossingB),
        Finset.card_insert_of_notMem (by simp [hk.mem.2])]
    have hother : ∀ u, markedCircle (.inl (M.crossingA, M.s)) k.state ≠
        markedCircle (.inl (M.old c₀, u)) k.state := fun u e => by
      obtain ⟨x, hx, hi⟩ := (M.markedCircle_small hk.mem.1 hk.mem.2).1 e.symm
      exact M.not_isInner_old c₀ u (Sum.inl.inj hx ▸ hi)
    split_ifs with hℓ
    · subst hℓ
      have hlh : M.IsLiftable h := Or.inr hh
      have hlh₁ : M.IsLiftable h₁ := Or.inr hh₁
      have hr : M.retract h₁ = M.retract h := by simp [retract, hha.1, hh₁a.1]
      have hedge : edgeCoeff η τ (M.old c₀) k k₁ =
          edgeCoeff η τ (M.old c₀) h h₁ :=
        edgeCoeff_transport (φ := M.retract h)
          (M.circlesAgree_retract hD' hlh hk.resolution_eq hk.sdiff_eq)
          (hr ▸ M.circlesAgree_retract hD' hlh₁ hk₁.resolution_eq hk₁.sdiff_eq)
          (hk.label_retract hlh) (hr ▸ hk₁.label_retract hlh₁)
          (fun u => M.retract_of_not h fun ⟨x, hx, hi⟩ =>
            M.not_isInner_old c₀ u (Sum.inl.inj hx ▸ hi))
          fun q => by
            by_cases hq : M.IsInnerPoint q
            · right
              rw [(M.markedCircle_small hk.mem.1 hk.mem.2).2 hq, hk.label_small,
                (M.markedCircle_small hk₁.mem.1 hk₁.mem.2).2 hq, hk₁.label_small]
            · exact Or.inl ⟨q, by rw [M.retract_of_not h hq], by rw [M.retract_of_not h hq]⟩
      rw [hedge, hcard, pow_succ]
      ring
    · have hedge : edgeCoeff η τ (M.old c₀) k k₁ = 0 := by
        rw [edgeCoeff, if_neg fun hag => hℓ ?_]
        have := (agreeAwayFrom_iff _ _ _).1 hag _ (hother 0) (hother 2)
        rwa [hk.label_small, hk₁.label_small, eq_comm] at this
      rw [hedge]
      simp
  · push Not at H
    have hz : differentialCoeff η τ h h₁ = 0 :=
      differentialCoeff_eq_zero_of_forall fun c hc hkc => by
        obtain ⟨c₀, rfl⟩ := M.exists_old_of_ne (fun e : c = M.crossingA => hc (e ▸ hha.1))
          fun e => hc (e ▸ hha.2)
        exact H c₀ hc hkc
    rw [hz, ite_self, neg_zero]
    refine differentialCoeff_eq_zero_of_forall fun c hc hkc => ?_
    obtain ⟨c₀, rfl⟩ := M.exists_old_of_ne (fun e : c = M.crossingA => hc (e ▸ hk.mem.1))
      fun e => hk₁.mem.2 (hkc ▸ e ▸ Finset.mem_insert_self c k.state)
    refine H c₀ (fun h' => hc ((hmem h k _ hk c₀).2 h')) ?_
    ext d
    by_cases hdA : d = M.crossingA
    · subst hdA; simp [hha.1, hh₁a.1]
    · by_cases hdB : d = M.crossingB
      · subst hdB; simp [hha.2, hh₁a.2]
      · obtain ⟨d₀, rfl⟩ := M.exists_old_of_ne hdA hdB
        rw [← hmem h₁ k₁ _ hk₁ d₀, hkc, Finset.mem_insert, Finset.mem_insert, hmem h k _ hk d₀]

end Edges

end Canon.LinkHomology.ReidemeisterTwoData
