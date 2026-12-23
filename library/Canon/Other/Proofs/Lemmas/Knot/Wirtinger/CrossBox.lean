import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.StrandsOver

/-!
# Boxes below a crossing

Below both strands of a crossing there are small boxes that the two strands cut into four
quarters. Which quarters lie to the left of a strand depends on the sign of the crossing.

## Main results

* `Canon.LinkDiagram.Visits.exists_crossBox`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval ContDiff

namespace Canon.LinkDiagram

/-- The sign of a crossing as a real number. -/
def realSign (D : LinkDiagram) (c : Fin D.numCrossings) : ℝ :=
  if D.isPositive c then 1 else -1

namespace Visits

variable {D : LinkDiagram} {L : Link} (V : D.Visits L)

/-- The frame of the two strands of a crossing, the upper one first. -/
def crossFrame (c : Fin D.numCrossings) : PlaneFrame where
  fst := L.shadow (V.comp (c, true))
  snd := L.shadow (V.comp (c, false))
  fstTime := V.time (c, true)
  sndTime := V.time (c, false)
  fst_smooth := L.contDiff_shadow_infty _
  snd_smooth := L.contDiff_shadow_infty _
  meets := V.meets c
  transverse := V.generic.transverse (V.strand (c, true)) (V.strand (c, false)) (V.time_mem _)
    (V.time_mem _) (fun h => by simpa using V.injective h) (V.meets c)

lemma realSign_mul_pos (c : Fin D.numCrossings) :
    0 < D.realSign c *
      Link.planeCross (deriv (L.shadow (V.comp (c, true))) (V.time (c, true)))
        (deriv (L.shadow (V.comp (c, false))) (V.time (c, false))) := by
  have h : Link.planeCross (deriv (L.shadow (V.comp (c, true))) (V.time (c, true)))
      (deriv (L.shadow (V.comp (c, false))) (V.time (c, false))) ≠ 0 :=
    (V.crossFrame c).transverse
  by_cases hp : D.isPositive c = true
  · simpa [realSign, hp] using (V.positive c).1 hp
  · have := not_lt.1 fun h' => hp ((V.positive c).2 h')
    simpa [realSign, hp] using lt_of_le_of_ne this h

/-- A radius within which the coordinates of a crossing are one-to-one on every box. -/
def crossRadius (c : Fin D.numCrossings) : ℝ := ((V.crossFrame c).exists_box L).choose

/-- A set cut into quarters by the two strands of a crossing, which alone lie over it. -/
structure CrossBox (c : Fin D.numCrossings) where
  /-- The points of the box. -/
  carrier : Set ↥L.complement
  /-- The position along the upper strand, from the crossing. -/
  overCoord : ↥L.complement → ℝ
  /-- The position along the lower strand, from the crossing. -/
  underCoord : ↥L.complement → ℝ
  isOpen : IsOpen carrier
  isSimplyConnected : IsSimplyConnected carrier
  continuousOn_overCoord : ContinuousOn overCoord carrier
  continuousOn_underCoord : ContinuousOn underCoord carrier
  abs_lt : ∀ p ∈ carrier, |overCoord p| < 1 / 4 ∧ |underCoord p| < 1 / 4
  coord_eq : ∀ p ∈ carrier, ∀ x : ℝ × ℝ,
    x ∈ (V.crossFrame c).square (V.crossRadius c) ∧ (V.crossFrame c).map x = groundPoint p.1 ↔
      x = (V.time (c, true) + overCoord p, V.time (c, false) + underCoord p)
  overlies_iff : ∀ p ∈ carrier, ∀ j u, L.Overlies j u p.1 ↔
    (underCoord p = 0 ∧ j = V.comp (c, true) ∧ ∃ k : ℤ, u = V.time (c, true) + overCoord p + k) ∨
      (overCoord p = 0 ∧ j = V.comp (c, false) ∧
        ∃ k : ℤ, u = V.time (c, false) + underCoord p + k)
  joined : ∀ p ∈ carrier, ∀ p' ∈ carrier, ∃ γ : Path p p', ∀ τ, γ τ ∈ carrier ∧
    overCoord (γ τ) = AffineMap.lineMap (overCoord p) (overCoord p') (τ : ℝ) ∧
    underCoord (γ τ) = AffineMap.lineMap (underCoord p) (underCoord p') (τ : ℝ)
  push_over : ∀ p ∈ carrier, underCoord p = 0 → ∀ᶠ v in 𝓝 (0 : ℝ),
    ∀ h : L.push (V.comp (c, true)) (V.time (c, true) + overCoord p) v p.1 ∈ L.complement,
      (⟨_, h⟩ : ↥L.complement) ∈ carrier → v ≠ 0 →
        0 < v * underCoord ⟨_, h⟩ * D.realSign c
  push_under : ∀ p ∈ carrier, overCoord p = 0 → ∀ᶠ v in 𝓝 (0 : ℝ),
    ∀ h : L.push (V.comp (c, false)) (V.time (c, false) + underCoord p) v p.1 ∈ L.complement,
      (⟨_, h⟩ : ↥L.complement) ∈ carrier → v ≠ 0 →
        v * overCoord ⟨_, h⟩ * D.realSign c < 0
  exists_point : ∃ r > 0, ∀ a b : ℝ, |a| < r → |b| < r →
    ∃ p ∈ carrier, overCoord p = a ∧ underCoord p = b

/-- Small boxes cut by the two strands of a crossing exist around every point below it. -/
theorem exists_crossBox {c : Fin D.numCrossings} {q : ↥L.complement} (hq : V.IsBelow c q.1)
    {O : Set ↥L.complement} (hO : O ∈ 𝓝 q) :
    ∃ C : V.CrossBox c, q ∈ C.carrier ∧ C.carrier ⊆ O ∧ C.overCoord q = 0 ∧
      C.underCoord q = 0 := by
  let F := V.crossFrame c
  obtain ⟨hr₀, hbox⟩ := (F.exists_box L).choose_spec
  set r₀ := V.crossRadius c
  obtain ⟨r₁, hr₁, hsign⟩ := F.exists_planeCross_mul_pos
  obtain ⟨r', hr', hside⟩ := F.eventually_side
  obtain ⟨r₂, hr₂, hsign'⟩ := F.swap.exists_planeCross_mul_pos
  obtain ⟨r'', hr'', hside'⟩ := F.swap.eventually_side
  -- both strands stay above half way up to the lower one
  set mid := (q.1 2 + L.curve (V.comp (c, false)) (V.time (c, false)) 2) / 2
  have hmid : q.1 2 < mid ∧ ∀ b, mid < L.curve (V.comp (c, b)) (V.time (c, b)) 2 := by
    have := Link.Overlies.lt hq q.2
    refine ⟨by simp only [mid]; linarith, fun b => ?_⟩
    have := V.higher c
    cases b <;> simp only [mid] <;> linarith
  have hz : ∀ b, Continuous fun a => L.curve (V.comp (c, b)) a 2 := fun b => by
    have := (L.smooth (V.comp (c, b))).continuous
    fun_prop
  obtain ⟨δo, hδo, hhigho⟩ := Metric.mem_nhds_iff.1
    ((hz true).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (hmid.2 true)))
  obtain ⟨δu, hδu, hhighu⟩ := Metric.mem_nhds_iff.1
    ((hz false).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (hmid.2 false)))
  set δ := min (min (min r₀ (1 / 4)) (min r₁ r')) (min (min δo δu) (min r₂ r''))
  have hδ : 0 < δ :=
    lt_min (lt_min (lt_min hr₀ (by norm_num)) (lt_min hr₁ hr'))
      (lt_min (lt_min hδo hδu) (lt_min hr₂ hr''))
  have hle : δ ≤ r₀ ∧ δ ≤ 1 / 4 ∧ δ ≤ r₁ ∧ δ ≤ r' ∧ δ ≤ δo ∧ δ ≤ δu ∧ δ ≤ r₂ ∧ δ ≤ r'' := by
    simp [δ]
  let U : Fin L.numComponents → Set ℝ := fun j =>
    {u | ∃ b, j = V.comp (c, b) ∧ ∃ k : ℤ, |u - (V.time (c, b) + k)| < δ}
  have hU : ∀ j, IsOpen (U j) := fun j => by
    simp only [U, ofPred_exists]
    refine isOpen_iUnion fun b => ?_
    by_cases hj : j = V.comp (c, b)
    · simp only [hj, true_and, ofPred_exists]
      exact isOpen_iUnion fun k => isOpen_lt (by fun_prop) continuous_const
    · simp [hj]
  have hnear := L.eventually_overlies hU (fun j u m ⟨b, hj, k, hk⟩ => ⟨b, hj, k + m, by
      push_cast; convert hk using 2; ring⟩)
    fun j u hu => by
      obtain ⟨b, k, rfl, rfl⟩ := IsBelow.exists_eq V hq hu
      exact ⟨b, rfl, k, by simpa using hδ⟩
  have hlow : ∀ᶠ p : ↥L.complement in 𝓝 q, p.1 2 < mid :=
    (show Continuous fun p : ↥L.complement => p.1 2 by fun_prop).continuousAt.eventually
      (eventually_lt_nhds hmid.1)
  obtain ⟨B, hqB, hBO, hBr, hBq, hB⟩ := hbox q
    ((hq.overlies (V := V) true).1.symm) _
    (Filter.inter_mem hO (((continuous_subtype_val.tendsto q).eventually hnear).and hlow)) δ hδ
  have hr : ∀ p ∈ B.carrier, |(B.coord p).1 - V.time (c, true)| < δ ∧
      |(B.coord p).2 - V.time (c, false)| < δ := fun p hp => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := F.square_mono hBr (B.coord_mem p hp)
    exact ⟨abs_sub_lt_iff.2 ⟨by simp only [F, crossFrame] at h2; linarith,
      by simp only [F, crossFrame] at h1; linarith⟩,
      abs_sub_lt_iff.2 ⟨by simp only [F, crossFrame] at h4; linarith,
        by simp only [F, crossFrame] at h3; linarith⟩⟩
  have hfst : ∀ p ∈ B.carrier, (B.coord p).2 = V.time (c, false) →
      groundPoint p.1 = L.shadow (V.comp (c, true)) (B.coord p).1 := fun p hp h0 => by
    rw [← B.map_coord p hp, show B.coord p = ((B.coord p).1, F.sndTime) from Prod.ext rfl h0,
      F.map_fst_axis]
    rfl
  have hsnd : ∀ p ∈ B.carrier, (B.coord p).1 = V.time (c, true) →
      groundPoint p.1 = L.shadow (V.comp (c, false)) (B.coord p).2 := fun p hp h0 => by
    rw [← B.map_coord p hp, show B.coord p = (F.fstTime, (B.coord p).2) from Prod.ext h0 rfl,
      F.map_snd_axis]
    rfl
  obtain ⟨hle0, hle14, hle1, hle', hleo, hleu, hle2, hle''⟩ := hle
  refine ⟨{ carrier := B.carrier
            overCoord := fun p => (B.coord p).1 - V.time (c, true)
            underCoord := fun p => (B.coord p).2 - V.time (c, false)
            isOpen := B.isOpen
            isSimplyConnected := B.isSimplyConnected
            continuousOn_overCoord :=
              (continuous_fst.comp_continuousOn B.continuousOn).sub continuousOn_const
            continuousOn_underCoord :=
              (continuous_snd.comp_continuousOn B.continuousOn).sub continuousOn_const
            abs_lt := fun p hp => ⟨(hr p hp).1.trans_le hle14, (hr p hp).2.trans_le hle14⟩
            coord_eq := fun p hp x => by
              simp only [add_sub_cancel, Prod.mk.eta]
              refine ⟨fun h => (hB p hp x h.1 h.2).symm, ?_⟩
              rintro rfl
              exact ⟨F.square_mono (hBr.trans hle0) (B.coord_mem p hp), B.map_coord p hp⟩
            overlies_iff := ?_
            joined := ?_
            push_over := ?_
            push_under := ?_
            exists_point := ⟨B.radius, B.radius_pos, fun a b ha hb => ?_⟩ },
    hqB, hBO.trans inter_subset_left, sub_eq_zero.2 (congrArg Prod.fst hBq),
    sub_eq_zero.2 (congrArg Prod.snd hBq)⟩
  · intro p hp j u
    obtain ⟨hpnear, hplow⟩ := (hBO hp).2
    constructor
    · intro hu
      obtain ⟨b, rfl, k, hk⟩ := hpnear j u hu
      rw [show u - (V.time (c, b) + k) = u - k - V.time (c, b) by ring] at hk
      have hu1 : L.shadow (V.comp (c, b)) (u - k) = groundPoint p.1 := by
        rw [← hu.1, ← L.shadow_add_int _ (u - k) k, sub_add_cancel]
      cases b with
      | true =>
        have hc := hB p hp _ (F.mem_square_of_pos (a := u - k) (hk.trans_le hle0))
          (by rw [F.map_fst_axis]; exact hu1)
        exact .inl ⟨by rw [hc]; exact sub_self _, rfl, k, by rw [hc]; ring⟩
      | false =>
        have hx : (F.fstTime, u - k) ∈ F.square r₀ := by
          have := F.swap.mem_square_of_pos (a := u - k) (hk.trans_le hle0)
          exact ⟨this.2, this.1⟩
        have hc := hB p hp _ hx (by rw [F.map_snd_axis]; exact hu1)
        exact .inr ⟨by rw [hc]; exact sub_self _, rfl, k, by rw [hc]; ring⟩
    · rintro (⟨h0, rfl, k, rfl⟩ | ⟨h0, rfl, k, rfl⟩) <;> rw [L.overlies_add_int_iff] <;>
        simp only [add_sub_cancel]
      · refine ⟨(hfst p hp (sub_eq_zero.1 h0)).symm, hplow.le.trans (le_of_lt ?_)⟩
        exact hhigho (show (B.coord p).1 ∈ Metric.ball _ δo by
          rw [Metric.mem_ball, Real.dist_eq]; exact (hr p hp).1.trans_le hleo)
      · refine ⟨(hsnd p hp (sub_eq_zero.1 h0)).symm, hplow.le.trans (le_of_lt ?_)⟩
        exact hhighu (show (B.coord p).2 ∈ Metric.ball _ δu by
          rw [Metric.mem_ball, Real.dist_eq]; exact (hr p hp).2.trans_le hleu)
  · intro p hp p' hp'
    obtain ⟨γ, hγ⟩ := B.joined p hp p' hp'
    refine ⟨γ, fun τ => ⟨(hγ τ).1, ?_, ?_⟩⟩ <;>
      simp [(hγ τ).2, AffineMap.lineMap_apply_module] <;> ring
  · intro p hp h0
    simp only [add_sub_cancel]
    set a := (B.coord p).1
    set i := V.comp (c, true)
    have ha : |a - F.fstTime| < δ := (hr p hp).1
    have hcross : 0 < Link.planeCross (deriv (L.shadow i) a)
        (Link.turnLeft (deriv (L.shadow i) a)) :=
      Link.planeCross_turnLeft_pos (V.generic.immersed i a)
    have hd : HasDerivAt (fun v : ℝ => L.shadow i a + v • Link.turnLeft (deriv (L.shadow i) a))
        (Link.turnLeft (deriv (L.shadow i) a)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add (L.shadow i a)
    filter_upwards [hside a (ha.trans_le hle') _ _ hd (by simp [F, crossFrame, i]) hcross.ne']
      with v hv h hmem hv0
    have hpos := hv _ (F.square_mono (hBr.trans hle') (B.coord_mem _ hmem))
      (by rw [B.map_coord _ hmem, L.groundPoint_push, hfst p hp (sub_eq_zero.1 h0)]) hv0
    have hK := mul_pos (hsign a (ha.trans_le hle1)) (V.realSign_mul_pos c)
    simp only [F, crossFrame] at hpos hK ⊢
    set K₀ := Link.planeCross (deriv (L.shadow i) (V.time (c, true)))
      (deriv (L.shadow (V.comp (c, false))) (V.time (c, false)))
    set K := Link.planeCross (deriv (L.shadow i) a)
      (deriv (L.shadow (V.comp (c, false))) (V.time (c, false)))
    have hKs : 0 < K * D.realSign c := by
      nlinarith [mul_self_nonneg K₀]
    have := (pos_iff_pos_of_mul_pos hpos).2 hcross
    nlinarith [mul_pos this hKs, mul_self_nonneg K]
  · intro p hp h0
    simp only [add_sub_cancel]
    set a := (B.coord p).2
    set i := V.comp (c, false)
    have ha : |a - F.swap.fstTime| < δ := (hr p hp).2
    have hcross : 0 < Link.planeCross (deriv (L.shadow i) a)
        (Link.turnLeft (deriv (L.shadow i) a)) :=
      Link.planeCross_turnLeft_pos (V.generic.immersed i a)
    have hd : HasDerivAt (fun v : ℝ => L.shadow i a + v • Link.turnLeft (deriv (L.shadow i) a))
        (Link.turnLeft (deriv (L.shadow i) a)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add (L.shadow i a)
    filter_upwards [hside' a (ha.trans_le hle'') _ _ hd
      (by simp [F, crossFrame, PlaneFrame.swap, i]) hcross.ne'] with v hv h hmem hv0
    have hsq : (B.coord ⟨_, h⟩).swap ∈ F.swap.square r'' :=
      F.swap.square_mono (hBr.trans hle'')
        ⟨(B.coord_mem _ hmem).2, (B.coord_mem _ hmem).1⟩
    have hpos := hv _ hsq
      (by rw [F.swap_map, B.map_coord _ hmem, L.groundPoint_push, hsnd p hp (sub_eq_zero.1 h0)]) hv0
    have hK := mul_pos (hsign' a (ha.trans_le hle2)) (V.realSign_mul_pos c)
    simp only [F, crossFrame, PlaneFrame.swap, Prod.snd_swap] at hpos hK ⊢
    set K₀ := Link.planeCross (deriv (L.shadow (V.comp (c, true))) (V.time (c, true)))
      (deriv (L.shadow i) (V.time (c, false)))
    set K := Link.planeCross (deriv (L.shadow i) a)
      (deriv (L.shadow (V.comp (c, true))) (V.time (c, true)))
    rw [show Link.planeCross (deriv (L.shadow i) (V.time (c, false)))
      (deriv (L.shadow (V.comp (c, true))) (V.time (c, true))) = -K₀ by
        simp only [K₀, Link.planeCross]; ring] at hK
    have hKs : K * D.realSign c < 0 := by
      nlinarith [mul_self_nonneg K₀]
    have := (pos_iff_pos_of_mul_pos hpos).2 hcross
    nlinarith [mul_neg_of_pos_of_neg this hKs, mul_self_nonneg K]
  · obtain ⟨p, hp, hpc⟩ := B.exists_coord (F.fstTime + a, F.sndTime + b)
      ⟨⟨by linarith [(abs_lt.1 ha).1], by linarith [(abs_lt.1 ha).2]⟩,
        by linarith [(abs_lt.1 hb).1], by linarith [(abs_lt.1 hb).2]⟩
    exact ⟨p, hp, by simp [hpc, F, crossFrame], by simp [hpc, F, crossFrame]⟩

namespace CrossBox

variable {V} {c : Fin D.numCrossings} (C : V.CrossBox c) {p : ↥L.complement}

lemma mem_upperRegion_iff (hp : p ∈ C.carrier) :
    p ∈ L.upperRegion ↔ C.overCoord p ≠ 0 ∧ C.underCoord p ≠ 0 := by
  refine ⟨fun h => ⟨fun h0 => h _ _ ((C.overlies_iff p hp _ _).2 (.inr ⟨h0, rfl, 0, rfl⟩)),
    fun h0 => h _ _ ((C.overlies_iff p hp _ _).2 (.inl ⟨h0, rfl, 0, rfl⟩))⟩, fun h j u hu => ?_⟩
  rcases (C.overlies_iff p hp j u).1 hu with h' | h'
  exacts [h.2 h'.1, h.1 h'.1]

lemma isBelow (hp : p ∈ C.carrier) (hs : C.overCoord p = 0) (hw : C.underCoord p = 0) :
    V.IsBelow c p.1 :=
  (C.overlies_iff p hp _ _).2 (.inr ⟨hs, rfl, 0, by simp [hw]⟩)

lemma onlyUnder_over (hp : p ∈ C.carrier) (hw : C.underCoord p = 0) (hs : C.overCoord p ≠ 0) :
    L.OnlyUnder (V.comp (c, true)) (V.time (c, true) + C.overCoord p) p.1 := by
  refine ⟨(C.overlies_iff p hp _ _).2 (.inl ⟨hw, rfl, 0, by simp⟩), fun j u hu => ?_⟩
  rcases (C.overlies_iff p hp j u).1 hu with h | h
  exacts [h.2, absurd h.1 hs]

lemma onlyUnder_under (hp : p ∈ C.carrier) (hs : C.overCoord p = 0) (hw : C.underCoord p ≠ 0) :
    L.OnlyUnder (V.comp (c, false)) (V.time (c, false) + C.underCoord p) p.1 := by
  refine ⟨(C.overlies_iff p hp _ _).2 (.inr ⟨hs, rfl, 0, by simp⟩), fun j u hu => ?_⟩
  rcases (C.overlies_iff p hp j u).1 hu with h | h
  exacts [absurd h.1 hw, h.2]

end CrossBox

/-- On common points two boxes of a crossing have the same coordinates. -/
lemma CrossBox.coord_congr {c : Fin D.numCrossings} (C C' : V.CrossBox c) {p : ↥L.complement}
    (hp : p ∈ C.carrier) (hp' : p ∈ C'.carrier) :
    C.overCoord p = C'.overCoord p ∧ C.underCoord p = C'.underCoord p := by
  simpa [Prod.ext_iff] using (C'.coord_eq p hp' _).1 ((C.coord_eq p hp _).2 rfl)

end Visits

end Canon.LinkDiagram
