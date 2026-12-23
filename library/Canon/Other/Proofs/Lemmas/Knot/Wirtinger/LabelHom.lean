import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.CrossBox
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Group
import Canon.Other.Proofs.Lemmas.Topology.EdgeLoop

/-!
# Labellings of arcs as homomorphisms of the fundamental group

An arc function whose end values obey the Wirtinger relations gives a homomorphism of the
fundamental group of the complement that sends a loop passing once under a strand from right to
left to the value of the function there.

## Main results

* `Canon.LinkDiagram.Visits.exists_hom_of_isWirtingerLabelling`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Canon.LinkDiagram.Visits

variable {D : LinkDiagram} {L : Link} {V : D.Visits L} {G : Type*}
  {M : Fin L.numComponents → ℝ → G} {g : Fin D.numCrossings × Fin 4 → G}

lemma IsArcFunction.eq_of_segment (hM : V.IsArcFunction M) {i : Fin L.numComponents} {a b : ℝ}
    (h : ∀ τ : I, ¬ V.IsUnder i (AffineMap.lineMap a b (τ : ℝ))) : M i a = M i b := by
  have hc : Continuous fun τ : I => AffineMap.lineMap a b (τ : ℝ) :=
    AffineMap.lineMap_continuous.comp continuous_subtype_val
  have := ((IsLocallyConstant.iff_eventually_eq fun τ : I => M i (AffineMap.lineMap a b (τ : ℝ))).2
    fun τ => (hc.tendsto τ).eventually (hM.eventually_eq i _ (h τ))).apply_eq_of_preconnectedSpace
      0 1
  simpa using this

/-- Along the strand of a box an arc function is constant. -/
lemma IsArcFunction.eq_on_simpleBox (hM : V.IsArcFunction M) {i : Fin L.numComponents}
    (S : L.SimpleBox i) {p p' : ↥L.complement} (hp : p ∈ S.carrier) (hs : S.side p = 0)
    (hp' : p' ∈ S.carrier) (hs' : S.side p' = 0) : M i (S.param p) = M i (S.param p') := by
  obtain ⟨γ, hγ⟩ := S.joined p hp p' hp'
  refine hM.eq_of_segment fun τ => ?_
  have hτ : S.side (γ τ) = 0 := by simp [(hγ τ).2.2, hs, hs']
  exact (hγ τ).2.1 ▸ V.not_isUnder_of_onlyUnder (S.onlyUnder (hγ τ).1 hτ)

namespace CrossBox

variable {c : Fin D.numCrossings} (C : V.CrossBox c) {p : ↥L.complement}

/-- Along the upper strand of a crossing an arc function has the upper end value. -/
lemma arc_over (hM : V.IsArcFunction M) (hg : V.HasEndValues M g) (hp : p ∈ C.carrier)
    (hw : C.underCoord p = 0) :
    M (V.comp (c, true)) (V.time (c, true) + C.overCoord p) = g (c, 1) := by
  rw [hg.upper_left c]
  obtain ⟨r, hr, hpt⟩ := C.exists_point
  obtain ⟨o, ho, ho1, ho2⟩ := hpt 0 0 (by simpa using hr) (by simpa using hr)
  obtain ⟨γ, hγ⟩ := C.joined p hp o ho
  refine hM.eq_of_segment fun τ => ?_
  have hline : AffineMap.lineMap (V.time (c, true) + C.overCoord p) (V.time (c, true)) (τ : ℝ) =
      V.time (c, true) + C.overCoord (γ τ) := by
    rw [(hγ τ).2.1, ho1, AffineMap.lineMap_apply_ring', AffineMap.lineMap_apply_ring']
    ring
  rw [hline]
  by_cases h0 : C.overCoord (γ τ) = 0
  · simpa [h0] using V.not_isUnder_upper c 0
  · exact V.not_isUnder_of_onlyUnder
      (C.onlyUnder_over (hγ τ).1 (by simp [(hγ τ).2.2, ho2, hw]) h0)

/-- Along either half of the lower strand an arc function has the matching end value. -/
lemma arc_under (hM : V.IsArcFunction M) (hg : V.HasEndValues M g) (hp : p ∈ C.carrier)
    (hs : C.overCoord p = 0) (hw : C.underCoord p ≠ 0) :
    M (V.comp (c, false)) (V.time (c, false) + C.underCoord p) =
      if 0 < C.underCoord p then g (c, 2) else g (c, 0) := by
  obtain ⟨r, hr, hpt⟩ := C.exists_point
  obtain ⟨o, ho, ho1, ho2⟩ := hpt 0 0 (by simpa using hr) (by simpa using hr)
  obtain ⟨γ, hγ⟩ := C.joined p hp o ho
  -- all but the end of the way to the crossing avoids the lower visits
  have key : ∀ s ∈ Ioc (0 : ℝ) 1, M (V.comp (c, false)) (V.time (c, false) + C.underCoord p) =
      M (V.comp (c, false)) (V.time (c, false) + s * C.underCoord p) := by
    intro s hs'
    refine hM.eq_of_segment fun τ => ?_
    have hmem : (τ : ℝ) * (1 - s) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg τ.2.1 (by linarith [hs'.2]),
        mul_le_one₀ τ.2.2 (by linarith [hs'.2]) (by linarith [hs'.1])⟩
    have hb : C.underCoord (γ ⟨_, hmem⟩) = (1 - (τ : ℝ) * (1 - s)) * C.underCoord p := by
      rw [(hγ _).2.2, ho2, AffineMap.lineMap_apply_ring']
      ring
    have hne : C.underCoord (γ ⟨_, hmem⟩) ≠ 0 := by
      rw [hb]
      refine mul_ne_zero ?_ hw
      nlinarith [hs'.1, mul_le_mul_of_nonneg_right τ.2.2 (sub_nonneg.2 hs'.2)]
    have hline : AffineMap.lineMap (V.time (c, false) + C.underCoord p)
        (V.time (c, false) + s * C.underCoord p) (τ : ℝ) =
          V.time (c, false) + C.underCoord (γ ⟨_, hmem⟩) := by
      rw [hb, AffineMap.lineMap_apply_ring']
      ring
    rw [hline]
    exact V.not_isUnder_of_onlyUnder
      (C.onlyUnder_under (hγ _).1 (by simp [(hγ _).2.1, ho1, hs]) hne)
  have hlim : Tendsto (fun s : ℝ => V.time (c, false) + s * C.underCoord p) (𝓝[>] 0)
      (𝓝 (V.time (c, false))) := by
    have : Continuous fun s : ℝ => V.time (c, false) + s * C.underCoord p := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rcases lt_or_gt_of_ne hw with h | h
  · rw [if_neg h.not_gt]
    have ht : Tendsto (fun s : ℝ => V.time (c, false) + s * C.underCoord p) (𝓝[>] 0)
        (𝓝[<] V.time (c, false)) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => by
        simp only [mem_Iio]
        nlinarith⟩
    obtain ⟨s, h1, h2⟩ := ((ht.eventually (hg.before c)).and
      (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
    rw [key s h2, h1]
  · rw [if_pos h]
    have ht : Tendsto (fun s : ℝ => V.time (c, false) + s * C.underCoord p) (𝓝[>] 0)
        (𝓝[>] V.time (c, false)) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => by
        simp only [mem_Ioi]
        nlinarith⟩
    obtain ⟨s, h1, h2⟩ := ((ht.eventually (hg.after c)).and
      (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
    rw [key s h2, h1]

end CrossBox

variable (V) in
/-- The sets that cover the complement: the points seen from above, the boxes below a strand and
the boxes below a crossing. -/
abbrev ChartIndex : Type := Option ((Σ i, L.SimpleBox i) ⊕ Σ c, V.CrossBox c)

variable (V) in
/-- The set of a chart. -/
abbrev chartSet : V.ChartIndex → Set ↥L.complement
  | none => L.upperRegion
  | some (.inl S) => S.2.carrier
  | some (.inr C) => C.2.carrier

variable (V) in
lemma isOpen_chartSet : ∀ k, IsOpen (V.chartSet k)
  | none => L.isOpen_upperRegion
  | some (.inl S) => S.2.isOpen
  | some (.inr C) => C.2.isOpen

variable (V) in
lemma exists_mem_chartSet (p : ↥L.complement) : ∃ k, p ∈ V.chartSet k := by
  rcases V.trichotomy p with h | ⟨i, t, h⟩ | ⟨c, h⟩
  · exact ⟨none, h⟩
  · obtain ⟨S, hS, -⟩ := Link.exists_simpleBox V.generic h (O := univ) univ_mem
    exact ⟨some (.inl ⟨i, S⟩), hS⟩
  · obtain ⟨C, hC, -⟩ := V.exists_crossBox h (O := univ) univ_mem
    exact ⟨some (.inr ⟨c, C⟩), hC⟩

variable [Group G]

/-- The label of a point in a box below a crossing. -/
private def crossLabel (g : Fin D.numCrossings × Fin 4 → G) {c : Fin D.numCrossings}
    (C : V.CrossBox c) (r : ↥L.complement) : G :=
  (if 0 < C.underCoord r then (if D.isPositive c then g (c, 1) else (g (c, 1))⁻¹) else 1) *
    (if 0 < C.overCoord r then (if D.isPositive c then (g (c, 0))⁻¹ else g (c, 0)) else 1)

/-- The label of a point in a box below a single strand with value `x`. -/
private def sideLabel (x : G) {i : Fin L.numComponents} (S : L.SimpleBox i)
    (r : ↥L.complement) : G :=
  if 0 < S.side r then x else 1

private lemma eventually_sign_eq {R : Set ↥L.complement} {g : ↥L.complement → ℝ}
    {O : Set ↥L.complement} (hO : IsOpen O) (hg : ContinuousOn g O) {p : ↥L.complement}
    (hp : p ∈ O) (h0 : g p ≠ 0) : ∀ᶠ r in 𝓝[R] p, (0 < g r ↔ 0 < g p) := by
  refine nhdsWithin_le_nhds ?_
  have hc := hg.continuousAt (hO.mem_nhds hp)
  rcases lt_or_gt_of_ne h0 with h | h
  · filter_upwards [hc.eventually (eventually_lt_nhds h)] with r hr
    exact iff_of_false hr.not_gt h.not_gt
  · filter_upwards [hc.eventually (eventually_gt_nhds h)] with r hr
    exact iff_of_true hr h

/-- Near a point with a single strand over it the label of a box is, up to a constant on the
right, that of a box of the strand. -/
private lemma eventually_crossLabel (hM : V.IsArcFunction M) (hg : V.HasEndValues M g)
    (hl : D.IsWirtingerLabelling g) {i : Fin L.numComponents} {p : ↥L.complement}
    {S : L.SimpleBox i} (hpS : p ∈ S.carrier) (hs : S.side p = 0) {c : Fin D.numCrossings}
    (C : V.CrossBox c) (hp : p ∈ C.carrier) :
    ∃ k, ∀ᶠ r in 𝓝[L.upperRegion] p,
      crossLabel g C r = sideLabel (M i (S.param p)) S r * k := by
  have honly := S.onlyUnder hpS hs
  have hnot : ¬ (C.overCoord p = 0 ∧ C.underCoord p = 0) := fun ⟨h1, h2⟩ =>
    V.not_isUnder_of_onlyUnder honly (by
      obtain ⟨-, m, hm⟩ := honly.2 _ _ (C.isBelow hp h1 h2)
      obtain ⟨hi, -⟩ := honly.2 _ _ (C.isBelow hp h1 h2)
      exact ⟨c, -m, hi, by push_cast; linarith⟩)
  rcases (C.overlies_iff p hp i (S.param p)).1 honly.1 with ⟨hw, rfl, k, hk⟩ | ⟨hs0, rfl, k, hk⟩
  · -- on the upper strand, off the crossing
    have hs0 : C.overCoord p ≠ 0 := fun h => hnot ⟨h, hw⟩
    have hx : M (V.comp (c, true)) (S.param p) = g (c, 1) := by
      rw [hk, hM.add_int, C.arc_over hM hg hp hw]
    have hside := S.eventually_side_mul_pos V.generic hpS hs (ε₀ := D.realSign c)
      (C.isOpen.mem_nhds hp) C.continuousOn_underCoord
      (fun r hr hR => ((C.mem_upperRegion_iff hr).1 hR).2) (by
        have hpush : ∀ v, L.push (V.comp (c, true)) (S.param p) v p.1 =
            L.push (V.comp (c, true)) (V.time (c, true) + C.overCoord p) v p.1 := fun v => by
          simp only [Link.push, hk, Link.deriv_shadow_add_int]
        filter_upwards [C.push_over p hp hw] with v hv
        simp only [hpush]
        intro h hmem hv0
        linarith [hv h hmem hv0])
    simp only [hx, crossLabel, sideLabel]
    set K := if 0 < C.overCoord p then (if D.isPositive c then (g (c, 0))⁻¹ else g (c, 0)) else 1
    refine ⟨(if D.isPositive c then 1 else (g (c, 1))⁻¹) * K, ?_⟩
    filter_upwards [hside, eventually_sign_eq C.isOpen C.continuousOn_overCoord hp hs0]
      with r hr hr'
    simp only [hr']
    by_cases hpos : D.isPositive c = true
    · simp only [realSign, if_pos hpos] at hr ⊢
      rw [one_mul] at hr ⊢
      simp only [K, if_pos hpos, if_congr (pos_iff_pos_of_mul_pos hr) rfl rfl]
    · simp only [realSign, if_neg hpos] at hr ⊢
      rw [← mul_assoc]
      simp only [K, if_neg hpos]
      congr 1
      by_cases hS : 0 < S.side r
      · rw [if_neg (show ¬ 0 < C.underCoord r by intro h; nlinarith), if_pos hS, mul_inv_cancel]
      · rw [if_pos (show 0 < C.underCoord r by nlinarith), if_neg hS, one_mul]
  · -- on the lower strand, off the crossing
    have hw : C.underCoord p ≠ 0 := fun h => hnot ⟨hs0, h⟩
    have hy : M (V.comp (c, false)) (S.param p) =
        if 0 < C.underCoord p then g (c, 2) else g (c, 0) := by
      rw [hk, hM.add_int, C.arc_under hM hg hp hs0 hw]
    have hside := S.eventually_side_mul_pos V.generic hpS hs (ε₀ := -D.realSign c)
      (C.isOpen.mem_nhds hp) C.continuousOn_overCoord
      (fun r hr hR => ((C.mem_upperRegion_iff hr).1 hR).1) (by
        have hpush : ∀ v, L.push (V.comp (c, false)) (S.param p) v p.1 =
            L.push (V.comp (c, false)) (V.time (c, false) + C.underCoord p) v p.1 := fun v => by
          simp only [Link.push, hk, Link.deriv_shadow_add_int]
        filter_upwards [C.push_under p hp hs0] with v hv
        simp only [hpush]
        intro h hmem hv0
        linarith [hv h hmem hv0])
    simp only [hy, crossLabel, sideLabel]
    set P := if 0 < C.underCoord p then (if D.isPositive c then g (c, 1) else (g (c, 1))⁻¹) else 1
    refine ⟨if D.isPositive c then P * (g (c, 0))⁻¹ else P, ?_⟩
    filter_upwards [hside, eventually_sign_eq C.isOpen C.continuousOn_underCoord hp hw]
      with r hr hr'
    simp only [hr']
    by_cases hpos : D.isPositive c = true
    · simp only [realSign, if_pos hpos] at hr
      simp only [if_pos hpos]
      have hP : P = if 0 < C.underCoord p then g (c, 1) else 1 := by simp [P, hpos]
      by_cases hS : 0 < S.side r
      · rw [if_neg (show ¬ 0 < C.overCoord r by intro h; nlinarith), if_pos hS, hP, mul_one]
        split_ifs with h
        · rw [hl.lower c, if_pos hpos]; group
        · group
      · rw [if_pos (show 0 < C.overCoord r by nlinarith), if_neg hS, one_mul, hP]
    · simp only [realSign, if_neg hpos] at hr
      simp only [if_neg hpos]
      have hP : P = if 0 < C.underCoord p then (g (c, 1))⁻¹ else 1 := by simp [P, hpos]
      by_cases hS : 0 < S.side r
      · rw [if_pos (show 0 < C.overCoord r by nlinarith), if_pos hS, hP]
        split_ifs with h
        · rw [hl.lower c, if_neg hpos]; group
        · group
      · rw [if_neg (show ¬ 0 < C.overCoord r by intro h; nlinarith), if_neg hS, one_mul, mul_one,
          hP]

variable (V)

/-- A labelling of the arcs that obeys the Wirtinger relations gives a homomorphism of the
fundamental group that takes a loop under a strand from right to left to the value there. -/
theorem exists_hom_of_isWirtingerLabelling (hM : V.IsArcFunction M) (hg : V.HasEndValues M g)
    (hl : D.IsWirtingerLabelling g) {x₀ : ↥L.complement} (hx₀ : x₀ ∈ L.upperRegion) :
    ∃ ψ : FundamentalGroup ↥L.complement x₀ →* G,
      ∀ i (S : L.SimpleBox i) p a b γ, p ∈ S.carrier → S.side p = 0 → S.side a < 0 →
        0 < S.side b → IsEdgeLoop L.upperRegion S.carrier a b γ → ψ γ = M i (S.param p) := by
  classical
  have : LocallyPathConnectedSpace ↥L.complement :=
    L.isCompact_image.isClosed.isOpen_compl.locallyPathConnectedSpace
  let f : V.ChartIndex → ↥L.complement → G := fun k => match k with
    | none => fun _ => 1
    | some (.inl S) => sideLabel (M S.1 (S.2.param S.2.exists_center.choose)) S.2
    | some (.inr C) => crossLabel g C.2
  have hcentre : ∀ i (S : L.SimpleBox i) p, p ∈ S.carrier → S.side p = 0 →
      M i (S.param S.exists_center.choose) = M i (S.param p) := fun i S p hp hs =>
    hM.eq_on_simpleBox S S.exists_center.choose_spec.1 S.exists_center.choose_spec.2 hp hs
  -- each label is constant near a point seen from above
  have hfree : ∀ k p, p ∈ V.chartSet k → p ∈ L.upperRegion →
      ∀ᶠ r in 𝓝[L.upperRegion] p, f k r = f k p := by
    rintro (_ | S | C) p hp hR
    · exact Eventually.of_forall fun r => rfl
    · filter_upwards [eventually_sign_eq S.2.isOpen S.2.continuousOn_side hp
        ((S.2.mem_upperRegion_iff hp).1 hR)] with r hr
      exact if_congr hr rfl rfl
    · obtain ⟨h1, h2⟩ := (C.2.mem_upperRegion_iff hp).1 hR
      filter_upwards [eventually_sign_eq C.2.isOpen C.2.continuousOn_overCoord hp h1,
        eventually_sign_eq C.2.isOpen C.2.continuousOn_underCoord hp h2] with r hr hr'
      show crossLabel g C.2 r = crossLabel g C.2 p
      simp only [crossLabel, hr, hr']
  -- near a point below a single strand each label differs by a constant from that of the strand
  have hhalf : ∀ i (S₀ : L.SimpleBox i) p, p ∈ S₀.carrier → S₀.side p = 0 → ∀ k, p ∈ V.chartSet k →
      ∃ c, ∀ᶠ r in 𝓝[L.upperRegion] p, f k r = sideLabel (M i (S₀.param p)) S₀ r * c := by
    rintro i S₀ p hp₀ hs₀ (_ | S | C) hp
    · exact absurd (S₀.mem_upperRegion_iff hp₀ |>.1 hp) (not_not.2 hs₀)
    · obtain ⟨hs, hi, m, hm⟩ :=
        (S.2.overlies_iff p hp i (S₀.param p)).1 (S₀.onlyUnder hp₀ hs₀).1
      obtain ⟨j, S⟩ := S
      obtain rfl : i = j := hi
      refine ⟨1, ?_⟩
      filter_upwards [S₀.eventually_mul_pos V.generic S hp₀ hp hs₀] with r hr
      show sideLabel (M i (S.param S.exists_center.choose)) S r = _
      rw [hcentre i S p hp hs, mul_one, sideLabel, sideLabel, hm, hM.add_int]
      exact if_congr (pos_iff_pos_of_mul_pos hr).symm rfl rfl
    · exact eventually_crossLabel hM hg hl hp₀ hs₀ C.2 hp
  have hf : ∀ k l, ∀ p ∈ V.chartSet k ∩ V.chartSet l,
      ∃ c, ∀ᶠ r in 𝓝[L.upperRegion] p, (f k r)⁻¹ * f l r = c := by
    intro k l p hp
    rcases V.trichotomy p with hR | ⟨i, t, h⟩ | ⟨c, hc⟩
    · refine ⟨(f k p)⁻¹ * f l p, ?_⟩
      filter_upwards [hfree k p hp.1 hR, hfree l p hp.2 hR] with r h1 h2
      rw [h1, h2]
    · obtain ⟨S₀, hp₀, -, -, hs₀⟩ := Link.exists_simpleBox V.generic h (O := univ) univ_mem
      obtain ⟨a, ha⟩ := hhalf i S₀ p hp₀ hs₀ k hp.1
      obtain ⟨b, hb⟩ := hhalf i S₀ p hp₀ hs₀ l hp.2
      refine ⟨a⁻¹ * b, ?_⟩
      filter_upwards [ha, hb] with r h1 h2
      rw [h1, h2]
      group
    · -- only boxes of the same crossing hold a point below it
      have hC : ∀ m, p ∈ V.chartSet m → ∃ C : V.CrossBox c, m = some (.inr ⟨c, C⟩) := by
        rintro (_ | ⟨i, S⟩ | ⟨d, C⟩) hm
        · exact absurd hc (hm _ _)
        · obtain ⟨hs, hi, k₁, hk₁⟩ := (S.overlies_iff p hm _ _).1 hc
          exact absurd ⟨c, -k₁, hi, by push_cast; linarith⟩
            (V.not_isUnder_of_onlyUnder (S.onlyUnder hm hs))
        · have hb : V.IsBelow d p.1 := by
            rcases (C.overlies_iff p hm _ _).1 (hc.overlies (V := V) true) with
              ⟨hw, h1, k₁, hk₁⟩ | ⟨hs, h1, k₁, hk₁⟩ <;>
            rcases (C.overlies_iff p hm _ _).1 hc with ⟨hw', h2, k₂, hk₂⟩ | ⟨hs', h2, k₂, hk₂⟩
            · have := (V.eq_of_time_eq (x := (c, true)) (y := (c, false)) (k := -k₁) (k' := -k₂)
                (h1.trans h2.symm) (by push_cast; linarith)).1
              simp at this
            · exact C.isBelow hm hs' hw
            · exact C.isBelow hm hs hw'
            · have := (V.eq_of_time_eq (x := (c, true)) (y := (c, false)) (k := -k₁) (k' := -k₂)
                (h1.trans h2.symm) (by push_cast; linarith)).1
              simp at this
          obtain rfl : d = c := V.fst_eq_of_shadow_eq (x := (d, false)) (y := (c, false))
            (hb.1.trans hc.1.symm)
          exact ⟨C, rfl⟩
      obtain ⟨C, rfl⟩ := hC k hp.1
      obtain ⟨C', rfl⟩ := hC l hp.2
      refine ⟨1, ?_⟩
      filter_upwards [nhdsWithin_le_nhds ((C.isOpen.inter C'.isOpen).mem_nhds hp)] with r hr
      obtain ⟨e1, e2⟩ := CrossBox.coord_congr V C C' hr.1 hr.2
      show (crossLabel g C r)⁻¹ * crossLabel g C' r = 1
      rw [crossLabel, crossLabel, e1, e2, inv_mul_cancel]
  obtain ⟨ψ, hψ⟩ := exists_hom_of_cut V.isOpen_chartSet V.exists_mem_chartSet
    L.isPathConnected_upperRegion L.dense_upperRegion none rfl f (fun _ => rfl) hf hx₀
  refine ⟨ψ, fun i S p a b γ hp hs ha hb hγ => ?_⟩
  rw [hψ (some (.inl ⟨i, S⟩)) a b γ hγ]
  show sideLabel (M i (S.param S.exists_center.choose)) S b *
    (sideLabel (M i (S.param S.exists_center.choose)) S a)⁻¹ = _
  rw [sideLabel, sideLabel, if_pos hb, if_neg ha.not_gt, inv_one, mul_one, hcentre i S p hp hs]

end Canon.LinkDiagram.Visits
