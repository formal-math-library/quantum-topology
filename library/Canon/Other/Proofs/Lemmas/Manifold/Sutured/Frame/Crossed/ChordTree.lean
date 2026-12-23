import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.ArcSides
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.OuterParts

/-!
# Trees of pieces of a disc beyond an arc

The closure of a piece of a disc off the sheet is a disc, inside which any two of its points are
joined. If no piece beyond an arc is one sided, each sees from the side missing at the crossing by
which it is entered either the edge or a further arc, beyond which there are fewer arcs. The
segments through these pieces make a set that is two sided relative to the first crossing.

## Main results

* `Canon.Sutured.Frame.IsTransversal.exists_disc_closure_component`
* `Canon.Sutured.Frame.IsTransversal.exists_isTwoSided_beyond`,
  `Canon.Sutured.Frame.IsTransversal.exists_edge_against_beyond`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ}

private theorem mul_pos_trans {a b c : ℝ} (h : 0 < a * b) (h' : 0 < b * c) : 0 < a * c := by
  nlinarith [mul_pos h h', mul_self_nonneg b]

/-- A component of a part of the discs in a disc is a component of the part of that disc. -/
private theorem connectedComponentIn_inter_eq {D : Set N} (hD : D ∈ F.discs) {S : Set N} {z : N}
    (hz : z ∈ D ∩ S) :
    connectedComponentIn (discSet P F.core F.disc ∩ S) z = connectedComponentIn (D ∩ S) z := by
  have hzd : z ∈ discSet P F.core F.disc ∩ S := ⟨F.subset_discSet hD hz.1, hz.2⟩
  refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hzd) fun y hy => ⟨?_, (connectedComponentIn_subset _ _ hy).2⟩)
    (connectedComponentIn_mono _ (inter_subset_inter_left _ (F.subset_discSet hD)))
  rw [← F.eq_of_mem_discs hD hz.1]
  exact connectedComponentIn_mono _ inter_subset_left hy

namespace IsTransversal

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]

/-- The closure of a piece of a disc off the sheet is a disc, the open disc in the piece. -/
theorem exists_disc_closure_component (hF : F.IsTransversal φ) (hφ : P.IsSheet φ) {z : N}
    (hz : z ∈ discSet P F.core F.disc \ φ ⁻¹' {1}) :
    ∃ q : ℂ → N, IsDiscMap q ∧
      q '' closedBall 0 1 = closure (connectedComponentIn (discSet P F.core F.disc \ φ ⁻¹' {1}) z) ∧
      q '' ball 0 1 ⊆ connectedComponentIn (discSet P F.core F.disc \ φ ⁻¹' {1}) z := by
  set D := connectedComponentIn (discSet P F.core F.disc) z
  have hD : D ∈ F.discs := mem_image_of_mem _ hz.1
  have hzD : z ∈ D \ φ ⁻¹' {1} := ⟨mem_connectedComponentIn hz.1, hz.2⟩
  simp only [sdiff_eq] at hzD ⊢
  rw [connectedComponentIn_inter_eq hD hzD]
  set Y := connectedComponentIn (D ∩ (φ ⁻¹' {1})ᶜ) z
  obtain ⟨g, hg, hgD, hrim⟩ := exists_param_rim hD
  obtain ⟨κ, _, c, hc, hcd, hcov⟩ := exists_crosscuts hφ hF hD hg hgD hrim
  set B := closedBall (0 : ℂ) 1
  set cuts := ⋃ k, c k '' Icc 0 1
  have hcut : ∀ w ∈ B, (φ (g w) = 1 ↔ w ∈ cuts) := fun w hw =>
    (hcov w (mem_closedBall_zero_iff.1 hw)).trans mem_iUnion.symm
  have hcutc : IsClosed cuts := isClosed_iUnion_of_finite fun k =>
    (isCompact_Icc.image_of_continuousOn (hc k).continuousOn).isClosed
  set inv := invFunOn g B
  have hinv : ∀ y ∈ D, inv y ∈ B := fun y hy => invFunOn_mem (hgD.symm.subset hy)
  have hginv : ∀ y ∈ D, g (inv y) = y := fun y hy => invFunOn_eq (hgD.symm.subset hy)
  set K := connectedComponentIn (B \ cuts) (inv z)
  have hw₀ : inv z ∈ B \ cuts := ⟨hinv z hzD.1, fun h => hzD.2
    ((hginv z hzD.1) ▸ (hcut _ (hinv z hzD.1)).2 h)⟩
  have hKB : K ⊆ B \ cuts := connectedComponentIn_subset _ _
  have hYK : g '' K = Y := by
    refine Subset.antisymm ?_ fun y hy =>
      ⟨inv y, ?_, hginv y (connectedComponentIn_subset _ _ hy).1⟩
    · refine (isPreconnected_connectedComponentIn.image g
        (hg.continuousOn.mono (hKB.trans sdiff_subset))).subset_connectedComponentIn
          ⟨inv z, mem_connectedComponentIn hw₀, hginv z hzD.1⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨hgD ▸ mem_image_of_mem g (hKB hw).1, fun h => (hKB hw).2 ((hcut w (hKB hw).1).1 h)⟩
    · refine (isPreconnected_connectedComponentIn.image inv ((continuousOn_invFunOn
        (isCompact_closedBall _ _) hg.continuousOn hg.injOn).mono fun v hv =>
          hgD.symm.subset (connectedComponentIn_subset _ _ hv).1)).subset_connectedComponentIn
        (mem_image_of_mem inv (mem_connectedComponentIn hzD)) ?_ (mem_image_of_mem inv hy)
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨hvD, hv1⟩ := connectedComponentIn_subset _ _ hv
      exact ⟨hinv v hvD, fun h => hv1 (hginv v hvD ▸ (hcut _ (hinv v hvD)).2 h)⟩
  -- a point of the open disc in the piece
  obtain ⟨r, hr, hrc⟩ := Metric.isOpen_iff.1 hcutc.isOpen_compl _ hw₀.2
  obtain ⟨w, hwr, hw⟩ := mem_closure_iff_nhds.1
    ((closure_ball (0 : ℂ) one_ne_zero).symm ▸ hw₀.1 : inv z ∈ closure (ball (0 : ℂ) 1)) _
    (ball_mem_nhds _ hr)
  have hwK : w ∈ K := (((convex_closedBall (0 : ℂ) 1).inter
    (convex_ball (inv z) r)).isPreconnected.subset_connectedComponentIn (F := B \ cuts)
      ⟨hw₀.1, mem_ball_self hr⟩ fun v hv => ⟨hv.1, hrc hv.2⟩)
      (show w ∈ B ∩ ball (inv z) r from ⟨ball_subset_closedBall hw, hwr⟩)
  obtain ⟨J, O', -, ⟨f, hf, hfc, hfi⟩, hcover, -, hOC, -, hdisc, -⟩ :=
    exists_chord_parts hc hcd hw fun k hk => hrc hwr (mem_iUnion.2 ⟨k, hk⟩)
  set C := connectedComponentIn (ball (0 : ℂ) 1 \ cuts) w
  have hCK : C ⊆ K := by
    rw [show K = connectedComponentIn (B \ cuts) w from connectedComponentIn_eq hwK]
    exact connectedComponentIn_mono _ (sdiff_subset_sdiff_left ball_subset_closedBall)
  have hKC : K ⊆ closure C := by
    have hOcl : IsClosed (⋃ i ∈ J, O' i) := J.finite_toSet.isClosed_biUnion fun i hi => by
      obtain ⟨h, hh, hhc, -⟩ := hdisc i hi
      exact hhc ▸ hh.isCompact_image.isClosed
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
      isClosed_closure hOcl (hKB.trans (sdiff_subset.trans hcover.subset)) ?_).resolve_right
      fun hsub => ?_
    · refine eq_empty_of_forall_notMem fun v ⟨hv, hvC, hvO⟩ => ?_
      obtain ⟨i, hi, hvi⟩ := mem_iUnion₂.1 hvO
      exact (hKB hv).2 (mem_iUnion.2 ⟨i, (hOC i hi).subset ⟨hvi, hvC⟩⟩)
    · obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 (hsub hwK)
      exact hrc hwr (mem_iUnion.2 ⟨i, (hOC i hi).subset
        ⟨hwi, subset_closure (mem_connectedComponentIn ⟨hw, hrc hwr⟩)⟩⟩)
  have hKc : closure K = closure C :=
    (closure_minimal hKC isClosed_closure).antisymm (closure_mono hCK)
  have hCb : closure C ⊆ B := hKc ▸ closure_minimal (hKB.trans sdiff_subset) isClosed_closedBall
  refine ⟨g ∘ f, hg.comp hf fun u hu => hCb (hfc.subset (mem_image_of_mem f hu)), ?_, ?_⟩
  · rw [image_comp, hfc, ← hYK]
    refine Subset.antisymm ?_ (closure_minimal (image_mono hKC)
      (((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure hCb
        ).image_of_continuousOn (hg.continuousOn.mono hCb)).isClosed)
    rw [← hKc]
    exact (hg.continuousOn.mono (hKc ▸ hCb)).image_closure
  · rw [image_comp, hfi, ← hYK]
    exact image_mono hCK

/-- Two points of the closure of a piece are joined through it. -/
private theorem exists_joining (hF : F.IsTransversal φ) (hφ : P.IsSheet φ) {z : N}
    (hz : z ∈ discSet P F.core F.disc \ φ ⁻¹' {1}) {a b : N}
    (ha : a ∈ closure (connectedComponentIn (discSet P F.core F.disc \ φ ⁻¹' {1}) z))
    (hb : b ∈ closure (connectedComponentIn (discSet P F.core F.disc \ φ ⁻¹' {1}) z))
    (hab : a ≠ b) :
    ∃ M, IsPreconnected M ∧ M ⊆ connectedComponentIn (discSet P F.core F.disc \ φ ⁻¹' {1}) z ∧
      a ∈ closure M ∧ b ∈ closure M ∧ IsCompact (insert a (insert b M)) := by
  obtain ⟨q, hq, hqc, hqi⟩ := hF.exists_disc_closure_component hφ hz
  obtain ⟨u, hu, rfl⟩ := hqc.symm.subset ha
  obtain ⟨v, hv, rfl⟩ := hqc.symm.subset hb
  have hsb : segment ℝ u v ⊆ closedBall 0 1 := (convex_closedBall (0 : ℂ) 1).segment_subset hu hv
  have hob : openSegment ℝ u v ⊆ ball 0 1 :=
    openSegment_subset_ball_of_ne hu hv fun h => hab (congrArg q h)
  have hcl : ∀ w ∈ segment ℝ u v, q w ∈ closure (q '' openSegment ℝ u v) := fun w hw =>
    ((hq.continuousOn w (hsb hw)).mono (hob.trans ball_subset_closedBall)).mem_closure_image
      (segment_subset_closure_openSegment hw)
  refine ⟨q '' openSegment ℝ u v, (convex_openSegment u v).isPreconnected.image q
      (hq.continuousOn.mono (hob.trans ball_subset_closedBall)),
    (image_mono hob).trans hqi, hcl u (left_mem_segment ℝ u v), hcl v (right_mem_segment ℝ u v), ?_⟩
  rw [← image_insert_eq, ← image_insert_eq, insert_endpoints_openSegment]
  refine (IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) ?_ hsb).image_of_continuousOn
    (hq.continuousOn.mono hsb)
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

omit [SigmaCompactSpace N] in
/-- The components of a disc less an arc are told apart by the sign of a function with the germ of
`Im φ` along the arc. -/
private theorem exists_side_eq (hF : F.IsTransversal φ) (hφ : P.IsSheet φ) {a : N}
    (ha : a ∈ discSet P F.core F.disc) (h1 : φ a = 1) :
    let D := connectedComponentIn (discSet P F.core F.disc) a
    let A := connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) a
    ∃ H : N → ℝ, (∀ p ∈ A, ∀ᶠ w in 𝓝 p, w ∈ D → H w = (φ w).im) ∧
      (∀ w ∈ D, H w = 0 ↔ w ∈ A) ∧
      ∀ u ∈ D \ A, connectedComponentIn (discSet P F.core F.disc \ A) u =
        {w | w ∈ D ∧ 0 < H u * H w} := by
  intro D A
  have hD : D ∈ F.discs := mem_image_of_mem _ ha
  have haD : a ∈ D ∩ φ ⁻¹' {1} := ⟨mem_connectedComponentIn ha, h1⟩
  have hA : A = connectedComponentIn (D ∩ φ ⁻¹' {1}) a := connectedComponentIn_inter_eq hD haD
  obtain ⟨H, hH, hzero, hgerm, hpre⟩ := hF.exists_sideFun hφ hD haD
  rw [← hA] at hzero hgerm
  refine ⟨H, fun p hp => eventually_nhdsWithin_iff.1 (hgerm p hp), hzero, fun u hu => ?_⟩
  have hHu : H u ≠ 0 := fun h => hu.2 ((hzero u hu.1).1 h)
  have hsub : connectedComponentIn (discSet P F.core F.disc \ A) u ⊆ D \ A := fun w hw =>
    ⟨F.eq_of_mem_discs hD hu.1 ▸ connectedComponentIn_mono _ sdiff_subset hw,
      (connectedComponentIn_subset _ _ hw).2⟩
  refine Subset.antisymm (fun w hw => ⟨(hsub hw).1, ?_⟩) ((hpre (H u) hHu
    ).subset_connectedComponentIn ⟨hu.1, mul_self_pos.2 hHu⟩ fun w hw =>
      ⟨F.subset_discSet hD hw.1, fun h => by simp [(hzero w hw.1).2 h] at hw⟩)
  by_contra hle
  obtain ⟨q, hq, hq0⟩ := isPreconnected_connectedComponentIn.intermediate_value hw
    (mem_connectedComponentIn
      (show u ∈ discSet P F.core F.disc \ A from ⟨F.subset_discSet hD hu.1, hu.2⟩))
    ((continuousOn_const (c := H u)).mul (hH.mono (hsub.trans sdiff_subset)))
    ⟨not_lt.1 hle, mul_self_nonneg _⟩
  exact (hsub hq).2 ((hzero q (hsub hq).1).1 ((mul_eq_zero.1 hq0).resolve_left hHu))

/-- Beyond an arc where no piece is one sided, a two sided set runs up to the arc, and the edge
is seen with the sign that is missing next to the arc. -/
private theorem exists_beyond (hF : F.IsTransversal φ) (hφ : P.IsSheet φ) {a x : N}
    (ha : a ∈ discSet P F.core F.disc) (h1 : φ a = 1) (h0 : 0 < P.height a)
    (hax : a ∈ closure (connectedComponentIn (discSet P F.core F.disc \
      connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) a) x))
    (hsee : ∀ w ∈ connectedComponentIn (discSet P F.core F.disc \
        connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) a) x,
      φ w ≠ 1 → ∀ τ : ℝ, τ ≠ 0 →
        P.IsSeenAgainst φ (connectedComponentIn (discSet P F.core F.disc \ φ ⁻¹' {1}) w) τ) :
    (∃ V, a ∈ V ∧ P.IsTwoSided φ {a} V ∧
      V ⊆ insert a (connectedComponentIn (discSet P F.core F.disc \
        connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) a) x) ∧
      ∃ᶠ w in 𝓝 a, w ∈ V ∧ φ w ≠ 1) ∧
    ∀ κ : ℝ, (∀ᶠ y in 𝓝 a, y ∈ connectedComponentIn (discSet P F.core F.disc \
        connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) a) x → κ * (φ y).im < 0) →
      ∃ u ∈ connectedComponentIn (discSet P F.core F.disc \
        connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) a) x,
        P.height u = 0 ∧ κ * P.sign u ≤ 0 := by
  set Ds := discSet P F.core F.disc
  set Z := Ds ∩ φ ⁻¹' {1}
  induction hn : ({C ∈ connectedComponentIn Z '' Z | C ⊆ connectedComponentIn
      (Ds \ connectedComponentIn Z a) x}).ncard using Nat.strong_induction_on generalizing a x with
  | _ n ih =>
  subst hn
  set D := connectedComponentIn Ds a
  set A := connectedComponentIn Z a
  set X := connectedComponentIn (Ds \ A) x
  have hD : D ∈ F.discs := mem_image_of_mem _ ha
  have haD : a ∈ D := mem_connectedComponentIn ha
  have haA : a ∈ A := mem_connectedComponentIn ⟨ha, h1⟩
  obtain ⟨H, hgerm, hzero, hside⟩ := exists_side_eq hF hφ ha h1
  have hxU : x ∈ Ds \ A := by
    by_contra h
    simp [X, connectedComponentIn_eq_empty h] at hax
  have hxD : x ∈ D \ A := by
    have hD' : connectedComponentIn Ds x ∈ F.discs := mem_image_of_mem _ hxU.1
    have : a ∈ connectedComponentIn Ds x :=
      closure_minimal (connectedComponentIn_mono _ sdiff_subset)
        (F.isCompact_of_mem_discs hD').isClosed hax
    exact ⟨by rw [show D = _ from F.eq_of_mem_discs hD' this]; exact mem_connectedComponentIn hxU.1,
      hxU.2⟩
  set s := H x
  have hs : s ≠ 0 := fun h => hxD.2 ((hzero x hxD.1).1 h)
  have hXs : X = {w | w ∈ D ∧ 0 < s * H w} := hside x hxD
  have hnear : ∀ᶠ w in 𝓝 a, w ∈ X → 0 < s * (φ w).im := by
    filter_upwards [hgerm a haA] with w hw hwX
    rw [hXs] at hwX
    exact hw hwX.1 ▸ hwX.2
  obtain ⟨S, hS, hSsub, hSev, hfr⟩ := F.exists_preconnected_side hφ hD hF.off_cores
    (fun y hy => hF.transverse y (F.subset_discSet hD hy))
    (fun y hy => hF.transverse_edge y (F.subset_discSet hD hy)) haD h1 hs
  have hSoff : S ⊆ Ds \ φ ⁻¹' {1} := fun w hw => ⟨F.subset_discSet hD (hSsub hw).1, fun h => by
    have := (hSsub hw).2
    simp [show φ w = 1 from h] at this⟩
  obtain ⟨w₁, ⟨hw₁D, hw₁s⟩, hw₁g, hw₁S⟩ := (hfr.and_eventually ((hgerm a haA).and hSev)).exists
  replace hw₁S := hw₁S hw₁D hw₁s
  have hw₁X : w₁ ∈ X := hXs.symm.subset ⟨hw₁D, by rwa [hw₁g hw₁D]⟩
  set Y := connectedComponentIn (Ds \ φ ⁻¹' {1}) w₁
  have hYoff : Y ⊆ Ds \ φ ⁻¹' {1} := connectedComponentIn_subset _ _
  have hYA : Y ⊆ Ds \ A := fun w hw =>
    ⟨(hYoff hw).1, fun h => (hYoff hw).2 (connectedComponentIn_subset _ _ h).2⟩
  have hw₁Y : w₁ ∈ Y := mem_connectedComponentIn (hSoff hw₁S)
  have hYX : Y ⊆ X := (isPreconnected_connectedComponentIn.subset_connectedComponentIn hw₁Y hYA
    ).trans (connectedComponentIn_eq hw₁X).ge
  have haY : a ∈ closure Y := mem_closure_iff_frequently.2 <|
    (hfr.and_eventually hSev).mono fun w hw =>
      hS.subset_connectedComponentIn hw₁S hSoff (hw.2 hw.1.1 hw.1.2)
  -- the side the arc is entered from
  have hκ : ∀ κ : ℝ, (∀ᶠ y in 𝓝 a, y ∈ X → κ * (φ y).im < 0) → 0 < -κ * s := fun κ h => by
    obtain ⟨w, hwY, hwg, hwκ⟩ := ((mem_closure_iff_frequently.1 haY).and_eventually
      (hnear.and h)).exists
    have hwX := hYX hwY
    rw [mul_comm (-κ)]
    refine mul_pos_trans (b := (φ w).im) (hwg hwX) ?_
    nlinarith [hwκ hwX]
  -- the crossing gives one sign of the piece entered
  have hseeA : ∀ {M C : Set N}, a ∈ closure M → M ⊆ X → M ⊆ C → ∀ τ : ℝ, 0 < τ * s →
      ∃ᶠ u in 𝓝 a, u ∈ C ∧ 0 ≤ τ * (φ u).im := fun {M C} hM hMX hMC τ hτ =>
    ((mem_closure_iff_frequently.1 hM).and_eventually hnear).mono fun u hu =>
      ⟨hMC hu.1, (mul_pos_trans hτ (hu.2 (hMX hu.1))).le⟩
  have hneg : ∀ {τ : ℝ}, τ ≠ 0 → ¬ 0 < τ * s → 0 < τ * -s := fun hτ h => by
    rw [mul_neg, neg_pos]
    exact (not_lt.1 h).lt_of_ne (mul_ne_zero hτ hs)
  rcases hsee w₁ hw₁X (hYoff hw₁Y).2 (-s) (neg_ne_zero.2 hs) with
    ⟨u, hu, hu0, hus⟩ | ⟨p, hp, hp1, hp0, hpfr⟩
  · -- the edge gives the other
    have hua : u ≠ a := fun h => (hYoff hu).2 (h ▸ h1)
    obtain ⟨M, hM, hMY, haM, huM, hcpt⟩ :=
      hF.exists_joining hφ (hSoff hw₁S) haY (subset_closure hu) hua.symm
    have hMu : IsPreconnected (insert u M) :=
      hM.subset_closure (subset_insert _ _) (insert_subset huM subset_closure)
    have hMu1 : insert u M ⊆ Y := insert_subset hu hMY
    have hVX : insert a (insert u M) ⊆ insert a X := insert_subset_insert (hMu1.trans hYX)
    refine ⟨⟨_, mem_insert a _, ⟨hcpt, hM.subset_closure
        ((subset_insert _ _).trans (subset_insert _ _))
        (insert_subset haM (insert_subset huM subset_closure)),
      fun z hz hz1 => ?_, fun w hw hw1 τ hτ => ?_⟩, hVX,
      (mem_closure_iff_frequently.1 haM).mono fun v hv => ⟨.inr (.inr hv), (hYoff (hMY hv)).2⟩⟩,
      fun κ hside => ⟨u, hYX hu, hu0, ?_⟩⟩
    · obtain rfl : z = a := hz.resolve_right fun h => (hYoff (hMu1 h)).2 hz1
      exact ⟨h0, .inl rfl⟩
    · have hsub : insert u M ⊆ connectedComponentIn (insert a (insert u M) \ φ ⁻¹' {1}) w :=
        hMu.subset_connectedComponentIn (hw.resolve_left fun h => hw1 (h ▸ h1))
          fun v hv => ⟨.inr hv, (hYoff (hMu1 hv)).2⟩
      by_cases hτs : 0 < τ * s
      · exact .inr ⟨a, .inl rfl, h1, hseeA haM (hMY.trans hYX)
          ((subset_insert u M).trans hsub) τ hτs⟩
      · refine .inl ⟨u, hsub (mem_insert u M), hu0, ?_⟩
        by_contra! h
        exact hus.not_gt (mul_pos_trans (b := τ) (mul_comm τ (-s) ▸ hneg hτ hτs) h)
    · have := hκ κ hside
      by_contra! h
      exact hus.not_gt (mul_pos_trans (b := κ) (by linarith) h)
  -- an arc gives the other, and fewer arcs lie beyond it
  set A' := connectedComponentIn Z p
  have hpD : p ∈ D := closure_minimal (fun w hw => by
      rw [show D = connectedComponentIn Ds w₁ from (F.eq_of_mem_discs hD hw₁D).symm]
      exact connectedComponentIn_mono _ sdiff_subset hw)
    (F.isCompact_of_mem_discs hD).isClosed hp
  have hpDs : p ∈ Ds := F.subset_discSet hD hpD
  have hpA' : p ∈ A' := mem_connectedComponentIn ⟨hpDs, hp1⟩
  have hpA : p ∉ A := fun h => by
    obtain ⟨w, ⟨hwY, hwle⟩, hwg⟩ := (hpfr.and_eventually (hgerm p h)).exists
    have hwX := hXs.subset (hYX hwY)
    rw [← hwg hwX.1] at hwle
    linarith [hwX.2]
  have hAA' : A' ⊆ Ds \ A := fun w hw =>
    ⟨(connectedComponentIn_subset _ _ hw).1, fun h => hpA
      (((connectedComponentIn_eq h).trans (connectedComponentIn_eq hw).symm).ge hpA')⟩
  obtain ⟨H', hgerm', hzero', hside'⟩ := exists_side_eq hF hφ hpDs hp1
  rw [F.eq_of_mem_discs hD hpD] at hgerm' hzero' hside'
  obtain ⟨y, ⟨hyY, hys⟩, hyg⟩ := (hpfr.and_eventually (hgerm' p hpA')).exists
  have hyD : y ∈ D := (hXs.subset (hYX hyY)).1
  have hy' : y ∈ D \ A' := ⟨hyD, fun h => (hYoff hyY).2 (connectedComponentIn_subset _ _ h).2⟩
  have hys' : 0 < -s * H' y := by
    rw [← hyg hyD] at hys
    exact hys.lt_of_ne' (mul_ne_zero (neg_ne_zero.2 hs) fun h => hy'.2 ((hzero' y hyD).1 h))
  -- the piece and the first arc lie on one side of the second
  have hnearSide : Y ∪ A ⊆ {w | w ∈ D ∧ 0 < -s * H' w} := by
    have hsub : insert a Y ∪ A ⊆ Ds \ A' := union_subset
      (insert_subset ⟨ha, fun h => hpA ((connectedComponentIn_eq h).le hpA')⟩ fun w hw =>
        ⟨(hYoff hw).1, fun h => (hYoff hw).2 (connectedComponentIn_subset _ _ h).2⟩)
      fun w hw => ⟨(connectedComponentIn_subset _ _ hw).1, fun h => (hAA' h).2 hw⟩
    have hpre : IsPreconnected (insert a Y ∪ A) := IsPreconnected.union a (mem_insert a Y) haA
      (isPreconnected_connectedComponentIn.subset_closure (subset_insert a _)
        (insert_subset haY subset_closure)) isPreconnected_connectedComponentIn
    intro w hw
    have hwside := hside' y hy' ▸ hpre.subset_connectedComponentIn (.inl (.inr hyY)) hsub
      (hw.imp (fun h => .inr h) id)
    exact ⟨hwside.1, mul_pos_trans hys' hwside.2⟩
  obtain ⟨S', -, -, -, hfr'⟩ := F.exists_preconnected_side hφ hD hF.off_cores
    (fun y hy => hF.transverse y (F.subset_discSet hD hy))
    (fun y hy => hF.transverse_edge y (F.subset_discSet hD hy)) hpD hp1 hs
  obtain ⟨x', ⟨hx'D, hx's⟩, hx'g⟩ := (hfr'.and_eventually (hgerm' p hpA')).exists
  rw [← hx'g hx'D] at hx's
  set X' := connectedComponentIn (Ds \ A') x'
  have hX's : X' = {w | w ∈ D ∧ 0 < H' x' * H' w} :=
    hside' x' ⟨hx'D, fun h => by simp [(hzero' x' hx'D).2 h] at hx's⟩
  have hX'pos : ∀ w ∈ X', w ∈ D ∧ 0 < s * H' w := fun w hw =>
    ⟨(hX's.subset hw).1, mul_pos_trans hx's (hX's.subset hw).2⟩
  have hpX' : p ∈ closure X' := mem_closure_iff_frequently.2 <|
    (hfr'.and_eventually (hgerm' p hpA')).mono fun w ⟨⟨hwD, hws⟩, hwg⟩ =>
      hX's.symm.subset ⟨hwD, mul_pos_trans (b := s) (mul_comm s (H' x') ▸ hx's) (hwg hwD ▸ hws)⟩
  have hX'A : X' ∪ A' ⊆ Ds \ A := union_subset (fun w hw => ⟨F.subset_discSet hD (hX'pos w hw).1,
    fun h => by linarith [(hX'pos w hw).2, (hnearSide (.inr h)).2]⟩) hAA'
  have hpX : p ∈ X := by
    rw [show X = _ from connectedComponentIn_eq hw₁X]
    exact ((isPreconnected_connectedComponentIn).subset_closure (subset_insert p _)
      (insert_subset hp subset_closure)).subset_connectedComponentIn (.inr hw₁Y)
        (insert_subset (show p ∈ Ds \ A from ⟨hpDs, hpA⟩) hYA) (mem_insert p Y)
  have hpre' : IsPreconnected (insert p X' ∪ A') := IsPreconnected.union p (mem_insert p X') hpA'
    (isPreconnected_connectedComponentIn.subset_closure (subset_insert p _)
      (insert_subset hpX' subset_closure)) isPreconnected_connectedComponentIn
  have hX'X : insert p X' ∪ A' ⊆ X := by
    rw [show X = _ from connectedComponentIn_eq hpX]
    exact hpre'.subset_connectedComponentIn (.inl (mem_insert p X')) (union_subset
      (insert_subset ⟨hpDs, hpA⟩ (subset_union_left.trans hX'A)) hAA')
  have hfin : {C ∈ connectedComponentIn Z '' Z | C ⊆ X}.Finite := by
    refine (F.finite_arcs hφ hD hF.off_cores
      (fun y hy => hF.transverse y (F.subset_discSet hD hy))
      (fun y hy => hF.transverse_edge y (F.subset_discSet hD hy))).subset ?_
    rintro _ ⟨⟨w, hw, rfl⟩, hwX⟩
    have hwD : w ∈ D ∩ φ ⁻¹' {1} := ⟨(hXs.subset (hwX (mem_connectedComponentIn hw))).1, hw.2⟩
    exact ⟨w, hwD, (connectedComponentIn_inter_eq hD hwD).symm⟩
  have hlt : {C ∈ connectedComponentIn Z '' Z | C ⊆ X'}.ncard <
      {C ∈ connectedComponentIn Z '' Z | C ⊆ X}.ncard := by
    refine ncard_lt_ncard ⟨fun C hC => ⟨hC.1, fun w hw => hX'X (.inl (.inr (hC.2 hw)))⟩,
      fun h => ?_⟩ hfin
    exact (connectedComponentIn_subset _ _
      ((h ⟨mem_image_of_mem _ ⟨hpDs, hp1⟩, fun w hw => hX'X (.inr hw)⟩).2 hpA')).2 hpA'
  obtain ⟨⟨V', hpV, hV'2, hV', hpV'⟩, hedge⟩ := ih _ hlt (a := p) (x := x')
    (ha := hpDs) (h1 := hp1) (h0 := hp0) (hax := hpX')
    (hsee := fun z hz => hsee z (hX'X (.inl (.inr hz)))) (hn := rfl)
  have hV'X : V' ⊆ X := hV'.trans (subset_union_left.trans hX'X)
  obtain ⟨M, hM, hMY, haM, hpM, hcpt⟩ := hF.exists_joining hφ (hSoff hw₁S) haY hp
    fun h : a = p => hpA (h ▸ haA)
  refine ⟨⟨V' ∪ insert a (insert p M), .inr (mem_insert a _), ⟨hV'2.isCompact.union hcpt,
    hV'2.isPreconnected.union p hpV (.inr (.inl rfl))
      (hM.subset_closure ((subset_insert _ _).trans (subset_insert _ _))
        (insert_subset haM (insert_subset hpM subset_closure))),
    fun z hz hz1 => ?_, fun w hw hw1 τ hτ => ?_⟩,
    union_subset (hV'X.trans (subset_insert _ _))
      (insert_subset_insert (insert_subset hpX (hMY.trans hYX))),
    (mem_closure_iff_frequently.1 haM).mono fun v hv =>
      ⟨.inr (.inr (.inr hv)), (hYoff (hMY hv)).2⟩⟩, fun κ hside => ?_⟩
  · rcases eq_or_ne z a with rfl | hza
    · exact ⟨h0, .inl rfl⟩
    have hzV : z ∈ V' := hz.elim id fun h => (h.resolve_left hza).elim (fun h => h.symm ▸ hpV)
      fun h => absurd hz1 (hYoff (hMY h)).2
    refine ⟨(hV'2.sides z hzV hz1).1, .inr fun t ht => ?_⟩
    rcases eq_or_ne z p with rfl | hzp
    swap
    · exact (((hV'2.sides z hzV hz1).2.resolve_left hzp) t ht).mono fun v hv => ⟨.inl hv.1, hv.2⟩
    by_cases hts : 0 < t * s
    · refine (hpV'.and_eventually (hgerm' z hpA')).mono
        fun v ⟨⟨hv, hv1⟩, hvg⟩ => ⟨.inl hv, ?_⟩
      obtain ⟨hvD, hvs⟩ := hX'pos v ((hV' hv).resolve_left fun h => hv1 (h ▸ hz1))
      exact hvg hvD ▸ mul_pos_trans hts hvs
    · refine ((mem_closure_iff_frequently.1 hpM).and_eventually (hgerm' z hpA')).mono
        fun v ⟨hv, hvg⟩ => ⟨.inr (.inr (.inr hv)), ?_⟩
      obtain ⟨hvD, hvs⟩ := hnearSide (.inl (hMY hv))
      exact hvg hvD ▸ mul_pos_trans (hneg ht hts) hvs
  · by_cases hwV : w ∈ V'
    · have hsub : connectedComponentIn (V' \ φ ⁻¹' {1}) w ⊆
          connectedComponentIn ((V' ∪ insert a (insert p M)) \ φ ⁻¹' {1}) w :=
        connectedComponentIn_mono _ (sdiff_subset_sdiff_left subset_union_left)
      rcases hV'2.seen w hwV hw1 τ hτ with ⟨u, hu, h⟩ | ⟨z, hz, hz1, hf⟩
      · exact .inl ⟨u, hsub hu, h⟩
      · exact .inr ⟨z, .inl hz, hz1, hf.mono fun u hu => ⟨hsub hu.1, hu.2⟩⟩
    have hwM : w ∈ M := by
      rcases hw.resolve_left hwV with h | h | h
      exacts [absurd (h ▸ h1) hw1, absurd (h ▸ hp1) hw1, h]
    have hsub : M ⊆ connectedComponentIn ((V' ∪ insert a (insert p M)) \ φ ⁻¹' {1}) w :=
      hM.subset_connectedComponentIn hwM fun v hv => ⟨.inr (.inr (.inr hv)), (hYoff (hMY hv)).2⟩
    by_cases hτs : 0 < τ * s
    · exact .inr ⟨a, .inr (.inl rfl), h1, hseeA haM (hMY.trans hYX) hsub τ hτs⟩
    · refine .inr ⟨p, .inl hpV, hp1,
        ((mem_closure_iff_frequently.1 hpM).and_eventually (hgerm' p hpA')).mono
          fun v ⟨hv, hvg⟩ => ⟨hsub hv, ?_⟩⟩
      obtain ⟨hvD, hvs⟩ := hnearSide (.inl (hMY hv))
      exact (hvg hvD ▸ mul_pos_trans (hneg hτ hτs) hvs).le
  · obtain ⟨u, hu, hu0, hus⟩ := hedge κ <| (hgerm' p hpA').mono fun v hvg hv => by
      obtain ⟨hvD, hvs⟩ := hX'pos v hv
      rw [← hvg hvD]
      have := mul_pos_trans (hκ κ hside) hvs
      linarith
    exact ⟨u, hX'X (.inl (.inr hu)), hu0, hus⟩

/-- Beyond an arc of the sheet where each piece is seen against either sign, a two sided set runs
up to the arc. -/
theorem exists_isTwoSided_beyond (hF : F.IsTransversal φ) (hφ : P.IsSheet φ) {a x : N}
    (ha : a ∈ discSet P F.core F.disc) (ha1 : φ a = 1) (hah : 0 < P.height a)
    (hax : a ∈ closure (connectedComponentIn (discSet P F.core F.disc \
      connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) a) x))
    (hseen : ∀ w ∈ connectedComponentIn (discSet P F.core F.disc \
        connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) a) x,
      φ w ≠ 1 → ∀ τ : ℝ, τ ≠ 0 →
        P.IsSeenAgainst φ (connectedComponentIn (discSet P F.core F.disc \ φ ⁻¹' {1}) w) τ) :
    ∃ V, a ∈ V ∧ P.IsTwoSided φ {a} V ∧
      V ⊆ insert a (connectedComponentIn (discSet P F.core F.disc \
        connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) a) x) ∧
      ∃ᶠ w in 𝓝 a, w ∈ V ∧ φ w ≠ 1 :=
  (exists_beyond hF hφ ha ha1 hah hax hseen).1

/-- The sign that is missing next to the arc is found beyond it on the edge. -/
theorem exists_edge_against_beyond (hF : F.IsTransversal φ) (hφ : P.IsSheet φ) {a x : N}
    (ha : a ∈ discSet P F.core F.disc) (ha1 : φ a = 1) (hah : 0 < P.height a)
    (hax : a ∈ closure (connectedComponentIn (discSet P F.core F.disc \
      connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) a) x))
    (hseen : ∀ w ∈ connectedComponentIn (discSet P F.core F.disc \
        connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) a) x,
      φ w ≠ 1 → ∀ τ : ℝ, τ ≠ 0 →
        P.IsSeenAgainst φ (connectedComponentIn (discSet P F.core F.disc \ φ ⁻¹' {1}) w) τ)
    {κ : ℝ}
    (hside : ∀ᶠ y in 𝓝 a, y ∈ connectedComponentIn (discSet P F.core F.disc \
      connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) a) x → κ * (φ y).im < 0) :
    ∃ u ∈ connectedComponentIn (discSet P F.core F.disc \
        connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) a) x,
      P.height u = 0 ∧ κ * P.sign u ≤ 0 :=
  (exists_beyond hF hφ ha ha1 hah hax hseen).2 κ hside

end IsTransversal

end Canon.Sutured.Frame

end
