import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Keep
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Certified
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Kept

/-!
# The screen of a slide is a screen

After the slides the arcs through the copies of the top arcs of any of the slid cores are a screen,
if what is kept with them runs up to them and some push patterns in the slide boxes are kept as
well: the strips beyond the copies reach the cores and see every arc of the screen, and in a
pattern the sheet runs in a plane up to the lines in which the discs cross it.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.isScreenOn`
* `Canon.Sutured.Frame.Slides.IsSlid.exists_isScreenOn`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.Slides

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P}
  {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ}
  {B : Set S.Index} {b : S.Index} {m : ℝ}

namespace IsSlid

variable (h : S.IsSlid F₂ G σ ψ φ')
include h

/-- What a slide keeps for some cores lies in the discs. -/
theorem keptOn_subset_discSet : S.keptOn F₂ φ' B ⊆ discSet P F₂.core F₂.disc := by
  refine union_subset (iUnion₂_subset fun b _ => iUnion₂_subset fun m _ =>
    (connectedComponentIn_subset _ _).trans inter_subset_left) ?_
  exact iUnion₂_subset fun b _ => iUnion₂_subset fun m hm => image_subset_iff.2 fun q hq =>
    h.point_mem hm hq.1

/-- In what is kept each point is joined to a zero of a core. -/
theorem exists_core_mem_component_keptOn {K : Set N} (hK : S.keptOn F₂ φ' B ⊆ K) {x : N}
    (hx : x ∈ S.keptOn F₂ φ' B) : ∃ i, (connectedComponentIn (K ∩ discSet P F₂.core F₂.disc) x ∩
      {y | F₂.core i y = 0}).Nonempty := by
  have hsub : S.keptOn F₂ φ' B ⊆ K ∩ discSet P F₂.core F₂.disc :=
    subset_inter hK h.keptOn_subset_discSet
  -- one connected set for each ray
  suffices hray : ∀ b ∈ B, ∀ m ∈ S.slopes b, ∃ W ⊆ S.keptOn F₂ φ' B, IsPreconnected W ∧
      S.screenArc F₂ φ' b m ⊆ W ∧ S.point b m '' {q ∈ slidStrip (S.shape b) m |
        S.arc b (slidRay (S.shift b) m q).1.re ≤ q.2} ⊆ W ∧
      ∃ y ∈ W, ∃ i, F₂.core i y = 0 by
    obtain ⟨b, hb, m, hm, hxW⟩ : ∃ b ∈ B, ∃ m ∈ S.slopes b, x ∈ S.screenArc F₂ φ' b m ∨
        x ∈ S.point b m '' {q ∈ slidStrip (S.shape b) m |
          S.arc b (slidRay (S.shift b) m q).1.re ≤ q.2} := by
      simp only [keptOn, screenOn, mem_union, mem_iUnion] at hx
      rcases hx with ⟨b, hb, m, hm, hx⟩ | ⟨b, hb, m, hm, hx⟩
      exacts [⟨b, hb, m, hm, .inl hx⟩, ⟨b, hb, m, hm, .inr hx⟩]
    obtain ⟨W, hWk, hW, harc, hstrip, y, hy, i, hi⟩ := hray b hb m hm
    exact ⟨i, y, hW.subset_connectedComponentIn (hxW.elim (@harc x) (@hstrip x))
      (hWk.trans hsub) hy, hi⟩
  intro b hb m hm
  have he := S.isSlideChart b
  obtain ⟨hst, ha⟩ := S.top_mem_slidStrip hm
  set t₁ := ‖S.shape b ⟨-m, 1⟩‖⁻¹
  obtain ⟨hpos, h1, -⟩ := he.norm_ray_mem (m := m)
  have hst₁ : (t₁, S.top b) ∈ slidStrip (S.shape b) m :=
    ⟨⟨le_rfl, by linarith⟩, hst.2⟩
  obtain ⟨j, -, -, hzero, -, -⟩ := h.box b _ (he.slidRay_mem hm hst₁).1 hst.2.1
  have hcore : F₂.core j (S.point b m (t₁, S.top b)) = 0 := hzero.2 <| by
    show ‖S.shape b ((slidRay (S.shift b) m (t₁, S.top b)).1 - S.shift b (S.top b))‖ = 1
    rw [show (slidRay (S.shift b) m (t₁, S.top b)).1 - S.shift b (S.top b) =
      t₁ • (⟨-m, 1⟩ : ℂ) from Complex.ext (by
        simp [slidRay,
          Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - t₁ by linarith)]
        ring) (by simp [slidRay]), map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
      inv_mul_cancel₀ (inv_pos.1 hpos).ne']
  set A := {q ∈ slidStrip (S.shape b) m | S.arc b (slidRay (S.shift b) m q).1.re < q.2}
  set T := {q ∈ slidStrip (S.shape b) m | q.2 = S.arc b (slidRay (S.shift b) m q).1.re}
  set U : Set (ℝ × ℝ) := {5 / 2} ×ˢ Icc (S.top b) 1
  have hre : ∀ x, (slidRay (S.shift b) m (5 / 2, x)).1.re ≤ 1 := fun x => by
    obtain ⟨hm0, -⟩ := he.slopes m hm
    simp only [slidRay,
      Real.smoothTransition.zero_of_nonpos (show (2 : ℝ) - 5 / 2 ≤ 0 by norm_num)]
    linarith
  have hAT : {q ∈ slidStrip (S.shape b) m | S.arc b (slidRay (S.shift b) m q).1.re ≤ q.2} =
      A ∪ T := by
    ext q
    simp only [A, T, mem_union, mem_ofPred_eq, le_iff_lt_or_eq, eq_comm (a := q.2)]
    tauto
  have hUAT : U ⊆ A ∪ T := by
    rintro ⟨t, x⟩ ⟨rfl : t = 5 / 2, hx⟩
    rw [← hAT]
    exact ⟨S.mem_slidStrip ⟨hst.2.1.trans hx.1, hx.2⟩, by rw [he.top_left _ (hre x)]; exact hx.1⟩
  have hconn : IsPreconnected (A ∪ T) := by
    have htT : ((5 / 2 : ℝ), S.top b) ∈ T := ⟨hst, ha⟩
    have hT' : IsPreconnected (T ∪ U) :=
      (he.isPreconnected_topArc hm).union _ htT ⟨rfl, le_rfl, hst.2.2⟩
        (isPreconnected_singleton.prod isPreconnected_Icc)
    have h1' : ((5 / 2 : ℝ), (1 : ℝ)) ∈ A :=
      ⟨S.mem_slidStrip ⟨zero_le_one, le_rfl⟩, by
        rw [he.top_left _ (hre 1)]; linarith [(S.top_mem_Ioo b).2]⟩
    have hAT' : IsPreconnected (A ∪ (T ∪ U)) := (he.isPreconnected_above hm).union _ h1'
      (.inr ⟨rfl, hst.2.2, le_rfl⟩) hT'
    rwa [← union_assoc, union_eq_self_of_subset_right hUAT] at hAT'
  have hstrip : A ∪ T ⊆ slidStrip (S.shape b) m := by
    rintro q (hq | hq)
    exacts [hq.1, hq.1]
  refine ⟨S.screenArc F₂ φ' b m ∪ S.point b m '' (A ∪ T), union_subset
    (fun z hz => .inl (mem_biUnion hb (mem_biUnion hm hz))) ?_, ?_, subset_union_left,
    hAT ▸ subset_union_right, _, .inr (mem_image_of_mem _ (.inl
      ⟨hst₁, he.lt_of_eq_norm_inv hm hst.2⟩)), j, hcore⟩
  · rw [← hAT]
    exact fun z hz => .inr (mem_biUnion hb (mem_biUnion hm hz))
  · exact isPreconnected_connectedComponentIn.union _ (h.topArc_mem_screenArc hm hst ha)
      (mem_image_of_mem _ (.inr ⟨hst, ha⟩))
      (hconn.image _ ((S.continuousOn_point hm).mono hstrip))

variable [T2Space N]

/-- The screen of some cores is closed. -/
theorem isClosed_screenOn : IsClosed (S.screenOn F₂ φ' B) :=
  B.toFinite.isClosed_biUnion fun _ _ =>
    (Finset.finite_toSet _).isClosed_biUnion fun _ hm => h.isClosed_screenArc hm

/-- What a slide keeps for some cores is compact. -/
theorem isCompact_keptOn : IsCompact (S.keptOn F₂ φ' B) := by
  refine (F₂.isCompact_discSet.of_isClosed_subset h.isClosed_screenOn
    (subset_union_left.trans h.keptOn_subset_discSet)).union ?_
  refine B.toFinite.isCompact_biUnion fun b _ => (S.slopes b).isCompact_biUnion fun m hm => ?_
  exact IsCompact.image_of_continuousOn ((isCompact_slidStrip _ m).inter_right (isClosed_le
    ((S.isSlideChart b).contDiff_top.continuous.comp (Complex.continuous_re.comp
      (continuous_fst.comp (continuous_slidRay (S.isSlideChart b).contDiff_profile.continuous m))))
    continuous_snd)) ((S.continuousOn_point hm).mono fun _ hq => hq.1)

variable [IsManifold (𝓡 3) ∞ N]

/-- The screen of some cores is open in the crossings. -/
theorem eventually_mem_screenOn {x : N} (hx : x ∈ S.screenOn F₂ φ' B) :
    ∀ᶠ y in 𝓝 x, y ∈ discSet P F₂.core F₂.disc → φ' y = 1 → y ∈ S.screenOn F₂ φ' B := by
  set Z := discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1}
  set T := S.screenOn F₂ φ' B
  set C := ⋃₀ ((connectedComponentIn Z '' Z) \ {A | A ⊆ T})
  have hZ : IsClosed Z := F₂.isCompact_discSet.isClosed.inter
    (isClosed_singleton.preimage h.isSheet.contMDiff.continuous)
  have hC : IsClosed C := by
    rw [show C = ⋃₀ _ from rfl, sUnion_eq_biUnion]
    refine ((h.isTransversal.finite_crossing_arcs h.isSheet).sdiff).isClosed_biUnion ?_
    rintro _ ⟨⟨z, hz, rfl⟩, -⟩
    rw [connectedComponentIn_eq_image hz]
    exact hZ.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hxC : x ∉ C := by
    rintro ⟨_, ⟨⟨z, hz, rfl⟩, hzT⟩, hxz⟩
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hx
    obtain ⟨m, hm, hxb⟩ := mem_iUnion₂.1 hxb
    refine hzT fun y hy => mem_biUnion hb (mem_biUnion hm ?_)
    have h1 : S.screenArc F₂ φ' b m = connectedComponentIn Z x := connectedComponentIn_eq hxb
    rw [h1, ← connectedComponentIn_eq hxz]
    exact hy
  filter_upwards [hC.isOpen_compl.mem_nhds hxC] with y hy hyd hy1
  by_contra hyT
  exact hy ⟨_, ⟨mem_image_of_mem _ ⟨hyd, hy1⟩, fun hsub =>
    hyT (hsub (mem_connectedComponentIn ⟨hyd, hy1⟩))⟩, mem_connectedComponentIn ⟨hyd, hy1⟩⟩

/-- **The screen of some cores is a screen**, if what is kept with it runs up to it within what
is kept, contains the sheet off the discs only in push patterns in their boxes, and no negative
piece lies beside it. -/
theorem isScreenOn {ι : Type} {j : ι → Fin F₂.card} {n : ι → ℕ}
    {c : ∀ a, Fin (n a) → ℝ} {e : ι → OpenPartialHomeomorph (ℂ × ℝ) N}
    (hn : ∀ a, n a ≠ 0)
    (hp : ∀ a, F₂.HasPushPattern φ' (j a) (c a) (e a))
    {K : Set N} (hKc : IsCompact K) (hKside : K ⊆ P.side) (hK : S.keptOn F₂ φ' B ⊆ K)
    (hside : ∀ a, e a '' pushBox ∩ P.side ⊆ K)
    (hoff : K \ discSet P F₂.core F₂.disc ⊆ ⋃ a, e a '' pushBox)
    (hrest : ∀ z ∈ (K ∩ discSet P F₂.core F₂.disc) \ S.keptOn F₂ φ' B, ∃ W, IsPreconnected W ∧
      z ∈ W ∧ W ⊆ K ∩ discSet P F₂.core F₂.disc ∧ (closure W ∩ S.keptOn F₂ φ' B).Nonempty)
    (hcert : ∀ F' : Frame O P, F₂.AgreesNear F' K → F'.IsTransversal φ' →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ discSet P F'.core F'.disc ∩ {y | 0 ≤ P.cutHeight φ' δ y},
        (∀ i, Disjoint (connectedComponentIn
          (discSet P F'.core F'.disc ∩ {y | 0 ≤ P.cutHeight φ' δ y}) x) {y | F'.core i y = 0}) →
        (closure (connectedComponentIn (discSet P F'.core F'.disc \ φ' ⁻¹' {1}) x) ∩
          (K ∩ discSet P F'.core F'.disc)).Nonempty →
        2 ≤ (connectedComponentIn
          (discSet P F'.core F'.disc ∩ {y | 0 ≤ P.cutHeight φ' δ y}) x ∩
          {y | P.cutHeight φ' δ y = 0 ∧ P.cutSign φ' y = 0}).ncard) :
    F₂.IsScreen φ' K (S.screenOn F₂ φ' B) := by
  have hscreen : S.screenOn F₂ φ' B ⊆ K ∩ (discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1}) :=
    fun x hx => by
    refine ⟨hK (.inl hx), ?_⟩
    obtain ⟨b, -, hxb⟩ := mem_iUnion₂.1 hx
    obtain ⟨m, -, hxb⟩ := mem_iUnion₂.1 hxb
    exact connectedComponentIn_subset _ _ hxb
  refine
    { isCompact := hKc
      subset_side := hKside
      screen_subset := hscreen
      isClosed_screen := h.isClosed_screenOn
      arcs := fun x hx => h.eventually_mem_screenOn hx
      visible := fun x hx => ?_
      core_reach := fun x hx => ?_
      guard := fun x hxK hx1 hxd => ?_
      certified := hcert }
  · obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hx
    obtain ⟨m, hm, hxb⟩ := mem_iUnion₂.1 hxb
    have he := S.isSlideChart b
    obtain ⟨hst, ha⟩ := S.top_mem_slidStrip hm
    have hy := h.topArc_mem_screenArc hm hst ha
    refine ⟨S.point b m (5 / 2, S.top b), ?_, ?_⟩
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxb
        (fun z hz => mem_biUnion hb (mem_biUnion hm hz)) hy
    set A := {q ∈ slidStrip (S.shape b) m | S.arc b (slidRay (S.shift b) m q).1.re < q.2}
    have hre : ∀ z, (slidRay (S.shift b) m (5 / 2, z)).1.re ≤ 1 := fun z => by
      obtain ⟨hm0, -⟩ := he.slopes m hm
      simp only [slidRay,
        Real.smoothTransition.zero_of_nonpos (show (2 : ℝ) - 5 / 2 ≤ 0 by norm_num)]
      linarith
    have htop : S.top b < 1 := (S.top_mem_Ioo b).2.trans one_half_lt_one
    have hclA : ((5 / 2 : ℝ), S.top b) ∈ closure A := by
      refine closure_mono (s := ({5 / 2} : Set ℝ) ×ˢ Ioc (S.top b) 1) ?_ ?_
      · rintro ⟨t, z⟩ ⟨rfl : t = 5 / 2, hz⟩
        exact ⟨S.mem_slidStrip ⟨hst.2.1.trans hz.1.le, hz.2⟩, by
          rw [he.top_left _ (hre z)]; exact hz.1⟩
      · rw [closure_prod_eq, closure_Ioc htop.ne]
        exact ⟨subset_closure rfl, le_rfl, htop.le⟩
    have hA : S.point b m '' A ⊆ (K ∩ discSet P F₂.core F₂.disc) \ S.screenOn F₂ φ' B :=
      image_subset_iff.2 fun q hq => ⟨⟨hK (.inr (mem_biUnion hb (mem_biUnion hm
        (mem_image_of_mem _ ⟨hq.1, hq.2.le⟩)))), h.point_mem hm hq.1⟩,
        fun hT => h.ne_one_of_lt hm hq.1 hq.2 (hscreen hT).2.2⟩
    obtain ⟨hpos, h1, -⟩ := he.norm_ray_mem (m := m)
    set t₁ := ‖S.shape b ⟨-m, 1⟩‖⁻¹
    have hst₁ : (t₁, (1 : ℝ)) ∈ slidStrip (S.shape b) m :=
      ⟨⟨le_rfl, by linarith⟩, zero_le_one, le_rfl⟩
    obtain ⟨i, -, -, hzero, -, -⟩ := h.box b _ (he.slidRay_mem hm hst₁).1 zero_le_one
    have hcore : F₂.core i (S.point b m (t₁, 1)) = 0 := hzero.2 <| by
      show ‖S.shape b ((slidRay (S.shift b) m (t₁, 1)).1 - S.shift b 1)‖ = 1
      rw [show (slidRay (S.shift b) m (t₁, 1)).1 - S.shift b 1 = t₁ • (⟨-m, 1⟩ : ℂ) from
        Complex.ext (by
          simp [slidRay,
            Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - t₁ by linarith)]
          ring) (by simp [slidRay]), map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
        inv_mul_cancel₀ (inv_pos.1 hpos).ne']
    have hcore' : (t₁, (1 : ℝ)) ∈ A := ⟨hst₁, he.lt_of_eq_norm_inv hm hst₁.2⟩
    have hAs : ∀ z ∈ S.point b m '' A,
        z ∈ {z ∈ (K ∩ discSet P F₂.core F₂.disc) \ S.screenOn F₂ φ' B |
        ∃ i, (connectedComponentIn ((K ∩ discSet P F₂.core F₂.disc) \ S.screenOn F₂ φ' B) z ∩
          {w | F₂.core i w = 0}).Nonempty} := fun z hz =>
      ⟨hA hz, i, _, ((he.isPreconnected_above hm).image _
        ((S.continuousOn_point hm).mono fun _ h => h.1)).subset_connectedComponentIn hz hA
          (mem_image_of_mem _ hcore'), hcore⟩
    exact closure_mono hAs ((((S.continuousOn_point hm) _ hst).mono fun _ hq =>
      hq.1).mem_closure_image hclA)
  · by_cases hk : x ∈ S.keptOn F₂ φ' B
    · exact h.exists_core_mem_component_keptOn hK hk
    obtain ⟨W, hW, hxW, hWsub, z, hzW, hzk⟩ := hrest x ⟨hx, hk⟩
    obtain ⟨i, hi⟩ := h.exists_core_mem_component_keptOn hK hzk
    refine ⟨i, ?_⟩
    rwa [connectedComponentIn_eq (hW.closure.subset_connectedComponentIn (subset_closure hxW)
      (closure_minimal hWsub (hKc.isClosed.inter F₂.isCompact_discSet.isClosed)) hzW)]
  · obtain ⟨a, hxa⟩ : ∃ a, x ∈ e a '' pushBox ∩ P.side :=
      let ⟨a, ha⟩ := mem_iUnion.1 (hoff ⟨hxK, hxd⟩)
      ⟨a, ha, hKside hxK⟩
    obtain ⟨⟨p, hpb, rfl⟩, hx0⟩ := hxa
    have hlev := (hp a).isLevelChart
    have hps : ∀ q ∈ pushBox, 0 ≤ q.2 → 0 ≤ P.height (e a q) := fun q hq h0 => by
      rcases h0.eq_or_lt with h0 | h0
      exacts [((hlev.eq_zero_iff _ ((hp a).box_subset hq)).2 h0.symm).ge,
        ((hlev.pos_iff _ ((hp a).box_subset hq)).2 h0).le]
    have hp0 : 0 ≤ p.2 := by
      by_contra hneg
      rcases (show 0 ≤ P.height (e a p) from hx0).eq_or_lt with h0 | h0
      · exact hneg ((hlev.eq_zero_iff _ ((hp a).box_subset hpb)).1 h0.symm).ge
      · exact hneg ((hlev.pos_iff _ ((hp a).box_subset hpb)).1 h0).le
    have hre : p.1.re = 0 := ((hp a).sheet_iff p hpb hp0).1 hx1
    have hiff := fun q (hq : q ∈ pushBox) (h0 : 0 ≤ q.2) (hre' : q.1.re = 0) =>
      (hp a).disc_iff q hq h0 (by rw [hre']; norm_num)
    -- the nearest line in which a disc crosses the sheet
    have : Nonempty (Fin (n a)) := ⟨⟨0, Nat.pos_of_ne_zero (hn a)⟩⟩
    obtain ⟨k, hk⟩ := Finite.exists_min fun k => |c a k - p.1.im|
    have hck : c a k ≠ p.1.im := fun heq => hxd ((hiff p hpb hp0 hre).2 ⟨k, heq⟩)
    set γ : ℝ → ℂ × ℝ := fun s => (((p.1.im + s * (c a k - p.1.im) : ℝ) : ℂ) * Complex.I, p.2)
    have hγb : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ pushBox := fun s hs => by
      refine ⟨by simp [γ], ?_, hpb.2.2⟩
      have h1 := abs_le.1 hpb.2.1
      have h2 := abs_lt.1 ((hp a).abs_lt k)
      simp only [γ, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      exact abs_le.2 ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    have hγK : ∀ s ∈ Icc (0 : ℝ) 1, e a (γ s) ∈ K := fun s hs =>
      hside a ⟨mem_image_of_mem _ (hγb s hs), hps _ (hγb s hs) hp0⟩
    have hγc : ContinuousOn (e a ∘ γ) (Icc 0 1) := (e a).continuousOn.comp
      (Continuous.continuousOn (by fun_prop)) fun s hs => (hp a).box_subset (hγb s hs)
    set W := (e a ∘ γ) '' Ico 0 1
    have hW : IsPreconnected W := isPreconnected_Ico.image _ (hγc.mono Ico_subset_Icc_self)
    have hWsub : W ⊆ P.sheet φ' \ discSet P F₂.core F₂.disc := by
      rintro _ ⟨s, hs, rfl⟩
      have hs' := Ico_subset_Icc_self hs
      refine ⟨⟨hps _ (hγb s hs') hp0, ((hp a).sheet_iff _ (hγb s hs') hp0).2 (by simp [γ])⟩,
        fun hd => ?_⟩
      obtain ⟨l, hl⟩ := (hiff _ (hγb s hs') hp0 (by simp [γ])).1 hd
      have hl' : c a l - p.1.im = s * (c a k - p.1.im) := by
        rw [hl]; simp [γ]
      have := hk l
      rw [hl', abs_mul, abs_of_nonneg hs.1] at this
      nlinarith [abs_pos.2 (sub_ne_zero.2 hck), hs.2]
    have hxW : e a p ∈ W := ⟨0, ⟨le_rfl, zero_lt_one⟩, congrArg (e a) (Prod.ext
      (Complex.ext (by simp [γ, hre]) (by simp [γ])) rfl)⟩
    refine ⟨e a (γ 1), ?_, hγK 1 (right_mem_Icc.2 zero_le_one), ?_⟩
    · refine closure_mono (hW.subset_connectedComponentIn hxW hWsub)
        (((hγc.continuousWithinAt (right_mem_Icc.2 zero_le_one)).mono
          Ico_subset_Icc_self).mem_closure_image ?_)
      rw [closure_Ico zero_ne_one]
      exact right_mem_Icc.2 zero_le_one
    · exact (hiff _ (hγb 1 (right_mem_Icc.2 zero_le_one)) hp0 (by simp [γ])).2 ⟨k, by simp [γ]⟩

/-- The screen of cores with witnesses on all rays, with patterns at some of them, is a screen. -/
theorem exists_isScreenOn [SigmaCompactSpace N] {B : Set S.Index}
    (hwit : ∀ b ∈ B, ∀ m ∈ S.slopes b,
      S.HasWitness φ' (discSet P F₂.core F₂.disc) (S.screenArc F₂ φ' b m) b m)
    {ι : Type} [Finite ι] {β : ι → S.Index} (hβ : ∀ a, β a ∈ B) {j : ι → Fin F₂.card}
    {n : ι → ℕ} {c : ∀ a, Fin (n a) → ℝ} {e : ι → OpenPartialHomeomorph (ℂ × ℝ) N}
    (hj : ∀ a, σ (j a) = S.core (β a)) (hn : ∀ a, n a ≠ 0)
    (hp : ∀ a, F₂.HasPushPattern φ' (j a) (c a) (e a))
    (hbox : ∀ a, e a '' pushBox ⊆ S.chart (β a) '' slideBox (S.len (β a))) :
    ∃ K, F₂.IsScreen φ' K (S.screenOn F₂ φ' B) ∧ ∀ a, e a '' pushBox ∩ P.side ⊆ K := by
  choose! V hVsub htwo x hx hlev hmem using hwit
  set W : S.Index → ℝ → Set N := fun b m =>
    V b m ∪ S.point b m '' ({5 / 2} ×ˢ Icc (x b m) (S.top b))
  set K := S.keptOn F₂ φ' B ∪
    ((⋃ b ∈ B, ⋃ m ∈ S.slopes b, W b m) ∪ ⋃ a, e a '' pushBox ∩ P.side)
  have hseg : ∀ b ∈ B, ∀ m ∈ S.slopes b, ∀ y ∈ Icc (x b m) (S.top b),
      ((5 / 2 : ℝ), y) ∈ slidStrip (S.shape b) m := fun b hb m hm y hy =>
    S.mem_slidStrip ⟨(hx b hb m hm).1.trans hy.1, hy.2.trans (by linarith [(S.top_mem_Ioo b).2])⟩
  have hWd : ∀ b ∈ B, ∀ m ∈ S.slopes b, W b m ⊆ discSet P F₂.core F₂.disc := fun b hb m hm =>
    union_subset (hVsub b hb m hm) (image_subset_iff.2 fun q hq => h.point_mem hm <| by
      rw [show q = (5 / 2, q.2) from Prod.ext hq.1 rfl]
      exact hseg b hb m hm q.2 hq.2)
  have hKW : ∀ b ∈ B, ∀ m ∈ S.slopes b, W b m ⊆ K ∩ discSet P F₂.core F₂.disc :=
    fun b hb m hm z hz => ⟨.inr (.inl (mem_biUnion hb (mem_biUnion hm hz))), hWd b hb m hm hz⟩
  have htop : ∀ b ∈ B, ∀ m ∈ S.slopes b, S.point b m (5 / 2, S.top b) ∈ S.keptOn F₂ φ' B :=
    fun b hb m hm => .inl (mem_biUnion hb (mem_biUnion hm
      (h.topArc_mem_screenArc hm (S.top_mem_slidStrip hm).1 (S.top_mem_slidStrip hm).2)))
  have hbox' : ∀ a, e a '' pushBox ∩ P.side ⊆ K := fun a z hz =>
    .inr (.inr (mem_iUnion.2 ⟨a, hz⟩))
  have hKc : IsCompact K := by
    refine h.isCompact_keptOn.union ((B.toFinite.isCompact_biUnion fun b hb =>
      (S.slopes b).isCompact_biUnion fun m hm => (htwo b hb m hm).isCompact.union ?_).union
      (isCompact_iUnion fun a => (isCompact_pushBox.image_of_continuousOn
        ((e a).continuousOn.mono (hp a).box_subset)).inter_right
        (isClosed_le continuous_const P.continuous_height)))
    exact (isCompact_singleton.prod isCompact_Icc).image_of_continuousOn
      ((S.continuousOn_point hm).mono fun q hq => by
        rw [show q = (5 / 2, q.2) from Prod.ext hq.1 rfl]
        exact hseg b hb m hm q.2 hq.2)
  have hKside : K ⊆ P.side := by
    rintro z (hz | hz | hz)
    · exact (h.keptOn_subset_discSet hz).1.1
    · obtain ⟨b, hb, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨m, hm, hz⟩ := mem_iUnion₂.1 hz
      exact (hWd b hb m hm hz).1.1
    · obtain ⟨a, hz⟩ := mem_iUnion.1 hz
      exact hz.2
  have hoff : K \ discSet P F₂.core F₂.disc ⊆ ⋃ a, e a '' pushBox := by
    rintro z ⟨hz | hz | hz, hzd⟩
    · exact absurd (h.keptOn_subset_discSet hz) hzd
    · obtain ⟨b, hb, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨m, hm, hz⟩ := mem_iUnion₂.1 hz
      exact absurd (hWd b hb m hm hz) hzd
    · exact iUnion_mono (fun a => inter_subset_left) hz
  have hpattern : ∀ a, ∀ z ∈ (e a '' pushBox ∩ P.side ∩ discSet P F₂.core F₂.disc) \
      S.keptOn F₂ φ' B, ∃ W, IsPreconnected W ∧ z ∈ W ∧
        W ⊆ (K ∩ discSet P F₂.core F₂.disc) \ φ' ⁻¹' {1} ∧
        (closure W ∩ S.keptOn F₂ φ' B).Nonempty := fun a z hz => by
    obtain ⟨W, hW, hzW, hsub, hne, hdisj⟩ :=
      h.pattern_touches_keptOn (hβ a) (hj a) (hp a) (hbox a) hz.1
    exact ⟨W, hW, hzW, fun w hw => ⟨⟨union_subset subset_union_left (hbox' a) (hsub hw).1,
      (hsub hw).2⟩, disjoint_left.1 (hdisj hz.2) hw⟩, hne⟩
  have hsplit : ∀ z ∈ (K ∩ discSet P F₂.core F₂.disc) \ S.keptOn F₂ φ' B,
      (∃ b ∈ B, ∃ m ∈ S.slopes b, z ∈ W b m) ∨
        ∃ a, z ∈ e a '' pushBox ∩ P.side ∩ discSet P F₂.core F₂.disc := by
    rintro z ⟨⟨hz | hz | hz, hzd⟩, hzk⟩
    · exact absurd hz hzk
    · simp only [mem_iUnion] at hz
      obtain ⟨b, hb, m, hm, hz⟩ := hz
      exact .inl ⟨b, hb, m, hm, hz⟩
    · obtain ⟨a, hz⟩ := mem_iUnion.1 hz
      exact .inr ⟨a, hz, hzd⟩
  refine ⟨K, h.isScreenOn hn hp hKc hKside subset_union_left hbox' hoff ?_ ?_, hbox'⟩
  · intro z hz
    rcases hsplit z hz with ⟨b, hb, m, hm, hzW⟩ | ⟨a, ha⟩
    · refine ⟨W b m, ?_, hzW, hKW b hb m hm, S.point b m (5 / 2, S.top b),
        subset_closure (.inr (mem_image_of_mem _ ⟨rfl, (hx b hb m hm).2.le, le_rfl⟩)),
          htop b hb m hm⟩
      exact (htwo b hb m hm).isPreconnected.union _ (hmem b hb m hm)
        (mem_image_of_mem _ ⟨rfl, le_rfl, (hx b hb m hm).2.le⟩)
        ((isPreconnected_singleton.prod isPreconnected_Icc).image _
          ((S.continuousOn_point hm).mono fun q hq => by
            rw [show q = (5 / 2, q.2) from Prod.ext hq.1 rfl]
            exact hseg b hb m hm q.2 hq.2))
    · obtain ⟨W, hW, hzW, hsub, hne⟩ := hpattern a z ⟨ha, hz.2⟩
      exact ⟨W, hW, hzW, fun w hw => (hsub hw).1, hne⟩
  refine fun F' hag htr => h.certifiedOn (B := B) subset_union_left ?_ ?_ F' hag htr
  · exact fun b hb m hm => ⟨x b m, hx b hb m hm, hlev b hb m hm,
      subset_union_right.trans ((hKW b hb m hm).trans inter_subset_left), V b m,
      subset_union_left.trans (hKW b hb m hm),
      (htwo b hb m hm).mono fun z hz => mem_biUnion hb (mem_biUnion hm hz), hmem b hb m hm⟩
  intro z hz
  rcases hsplit z hz with ⟨b, hb, m, hm, hzV | ⟨q, ⟨hq₁, hq₂⟩, rfl⟩⟩ | ⟨a, ha⟩
  · exact .inl ⟨V b m, (htwo b hb m hm).mono fun z hz => mem_biUnion hb (mem_biUnion hm hz),
      hzV, subset_union_left.trans (hKW b hb m hm)⟩
  · obtain ⟨t, y⟩ := q
    obtain rfl : t = 5 / 2 := hq₁
    replace hq₂ : y ∈ Icc (x b m) (S.top b) := hq₂
    rcases hq₂.1.eq_or_lt with heq | hlt
    · exact .inl ⟨V b m, (htwo b hb m hm).mono fun z hz => mem_biUnion hb (mem_biUnion hm hz),
        heq ▸ hmem b hb m hm, subset_union_left.trans (hKW b hb m hm)⟩
    have hy : y < S.top b := hq₂.2.lt_of_ne fun he => hz.2 (he ▸ htop b hb m hm)
    have hI : Ico y (S.top b) ⊆ Icc (x b m) (S.top b) := fun u hu =>
      ⟨hlt.le.trans hu.1, hu.2.le⟩
    have hcont : ContinuousOn (fun u => S.point b m (5 / 2, u)) (Icc y (S.top b)) :=
      (S.continuousOn_point hm).comp (by fun_prop) fun u hu =>
        hseg b hb m hm u ⟨hlt.le.trans hu.1, hu.2⟩
    refine .inr ⟨(fun u => S.point b m (5 / 2, u)) '' Ico y (S.top b),
      isPreconnected_Ico.image _ (hcont.mono Ico_subset_Icc_self), ⟨y, ⟨le_rfl, hy⟩, rfl⟩, ?_,
      _, ?_, htop b hb m hm⟩
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨hKW b hb m hm (.inr ⟨(5 / 2, u), ⟨rfl, hI hu⟩, rfl⟩), fun h1 => ?_⟩
      have hst := hseg b hb m hm u (hI hu)
      have hl : u ∈ S.levels b := (S.mem_levels_of_two_le hm hst (by norm_num)).1
        ((h.eventuallyEq _ ⟨(S.height_point_nonneg hm hst).1, h1⟩
          (.inl (h.point_mem hm hst))).self_of_nhds.symm.trans h1)
      exact (hlev b hb m hm u hl hu.2).not_ge (hI hu).1
    · exact ((hcont _ (right_mem_Icc.2 hy.le)).mono Ico_subset_Icc_self).mem_closure_image
        (by rw [closure_Ico hy.ne]; exact right_mem_Icc.2 hy.le)
  · exact .inr (hpattern a z ⟨ha, hz.2⟩)

end IsSlid

end Canon.Sutured.Frame.Slides

end
