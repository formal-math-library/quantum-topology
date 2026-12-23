import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.BandExchange
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Confine
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.GrowMove
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Stage

/-!
# A tree in standard position grows

A tree that realises two layers in standard position grows, and the tree grown realises every
motion whose class is that of the first layer followed by the second seen through the exchange of
the new line with the bundle.

## Main results

* `Canon.Clasper.Realises.exists_grown_exchange`
-/

noncomputable section

open Set
open scoped ContDiff
open Real (smoothTransition)

namespace Canon.Clasper

open PlaneMotion (MeetsInLines IsTracks Homotopic slots slotPoint stemDrop bandMotion bandExchange
  bandTracks bandPoints IsBandConfig IsBandData carried concat)

variable {f : Fin 3 → ℝ → ℝ} {C : Set ℂ} {m : ℕ}
  {T : GraphClasper (standardOrientation 3)} {v : Fin T.numConstituents}

theorem re_of_mem_slots {q : ℂ} (hq : q ∈ slots m) : 1 ≤ q.re ∧ q.re ≤ m ∧ q.im = 0 := by
  obtain ⟨p, rfl⟩ := hq
  refine ⟨?_, ?_, rfl⟩
  · simp [slotPoint]
  · simp only [slotPoint]
    exact_mod_cast p.isLt

theorem mem_interior_stageWindow {w : ℂ} (hx : w.re ∈ Ioo (-200 : ℝ) (m + 1))
    (hy : w.im ∈ Ioo (-200 : ℝ) 200) : w ∈ interior (stageWindow m) :=
  interior_maximal (s := stageWindow m)
    (t := Complex.re ⁻¹' Ioo (-200 : ℝ) (m + 1) ∩ Complex.im ⁻¹' Ioo (-200 : ℝ) 200)
    (fun _ hu => ⟨Ioo_subset_Icc_self hu.1, Ioo_subset_Icc_self hu.2⟩)
    ((isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im)) ⟨hx, hy⟩

theorem IsStageLeaf.mem_Icc (hleaf : IsStageLeaf f) (hm : ∀ i, StrictMono (f i)) {a b : ℝ}
    (ha : a ∈ Icc (-5 : ℝ) 7) (hb : b ∈ Icc (-4 : ℝ) 4) :
    f 0 a ∈ Icc (-2 : ℝ) (1 / 8) ∧ f 1 b ∈ Icc (-6 : ℝ) 6 :=
  ⟨⟨hleaf.west_le.trans ((hm 0).monotone ha.1), ((hm 0).monotone ha.2).trans hleaf.east_le⟩,
    ⟨hleaf.south_le.trans ((hm 1).monotone hb.1), ((hm 1).monotone hb.2).trans hleaf.north_le⟩⟩

theorem isCompact_planRect {a b c d : ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    IsCompact (planRect f a b c d) :=
  (isCompact_Icc.prod isCompact_Icc).image (Complex.equivRealProdCLM.symm.continuous.comp
    (((hf 0).continuous.comp continuous_fst).prodMk ((hf 1).continuous.comp continuous_snd)))

/-- Seen in the plane of the exchange, the second layer is seen through the drop and then
through the exchange. -/
theorem changeCoordinates_bandMotion_symm {G : PlaneMotion} (hG : G.SupportedIn (sideStrip m))
    {L yp δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4)) :
    (G.changeCoordinates (bandMotion L yp δ).symm).toFun =
      ((G.changeCoordinates (stemDrop yp).symm).changeCoordinates (bandExchange L yp δ)).toFun := by
  rw [PlaneMotion.changeCoordinates_changeCoordinates]
  refine PlaneMotion.changeCoordinates_toFun_congr hG fun w hw => ?_
  have hwest : (PlaneMotion.westLift (2 - L)).toFun 1 w = w :=
    PlaneMotion.shearIm_toFun_of_eq_zero _ _ (by
      rw [smoothTransition.zero_of_nonpos (by linarith [hw.1.1]), mul_zero])
  have hrow : (PlaneMotion.rowShift δ).toFun 1 w = w :=
    PlaneMotion.shearRe_toFun_of_eq_zero _ _ (by
      rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith [hw.2.2, hδ.2]) hδ.1.le), zero_mul, mul_zero])
  simp [bandExchange, PlaneMotion.trans_toFun_one, PlaneMotion.right_inv, hwest, hrow]

/-- The tree grown at the leaf of a tree in standard position realises the motions whose classes
are those of the first layer followed by the second seen through the exchange. -/
theorem Realises.exists_grown_exchange {G₁ G₁' G₂ : PlaneMotion}
    (h : Realises T v f C (slots m) (G₁.trans G₂)) (hleaf : IsStageLeaf f)
    (hwin : stageWindow m ⊆ C) {K₀ : Knot} (hK₀ : MeetsInLines K₀ C (slots m))
    (hG₁ : G₁.SupportedIn (stageWindow m \ leafZone))
    (hG₂ : G₂.SupportedIn (sideStrip m)) (h0 : ∀ z, G₂.toFun z 0 = 0)
    (hfix₁ : ∀ q ∈ slots m, G₁.toFun 1 q = q) (hfix₂ : ∀ q ∈ slots m, G₂.toFun 1 q = q)
    (hfirst : ∀ yp ∈ Ioo (2 : ℝ) 6, ∀ R : Set ℂ,
      (∀ q ∈ R, q.re ∈ Icc (-2 : ℝ) (-1) ∧ q.im ≤ -200) → R.Finite →
      Homotopic univ (insert ⟨0, yp⟩ (slots m) ∪ R) G₁.tracks
        (G₁'.changeCoordinates (stemDrop yp).symm).tracks) :
    ∃ (T₂ : GraphClasper (standardOrientation 3)) (v₂ : Fin T₂.numConstituents)
      (f₂ : Fin 3 → ℝ → ℝ) (yp δ : ℝ),
      T₂.treeDegree = T.treeDegree + 1 ∧ yp ∈ Ioo (2 : ℝ) 6 ∧ (∀ i, ContDiff ℝ ∞ (f₂ i)) ∧
      (∀ i, StrictMono (f₂ i)) ∧
      (∀ a ∈ Icc (-5 : ℝ) 7, ∀ b ∈ Icc (-4 : ℝ) 4,
        f₂ 0 a ∈ Icc (-3 / 2 : ℝ) (-9 / 8) ∧ f₂ 1 b < -200) ∧
      (∀ R ⊆ leafAxis f₂, ∀ Q ⊆ leafSide f₂,
        IsBandConfig (f₂ 1 0) yp δ R Q (slots m)) ∧
      ∀ (F₂ : PlaneMotion) (C' : Set ℂ), IsCompact C' →
        F₂.SupportedIn (C' \ planRect f₂ (-3) 6 (-2) 2) →
        (∀ w ∈ leafSide f₂, F₂.toFun 1 w = w) →
        (∀ w ∈ insert ⟨0, yp⟩ (slots m), F₂.toFun 1 w = w) →
        (∀ R ⊆ leafAxis f₂, ∀ Q ⊆ leafSide f₂, (R ∪ Q).Finite →
          Homotopic univ (insert ⟨0, yp⟩ (slots m) ∪ R ∪ Q)
            ((G₁'.changeCoordinates (stemDrop yp).symm).trans
              ((G₂.changeCoordinates (stemDrop yp).symm).changeCoordinates
                (bandExchange (f₂ 1 0) yp δ))).tracks F₂.tracks) →
        ∃ C'' : Set ℂ, C' ⊆ C'' ∧ Realises T₂ v₂ f₂ C'' (insert ⟨0, yp⟩ (slots m)) F₂ := by
  classical
  have hfm := h.upright.strictMono
  have hwi : ∀ {w : ℂ}, w.re ∈ Ioo (-200 : ℝ) (m + 1) → w.im ∈ Ioo (-200 : ℝ) 200 →
      w ∈ interior C := fun hx hy => interior_mono hwin (mem_interior_stageWindow hx hy)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hSC : slots m ⊆ C := fun q hq => by
    obtain ⟨a, b, c⟩ := re_of_mem_slots hq
    exact interior_subset (hwi ⟨by linarith, by linarith⟩ (by rw [c]; norm_num))
  have hc0 : (⟨f 0 0, f 1 (-11 / 4)⟩ : ℂ) = 0 := by
    rw [hleaf.centre, hleaf.side]; rfl
  have h0₁ : ∀ z, G₁.toFun z 0 = 0 := fun z =>
    hG₁ z 0 fun hm => hm.2 ⟨by norm_num, by norm_num⟩
  -- the layers
  set g₁ : ℂ → ℝ → ℂ := fun q z => if q ∈ slots m then G₁.tracks q z else q with hg₁
  set g₂ : ℂ → ℝ → ℂ := fun q z => if q ∈ slots m then G₂.tracks q z else q with hg₂
  have hG₁C : G₁.SupportedIn C := hG₁.mono fun w hw => hwin hw.1
  have hstrip : sideStrip m ⊆ stageWindow m := fun w hw =>
    ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, by linarith [hw.2.1], by linarith [hw.2.2]⟩
  have hG₂C : G₂.SupportedIn C := hG₂.mono (hstrip.trans hwin)
  have ht₁ : IsTracks C (slots m) g₁ := (PlaneMotion.isTracks_tracks hG₁C hSC hfix₁).congr
    fun q hq => funext fun z => by simp [hg₁, hq]
  have ht₂ : IsTracks C (slots m) g₂ := (PlaneMotion.isTracks_tracks hG₂C hSC hfix₂).congr
    fun q hq => funext fun z => by simp [hg₂, hq]
  obtain ⟨T₂, v₂, f₂, C₂, p, hT, hstrict, hdeg, hup, hCC, hp, hpm, hpin, hplan, hfor, hcov, ψ,
    hψ, hsur⟩ := h.exists_grown (g₁ := g₁) (g₂ := g₂)
      (fun w hw => by
        rcases hw with hw | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        · obtain ⟨i, j, k⟩ := re_of_mem_slots hw
          exact hwi ⟨by linarith, by linarith⟩ (by rw [k]; norm_num)
        · obtain ⟨⟨i, j⟩, k, l⟩ := hleaf.mem_Icc hfm (a := a) (b := b)
            ⟨ha.1, by linarith [ha.2]⟩ ⟨by linarith [hb.1], by linarith [hb.2]⟩
          exact hwi ⟨by show -200 < f 0 a; linarith, by show f 0 a < m + 1; linarith⟩
            ⟨by show -200 < f 1 b; linarith, by show f 1 b < 200; linarith⟩)
      (fun w hw hx => by
        linarith [(re_of_mem_slots hw).1, hx.2, (hleaf.mem_Icc hfm (a := 3) (b := 0)
          ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).1.2])
      hK₀ (fun z => by rw [hc0, PlaneMotion.trans_toFun, h0₁, h0]) ht₁ ht₂
      (fun q hq z => by simp [hg₁, hq]) (fun q hq z => by simp [hg₂, hq])
      (fun q hq z => by
        rw [PlaneMotion.tracks_trans G₁ G₂ (hfix₁ q hq)]
        simp [concat, hg₁, hg₂, hq])
      (fun q hq z hz => by
        obtain ⟨a, b, c⟩ := re_of_mem_slots hq
        have hzone : (G₁.toFun z q) ∉ leafZone := by
          by_cases hm : q ∈ stageWindow m \ leafZone
          · exact (hG₁.mem z hm).2
          · rw [hG₁ z q hm]
            exact fun hl => by linarith [hl.1.2]
        rw [show g₁ q z = G₁.toFun z q by simp [hg₁, hq, PlaneMotion.tracks]] at hz
        refine hzone ?_
        rcases hz with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hhi := (hfm 0).monotone (show (2 : ℝ) ≤ 7 by norm_num)
          exact ⟨⟨hleaf.axis_lo.trans hx.1, hx.2.trans (hhi.trans hleaf.east_le)⟩,
            by rw [hy, hleaf.axis]; norm_num⟩
        · have hhi := ((hfm 1).monotone (show (3 : ℝ) ≤ 4 by norm_num)).trans hleaf.north_le
          rw [hleaf.side] at hy
          exact ⟨by rw [hx, hleaf.centre]; norm_num, hy.1, hy.2.trans hhi⟩)
      (fun q hq z hz => by
        obtain ⟨a, b, c⟩ := re_of_mem_slots hq
        have hmem : G₂.toFun z q ∈ sideStrip m :=
          hG₂.mem z ⟨⟨by linarith, by linarith⟩, by rw [c]; norm_num⟩
        rw [show g₂ q z = G₂.toFun z q by simp [hg₂, hq, PlaneMotion.tracks]] at hz
        rcases hz with ⟨-, hy⟩ | ⟨hx, -⟩
        · rw [hleaf.axis] at hy
          linarith [hmem.2.2]
        · rw [hleaf.bundle_hi] at hx
          linarith [hmem.1.1, hx.2])
  rw [hleaf.centre] at hp
  obtain ⟨px, yp⟩ := p
  obtain rfl : px = 0 := hp
  have hpy : yp ∈ Ioo (2 : ℝ) 6 := by
    have h1 := (hfm 1) (show (0 : ℝ) < 2 by norm_num)
    have h2 := ((hfm 1).monotone (show (3 : ℝ) ≤ 4 by norm_num)).trans hleaf.north_le
    rw [hleaf.axis] at h1
    exact ⟨h1.trans hpm.1, hpm.2.trans_le h2⟩
  have hf₂ := hup.contDiff
  have hm₂ := hup.strictMono
  have hbox : ∀ a ∈ Icc (-5 : ℝ) 7, ∀ b ∈ Icc (-4 : ℝ) 4,
      f₂ 0 a ∈ Icc (-3 / 2 : ℝ) (-9 / 8) ∧ f₂ 1 b < -200 := fun a ha b hb => by
    obtain ⟨-, hx, hy⟩ := hplan _ ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    have := hy _ (hwin (show (⟨0, -200⟩ : ℂ) ∈ stageWindow m from
      ⟨⟨by norm_num, by show (0 : ℝ) ≤ m + 1; linarith⟩, by norm_num⟩))
    rw [hleaf.bundle_lo, hleaf.bundle_hi] at hx
    exact ⟨hx, this⟩
  set L : ℝ := f₂ 1 0 with hL
  set δ : ℝ := min (1 / 4) (min (yp - 2) (L - f₂ 1 (-5 / 2))) with hδ
  have hδm : δ ∈ Ioc (0 : ℝ) (1 / 4) :=
    ⟨lt_min (by norm_num) (lt_min (by linarith [hpy.1])
      (sub_pos.2 ((hm₂ 1) (by norm_num)))), min_le_left _ _⟩
  have haxis : ∀ q ∈ leafAxis f₂, q.re ∈ Icc (-3 / 2 : ℝ) (-9 / 8) ∧ q.im = L := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨(hbox a ⟨by linarith [ha.1], by linarith [ha.2]⟩ 0 (by norm_num)).1, rfl⟩
  have hside : ∀ q ∈ leafSide f₂, q.re ∈ Icc (-3 / 2 : ℝ) (-9 / 8) ∧ q.im ≤ L - δ ∧
      q.im < -200 := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨i, j⟩ := hbox 0 (by norm_num) b ⟨by linarith [hb.1], by linarith [hb.2]⟩
    refine ⟨i, ?_, j⟩
    have h1 := (hm₂ 1).monotone hb.2.le
    have h2 : δ ≤ L - f₂ 1 (-5 / 2) := (min_le_right _ _).trans (min_le_right _ _)
    show f₂ 1 b ≤ L - δ
    linarith
  have hL200 : L < -200 := (hbox 0 (by norm_num) 0 (by norm_num)).2
  have hconf : ∀ R ⊆ leafAxis f₂, ∀ Q ⊆ leafSide f₂, IsBandConfig L yp δ R Q (slots m) :=
    fun R hR Q hQ => ⟨hδm, by
      linarith [(min_le_right (1 / 4 : ℝ) _).trans (min_le_left (yp - 2) (L - f₂ 1 (-5 / 2)))],
      by linarith, fun q hq => haxis q (hR hq),
      fun q hq => ⟨(hside q (hQ hq)).1, (hside q (hQ hq)).2.1⟩,
      fun q hq => ⟨(re_of_mem_slots hq).1, (re_of_mem_slots hq).2.2⟩⟩
  refine ⟨T₂, v₂, f₂, yp, δ, hdeg, hpy, hf₂, hm₂, hbox, hconf,
    fun F₂ C' hC' hsupp hF₂side hF₂fix hhom => ?_⟩
  -- a square that holds both sets, and a ball round it
  obtain ⟨r₀, hr₀⟩ := ((hup.isCompact.union hC').isBounded).subset_closedBall 0
  set r : ℝ := max r₀ 0 with hr
  set C'' : Set ℂ := Metric.closedBall 0 (2 * (r + 3)) with hC''
  have habs : ∀ w ∈ C₂ ∪ C', |w.re| ≤ r ∧ |w.im| ≤ r := fun w hw => by
    have := mem_closedBall_zero_iff.1 (hr₀ hw)
    exact ⟨(Complex.abs_re_le_norm w).trans (this.trans (le_max_left _ _)),
      (Complex.abs_im_le_norm w).trans (this.trans (le_max_left _ _))⟩
  have hbig : ∀ w : ℂ, |w.re| ≤ r + 3 → |w.im| ≤ r + 3 → w ∈ C'' := fun w a b =>
    mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im w).trans (by linarith))
  have hC₂' : ∀ w ∈ C₂ ∪ C', w ∈ C'' := fun w hw => by
    obtain ⟨a, b⟩ := habs w hw
    exact hbig w (by linarith) (by linarith)
  have hC'sub : C' ⊆ C'' := fun w hw => hC₂' w (.inr hw)
  have hpts : ∀ R ⊆ leafAxis f₂, ∀ Q ⊆ leafSide f₂,
      insert ⟨0, yp⟩ (slots m) ∪ R ∪ Q ⊆ interior C₂ := fun R hR Q hQ => by
    rintro q (((rfl | hq) | hq) | hq)
    · exact hpin
    · obtain ⟨a, b, c⟩ := re_of_mem_slots hq
      exact interior_mono hCC (hwi ⟨by linarith, by linarith⟩ (by rw [c]; norm_num))
    · obtain ⟨a, ha, rfl⟩ := hR hq
      exact (hplan _ ⟨(a, 0), ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, by norm_num⟩, rfl⟩).1
    · obtain ⟨b, hb, rfl⟩ := hQ hq
      exact (hplan _ ⟨(0, b),
        ⟨by norm_num, ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩, rfl⟩).1
  have hanti : ∀ {R Q : Set ℂ}, R ⊆ leafAxis f₂ → Q ⊆ leafSide f₂ → ∀ {K : Knot},
      MeetsInLines K C'' (insert ⟨0, yp⟩ (slots m) ∪ R ∪ Q) →
      MeetsInLines K C₂ (insert ⟨0, yp⟩ (slots m) ∪ R ∪ Q) := fun hR hQ K hK =>
    hK.anti (fun w hw => hC₂' w (.inl hw)) hup.isCompact.isClosed (hpts _ hR _ hQ)
  refine ⟨C'', hC'sub, hT, hstrict,
    ⟨hup.kind_eq, hf₂, hm₂, hup.chart_eq, isCompact_closedBall _ _,
      hup.region_subset.trans (interior_mono
        (PlaneMotion.slab_mono fun w hw => hC₂' w (.inl hw))), hup.column_subset⟩,
    hsupp.mono (sdiff_subset_sdiff_left hC'sub), hF₂side, hF₂fix, ?_, hcov,
    fun R hR Q hQ K hK => hfor R hR Q hQ K (hanti hR hQ hK), ψ, hψ,
    fun R hR Q hQ K hK hγ => ?_⟩
  · refine disjoint_left.2 fun w hw hw' => ?_
    obtain ⟨a, ha, rfl⟩ : ∃ x : ℝ × ℝ, x ∈ Icc (-5 : ℝ) 7 ×ˢ Icc (-4 : ℝ) 4 ∧
        (⟨f₂ 0 x.1, f₂ 1 x.2⟩ : ℂ) = w := by
      rcases hw' with ⟨x, ⟨ha, hb⟩, e⟩ | ⟨x, ⟨ha, hb⟩, e⟩
      · exact ⟨x, ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩,
          ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩, e⟩
      · exact ⟨x, ⟨⟨ha.1, by linarith [ha.2]⟩, ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩, e⟩
    have hlow := (hbox _ ha.1 _ ha.2).2
    rcases hw with e | hq
    · have := congrArg Complex.im e
      simp at this
      linarith [hpy.1]
    · have := (re_of_mem_slots hq).2.2
      simp at this
      linarith
  obtain ⟨σ, η, ρ, ξ, hσ, hloop, hτ, K', hK', htype⟩ := hsur R hR Q hQ K (hanti hR hQ hK)
  refine ⟨K', hK', ?_⟩
  set P : Set ℂ := insert ⟨0, yp⟩ (slots m) ∪ R ∪ Q with hP
  have hτ' : IsTracks C'' P (concat (1 / 4) g₁ (carried σ g₂)) :=
    hτ.mono fun w hw => hC₂' w (.inl hw)
  refine ((htype.mono (PlaneMotion.slab_mono fun w hw => hC₂' w (.inl hw))).trans
    (hK.insert_anti (fun w hw => hC₂' w (.inl hw)) (hanti hR hQ hK) hτ' hτ)).trans
    (Homotopic.isotopicNear_insert hK ?_)
  refine (Homotopic.confine (r := r) ?_ (le_max_right _ _)
    (fun q hq z => habs _ (.inl (hτ.mem q hq z))) (fun q hq z => ?_) hbig)
  swap
  · by_cases hqC : q ∈ C' \ planRect f₂ (-3) 6 (-2) 2
    · exact habs _ (.inr (hsupp.mem z hqC).1)
    · rw [PlaneMotion.tracks, hsupp z q hqC]
      exact habs _ (.inl (interior_subset (hpts R hR Q hQ hq)))
  -- the homotopy in the plane
  have hfin : (R ∪ Q).Finite := hK.finite.subset fun q hq => by
    rcases hq with hq | hq
    exacts [.inl (.inr hq), .inr hq]
  refine Homotopic.trans ?_ (hhom R hR Q hQ hfin)
  have hPeq : bandPoints yp R Q (slots m) = P := by
    rw [hP, bandPoints, union_singleton]
  have hcase : ∀ q ∈ P, q ∉ slots m →
      q = ⟨0, yp⟩ ∨ (q.re ∈ Icc (-2 : ℝ) (-1) ∧ q.im < -200) := by
    rintro q (((rfl | hq) | hq) | hq) hns
    · exact .inl rfl
    · exact absurd hq hns
    · obtain ⟨⟨a, b⟩, c⟩ := haxis q (hR hq)
      exact .inr ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · obtain ⟨⟨a, b⟩, -, c⟩ := hside q (hQ hq)
      exact .inr ⟨⟨by linarith, by linarith⟩, c⟩
  have hfirst' : Homotopic univ P g₁ (G₁'.changeCoordinates (stemDrop yp).symm).tracks := by
    have hR' : ∀ q ∈ R ∪ Q, q.re ∈ Icc (-2 : ℝ) (-1) ∧ q.im ≤ -200 := by
      rintro q (hq | hq)
      · obtain ⟨⟨a, b⟩, c⟩ := haxis q (hR hq)
        exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · obtain ⟨⟨a, b⟩, -, c⟩ := hside q (hQ hq)
        exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    have key := hfirst yp hpy (R ∪ Q) hR' hfin
    rw [← union_assoc] at key
    refine (Homotopic.of_eq key.left fun q hq => funext fun z => ?_).symm.trans key
    by_cases hs : q ∈ slots m
    · simp [hg₁, hs]
    · simp only [hg₁, if_neg hs, PlaneMotion.tracks]
      refine hG₁ z q fun hm => ?_
      rcases hcase q hq hs with rfl | ⟨-, hlow⟩
      · exact hm.2 ⟨by norm_num, by show (0 : ℝ) ≤ yp; linarith [hpy.1],
          by show yp ≤ 6; linarith [hpy.2]⟩
      · linarith [hm.1.2.1]
  have hconfR := hconf R hR Q hQ
  have hpm' : (⟨0, yp⟩ : ℂ) ∈ P := .inl (.inl (mem_insert _ _))
  have hRP : R ⊆ P := fun q hq => .inl (.inr hq)
  set ρ' : ℝ → ℝ := if R.Nonempty then ρ else
    fun z => L + (2 - L) * (smoothTransition (3 * z) * smoothTransition (3 - 3 * z)) with hρ'
  have hρR : ∀ q ∈ R, ρ' = ρ := fun q hq => if_pos ⟨q, hq⟩
  have hσeq : ∀ q ∈ P, σ q = bandTracks L yp η ρ' (fun _ => 0) ξ q := fun q hq => funext fun z => by
    rw [← hPeq] at hq
    rcases hconfR.cases hq with rfl | ⟨hR', -⟩ | ⟨hQ', -⟩ | ⟨hS', -⟩
    · rw [hloop.leaf_eq, hleaf.centre, PlaneMotion.bandTracks_point]
    · rw [hloop.bundle_eq q hR', hconfR.tracks_bundle hR', hρR q hR']
    · rw [hloop.rest q (.inr hQ'), hconfR.tracks_below hQ', add_zero]
    · rw [hloop.rest q (.inl hS'), hconfR.tracks_row hS']
  have hηs : η = fun z => (σ ⟨0, yp⟩ z).im := funext fun z => by rw [hloop.leaf_eq]
  have hends : ∀ z ∉ Ioo (0 : ℝ) 1, η z = yp ∧ ρ' z = L ∧ ∀ q ∈ R, ξ q z = q.re := fun z hz => by
    refine ⟨by rw [hηs]; simp [hσ.ends _ hpm' z hz], ?_, fun q hq => ?_⟩
    · by_cases hne : R.Nonempty
      · obtain ⟨q, hq⟩ := hne
        have e := hσ.ends q (hRP hq) z hz
        rw [hloop.bundle_eq q hq] at e
        rw [hρR q hq, ← (haxis q (hR hq)).2, ← e]
      · rw [hρ', if_neg hne]
        rcases not_and_or.1 hz with hz | hz <;> rw [not_lt] at hz
        · simp [smoothTransition.zero_of_nonpos (show 3 * z ≤ 0 by linarith)]
        · simp [smoothTransition.zero_of_nonpos (show 3 - 3 * z ≤ 0 by linarith)]
    · have e := hσ.ends q (hRP hq) z hz
      rw [hloop.bundle_eq q hq] at e
      simpa using congrArg Complex.re e
  have hax : f 1 0 = 2 := hleaf.axis
  have hpass : ∀ q ∈ R, ∀ z, η z ≤ 2 → ρ' z = 2 ∧ 0 < ξ q z := fun q hq z hz => by
    have := hloop.arrived q hq z (hax.symm ▸ hz)
    rw [hax, hleaf.centre] at this
    rwa [hρR q hq]
  have hD : IsBandData L yp R η ρ' (fun _ => 0) ξ := by
    refine ⟨?_, ?_, contDiff_const, fun q hq => ?_,
      fun z hz => ⟨(hends z hz).1, (hends z hz).2.1, rfl, (hends z hz).2.2⟩,
      fun z => by simpa [hleaf.side] using hloop.leaf_mem z, fun z => ?_, fun z => ?_,
      fun q hq z => ?_, hloop.abscissa_lt, fun q hq z hne => ?_, fun q hq z e e' => ?_⟩
    · rw [hηs]
      exact Complex.imCLM.contDiff.comp (hσ.contDiff _ hpm')
    · by_cases hne : R.Nonempty
      · obtain ⟨q, hq⟩ := hne
        rw [hρR q hq, show ρ = fun z => (σ q z).im from funext fun z => by
          rw [hloop.bundle_eq q hq]]
        exact Complex.imCLM.contDiff.comp (hσ.contDiff q (hRP hq))
      · rw [hρ', if_neg hne]
        exact contDiff_const.add (contDiff_const.mul ((smoothTransition.contDiff.comp
          (contDiff_const.mul contDiff_id)).mul (smoothTransition.contDiff.comp
            (contDiff_const.sub (contDiff_const.mul contDiff_id)))))
    · rw [show ξ q = fun z => (σ q z).re from funext fun z => by rw [hloop.bundle_eq q hq]]
      exact Complex.reCLM.contDiff.comp (hσ.contDiff q (hRP hq))
    · by_cases hne : R.Nonempty
      · obtain ⟨q, hq⟩ := hne
        simpa [hρR q hq, hax] using hloop.row_mem z
      · rw [hρ', if_neg hne]
        obtain ⟨a, b⟩ : 0 ≤ smoothTransition (3 * z) * smoothTransition (3 - 3 * z) ∧
            smoothTransition (3 * z) * smoothTransition (3 - 3 * z) ≤ 1 :=
          ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
            mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
              (smoothTransition.le_one _)⟩
        constructor <;> nlinarith
    · refine ⟨le_rfl, sub_nonneg.2 ?_⟩
      by_cases hne : R.Nonempty
      · obtain ⟨q, hq⟩ := hne
        exact (hρR q hq).symm ▸ (hloop.row_mem z).1
      · rw [hρ', if_neg hne]
        have := mul_nonneg (smoothTransition.nonneg (3 * z)) (smoothTransition.nonneg (3 - 3 * z))
        nlinarith
    · have h1 := hloop.abscissa_mem q hq z
      have h2 := (hfm 0).monotone (show (29 / 10 : ℝ) ≤ 7 by norm_num)
      rw [hleaf.bundle_lo] at h1
      exact ⟨by linarith [h1.1], by linarith [h1.2, hleaf.east_le]⟩
    · rw [hρR q hq, ← hax]
      exact hloop.row_of_ne q hq z hne
    · have hle : η z ≤ 2 := by
        rw [e', hρR q hq, ← hax]
        exact (hloop.row_mem z).2
      linarith [(hpass q hq z hle).2]
  have hwait : ∀ z ∈ Icc (1 / 3 : ℝ) (2 / 3), η z = 0 ∧ ρ' z = 2 ∧
      ∀ q ∈ R, ξ q z = ξ q (1 / 2) := fun z hz => by
    have hRw : ∀ q ∈ R, ξ q z = ξ q (1 / 2) ∧ ρ z = ρ (1 / 2) := fun q hq => by
      have e := hloop.wait q (hRP hq) z hz
      rw [hloop.bundle_eq q hq, hloop.bundle_eq q hq, Complex.mk.injEq] at e
      exact e
    refine ⟨?_, ?_, fun q hq => (hRw q hq).1⟩
    · have e := hloop.wait ⟨0, yp⟩ hpm' z hz
      rw [hloop.leaf_eq, hloop.leaf_eq, hloop.leaf_half, hleaf.side, Complex.mk.injEq] at e
      exact e.2
    · by_cases hne : R.Nonempty
      · obtain ⟨q, hq⟩ := hne
        rw [hρR q hq, (hRw q hq).2, hloop.row_half, hax]
      · rw [hρ', if_neg hne]
        simp [smoothTransition.one_of_one_le (show 1 ≤ 3 * z by linarith [hz.1]),
          smoothTransition.one_of_one_le (show 1 ≤ 3 - 3 * z by linarith [hz.2])]
  have hsecond := hconfR.homotopic_carried (C := univ) (subset_univ _) (fun _ _ _ => mem_univ _)
    (fun _ _ _ _ => mem_univ _) (G := G₂) (hG₂.mono (subset_univ _))
    (fun w hw => ?_) hfix₂ (fun _ _ _ _ => mem_univ _) hD hpass hwait
  swap
  · rcases hw with rfl | hw | hw
    · exact h0 1
    · exact hG₂ 1 w fun hm => by linarith [hm.2.2]
    · exact hG₂ 1 w fun hm => by linarith [hm.1.1]
  rw [hPeq] at hsecond
  have hsecond' : Homotopic univ P (carried σ g₂)
      ((G₂.changeCoordinates (stemDrop yp).symm).changeCoordinates
        (bandExchange L yp δ)).tracks := by
    refine (Homotopic.of_eq hsecond.left (δ := carried σ g₂)
      fun q hq => funext fun z => ?_).symm.trans
          (hsecond.trans (Homotopic.of_eq hsecond.right fun q _ => ?_))
    · simp only [carried, ← hσeq q hq]
      congr 2
      by_cases hs : σ q (1 / 2) ∈ slots m
      · exact (if_pos hs).symm
      simp only [hg₂, if_neg hs, PlaneMotion.tracks]
      by_cases hqs : q ∈ slots m
      · exact absurd (by rw [hloop.rest q (.inl hqs)]; exact hqs) hs
      rw [← hPeq] at hq
      rcases hconfR.cases hq with rfl | ⟨hR', -⟩ | ⟨hQ', -⟩ | ⟨hS', -⟩
      · rw [hloop.leaf_eq, hloop.leaf_half, hleaf.centre, hleaf.side]
        exact h0 _
      · rw [hloop.bundle_eq q hR', hloop.row_half, hax]
        refine hG₂ _ _ fun hm => ?_
        linarith [show (2 : ℝ) ≤ 1 from hm.2.2]
      · rw [hloop.rest q (.inr hQ')]
        exact hG₂ _ q fun hm => by linarith [hm.2.1, (hside q (hQ hQ')).2.2]
      · exact absurd hS' hqs
    · funext z
      simp only [PlaneMotion.tracks, changeCoordinates_bandMotion_symm hG₂ hδm]
  refine ((hfirst'.left.homotopic_concat_concat hsecond'.left (a := 1 / 4) (by norm_num)
    (b := 1 / 2) (by norm_num)).trans (hfirst'.concat hsecond' (by norm_num))).trans ?_
  refine Homotopic.of_eq (hfirst'.right.concat hsecond'.right (by norm_num)) fun q hq => ?_
  exact (PlaneMotion.tracks_trans _ _ (hfirst'.right.ends q hq 1 (by simp))).symm

end Canon.Clasper
