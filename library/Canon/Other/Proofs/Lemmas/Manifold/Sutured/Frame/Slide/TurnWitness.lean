import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.ChordTree
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.TurnSides

/-!
# Witnesses at the first turn

Above the first turning gap the segment at `t = 5/2` sees both sides of the sheet at each level.
So with a connected set at the gap that reaches what is seen against the direction of the turn,
and a two sided set beyond, it is a witness.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.isTwoSided_segment_union`
* `Canon.Sutured.Frame.Slides.IsSlid.subset_innerStrip_or_disjoint`
* `Canon.Sutured.Frame.Slides.IsSlid.exists_joining`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.Slides

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N} [T2Space N] [IsManifold (𝓡 3) ∞ N]
  {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ} {b : S.Index} {m n x₀ hi : ℝ}
  {s : ℝ → ℝ}

/-- Two signs agree if both agree with a third. -/
private theorem mul_pos_of_mul_pos {a c v : ℝ} (h₁ : 0 < a * c) (h₂ : 0 < c * v) : 0 < a * v :=
  (mul_pos_iff_of_pos_left (lt_of_le_of_ne' (sq_nonneg c) (by
    rintro h0; simp [pow_eq_zero_iff two_ne_zero |>.1 h0] at h₁))).1
    (show 0 < c ^ 2 * (a * v) by nlinarith [mul_pos h₁ h₂])

namespace IsSlid

variable (h : S.IsSlid F₂ G σ ψ φ')
include h

omit [IsManifold (𝓡 3) ∞ N] in
/-- The segment above the gap of the first turn, a connected set at the gap that reaches what is
seen against the direction `s hi`, and a two sided set beyond it form a witness. -/
theorem isTwoSided_segment_union (hs : ∀ p ∈ slideBox (S.len b), p.1.re ≤ 1 → p.2 ∈ S.levels b →
      0 < s p.2 * deriv (fun x => (φ (S.chart b (p.1, x))).im) p.2)
    (hplanar : ∀ b, ∀ z ∈ S.baseSquare b, φ z = 1 →
      (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
    (ht : S.IsFirstTurn b s x₀ hi) (hn : n ∈ S.slopes b) {y : ℝ}
    (hy : 0 ≤ y) (hyhi : y < hi) (hgap : ∀ k ∈ S.levels b, k < hi → k < y) {K V₁ : Set N}
    (hKc : IsCompact K) (hKp : IsPreconnected K) (hyK : S.point b n (5 / 2, y) ∈ K)
    (hev : ((∀ z ∈ K, φ' z ≠ 1) ∧ V₁ = ∅ ∧ ∃ u ∈ K, P.height u = 0 ∧ s hi * P.sign u ≤ 0) ∨
      ∃ a ∈ K, φ' a = 1 ∧ 0 < P.height a ∧ (∀ z ∈ K, φ' z = 1 → z = a) ∧
        IsPreconnected (K \ {a}) ∧ (∃ᶠ w in 𝓝 a, w ∈ K ∧ 0 < s hi * (φ' w).im) ∧
        P.IsTwoSided φ' {a} V₁ ∧ a ∈ V₁ ∧ ∃ᶠ w in 𝓝 a, w ∈ V₁ ∧ s hi * (φ' w).im < 0) :
    P.IsTwoSided φ' (S.screenArc F₂ φ' b n)
      ((fun x => S.point b n (5 / 2, x)) '' Icc y (S.top b) ∪ K ∪ V₁) := by
  have htop := S.top_mem_Ioo b
  have hhiI := S.level_mem_Ioc ht.mem
  set p := fun x => S.point b n (5 / 2, x)
  set L := p '' Icc y (S.top b)
  set V := L ∪ K ∪ V₁
  have hI : Icc y (S.top b) ⊆ Icc 0 1 := Icc_subset_Icc hy (by linarith [htop.2])
  have hpc : ContinuousOn p (Icc 0 1) :=
    (S.continuousOn_point hn).comp (by fun_prop) fun x hx => S.mem_slidStrip hx
  have hlev : ∀ x ∈ Icc (0 : ℝ) 1, φ' (p x) = 1 → x ∈ S.levels b := fun x hx h1 =>
    (S.mem_levels_of_two_le hn (S.mem_slidStrip hx) (by norm_num)).1
      (h.eq_one_of_eq_one (h.point_mem hn (S.mem_slidStrip hx)) h1)
  have hnotlev : ∀ x ∈ Icc y (S.top b), x < hi → φ' (p x) ≠ 1 := fun x hx hxhi h1 =>
    (hgap x (hlev x (hI hx) h1) hxhi).not_ge hx.1
  have hyI : y ∈ Icc y (S.top b) := ⟨le_rfl, by linarith [hhiI.2]⟩
  have hy1 : φ' (p y) ≠ 1 := hnotlev y hyI hyhi
  have hsne : s hi ≠ 0 := fun h0 => by simpa [h0] using ht.climb hi ht.mem le_rfl
  have hsub : K ⊆ V ∧ L ⊆ V ∧ V₁ ⊆ V :=
    ⟨fun z hz => .inl (.inr hz), fun z hz => .inl (.inl hz), subset_union_right⟩
  have hLc : IsCompact L := isCompact_Icc.image_of_continuousOn (hpc.mono hI)
  have hLp : IsPreconnected L := isPreconnected_Icc.image _ (hpc.mono hI)
  have hLKp : IsPreconnected (L ∪ K) :=
    IsPreconnected.union (p y) (mem_image_of_mem _ hyI) hyK hLp hKp
  -- at a level inside the segment both sides are seen
  have hnear : ∀ x ∈ Icc y (S.top b), φ' (p x) = 1 → ∀ U ∈ 𝓝 x, ∀ r : ℝ, 0 < r * s x →
      (x < S.top b → ∃ᶠ x' in 𝓝[>] x, x' ∈ U ∧ x' ∈ Icc y (S.top b) ∧
        0 < r * (φ' (p x')).im) ∧
      (y < x → ∃ᶠ x' in 𝓝[<] x, x' ∈ U ∧ x' ∈ Icc y (S.top b) ∧
        r * (φ' (p x')).im < 0) := by
    intro x hx h1 U hU r hr
    have hcl := h.eventually_climb hs hn (hI hx) h1
    refine ⟨fun hlt => Eventually.frequently ?_, fun hlt => Eventually.frequently ?_⟩
    · filter_upwards [hcl.filter_mono (nhdsGT_le_nhdsNE x), nhdsWithin_le_nhds hU,
        Ioo_mem_nhdsGT hlt] with x' h' hxU hx'
      have hx'I : x' ∈ Icc y (S.top b) := ⟨hx.1.trans hx'.1.le, hx'.2.le⟩
      have := h' (hI hx'I)
      refine ⟨hxU, hx'I, ?_⟩
      have hd : 0 < x' - x := sub_pos.2 hx'.1
      by_contra! hle
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd.le hr.le) hle, mul_pos hd hr,
        mul_pos hr this, sq_nonneg (s x)]
    · filter_upwards [hcl.filter_mono (nhdsLT_le_nhdsNE x), nhdsWithin_le_nhds hU,
        Ioo_mem_nhdsLT hlt] with x' h' hxU hx'
      have hx'I : x' ∈ Icc y (S.top b) := ⟨hx'.1.le, hx'.2.le.trans hx.2⟩
      have := h' (hI hx'I)
      refine ⟨hxU, hx'I, ?_⟩
      have hd : 0 < x - x' := sub_pos.2 hx'.2
      by_contra! hle
      nlinarith [mul_nonneg (mul_nonneg hd.le hr.le) hle, mul_pos hd hr,
        mul_pos hr this, sq_nonneg (s x)]
  -- the lowest part: the segment below `hi` and the set at the gap
  set R := (p '' Ico y hi) ∪ (K \ φ' ⁻¹' {1})
  have hRpre : IsPreconnected R := by
    have hIco : Ico y hi ⊆ Icc 0 1 := fun x hx => hI ⟨hx.1, hx.2.le.trans hhiI.2⟩
    refine IsPreconnected.union (p y) (mem_image_of_mem _ ⟨le_rfl, hyhi⟩) ⟨hyK, hy1⟩
      (isPreconnected_Ico.image _ (hpc.mono hIco)) ?_
    rcases hev with ⟨hoff, -, -⟩ | ⟨a, haK, ha1, -, honly, hKa, -⟩
    · convert hKp using 1
      exact sdiff_eq_left.2 (disjoint_left.2 fun z hz => hoff z hz)
    · convert hKa using 1
      ext z
      exact ⟨fun hz => ⟨hz.1, fun hza => hz.2 (hza ▸ ha1)⟩,
        fun hz => ⟨hz.1, fun h1 => hz.2 (honly z hz.1 h1)⟩⟩
  have hRV : R ⊆ V \ φ' ⁻¹' {1} := union_subset
    (image_subset_iff.2 fun x hx =>
      have hx' : x ∈ Icc y (S.top b) := ⟨hx.1, hx.2.le.trans hhiI.2⟩
      ⟨hsub.2.1 (mem_image_of_mem _ hx'), hnotlev x hx' hx.2⟩)
    fun z hz => ⟨hsub.1 hz.1, hz.2⟩
  refine ⟨(hLc.union hKc).union ?_, ?_, ?_, ?_⟩
  · rcases hev with ⟨-, rfl, -⟩ | ⟨a, -, -, -, -, -, -, hV₁, -⟩
    exacts [isCompact_empty, hV₁.isCompact]
  · rcases hev with ⟨-, rfl, -⟩ | ⟨a, haK, -, -, -, -, -, hV₁, ha, -⟩
    exacts [by simpa [V] using hLKp,
      IsPreconnected.union a (.inr haK) ha hLKp hV₁.isPreconnected]
  · rintro z hz h1
    rcases hz with (⟨x, hx, rfl⟩ | hzK) | hz1
    · have hxhi : hi ≤ x := not_lt.1 fun hlt => hnotlev x hx hlt h1
      have hxl := hlev x (hI hx) h1
      obtain ⟨h0, hzero⟩ := S.height_point_nonneg hn (S.mem_slidStrip (hI hx))
      refine ⟨h0.lt_of_ne' fun he => (S.level_mem_Ioc hxl).1.ne' (hzero.1 he), ?_⟩
      rcases hx.2.eq_or_lt with rfl | hxtop
      · exact .inl (h.topArc_mem_screenArc hn (S.top_mem_slidStrip hn).1
          (S.top_mem_slidStrip hn).2)
      refine .inr fun r hr => frequently_nhds_iff.2 fun U hxU hU => ?_
      have hyx : y < x := hyhi.trans_le hxhi
      have hsx : s x ≠ 0 := fun h0 => by simpa [h0] using ht.climb x hxl hxhi
      have hU' : p ⁻¹' U ∈ 𝓝 x :=
        (hpc.continuousAt (Icc_mem_nhds (hy.trans_lt hyx)
          (by linarith [htop.2]))).preimage_mem_nhds (hU.mem_nhds hxU)
      rcases (mul_ne_zero hr hsx).lt_or_gt with hneg | hpos
      · obtain ⟨x', hx'U, hx'I, hval⟩ := ((hnear x hx h1 _ hU' (-r) (by linarith)).2 hyx).exists
        exact ⟨_, hx'U, hsub.2.1 (mem_image_of_mem _ hx'I), by linarith⟩
      · obtain ⟨x', hx'U, hx'I, hval⟩ := ((hnear x hx h1 _ hU' r hpos).1 hxtop).exists
        exact ⟨_, hx'U, hsub.2.1 (mem_image_of_mem _ hx'I), hval⟩
    · rcases hev with ⟨hoff, -, -⟩ | ⟨a, -, -, hah, honly, -, hKfr, -, -, hVfr⟩
      · exact absurd h1 (hoff z hzK)
      obtain rfl := honly z hzK h1
      refine ⟨hah, .inr fun r hr => ?_⟩
      rcases (mul_ne_zero hr hsne).lt_or_gt with hneg | hpos
      · exact hVfr.mono fun w hw => ⟨hsub.2.2 hw.1,
          mul_pos_of_mul_pos (c := -s hi) (by linarith) (by linarith [hw.2])⟩
      · exact hKfr.mono fun w hw => ⟨hsub.1 hw.1, mul_pos_of_mul_pos hpos hw.2⟩
    · rcases hev with ⟨-, rfl, -⟩ | ⟨a, haK, ha1, hah, honly, -, hKfr, hV₁, -, hVfr⟩
      · exact hz1.elim
      obtain ⟨hh, hside⟩ := hV₁.sides z hz1 h1
      refine ⟨hh, .inr fun r hr => ?_⟩
      rcases hside with hza | hfr
      · obtain rfl : z = a := hza
        rcases (mul_ne_zero hr hsne).lt_or_gt with hneg | hpos
        · exact hVfr.mono fun w hw => ⟨hsub.2.2 hw.1,
            mul_pos_of_mul_pos (c := -s hi) (by linarith) (by linarith [hw.2])⟩
        · exact hKfr.mono fun w hw => ⟨hsub.1 hw.1, mul_pos_of_mul_pos hpos hw.2⟩
      · exact (hfr r hr).mono fun w hw => ⟨hsub.2.2 hw.1, hw.2⟩
  · intro w hw hw1 τ hτ
    set C := connectedComponentIn (V \ φ' ⁻¹' {1}) w
    rcases hw with hwLK | hwV₁
    swap
    · rcases hev with ⟨-, rfl, -⟩ | ⟨a, -, -, -, -, -, -, hV₁, -, -⟩
      · exact hwV₁.elim
      have hC : connectedComponentIn (V₁ \ φ' ⁻¹' {1}) w ⊆ C :=
        connectedComponentIn_mono _ (sdiff_subset_sdiff_left hsub.2.2)
      rcases hV₁.seen w hwV₁ hw1 τ hτ with ⟨u, hu, hu'⟩ | ⟨z, hz, hz1, hfr⟩
      · exact .inl ⟨u, hC hu, hu'⟩
      · exact .inr ⟨z, hsub.2.2 hz, hz1, hfr.mono fun u hu => ⟨hC hu.1, hu.2⟩⟩
    by_cases hwR : w ∈ R
    · have hC : R ⊆ C := hRpre.subset_connectedComponentIn hwR hRV
      rcases (mul_ne_zero hτ hsne).lt_or_gt with hneg | hpos
      · -- the level `hi` from below
        have hhi' : hi ∈ Icc y (S.top b) := ⟨hyhi.le, hhiI.2⟩
        have hh1 : φ' (p hi) = 1 :=
          (connectedComponentIn_subset _ _ (h.point_mem_levelArc (hplanar b) hn ht.mem)).2
        refine .inr ⟨p hi, hsub.2.1 (mem_image_of_mem _ hhi'), hh1,
          frequently_nhds_iff.2 fun U hxU hU => ?_⟩
        have hU' : p ⁻¹' U ∈ 𝓝 hi := (hpc.continuousAt (Icc_mem_nhds (hy.trans_lt hyhi)
          (by linarith [htop.2, hhiI.2]))).preimage_mem_nhds (hU.mem_nhds hxU)
        obtain ⟨x', ⟨hx'U, hx'I, hval⟩, hx'lt⟩ := (((hnear hi hhi' hh1 _ hU' (-τ)
          (by linarith)).2 hyhi).and_eventually (eventually_mem_nhdsWithin)).exists
        exact ⟨_, hx'U, hC (.inl (mem_image_of_mem _ ⟨hx'I.1, hx'lt⟩)), by linarith⟩
      · rcases hev with ⟨hoff, -, u, huK, hu0, hus⟩ | ⟨a, haK, ha1, -, -, -, hKfr, -⟩
        · refine .inl ⟨u, hC (.inr ⟨huK, hoff u huK⟩), hu0, not_lt.1 fun hu => ?_⟩
          exact hus.not_gt (mul_pos_of_mul_pos (c := τ) (by linarith) hu)
        · refine .inr ⟨a, hsub.1 haK, ha1, hKfr.mono fun u hu => ⟨hC (.inr ⟨hu.1, fun h1 => ?_⟩),
            ?_⟩⟩
          · simp [show φ' u = 1 from h1] at hu
          · exact (mul_pos_of_mul_pos hpos hu.2).le
    -- between two levels that climb alike
    obtain ⟨x, hx, rfl⟩ : w ∈ L := hwLK.resolve_right fun hK => hwR (.inr ⟨hK, hw1⟩)
    have hxhi : hi ≤ x := not_lt.1 fun hlt => hwR (.inl (mem_image_of_mem _ ⟨hx.1, hlt⟩))
    have hxlev : x ∉ S.levels b := fun hl => hw1
      (connectedComponentIn_subset _ _ (h.point_mem_levelArc (hplanar b) hn hl)).2
    obtain ⟨lo, hlo, hlmax⟩ := Finset.exists_max_image ((S.levels b).filter (· ≤ x)) id
      ⟨hi, by simp [ht.mem, hxhi]⟩
    obtain ⟨up, hup, humin⟩ := Finset.exists_min_image ((S.levels b).filter (x ≤ ·)) id
      ⟨S.top b, by simp [(S.isSlideChart b).top_mem.1, hx.2]⟩
    simp only [Finset.mem_filter, id] at hlo hlmax hup humin
    have hlox : lo < x := hlo.2.lt_of_ne fun he => hxlev (he ▸ hlo.1)
    have hxup : x < up := hup.2.lt_of_ne fun he => hxlev (he ▸ hup.1)
    have hhilo : hi ≤ lo := hlmax hi ⟨ht.mem, hxhi⟩
    have hupt : up ≤ S.top b := (S.level_mem_Ioc hup.1).2
    have hloI : lo ∈ Icc y (S.top b) := ⟨by linarith, by linarith⟩
    have hupI : up ∈ Icc y (S.top b) := ⟨by linarith, hupt⟩
    have hC : p '' Ioo lo up ⊆ C := by
      refine (isPreconnected_Ioo.image _ (hpc.mono fun z hz =>
        hI ⟨hloI.1.trans hz.1.le, hz.2.le.trans hupt⟩)).subset_connectedComponentIn
        (mem_image_of_mem _ ⟨hlox, hxup⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      have hzI : z ∈ Icc y (S.top b) := ⟨hloI.1.trans hz.1.le, hz.2.le.trans hupt⟩
      refine ⟨hsub.2.1 (mem_image_of_mem _ hzI), fun h1 => ?_⟩
      rcases le_total z x with hzx | hzx
      · linarith [hlmax z ⟨hlev z (hI hzI) h1, hzx⟩, hz.1]
      · linarith [humin z ⟨hlev z (hI hzI) h1, hzx⟩, hz.2]
    have hloc := ht.climb lo hlo.1 hhilo
    have hupc := ht.climb up hup.1 (hhilo.trans (by linarith))
    rcases (mul_ne_zero hτ hsne).lt_or_gt with hneg | hpos
    · have hh1 : φ' (p up) = 1 :=
        (connectedComponentIn_subset _ _ (h.point_mem_levelArc (hplanar b) hn hup.1)).2
      refine .inr ⟨p up, hsub.2.1 (mem_image_of_mem _ hupI), hh1,
        frequently_nhds_iff.2 fun U hxU hU => ?_⟩
      have hU' : p ⁻¹' U ∈ 𝓝 up := (hpc.continuousAt (Icc_mem_nhds (by linarith)
        (by linarith [htop.2]))).preimage_mem_nhds (hU.mem_nhds hxU)
      have hr : 0 < -τ * s up :=
        mul_pos_of_mul_pos (c := s hi) (by linarith) (by linarith)
      obtain ⟨x', ⟨hx'U, hx'I, hval⟩, hx'⟩ := (((hnear up hupI hh1 _ hU' (-τ) hr).2
        (by linarith)).and_eventually (Ioo_mem_nhdsLT (hlox.trans hxup))).exists
      exact ⟨_, hx'U, hC (mem_image_of_mem _ hx'), by linarith⟩
    · have hh1 : φ' (p lo) = 1 :=
        (connectedComponentIn_subset _ _ (h.point_mem_levelArc (hplanar b) hn hlo.1)).2
      refine .inr ⟨p lo, hsub.2.1 (mem_image_of_mem _ hloI), hh1,
        frequently_nhds_iff.2 fun U hxU hU => ?_⟩
      have hU' : p ⁻¹' U ∈ 𝓝 lo := (hpc.continuousAt (Icc_mem_nhds (by linarith)
        (by linarith [htop.2]))).preimage_mem_nhds (hU.mem_nhds hxU)
      have hr : 0 < τ * s lo := mul_pos_of_mul_pos hpos (by linarith)
      obtain ⟨x', ⟨hx'U, hx'I, hval⟩, hx'⟩ := (((hnear lo hloI hh1 _ hU' τ hr).1
        (by linarith)).and_eventually (Ioo_mem_nhdsGT (hlox.trans hxup))).exists
      exact ⟨_, hx'U, hC (mem_image_of_mem _ hx'), hval.le⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- A connected part of the discs that misses the segments, and what is beyond the top arcs on
the strips of a core, lies in one inner strip or misses them all. -/
theorem subset_innerStrip_or_disjoint {C : Set N} (hC : IsPreconnected C)
    (hCd : C ⊆ discSet P F₂.core F₂.disc) (hseg : Disjoint C (S.segments b))
    (hbeyond : ∀ k ∈ S.slopes b, ∀ q ∈ slidStrip (S.shape b) k, S.point b k q ∈ C →
      q.2 ≤ S.arc b (slidRay (S.shift b) k q).1.re) :
    (∃ k ∈ S.slopes b, C ⊆ S.innerStrip b k) ∨
      ∀ k ∈ S.slopes b, Disjoint C (S.innerStrip b k) := by
  by_contra! hno
  obtain ⟨k, hk, hmeet⟩ := hno.2
  obtain ⟨z₀, hz₀C, hz₀⟩ := not_disjoint_iff.1 hmeet
  refine hno.1 k hk fun w hw => by_contra fun hwW => ?_
  have hWc := S.isClosed_innerStrip hk
  set U := interior ((discSet P F₂.core F₂.disc)ᶜ ∪ S.innerStrip b k)
  have hmemU : ∀ z ∈ C, z ∈ S.innerStrip b k → z ∈ U := by
    rintro _ hzC ⟨q, ⟨hq, hq52⟩, rfl⟩
    have hlt : q.1 < 5 / 2 := hq52.lt_of_ne fun he => hseg.le_bot ⟨hzC,
      mem_iUnion₂.2 ⟨k, hk, q.2, hq.2, congrArg (S.point b k) (Prod.ext he.symm rfl)⟩⟩
    have hx : q.2 < 1 := by
      linarith [hbeyond k hk q hq hzC, (S.isSlideChart b).top_arc_le
        (slidRay (S.shift b) k q).1.re, (S.top_mem_Ioo b).2]
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [h.eventually_eq_point hk hq (by linarith) hx
      ((isOpen_lt continuous_fst continuous_const).mem_nhds
        (show q ∈ {v : ℝ × ℝ | v.1 < 5 / 2} from hlt))] with z hz
    refine (em (z ∈ discSet P F₂.core F₂.disc)).symm.imp id fun hzd => ?_
    obtain ⟨v, hv, rfl⟩ := hz hzd
    exact ⟨v, ⟨hv.1, (show v.1 < 5 / 2 from hv.2).le⟩, rfl⟩
  obtain ⟨z, hzC, hzU, hzW⟩ := hC U (S.innerStrip b k)ᶜ isOpen_interior hWc.isOpen_compl
    (fun z hz => (em (z ∈ S.innerStrip b k)).imp (hmemU z hz) id)
    ⟨z₀, hz₀C, hmemU z₀ hz₀C hz₀⟩ ⟨w, hw, hwW⟩
  exact (interior_subset hzU).elim (fun h' => h' (hCd hzC)) hzW

variable [SigmaCompactSpace N]

/-- From a point of the closure of the piece of the gap, off the segments if it is on the sheet, a
compact connected set runs in the piece to its first point on a segment. -/
theorem exists_joining (ht : S.IsFirstTurn b s x₀ hi) (hm : m ∈ S.slopes b) {e : N}
    (he : e ∈ closure
      (connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1}) (S.point b m (5 / 2, x₀))))
    (hoff : φ' e = 1 → e ∉ S.segments b) :
    ∃ n ∈ S.slopes b, ∃ y ∈ Icc (0 : ℝ) 1, ∃ K, IsCompact K ∧ IsPreconnected K ∧ e ∈ K ∧
      S.point b n (5 / 2, y) ∈ K ∧ IsPreconnected (K \ {e}) ∧
      IsPreconnected (K \ {S.point b n (5 / 2, y)}) ∧
      S.point b n (5 / 2, y) ∈
        connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1}) (S.point b m (5 / 2, x₀)) ∧
      K \ {e} ⊆
        connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1}) (S.point b m (5 / 2, x₀)) ∧
      Disjoint (K \ {S.point b n (5 / 2, y)}) (S.segments b) ∧
      (S.point b n (5 / 2, y) ≠ e →
        S.point b n (5 / 2, y) ∈ closure (K \ {S.point b n (5 / 2, y)})) := by
  set p₀ := S.point b m (5 / 2, x₀)
  set Y := connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1}) p₀
  have hp₀ : p₀ ∈ discSet P F₂.core F₂.disc \ φ' ⁻¹' {1} := by_contra fun hp => by
    simp [Y, connectedComponentIn_eq_empty hp] at he
  have hseg : ∀ z, z ∈ S.segments b ↔
      ∃ n ∈ S.slopes b, ∃ y ∈ Icc (0 : ℝ) 1, S.point b n (5 / 2, y) = z := fun z => by
    simp [segments]
  obtain ⟨q, hq, hqc, hqi⟩ := h.isTransversal.exists_disc_closure_component h.isSheet hp₀
  obtain ⟨u, hu, rfl⟩ := hqc.symm.subset he
  obtain ⟨v, hv, hqv⟩ := hqc.symm.subset (subset_closure (mem_connectedComponentIn hp₀))
  rw [mem_closedBall_zero_iff] at hu hv
  -- the path through the centre
  set c : ℝ → ℂ := fun t => max (1 - 2 * t) 0 • u + max (2 * t - 1) 0 • v
  have hcball : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ closedBall (0 : ℂ) 1 ∧
      (t ∈ Ioo (0 : ℝ) 1 → c t ∈ ball (0 : ℂ) 1) := fun t htI => by
    have hle : ‖c t‖ ≤ |1 - 2 * t| := by
      rcases le_total (2 * t) 1 with h' | h'
      · simp only [c, max_eq_left (sub_nonneg.2 h'), max_eq_right (sub_nonpos.2 h'), zero_smul,
          add_zero, norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) hu
      · simp only [c, max_eq_right (sub_nonpos.2 h'), max_eq_left (sub_nonneg.2 h'), zero_smul,
          zero_add, norm_smul, Real.norm_eq_abs, abs_sub_comm (1 : ℝ)]
        exact mul_le_of_le_one_right (abs_nonneg _) hv
    exact ⟨mem_closedBall_zero_iff.2 (hle.trans (abs_le.2 ⟨by linarith [htI.2],
      by linarith [htI.1]⟩)), fun htI' => mem_ball_zero_iff.2 (hle.trans_lt (abs_lt.2
      ⟨by linarith [htI'.2], by linarith [htI'.1]⟩))⟩
  set γ := fun t => q (c t)
  have hγc : ContinuousOn γ (Icc 0 1) :=
    hq.continuousOn.comp (by fun_prop) fun t htI => (hcball t htI).1
  have hγ0 : γ 0 = q u := by simp [γ, c]
  have hγ1 : γ 1 = p₀ := by norm_num [γ, c, hqv]
  have hγY : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∈ Y := fun t htI => by
    rcases htI.2.eq_or_lt with rfl | hlt
    · exact hγ1 ▸ mem_connectedComponentIn hp₀
    · exact hqi (mem_image_of_mem _ ((hcball t ⟨htI.1.le, htI.2⟩).2 ⟨htI.1, hlt⟩))
  by_cases heS : q u ∈ S.segments b
  · obtain ⟨n, hn, y, hy, hne⟩ := (hseg _).1 heS
    have hdisc : q u ∈ discSet P F₂.core F₂.disc := hne ▸ h.point_mem hn (S.mem_slidStrip hy)
    have hmem : q u ∈ Y := by
      have h1 : q u ∉ φ' ⁻¹' {1} := fun h1 => hoff h1 heS
      obtain ⟨W, hW, huW, hWU, hconn, -⟩ := F₂.exists_disc_box hdisc
        ((isClosed_singleton.preimage h.isSheet.contMDiff.continuous).isOpen_compl.mem_nhds h1)
      obtain ⟨z, hzW, hzY⟩ := mem_closure_iff.1 he W hW huW
      rw [show Y = _ from connectedComponentIn_eq hzY]
      exact hconn.subset_connectedComponentIn ⟨hzW, (connectedComponentIn_subset _ _ hzY).1⟩
        (fun w hw => show w ∈ _ \ _ from ⟨hw.2, hWU hw.1⟩) ⟨huW, hdisc⟩
    rw [← hne] at hmem ⊢
    exact ⟨n, hn, y, hy, {S.point b n (5 / 2, y)}, isCompact_singleton, isPreconnected_singleton,
      rfl, rfl, by simp [isPreconnected_empty], by simp [isPreconnected_empty], hmem,
      by simp, by simp, fun hne' => absurd rfl hne'⟩
  -- the first point on a segment, and the last point at the start before it
  have hSc : IsClosed (S.segments b) :=
    (S.slopes b).finite_toSet.isClosed_biUnion fun n hn =>
      (isCompact_Icc.image_of_continuousOn ((S.continuousOn_point hn).comp (by fun_prop)
        fun y hy => S.mem_slidStrip hy)).isClosed
  have hne1 : (Icc 0 1 ∩ γ ⁻¹' S.segments b).Nonempty :=
    ⟨1, right_mem_Icc.2 zero_le_one, (hseg _).2 ⟨m, hm, x₀, ht.mem_Icc, hγ1.symm⟩⟩
  obtain ⟨T, ⟨hTI, hTS⟩, hTmin⟩ := (isCompact_Icc.of_isClosed_subset
    (hγc.preimage_isClosed_of_isClosed isClosed_Icc hSc) inter_subset_left).exists_isLeast hne1
  have hT0 : 0 < T := hTI.1.lt_of_ne fun h0 => heS (hγ0 ▸ h0 ▸ hTS)
  have hIT : Icc 0 T ⊆ Icc 0 1 := Icc_subset_Icc_right hTI.2
  obtain ⟨T₀, ⟨hT₀I, hT₀e⟩, hT₀max⟩ := (isCompact_Icc.of_isClosed_subset
    ((hγc.mono hIT).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := q u))) inter_subset_left).exists_isGreatest
    ⟨0, left_mem_Icc.2 hT0.le, hγ0⟩
  have hγT : γ T ≠ q u := fun h' => heS (h' ▸ hTS)
  have hT₀T : T₀ < T := hT₀I.2.lt_of_ne fun h' => hγT (h' ▸ hT₀e)
  obtain ⟨n, hn, y, hy, hny⟩ := (hseg _).1 hTS
  have hJ : Icc T₀ T ⊆ Icc 0 1 := fun t htI => hIT ⟨hT₀I.1.trans htI.1, htI.2⟩
  have hKe : γ '' Icc T₀ T \ {q u} = γ '' Ioc T₀ T := by
    ext z
    constructor
    · rintro ⟨⟨t, htI, rfl⟩, hne⟩
      exact mem_image_of_mem _ ⟨htI.1.lt_of_ne fun h' => hne (h' ▸ hT₀e), htI.2⟩
    · rintro ⟨t, htI, rfl⟩
      exact ⟨mem_image_of_mem _ (Ioc_subset_Icc_self htI), fun h' =>
        (hT₀max ⟨⟨hT₀I.1.trans htI.1.le, htI.2⟩, h'⟩).not_gt htI.1⟩
  have hlow : ∀ t ∈ Ico T₀ T, γ t ∉ S.segments b := fun t htI hS =>
    (hTmin ⟨hJ (Ico_subset_Icc_self htI), hS⟩).not_gt htI.2
  have hKp : γ '' Icc T₀ T \ {S.point b n (5 / 2, y)} = γ '' Ico T₀ T := by
    ext z
    constructor
    · rintro ⟨⟨t, htI, rfl⟩, hne⟩
      exact mem_image_of_mem _ ⟨htI.1, htI.2.lt_of_ne fun h' => hne (h' ▸ hny.symm)⟩
    · rintro ⟨t, htI, rfl⟩
      exact ⟨mem_image_of_mem _ (Ico_subset_Icc_self htI),
        fun h' => hlow t htI ((hseg _).2 ⟨n, hn, y, hy, h'.symm⟩)⟩
  refine ⟨n, hn, y, hy, γ '' Icc T₀ T, isCompact_Icc.image_of_continuousOn (hγc.mono hJ),
    isPreconnected_Icc.image _ (hγc.mono hJ), ⟨T₀, left_mem_Icc.2 hT₀T.le, hT₀e⟩,
    ⟨T, right_mem_Icc.2 hT₀T.le, hny.symm⟩,
    hKe ▸ isPreconnected_Ioc.image _ (hγc.mono fun t htI => hJ (Ioc_subset_Icc_self htI)),
    hKp ▸ isPreconnected_Ico.image _ (hγc.mono fun t htI => hJ (Ico_subset_Icc_self htI)),
    hny.symm ▸ hγY T ⟨hT0, hTI.2⟩,
    hKe ▸ image_subset_iff.2 fun t htI => hγY t ⟨hT₀I.1.trans_lt htI.1, htI.2.trans hTI.2⟩,
    hKp ▸ disjoint_left.2 (by rintro _ ⟨t, htI, rfl⟩; exact hlow t htI), fun _ => hKp ▸ ?_⟩
  rw [hny]
  exact ((hγc.mono hJ) T (right_mem_Icc.2 hT₀T.le)).mono Ico_subset_Icc_self |>.mem_closure
    (by rw [closure_Ico hT₀T.ne]; exact right_mem_Icc.2 hT₀T.le) fun t htI => mem_image_of_mem _ htI

end IsSlid

end Canon.Sutured.Frame.Slides

end
