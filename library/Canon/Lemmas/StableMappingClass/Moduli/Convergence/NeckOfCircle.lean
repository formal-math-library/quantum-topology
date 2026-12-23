/-
The annulus over a node that opens to a circle.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.CollarEnd
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.CylinderGlue
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.NeckOfFibre
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface
import Canon.Lemmas.MarkedSurface.Parallel.CollarCircle
import Canon.Lemmas.Surface.CurveFlat

/-!
# Over a node that opens to a circle

When the fibre over the common centre of the two discs is a circle, a bicollar of the circle has
one side over each disc.  What is left of each disc beyond a level circle of the collar is an
annulus, so the part over the two closed discs is one annulus.

## Main results

* `StableMappingClass.Moduli.DiscPair.isNeck_preimage_circle`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {D : StableNodalCurve g n} {G : Type*} [TopologicalSpace G]

namespace DiscPair

variable [T2Space G] {π : C(D.carrier, G)} {τ : Bool → ℂ → G} {ψ : Bool → ℂ → D.carrier} {P : G}

/-- An open piece of a collar has an open image. -/
theorem isOpen_image_collar {Y : Type*} [TopologicalSpace Y] [T2Space Y] {c : Circle × ℝ → Y}
    (hc : ContinuousOn c (univ ×ˢ Icc (-1) 1)) (hi : InjOn c (univ ×ˢ Icc (-1) 1))
    (ho : IsOpen (c '' (univ ×ˢ Ioo (-1) 1))) {A : Set ℝ} (hA : IsOpen A)
    (hAI : A ⊆ Ioo (-1) 1) : IsOpen (c '' (univ ×ˢ A)) := by
  have he : c '' (univ ×ˢ A) = c '' (univ ×ˢ Ioo (-1) 1) ∩
      (c '' (univ ×ˢ (Icc (-1) 1 ∩ Aᶜ)))ᶜ := by
    refine Subset.antisymm (subset_inter (image_mono (prod_mono subset_rfl hAI)) ?_) ?_
    · rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, he⟩
      exact hv.2.2 (hi ⟨trivial, hv.2.1⟩ ⟨trivial, Ioo_subset_Icc_self (hAI hw.2)⟩ he ▸ hw.2)
    · rintro _ ⟨⟨w, hw, rfl⟩, hn⟩
      exact ⟨w, ⟨trivial, by_contra fun h =>
        hn ⟨w, ⟨trivial, Ioo_subset_Icc_self hw.2, h⟩, rfl⟩⟩, rfl⟩
  rw [he]
  exact ho.inter ((isCompact_univ.prod (isCompact_Icc.inter_right hA.isClosed_compl)
    ).image_of_continuousOn (hc.mono (prod_mono subset_rfl inter_subset_left))
    ).isClosed.isOpen_compl

/-- On one side of a collar, the part of the disc beyond a level circle is an annulus. -/
theorem exists_cylinder_beyond (h : DiscPair π τ ψ P) {γ : C(Circle, D.carrier)}
    (hfib : π ⁻¹' {P} = range γ) {b : Bool} {c : Circle × ℝ → D.carrier}
    (hc : ContinuousOn c (univ ×ˢ Icc (-1) 1)) (hi : InjOn c (univ ×ˢ Icc (-1) 1))
    (ho : IsOpen (c '' (univ ×ˢ Ioo (-1) 1))) (hc0 : ∀ u, c (u, 0) = γ u) {a : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) (ha0 : a ≠ 0)
    (hside : ∀ u, ∀ t ∈ Ioc (0 : ℝ) 1, c (u, a * t) ∈ ψ b '' puncturedDisc) :
    ∃ e : C(Circle × I, D.carrier), Injective e ∧
      range e = ψ b '' (closedBall 0 1 \ {0}) \ c '' (univ ×ˢ ((a * ·) '' Ioo 0 1)) ∧
      e '' {w | w.2 = 0} = range (fun u => c (u, a)) ∧
      e '' {w | w.2 = 1} = ψ b '' sphere 0 1 := by
  have hτi : InjOn (τ b) (closedBall 0 1) := fun v hv w hw he => by
    by_cases hv0 : v = 0
    · by_cases hw0 : w = 0
      · rw [hv0, hw0]
      · exact (h.inj b b w v hw hv hw0 he.symm).2.symm
    · exact (h.inj b b v w hv hw hv0 he).2
  have haI : ∀ t ∈ Icc (0 : ℝ) 1, a * t ∈ Icc (-1 : ℝ) 1 := fun t ht => abs_le.1 (by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_one₀ (abs_le.2 ha) ht.1 ht.2)
  let J := c '' (univ ×ˢ ((a * ·) '' Ioo 0 1))
  let q : Circle × ℝ → ℂ := fun w => invFunOn (τ b) (closedBall 0 1) (π (c (w.1, a * w.2)))
  have hq0 : ∀ u, q (u, 0) = 0 := fun u => by
    have he : π (c (u, a * 0)) = τ b 0 := by
      rw [mul_zero, h.map_zero, hc0]
      exact hfib.symm.subset (mem_range_self u)
    simp only [q, he, hτi.leftInvOn_invFunOn (mem_closedBall_self zero_le_one)]
  have hq : ∀ u, ∀ t ∈ Ioc (0 : ℝ) 1,
      q (u, t) ∈ puncturedDisc ∧ ψ b (q (u, t)) = c (u, a * t) := fun u t ht => by
    obtain ⟨v, hv, he⟩ := hside u t ht
    have : q (u, t) = v := by
      simp only [q, ← he, h.map_ψ (puncturedDisc_subset hv),
        hτi.leftInvOn_invFunOn (ball_subset_closedBall hv.1)]
    rw [this]
    exact ⟨hv, he⟩
  have hqc : ContinuousOn q (univ ×ˢ Icc 0 1) := by
    refine (Jordan.continuousOn_invFunOn (isCompact_closedBall _ _) (h.continuousOn_τ b)
      hτi).comp (π.continuous.comp_continuousOn (hc.comp (f := fun w : Circle × ℝ =>
        (w.1, a * w.2)) (by fun_prop) fun w hw => ⟨trivial, haI w.2 hw.2⟩)) fun w hw => ?_
    obtain h0 | h0 := hw.2.1.eq_or_lt
    · refine ⟨0, mem_closedBall_self zero_le_one, ?_⟩
      show τ b 0 = π (c (w.1, a * w.2))
      rw [← h0, mul_zero, h.map_zero, hc0]
      exact (hfib.symm.subset (mem_range_self _)).symm
    · obtain ⟨v, hv, he⟩ := hside w.1 w.2 ⟨h0, hw.2.2⟩
      exact ⟨v, ball_subset_closedBall hv.1,
        ((h.map_ψ (puncturedDisc_subset hv)).symm.trans (congrArg π he))⟩
  have hJ : q '' (univ ×ˢ Ioo 0 1) = puncturedDisc ∩ ψ b ⁻¹' J := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
      obtain ⟨h1, h2⟩ := hq u t (Ioo_subset_Ioc_self ht)
      exact ⟨h1, (u, a * t), ⟨trivial, t, ht, rfl⟩, h2.symm⟩
    · rintro v ⟨hv, ⟨u, _⟩, ⟨-, t, ht, rfl⟩, he⟩
      obtain ⟨h1, h2⟩ := hq u t (Ioo_subset_Ioc_self ht)
      exact ⟨(u, t), ⟨trivial, ht⟩, (h.eq_of_ψ_eq (puncturedDisc_subset h1)
        (puncturedDisc_subset hv) (h2.trans he)).2⟩
  have hJo : IsOpen J := by
    refine isOpen_image_collar hc hi ho ?_ ?_
    · exact (Homeomorph.mulLeft₀ a ha0).isOpenMap _ isOpen_Ioo
    · rintro _ ⟨t, ht, rfl⟩
      rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_pos ht.1]
      exact (mul_le_of_le_one_left ht.1.le (abs_le.2 ha)).trans_lt ht.2
  have hopen : IsOpen (q '' (univ ×ˢ Ioo 0 1)) := by
    rw [hJ]
    exact ((h.continuousOn_ψ b).mono puncturedDisc_subset).isOpen_inter_preimage
      (isOpen_ball.sdiff isClosed_singleton) hJo
  have hinj : InjOn q (univ ×ˢ Ioc 0 1) := by
    rintro ⟨u, t⟩ ⟨-, ht⟩ ⟨v, s⟩ ⟨-, hs⟩ he
    have := hi ⟨trivial, haI t (Ioc_subset_Icc_self ht)⟩ ⟨trivial, haI s (Ioc_subset_Icc_self hs)⟩
      (((hq u t ht).2.symm.trans (congrArg (ψ b) he)).trans (hq v s hs).2)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
    exact Prod.ext h1 (mul_left_cancel₀ ha0 h2)
  obtain ⟨e, he, her, he0, he1⟩ := exists_cylinder_collar_end hqc hq0
    (fun u t ht => (hq u t ht).1.2) (fun u t ht => mem_ball_zero_iff.1 (hq u t ht).1.1) hinj hopen
  have hmem : ∀ w, e w ∈ closedBall (0 : ℂ) 1 \ {0} := fun w =>
    have := her.subset (mem_range_self w)
    ⟨this.1, fun h0 => this.2 (.inl h0)⟩
  refine ⟨⟨fun w => ψ b (e w), (h.continuousOn_ψ b).comp_continuous e.continuous hmem⟩,
    fun v w hvw => he (h.eq_of_ψ_eq (hmem v) (hmem w) hvw).2, ?_, ?_, ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      refine ⟨⟨_, hmem w, rfl⟩, fun hw => ?_⟩
      obtain ⟨⟨u, _⟩, ⟨-, t, ht, rfl⟩, hct⟩ := hw
      obtain ⟨h1, h2⟩ := hq u t (Ioo_subset_Ioc_self ht)
      exact (her.subset (mem_range_self w)).2 (.inr ⟨(u, t), ⟨trivial, ht⟩,
        (h.eq_of_ψ_eq (puncturedDisc_subset h1) (hmem w) (h2.trans hct)).2⟩)
    · rintro _ ⟨⟨v, hv, rfl⟩, hn⟩
      obtain ⟨w, rfl⟩ : v ∈ range e := her.symm.subset ⟨hv.1, fun hv' => by
        obtain hv' | ⟨⟨u, t⟩, ⟨-, ht⟩, hv'⟩ := hv'
        · exact hv.2 hv'
        · exact hn ⟨(u, a * t), ⟨trivial, t, ht, rfl⟩,
            ((hq u t (Ioo_subset_Ioc_self ht)).2.symm.trans (congrArg (ψ b) hv'))⟩⟩
      exact ⟨w, rfl⟩
  · show (ψ b ∘ e) '' _ = _
    rw [image_comp, he0, ← range_comp]
    exact congrArg range (funext fun u => by
      simpa using (hq u 1 ⟨one_pos, le_rfl⟩).2)
  · show (ψ b ∘ e) '' _ = _
    rw [image_comp, he1]

/-- A collar of the fibre with its sides over the two discs makes a neck. -/
theorem isNeck_of_collar (h : DiscPair π τ ψ P) {γ : C(Circle, D.carrier)}
    (hfib : π ⁻¹' {P} = range γ) (hfree : Disjoint (range γ) (D.branchSet ∪ range D.mark))
    {d : Circle × ℝ → D.carrier} (hd : ContinuousOn d (univ ×ˢ Icc (-1) 1))
    (hdi : InjOn d (univ ×ˢ Icc (-1) 1)) (hdo : IsOpen (d '' (univ ×ˢ Ioo (-1) 1)))
    (hd0 : ∀ u, d (u, 0) = γ u)
    (hdn : ∀ u, ∀ t ∈ Ico (-1 : ℝ) 0, d (u, t) ∈ ψ false '' puncturedDisc)
    (hdp : ∀ u, ∀ t ∈ Ioc (0 : ℝ) 1, d (u, t) ∈ ψ true '' puncturedDisc) :
    IsNeck D (ψ false '' sphere 0 1) (ψ true '' sphere 0 1)
      (π ⁻¹' (τ false '' closedBall 0 1 ∪ τ true '' closedBall 0 1)) := by
  obtain ⟨e₀, he₀, hr₀, hs₀, ht₀⟩ := h.exists_cylinder_beyond hfib (b := false) hd hdi hdo hd0
    (a := -1 / 2) (by norm_num) (by norm_num) fun u t ht =>
      hdn u _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨e₁, he₁, hr₁, hs₁, ht₁⟩ := h.exists_cylinder_beyond hfib (b := true) hd hdi hdo hd0
    (a := 1 / 2) (by norm_num) (by norm_num) fun u t ht =>
      hdp u _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the middle cylinder
  have hm : ∀ w : Circle × I, (w.1, (w.2 : ℝ) - 1 / 2) ∈ univ ×ˢ Icc (-1 : ℝ) 1 := fun w =>
    ⟨trivial, by linarith [w.2.2.1], by linarith [w.2.2.2]⟩
  let m : C(Circle × I, D.carrier) :=
    ⟨fun w => d (w.1, (w.2 : ℝ) - 1 / 2), hd.comp_continuous (by fun_prop) hm⟩
  have hmi : Injective m := fun v w he => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hdi (hm v) (hm w) he)
    exact Prod.ext h1 (Subtype.ext (by linarith [h2]))
  have hlev : ∀ (t : I) (x : ℝ), (t : ℝ) - 1 / 2 = x →
      m '' {w | w.2 = t} = range fun u => d (u, x) := fun t x hx => by
    ext y
    refine ⟨?_, fun ⟨u, hu⟩ => ⟨(u, t), rfl, ?_⟩⟩
    · rintro ⟨⟨u, s⟩, (rfl : s = t), rfl⟩
      exact ⟨u, by rw [← hx]; rfl⟩
    · rw [← hu, ← hx]
      rfl
  -- which side a point of the middle is on
  have hside : ∀ w : Circle × I, ∀ b v, v ∈ closedBall (0 : ℂ) 1 \ {0} → ψ b v = m w →
      b = false ∧ (w.2 : ℝ) < 1 / 2 ∨ b = true ∧ 1 / 2 < (w.2 : ℝ) := fun w b v hv he => by
    obtain ht | ht | ht := lt_trichotomy (w.2 : ℝ) (1 / 2)
    · obtain ⟨x, hx, hxe⟩ := hdn w.1 _ ⟨(hm w).2.1, by linarith⟩
      exact .inl ⟨(h.eq_of_ψ_eq hv (puncturedDisc_subset hx) (he.trans hxe.symm)).1, ht⟩
    · refine absurd (hfib.symm.subset ⟨w.1, ?_⟩) (h.notMem_fibre (b := b) hv)
      rw [he, ← hd0]
      simp [m, ht]
    · obtain ⟨x, hx, hxe⟩ := hdp w.1 _ ⟨by linarith, (hm w).2.2⟩
      exact .inr ⟨(h.eq_of_ψ_eq hv (puncturedDisc_subset hx) (he.trans hxe.symm)).1, ht⟩
  obtain ⟨e₀', he₀', hr₀', hs₀', ht₀'⟩ := exists_cylinder_reverse he₀
  have h0m : range e₀' ∩ range m ⊆ e₀' '' {w | w.2 = 1} := by
    rw [hr₀', ht₀', hs₀]
    rintro y ⟨hy, w, rfl⟩
    obtain ⟨⟨v, hv, hvw⟩, hyn⟩ := hr₀.subset hy
    obtain ⟨-, ht⟩ | ⟨hbad, -⟩ := hside w false v hv hvw
    swap; · exact absurd hbad Bool.false_ne_true
    obtain h0 | h0 := w.2.2.1.eq_or_lt
    · exact ⟨w.1, by norm_num [m, ← h0]⟩
    · exact absurd ⟨(w.1, (w.2 : ℝ) - 1 / 2), ⟨trivial, 1 - 2 * (w.2 : ℝ),
        ⟨by linarith, by linarith⟩, by ring⟩, rfl⟩ hyn
  obtain ⟨k, hk, hkr, hk0, hk1⟩ := exists_cylinder_append he₀' hmi
    (ht₀'.trans (hs₀.trans (hlev 0 _ (by norm_num)).symm)) h0m
  have hk2 : range k ∩ range e₁ ⊆ k '' {w | w.2 = 1} := by
    rw [hkr, hk1, hr₀', hlev 1 (1 / 2) (by norm_num)]
    rintro y ⟨hy | ⟨w, rfl⟩, hy1⟩ <;> obtain ⟨⟨v, hv, hvw⟩, hyn⟩ := hr₁.subset hy1
    · obtain ⟨⟨v', hv', hvw'⟩, -⟩ := hr₀.subset hy
      exact absurd (h.eq_of_ψ_eq hv' hv (hvw'.trans hvw.symm)).1 Bool.false_ne_true
    · obtain ⟨hbad, -⟩ | ⟨-, ht⟩ := hside w true v hv hvw
      · exact absurd hbad.symm Bool.false_ne_true
      obtain h1 | h1 := w.2.2.2.eq_or_lt
      · exact ⟨w.1, by norm_num [m, h1]⟩
      · exact absurd ⟨(w.1, (w.2 : ℝ) - 1 / 2), ⟨trivial, 2 * (w.2 : ℝ) - 1,
          ⟨by linarith, by linarith⟩, by ring⟩, rfl⟩ hyn
  obtain ⟨e, he, her, he0, he1⟩ := exists_cylinder_append hk he₁
    (hk1.trans ((hlev 1 _ (by norm_num)).trans hs₁.symm)) hk2
  have hrange : range e = π ⁻¹' (τ false '' closedBall 0 1 ∪ τ true '' closedBall 0 1) := by
    rw [her, hkr, hr₀', h.preimage_eq subset_rfl (mem_closedBall_self zero_le_one), hfib]
    refine Subset.antisymm ?_ ?_
    · rintro y ((hy | ⟨w, rfl⟩) | hy)
      · exact .inr (.inl (hr₀.subset hy).1)
      · obtain ht | ht | ht := lt_trichotomy (w.2 : ℝ) (1 / 2)
        · exact .inr (.inl (image_mono puncturedDisc_subset
            (hdn w.1 _ ⟨(hm w).2.1, by linarith⟩)))
        · refine .inl ⟨w.1, ?_⟩
          rw [← hd0]
          simp [m, ht]
        · exact .inr (.inr (image_mono puncturedDisc_subset
            (hdp w.1 _ ⟨by linarith, (hm w).2.2⟩)))
      · exact .inr (.inr (hr₁.subset hy).1)
    · have half : ∀ (u : Circle) (x : ℝ), x ∈ Icc (-1 / 2 : ℝ) (1 / 2) → d (u, x) ∈ range m :=
        fun u x hx => ⟨(u, ⟨x + 1 / 2, by linarith [hx.1], by linarith [hx.2]⟩), by simp [m]⟩
      rintro y (⟨u, rfl⟩ | hy | hy)
      · exact .inl (.inr (hd0 u ▸ half u 0 (by norm_num)))
      · by_cases hn : y ∈ d '' (univ ×ˢ ((-1 / 2 * ·) '' Ioo (0 : ℝ) 1))
        · obtain ⟨⟨u, _⟩, ⟨-, t, ht, rfl⟩, rfl⟩ := hn
          exact .inl (.inr (half u _ ⟨by linarith [ht.2], by linarith [ht.1]⟩))
        · exact .inl (.inl (hr₀.symm.subset ⟨hy, hn⟩))
      · by_cases hn : y ∈ d '' (univ ×ˢ ((1 / 2 * ·) '' Ioo (0 : ℝ) 1))
        · obtain ⟨⟨u, _⟩, ⟨-, t, ht, rfl⟩, rfl⟩ := hn
          exact .inl (.inr (half u _ ⟨by linarith [ht.1], by linarith [ht.2]⟩))
        · exact .inr (hr₁.symm.subset ⟨hy, hn⟩)
  refine .inl ⟨e, he, hrange, he0.trans (hk0.trans (hs₀'.trans ht₀)), he1.trans ht₁, ?_⟩
  rw [h.preimage_eq subset_rfl (mem_closedBall_self zero_le_one), hfib]
  refine disjoint_union_left.2 ⟨hfree, ?_⟩
  refine disjoint_union_left.2 ⟨?_, ?_⟩ <;>
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    exact h.notMem_special _ v hv

/-- **Over a circle there is an annulus round it.** -/
theorem isNeck_preimage_circle (h : DiscPair π τ ψ P) {γ : C(Circle, D.carrier)}
    (hγ : Injective γ) (hfib : π ⁻¹' {P} = range γ)
    (hfree : Disjoint (range γ) (D.branchSet ∪ range D.mark)) :
    IsNeck D (ψ false '' sphere 0 1) (ψ true '' sphere 0 1)
      (π ⁻¹' (τ false '' closedBall 0 1 ∪ τ true '' closedBall 0 1)) := by
  classical
  have := D.compactSpace
  let O := π ⁻¹' (τ false '' ball 0 1 ∪ τ true '' ball 0 1)
  have hfibO : π ⁻¹' {P} ⊆ O := fun y hy =>
    .inl ⟨0, mem_ball_self one_pos, (h.map_zero false).trans hy.symm⟩
  obtain ⟨o⟩ := exists_orientation_real D.carrier
  have hemb : IsEmbedding γ := (γ.continuous.isClosedEmbedding hγ).isEmbedding
  obtain ⟨c, hc, hci, hco, hcW, hc0⟩ := MarkedSurface.exists_collar_circle o
    Complex.finrank_real_complex hemb (fun u => (Surface.IsSimpleClosedCurve.planarAt
      (fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩) ⟨γ, hemb, rfl⟩ (mem_range_self u)))
    (h.isOpen.preimage π.continuous) (hfib ▸ hfibO)
  -- off the core the collar misses the fibre
  have hoff : ∀ u, ∀ t ∈ Icc (-1 : ℝ) 1, π (c (u, t)) = P → t = 0 := fun u t ht he => by
    obtain ⟨v, hv⟩ := hfib.subset (show c (u, t) ∈ π ⁻¹' {P} from he)
    rw [← hc0] at hv
    exact (congrArg Prod.snd (hci ⟨trivial, by norm_num⟩ ⟨trivial, ht⟩ hv)).symm
  have side : ∀ s : Set ℝ, IsPreconnected s → s ⊆ Icc (-1) 1 → (0 : ℝ) ∉ s →
      ∃ b, ∀ u, ∀ t ∈ s, c (u, t) ∈ ψ b '' puncturedDisc := fun s hs hsI hs0 => by
    obtain ⟨b, hb⟩ := h.exists_side
      ((isPreconnected_univ.prod hs).image c (hc.mono (prod_mono subset_rfl hsI)))
      ((image_mono (prod_mono subset_rfl hsI)).trans hcW)
      (by rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩ he; exact hs0 (hoff u t (hsI ht) he ▸ ht))
    exact ⟨b, fun u t ht => hb ⟨(u, t), ⟨trivial, ht⟩, rfl⟩⟩
  obtain ⟨b₁, hb₁⟩ := side (Ioc 0 1) isPreconnected_Ioc
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl)) (by simp)
  obtain ⟨b₀, hb₀⟩ := side (Ico (-1) 0) isPreconnected_Ico
    (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num))) (by simp)
  have hb : b₀ ≠ b₁ := by
    rintro rfl
    obtain ⟨y, hy, hyc⟩ := h.exists_mem_closure (!b₀)
    obtain ⟨u, hu⟩ := hfib.subset (show y ∈ π ⁻¹' {P} from hy)
    obtain ⟨_, ⟨⟨v, t⟩, ⟨-, ht⟩, rfl⟩, w, hw, he⟩ := mem_closure_iff_nhds.1 hyc _
      (hco.mem_nhds ⟨(u, 0), ⟨trivial, by norm_num⟩, (hc0 u).trans hu⟩)
    obtain ⟨w', hw', he'⟩ : c (v, t) ∈ ψ b₀ '' puncturedDisc := by
      obtain ht0 | rfl | ht0 := lt_trichotomy t 0
      · exact hb₀ v t ⟨ht.1.le, ht0⟩
      · exact absurd (hfib.symm.subset ⟨v, (hc0 v).symm.trans he.symm⟩)
          (h.notMem_fibre (puncturedDisc_subset hw))
      · exact hb₁ v t ⟨ht0, ht.2.le⟩
    exact Bool.not_ne_self b₀ (h.eq_of_ψ_eq (puncturedDisc_subset hw) (puncturedDisc_subset hw')
      (he.trans he'.symm)).1
  -- turn the collar so that the negative side lies over the first disc
  obtain ⟨d, hd, hdi, hdo, hd0, hdn, hdp⟩ : ∃ d : Circle × ℝ → D.carrier,
      ContinuousOn d (univ ×ˢ Icc (-1) 1) ∧ InjOn d (univ ×ˢ Icc (-1) 1) ∧
      IsOpen (d '' (univ ×ˢ Ioo (-1) 1)) ∧
      (∀ u, d (u, 0) = γ u) ∧ (∀ u, ∀ t ∈ Ico (-1 : ℝ) 0, d (u, t) ∈ ψ false '' puncturedDisc) ∧
      ∀ u, ∀ t ∈ Ioc (0 : ℝ) 1, d (u, t) ∈ ψ true '' puncturedDisc := by
    cases b₀ <;> cases b₁
    · exact absurd rfl hb
    · exact ⟨c, hc, hci, hco, hc0, hb₀, hb₁⟩
    · have hI : ∀ s : Set ℝ, (fun w : Circle × ℝ => (w.1, -w.2)) '' (univ ×ˢ s) = univ ×ˢ (-s) :=
        fun s => by
        ext ⟨u, t⟩
        simp only [mem_image, mem_prod, mem_univ, true_and, Prod.mk.injEq, Set.mem_neg,
          Prod.exists]
        exact ⟨fun ⟨a, b, hb, _, h⟩ => by rw [← h, neg_neg]; exact hb,
          fun h => ⟨u, -t, h, rfl, neg_neg t⟩⟩
      have hIcc : MapsTo (fun w : Circle × ℝ => (w.1, -w.2)) (univ ×ˢ Icc (-1) 1)
          (univ ×ˢ Icc (-1) 1) := fun w hw =>
        ⟨trivial, by linarith [hw.2.2], by linarith [hw.2.1]⟩
      refine ⟨fun w => c (w.1, -w.2), hc.comp (by fun_prop) hIcc,
        fun v hv w hw he => ?_, ?_, fun u => by simpa using hc0 u, fun u t ht => ?_,
        fun u t ht => ?_⟩
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hci (hIcc hv) (hIcc hw) he)
        exact Prod.ext h1 (neg_injective h2)
      · rw [← image_image c, hI]
        simpa using hco
      · exact hb₁ u (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · exact hb₀ u (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · exact absurd rfl hb
  exact h.isNeck_of_collar hfib hfree hd hdi hdo hd0 hdn hdp

end DiscPair

end StableMappingClass.Moduli
