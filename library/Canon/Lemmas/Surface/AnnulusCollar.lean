/-
Closed annuli of a surface are parts of open annuli.
-/
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.MarkedSurface.Parallel.CollarCircle
import Canon.Lemmas.Surface.CurveFlat
import Canon.Lemmas.Surface.PlaneChartsDomain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Collars of closed annuli

A closed annulus of an oriented surface without boundary, given by a map that is only continuous
and injective, is part of an open annulus: beyond each end it goes on in that half of a collar of
the boundary circle that lies outside.

## Main results

* `Surface.exists_isOpenEmbedding_annuli`: for finitely many disjoint annuli.
-/

open Set Topology Filter

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [T2Space B]

/-- The open annulus has charts. -/
private theorem exists_chart_annulus (x : Circle × ℝ) :
    ∃ φ : OpenPartialHomeomorph (Circle × ℝ) (EuclideanSpace ℝ (Fin 1) × ℝ), x ∈ φ.source :=
  ⟨(chartAt _ x.1).prod (OpenPartialHomeomorph.refl ℝ), by simp⟩

/-- One half of a collar of the upper boundary circle of an annulus lies outside. -/
private theorem exists_half_outside (hB : ∀ b : B, ∃ e : OpenPartialHomeomorph B ℂ, b ∈ e.source)
    {p κ : Circle × ℝ → B} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (univ ×ˢ Icc a b)) (hpi : InjOn p (univ ×ˢ Icc a b))
    (hκ : ContinuousOn κ (univ ×ˢ Icc (-1) 1)) (hκi : InjOn κ (univ ×ˢ Icc (-1) 1))
    (hκo : IsOpen (κ '' (univ ×ˢ Ioo (-1) 1))) (hκ0 : ∀ z, κ (z, 0) = p (z, b))
    (hκa : ∀ x ∈ univ ×ˢ Icc (-1 : ℝ) 1, κ x ∉ p '' (univ ×ˢ {a})) :
    ∃ τ : ℝ, |τ| = 1 ∧ ∀ z, ∀ s ∈ Ioo (0 : ℝ) 1, κ (z, τ * s) ∉ p '' (univ ×ˢ Icc a b) := by
  have hK : IsCompact ((univ : Set Circle) ×ˢ Icc a b) := isCompact_univ.prod isCompact_Icc
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = Module.finrank ℝ ℂ := by simp
  have hoc : (univ : Set Circle) ×ˢ Ioo a b ⊆ univ ×ˢ Icc a b :=
    Set.prod_mono le_rfl Ioo_subset_Icc_self
  have ho : IsOpen (p '' (univ ×ˢ Ioo a b)) :=
    Brouwer.isOpen_image_of_injOn_of_charts hdim exists_chart_annulus hB
      (isOpen_univ.prod isOpen_Ioo) (hp.mono hoc) (hpi.mono hoc)
  have hmem : ∀ {τ s : ℝ}, |τ| = 1 → s ∈ Ioo (0 : ℝ) 1 → τ * s ∈ Icc (-1 : ℝ) 1 :=
    fun {τ s} hτ hs => abs_le.1 (by rw [abs_mul, hτ, one_mul, abs_of_pos hs.1]; exact hs.2.le)
  have key : ∀ τ : ℝ, |τ| = 1 → ∀ q ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      κ (q.1, τ * q.2) ∈ p '' (univ ×ˢ Icc a b) → κ (q.1, τ * q.2) ∈ p '' (univ ×ˢ Ioo a b) := by
    rintro τ hτ ⟨z, s⟩ ⟨-, hs⟩ ⟨⟨y, t⟩, ⟨-, ht⟩, e⟩
    refine ⟨(y, t), ⟨trivial, ht.1.lt_of_ne' ?_, ht.2.lt_of_ne ?_⟩, e⟩
    · rintro rfl
      exact hκa _ ⟨trivial, hmem hτ hs⟩ ⟨(y, t), ⟨trivial, rfl⟩, e⟩
    · rintro rfl
      rw [← hκ0] at e
      have h0 := (Prod.mk.inj (hκi ⟨trivial, by norm_num⟩ ⟨trivial, hmem hτ hs⟩ e)).2
      rcases zero_eq_mul.1 h0 with h1 | h1
      · simp [h1] at hτ
      · exact hs.1.ne' h1
  by_contra hn
  push Not at hn
  -- otherwise both halves lie in the annulus
  have hin : ∀ τ : ℝ, |τ| = 1 → ∀ q ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      κ (q.1, τ * q.2) ∈ p '' (univ ×ˢ Ioo a b) := by
    intro τ hτ
    have hcon : IsPreconnected ((fun q : Circle × ℝ => κ (q.1, τ * q.2)) '' (univ ×ˢ Ioo 0 1)) :=
      (isPreconnected_univ.prod isPreconnected_Ioo).image _
        (hκ.comp (by fun_prop) fun q hq => ⟨trivial, hmem hτ hq.2⟩)
    obtain ⟨z, s, hs, hzs⟩ := hn τ hτ
    rcases hcon.subset_or_subset ho (hK.image_of_continuousOn hp).isClosed.isOpen_compl
        (disjoint_compl_right.mono_left (image_mono hoc))
        (by
          rintro _ ⟨q, hq, rfl⟩
          exact or_iff_not_imp_right.2 fun h => key τ hτ q hq (not_not.1 h)) with h | h
    · exact fun q hq => h ⟨q, hq, rfl⟩
    · exact absurd hzs (h ⟨(z, s), ⟨trivial, hs⟩, rfl⟩)
  -- so the annulus is a neighbourhood of its boundary circle
  have hsub : κ '' (univ ×ˢ Ioo (-1) 1) ⊆ p '' (univ ×ˢ Icc a b) := by
    rintro _ ⟨⟨z, s⟩, ⟨-, hs⟩, rfl⟩
    rcases lt_trichotomy s 0 with h | rfl | h
    · have := hin (-1) (by simp) (z, -s) ⟨trivial, by linarith, by linarith [hs.1]⟩
      exact image_mono hoc (by simpa using this)
    · exact hκ0 z ▸ ⟨(z, b), ⟨trivial, right_mem_Icc.2 hab.le⟩, rfl⟩
    · have := hin 1 (by simp) (z, s) ⟨trivial, h, hs.2⟩
      exact image_mono hoc (by simpa using this)
  have hopen := Brouwer.isOpen_image_of_injOn_of_charts hdim.symm hB exists_chart_annulus hκo
    ((Jordan.continuousOn_invFunOn hK hp hpi).mono hsub) (fun x hx y hy e => by
      rw [← Function.invFunOn_eq (hsub hx), ← Function.invFunOn_eq (hsub hy), e])
  have hb : ((1 : Circle), b) ∈
      Function.invFunOn p (univ ×ˢ Icc a b) '' (κ '' (univ ×ˢ Ioo (-1) 1)) :=
    ⟨_, ⟨(1, 0), ⟨trivial, by norm_num⟩, rfl⟩, by
      rw [hκ0]
      exact hpi.leftInvOn_invFunOn ⟨trivial, right_mem_Icc.2 hab.le⟩⟩
  have hle : ∀ᶠ t in 𝓝 b, t ≤ b := by
    have h1 : Tendsto (fun t : ℝ => ((1 : Circle), t)) (𝓝 b) (𝓝 (1, b)) :=
      (by fun_prop : Continuous fun t : ℝ => ((1 : Circle), t)).tendsto b
    filter_upwards [h1 (hopen.mem_nhds hb)] with t ht
    obtain ⟨x, hx, e⟩ := ht
    have h2 := Function.invFunOn_mem (hsub hx)
    rw [e] at h2
    exact h2.2.2
  obtain ⟨t, ht, ht'⟩ := ((hle.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi b))).exists
  exact ht.not_gt ht'

variable [ChartedSpace H B] [IsManifold I 1 B]

/-- An annulus goes on beyond its upper end. -/
private theorem exists_extend_above (o : Manifold.Orientation I B) (hE : Module.finrank ℝ E = 2)
    (hB : ∀ b : B, ∃ e : OpenPartialHomeomorph B ℂ, b ∈ e.source) {p : Circle × ℝ → B} {a b : ℝ}
    (hab : a < b) (hp : ContinuousOn p (univ ×ˢ Icc a b)) (hpi : InjOn p (univ ×ˢ Icc a b))
    {W : Set B} (hW : IsOpen W) (hpW : p '' (univ ×ˢ Icc a b) ⊆ W) :
    ∃ q : Circle × ℝ → B, ContinuousOn q (univ ×ˢ Icc a (b + 1)) ∧
      InjOn q (univ ×ˢ Icc a (b + 1)) ∧ q '' (univ ×ˢ Icc a (b + 1)) ⊆ W ∧
      EqOn q p (univ ×ˢ Icc a b) := by
  have hmb : ∀ z : Circle, (z, b) ∈ univ ×ˢ Icc a b := fun z => ⟨trivial, right_mem_Icc.2 hab.le⟩
  have hma : (univ : Set Circle) ×ˢ {a} ⊆ univ ×ˢ Icc a b :=
    Set.prod_mono le_rfl (singleton_subset_iff.2 (left_mem_Icc.2 hab.le))
  have hγ : IsEmbedding fun z : Circle => p (z, b) :=
    ((hp.comp_continuous (by fun_prop) hmb).isClosedEmbedding fun z z' h =>
      (Prod.mk.inj (hpi (hmb z) (hmb z') h)).1).isEmbedding
  have ha : IsClosed (p '' (univ ×ˢ {a})) :=
    ((isCompact_univ.prod isCompact_singleton).image_of_continuousOn (hp.mono hma)).isClosed
  obtain ⟨κ, hκ, hκi, hκo, hκW, hκ0⟩ := MarkedSurface.exists_collar_circle o hE hγ
    (fun z => IsSimpleClosedCurve.planarAt hB ⟨_, hγ, rfl⟩ (mem_range_self z))
    (hW.inter ha.isOpen_compl) (by
      rintro _ ⟨z, rfl⟩
      refine ⟨hpW ⟨_, hmb z, rfl⟩, ?_⟩
      rintro ⟨x, hx, e⟩
      have h1 := congrArg Prod.snd (hpi (hma hx) (hmb z) e)
      exact hab.ne (hx.2.symm.trans h1))
  obtain ⟨τ, hτ, hout⟩ := exists_half_outside hB hab hp hpi hκ hκi hκo hκ0 fun x hx =>
    (hκW ⟨x, hx, rfl⟩).2
  have hmem : ∀ {t : ℝ}, t ∈ Icc b (b + 1) → τ * ((t - b) / 2) ∈ Icc (-1 : ℝ) 1 := fun {t} ht =>
    abs_le.1 (by rw [abs_mul, hτ, one_mul, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2])
  let q : Circle × ℝ → B := fun x => if x.2 ≤ b then p x else κ (x.1, τ * ((x.2 - b) / 2))
  have hq₁ : ∀ x ∈ univ ×ˢ Icc a b, q x = p x := fun x hx => if_pos hx.2.2
  have hq₂ : ∀ x ∈ univ ×ˢ Icc b (b + 1), q x = κ (x.1, τ * ((x.2 - b) / 2)) := by
    rintro ⟨z, t⟩ ⟨-, ht⟩
    rcases ht.1.eq_or_lt with rfl | h
    · simp [q, hκ0]
    · exact if_neg (not_le.2 h)
  have hcover : (univ : Set Circle) ×ˢ Icc a (b + 1) = univ ×ˢ Icc a b ∪ univ ×ˢ Icc b (b + 1) := by
    rw [← prod_union, Icc_union_Icc_eq_Icc hab.le (by linarith)]
  refine ⟨q, ?_, ?_, ?_, hq₁⟩
  · rw [hcover]
    refine ContinuousOn.union_of_isClosed (hp.congr hq₁) (ContinuousOn.congr (hκ.comp
      (f := fun x : Circle × ℝ => (x.1, τ * ((x.2 - b) / 2))) (by fun_prop)
      fun x hx => ⟨trivial, hmem hx.2⟩) hq₂) (isClosed_univ.prod isClosed_Icc)
      (isClosed_univ.prod isClosed_Icc)
  · rw [← Icc_union_Ioc_eq_Icc hab.le (by linarith), prod_union, injOn_union
      (Disjoint.set_prod_right (disjoint_left.2 fun t h h' => h'.1.not_ge h.2) _ _)]
    refine ⟨hpi.congr fun x hx => (hq₁ x hx).symm, fun x hx y hy h => ?_, fun x hx y hy h => ?_⟩
    · have hx' := Ioc_subset_Icc_self hx.2
      have hy' := Ioc_subset_Icc_self hy.2
      rw [hq₂ x ⟨trivial, hx'⟩, hq₂ y ⟨trivial, hy'⟩] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hκi ⟨trivial, hmem hx'⟩ ⟨trivial, hmem hy'⟩ h)
      have h3 := mul_left_cancel₀ (a := τ) (by rintro rfl; simp at hτ) h2
      exact Prod.ext h1 (by linarith)
    · rw [hq₁ x hx, hq₂ y ⟨trivial, Ioc_subset_Icc_self hy.2⟩] at h
      exact hout y.1 ((y.2 - b) / 2) ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩ ⟨x, hx, h⟩
  · rw [hcover]
    rintro _ ⟨x, hx | hx, rfl⟩
    · exact hq₁ x hx ▸ hpW ⟨x, hx, rfl⟩
    · exact hq₂ x hx ▸ (hκW ⟨_, ⟨trivial, hmem hx.2⟩, rfl⟩).1

/-- An embedding of the line in an interval that is the identity on a smaller interval. -/
private theorem exists_shrink : ∃ ρ : ℝ → ℝ, Continuous ρ ∧ Function.Injective ρ ∧
    (∀ t, ρ t ∈ Ioo (-2 : ℝ) 2) ∧ ∀ t ∈ Icc (-1 : ℝ) 1, ρ t = t := by
  have h1 : ∀ t : ℝ, max (-1) (min 1 t) ∈ Icc (-1 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨fun t => max (-1) (min 1 t) + Real.arctan (t - max (-1) (min 1 t)) / 2,
    by fun_prop, StrictMono.injective fun s t h => ?_, fun t => ?_, fun t ht => ?_⟩
  · have h2 : max (-1) (min 1 s) ≤ max (-1) (min 1 t) := max_le_max le_rfl (min_le_min le_rfl h.le)
    have h3 : s - max (-1) (min 1 s) ≤ t - max (-1) (min 1 t) := by
      rcases max_cases (-1) (min 1 s) with h4 | h4 <;>
      rcases max_cases (-1) (min 1 t) with h5 | h5 <;>
      rcases min_cases 1 s with h6 | h6 <;>
      rcases min_cases 1 t with h7 | h7 <;> linarith
    rcases h2.eq_or_lt with h4 | h4
    · have := Real.arctan_strictMono (h4 ▸ sub_lt_sub_right h _ :
        s - max (-1) (min 1 s) < t - max (-1) (min 1 t))
      linarith
    · have := Real.arctan_strictMono.monotone h3
      linarith
  · have h2 := Real.arctan_lt_pi_div_two (t - max (-1) (min 1 t))
    have h3 := Real.neg_pi_div_two_lt_arctan (t - max (-1) (min 1 t))
    have h4 := Real.pi_lt_four
    constructor <;> linarith [(h1 t).1, (h1 t).2]
  · simp [min_eq_right ht.2, max_eq_right ht.1]

/-- An annulus is part of an open annulus. -/
private theorem exists_isOpenEmbedding_annulus (o : Manifold.Orientation I B)
    (hE : Module.finrank ℝ E = 2) (hB : ∀ b : B, ∃ e : OpenPartialHomeomorph B ℂ, b ∈ e.source)
    {p : Circle × ℝ → B} (hp : ContinuousOn p (univ ×ˢ Icc (-1) 1))
    (hpi : InjOn p (univ ×ˢ Icc (-1) 1)) {W : Set B} (hW : IsOpen W)
    (hpW : p '' (univ ×ˢ Icc (-1) 1) ⊆ W) :
    ∃ c : Circle × ℝ → B, IsOpenEmbedding c ∧ range c ⊆ W ∧ EqOn c p (univ ×ˢ Icc (-1) 1) := by
  obtain ⟨q, hq, hqi, hqW, hqp⟩ := exists_extend_above o hE hB (by norm_num) hp hpi hW hpW
  let f : Circle × ℝ → Circle × ℝ := fun x => (x.1, -x.2)
  have hf : Function.Involutive f := fun x => by simp [f]
  have hfm : ∀ x ∈ univ ×ˢ Icc (-2 : ℝ) 1, f x ∈ univ ×ˢ Icc (-1 : ℝ) (1 + 1) := fun x hx =>
    ⟨trivial, by simp only [f]; constructor <;> linarith [hx.2.1, hx.2.2]⟩
  obtain ⟨r, hr, hri, hrW, hrq⟩ := exists_extend_above o hE hB (by norm_num)
    (hq.comp (by fun_prop) hfm) (hqi.comp hf.injective.injOn hfm) hW
    (by rw [image_comp]; exact (image_mono (image_subset_iff.2 hfm)).trans hqW)
  obtain ⟨ρ, hρ, hρi, hρm, hρ1⟩ := exists_shrink
  let g : Circle × ℝ → Circle × ℝ := fun x => (x.1, -ρ x.2)
  have hg : ∀ x, g x ∈ univ ×ˢ Icc (-2 : ℝ) (1 + 1) := fun x =>
    ⟨trivial, by simp only [g]; constructor <;> linarith [(hρm x.2).1, (hρm x.2).2]⟩
  have hc : Continuous (r ∘ g) := hr.comp_continuous (by fun_prop) hg
  have hi : Function.Injective (r ∘ g) := fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hri (hg x) (hg y) h)
    exact Prod.ext h1 (hρi (neg_injective h2))
  refine ⟨r ∘ g, .of_continuous_injective_isOpenMap hc hi fun U hU =>
    Brouwer.isOpen_image_of_injOn_of_charts (by simp) exists_chart_annulus hB hU hc.continuousOn
      hi.injOn, ?_, fun x hx => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hrW ⟨g x, hg x, rfl⟩
  · have h1 : g x = f x := by simp only [g, f, hρ1 _ hx.2]
    have h2 : f x ∈ univ ×ˢ Icc (-2 : ℝ) 1 :=
      ⟨trivial, by simp only [f]; constructor <;> linarith [hx.2.1, hx.2.2]⟩
    rw [Function.comp_apply, h1, hrq h2, Function.comp_apply, hf, hqp hx]

/-- **Collars of annuli.**  Finitely many disjoint closed annuli are parts of disjoint open
annuli. -/
theorem exists_isOpenEmbedding_annuli (o : Manifold.Orientation I B)
    (hE : Module.finrank ℝ E = 2) (hB : ∀ b : B, ∃ e : OpenPartialHomeomorph B ℂ, b ∈ e.source)
    {ι : Type*} [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι] {p : ι → Circle × ℝ → B}
    (hp : ∀ i, ContinuousOn (p i) (univ ×ˢ Icc (-1) 1))
    (hpi : ∀ i, InjOn (p i) (univ ×ˢ Icc (-1) 1))
    (hd : Pairwise fun i j =>
      Disjoint (p i '' (univ ×ˢ Icc (-1) 1)) (p j '' (univ ×ˢ Icc (-1) 1))) :
    ∃ c : (ι × Circle) × ℝ → B, IsOpenEmbedding c ∧
      ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, c ((i, z), t) = p i (z, t) := by
  have hK : ∀ i, IsCompact (p i '' (univ ×ˢ Icc (-1) 1)) := fun i =>
    (isCompact_univ.prod isCompact_Icc).image_of_continuousOn (hp i)
  obtain ⟨s, hs, hsd⟩ := Pairwise.exists_mem_filter_of_disjoint
    (l := fun i => 𝓝ˢ (p i '' (univ ×ˢ Icc (-1) 1))) fun i j hij =>
      (SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd hij)).disjoint_nhdsSet
  choose c hc hcs hcp using fun i => exists_isOpenEmbedding_annulus o hE hB (hp i) (hpi i)
    isOpen_interior (subset_interior_iff_mem_nhdsSet.2 (hs i))
  have hg : IsOpenEmbedding fun x : ι × (Circle × ℝ) => c x.1 x.2 := by
    refine .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun i => (hc i).continuous) (fun x y h => ?_)
      fun U hU => ?_
    · by_cases hxy : x.1 = y.1
      · refine Prod.ext hxy ((hc x.1).injective ?_)
        rw [h, hxy]
      · refine absurd h (disjoint_iff_forall_ne.1 (hsd hxy) ?_ ?_)
        exacts [interior_subset (hcs _ ⟨_, rfl⟩), interior_subset (hcs _ ⟨_, rfl⟩)]
    · have h1 : (fun x : ι × (Circle × ℝ) => c x.1 x.2) '' U = ⋃ i, c i '' (Prod.mk i ⁻¹' U) := by
        ext b
        simp only [mem_image, mem_iUnion, Prod.exists, mem_preimage]
      rw [h1]
      exact isOpen_iUnion fun i => (hc i).isOpenMap _ (hU.preimage (by fun_prop))
  exact ⟨_, hg.comp (Homeomorph.prodAssoc ι Circle ℝ).isOpenEmbedding,
    fun i z t ht => hcp i ⟨trivial, ht⟩⟩

end Surface
