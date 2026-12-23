/-
Segments of a curve of the level between crossings of the bottom circle, lifted to the plane.
-/
import Canon.Lemmas.GordonLitherland.Increments
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Banks
import Canon.Lemmas.MarkedSurface.SphereCharts

/-!
# Segments of a curve cut by the bottom circle

At a transverse crossing of the bottom circle a curve of the level passes from one side of the
circle to the other, in the coordinates of the bank of any spot. A segment between two crossings
lifts to a path of the plane between two spots, whose class is read from the sides at its ends.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.torusPoint`: the coordinates modulo the lattice.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_sides`
* `Manifold3.SeifertIsotopy.LevelFrame.exists_segment_lift`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Metric
open scoped ComplexConjugate

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A point of the plane modulo the lattice. -/
def latticeClass (z : ℂ) : UnitAddCircle × UnitAddCircle :=
  ((z.re : UnitAddCircle), (z.im : UnitAddCircle))

theorem continuous_latticeClass : Continuous latticeClass :=
  ((AddCircle.continuous_mk' (1 : ℝ)).comp Complex.continuous_re).prodMk
    ((AddCircle.continuous_mk' (1 : ℝ)).comp Complex.continuous_im)

/-- Two points have one class when they differ by the lattice. -/
theorem latticeClass_eq_iff {z w : ℂ} :
    latticeClass z = latticeClass w ↔ ∃ m n : ℤ, w = z + (m + n * Complex.I) := by
  have h1 : ∀ x y : ℝ, (x : UnitAddCircle) = y ↔ ∃ m : ℤ, y = x + m := fun x y => by
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by simp at hk; push_cast; linarith⟩
    · rintro ⟨m, hm⟩
      exact ⟨-m, by simp; linarith⟩
  simp only [latticeClass, Prod.mk.injEq, h1]
  constructor
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    exact ⟨m, n, Complex.ext (by simp [hm]) (by simp [hn])⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨⟨m, by simp⟩, n, by simp⟩

/-- A translate of a spot by the lattice is a spot. -/
theorem mem_spots_of_class {p z : ℂ} (hp : p ∈ spots) (h : latticeClass p = latticeClass z) :
    z ∈ spots := by
  obtain ⟨m, n, rfl⟩ := latticeClass_eq_iff.1 h
  obtain ⟨i, j, hi, hj⟩ := hp
  exact ⟨i + 2 * m, j + n, by simp [hi]; ring, by simp [hj]⟩

/-- A straightening of the unit circle has the two signs on the two sides. -/
theorem exists_sign_of_circle_chart (c : OpenPartialHomeomorph ℂ ℂ) {u : ℂ} (hu : u ∈ c.source)
    (hu1 : ‖u‖ = 1) (h0 : c u = 0) (h : ∀ x ∈ c.source, ‖x‖ = 1 ↔ (c x).re = 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ x in 𝓝 u, ‖x‖ ≠ 1 → 0 < σ * (c x).re * (1 - ‖x‖) := by
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 c.open_target 0 (h0 ▸ c.map_source hu)
  set U := c.source ∩ c ⁻¹' ball 0 r
  have hU : U ∈ 𝓝 u := (c.continuousOn.isOpen_inter_preimage c.open_source isOpen_ball).mem_nhds
    ⟨hu, by simp [h0, hr]⟩
  -- on each half disc the norm stays on one side of one
  have hhalf : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ x ∈ U, ∀ y ∈ U, 0 < s * (c x).re → 0 < s * (c y).re →
      ‖x‖ < 1 → ‖y‖ < 1 := by
    intro s hs x hx y hy hsx hsy hx1
    by_contra hy1
    have hconv : Convex ℝ (ball (0 : ℂ) r ∩ {z | 0 < s * z.re}) := by
      refine (convex_ball _ _).inter ?_
      rcases hs with rfl | rfl
      · simpa using convex_halfSpace_re_gt (0 : ℝ)
      · simpa using convex_halfSpace_re_lt (0 : ℝ)
    obtain ⟨z, hz, hz1⟩ := hconv.isPreconnected.intermediate_value (a := c x) (b := c y)
      ⟨hx.2, hsx⟩ ⟨hy.2, hsy⟩ (continuous_norm.comp_continuousOn
        (c.symm.continuousOn.mono fun z hz => hrt hz.1))
      (show (1 : ℝ) ∈ Icc _ _ from ⟨by simp [c.left_inv hx.1, hx1.le],
        by simpa [c.left_inv hy.1] using not_lt.1 hy1⟩)
    have := (h _ (c.map_target (hrt hz.1))).1 hz1
    rw [c.right_inv (hrt hz.1)] at this
    have h2 : 0 < s * z.re := hz.2
    simp [this] at h2
  -- radial points on the two sides
  have hray : ∀ᶠ t : ℝ in 𝓝 1, (t : ℂ) * u ∈ U :=
    ((Complex.continuous_ofReal.mul continuous_const).tendsto' 1 u (by simp)).eventually hU
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hray
  set δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hx : ((1 - δ : ℝ) : ℂ) * u ∈ U := hball (by
    rw [Real.dist_eq]; simp [abs_of_pos hδ]; linarith [min_le_left (ε / 2) (1 / 2)])
  have hy : ((1 + δ : ℝ) : ℂ) * u ∈ U := hball (by
    rw [Real.dist_eq]; simp [abs_of_pos hδ]; linarith [min_le_left (ε / 2) (1 / 2)])
  have hxn : ‖((1 - δ : ℝ) : ℂ) * u‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hu1, mul_one,
      abs_of_nonneg (by linarith [min_le_right (ε / 2) (1 / 2)])]
    linarith
  have hyn : 1 < ‖((1 + δ : ℝ) : ℂ) * u‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hu1, mul_one, abs_of_nonneg (by linarith)]
    linarith
  set x₀ := ((1 - δ : ℝ) : ℂ) * u
  set y₀ := ((1 + δ : ℝ) : ℂ) * u
  have hx0 : (c x₀).re ≠ 0 := fun e => hxn.ne ((h _ hx.1).2 e)
  have hy0 : (c y₀).re ≠ 0 := fun e => hyn.ne' ((h _ hy.1).2 e)
  set σ : ℝ := if 0 < (c x₀).re then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by by_cases e : 0 < (c x₀).re <;> simp [σ, e]
  have hσx : 0 < σ * (c x₀).re := by
    by_cases e : 0 < (c x₀).re
    · simp [σ, e]
    · simp [σ, e]
      exact lt_of_le_of_ne (not_lt.1 e) hx0
  have hσy : 0 < -σ * (c y₀).re := by
    rcases lt_or_gt_of_ne (mul_ne_zero (neg_ne_zero.2 (show σ ≠ 0 by rcases hσ with e | e <;>
      simp [e])) hy0) with h1 | h1
    · exact absurd (hhalf σ hσ x₀ hx y₀ hy hσx (by linarith) hxn) hyn.not_gt
    · exact h1
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hU] with z hz hz1
  have hz0 : (c z).re ≠ 0 := fun e => hz1 ((h _ hz.1).2 e)
  rcases lt_or_gt_of_ne hz1 with h1 | h1
  · have : 0 < σ * (c z).re := by
      by_contra hcon
      have hneg : 0 < -σ * (c z).re := lt_of_le_of_ne (by linarith) (Ne.symm (mul_ne_zero
        (neg_ne_zero.2 (show σ ≠ 0 by rcases hσ with e | e <;> simp [e])) hz0))
      exact hyn.not_gt (hhalf (-σ) (by rcases hσ with e | e <;> simp [e]) z hz y₀ hy hneg hσy h1)
    exact mul_pos this (by linarith)
  · have : σ * (c z).re < 0 := by
      by_contra hcon
      have hpos : 0 < σ * (c z).re := lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm (mul_ne_zero
        (show σ ≠ 0 by rcases hσ with e | e <;> simp [e]) hz0))
      exact absurd (hhalf σ hσ x₀ hx z hz hσx hpos hxn) h1.not_gt
    exact mul_pos_of_neg_of_neg this (by linarith)

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (F : LevelFrame L A A' D D' α β)

open Classical in
/-- The coordinates modulo the lattice of a point of the level off the bottom circle. -/
def torusPoint (x : M) : UnitAddCircle × UnitAddCircle :=
  if h : ∃ z ∉ spots, F.chart z = x then latticeClass h.choose else 0

theorem torusPoint_chart {z : ℂ} (hz : z ∉ spots) : F.torusPoint (F.chart z) = latticeClass z := by
  have h : ∃ w ∉ spots, F.chart w = F.chart z := ⟨z, hz, rfl⟩
  rw [torusPoint, dif_pos h]
  exact latticeClass_eq_iff.2 ((F.chart_eq_iff _ h.choose_spec.1 z hz).1 h.choose_spec.2)

/-- The coordinates are continuous on the level off the bottom circle. -/
theorem continuousOn_torusPoint : ContinuousOn F.torusPoint (L \ D) := by
  rintro x hx
  obtain ⟨z, hz, rfl⟩ := F.image_chart.ge hx
  refine ContinuousWithinAt.mono ?_ (sdiff_subset : L \ D ⊆ L)
  show Tendsto _ (𝓝[L] F.chart z) _
  rw [← F.map_nhds z hz, tendsto_map'_iff, F.torusPoint_chart hz]
  refine (continuous_latticeClass.tendsto z).congr' ?_
  have hsp : ∀ᶠ w in 𝓝 z, w ∉ spots := by
    by_cases hne : ∃ p ∈ spots, dist p z < 1 / 4
    · obtain ⟨p, hp, hpz⟩ := hne
      filter_upwards [Metric.ball_mem_nhds z (show (0 : ℝ) < 1 / 4 by norm_num),
        isOpen_ne.mem_nhds (fun h => hz (h ▸ hp) : z ≠ p)] with w hw hwp hws
      refine hwp (eq_of_mem_spots hp hws ?_)
      rw [← dist_eq_norm]
      linarith [dist_triangle w z p, (mem_ball.1 hw : dist w z < 1 / 4), dist_comm p z]
    · push Not at hne
      filter_upwards [Metric.ball_mem_nhds z (show (0 : ℝ) < 1 / 4 by norm_num)] with w hw hws
      linarith [hne w hws, (mem_ball.1 hw : dist w z < 1 / 4)]
  filter_upwards [hsp] with w hw using (F.torusPoint_chart hw).symm

/-- **The two sides at a crossing.** In the bank coordinates of the spot `p` the curve runs
inside the circle on one side of the crossing and outside on the other. -/
theorem exists_sides (hS : Port.HasPlaneCharts L) {p : ℂ} (hp : p ∈ spots) {E : Set M}
    {γ : ℝ → L} (hγ : Continuous γ) {a η : ℝ} (hη : 0 < η)
    (hinj : InjOn γ (Icc (a - η) (a + η))) (hE : ∀ t, (γ t : M) ∈ E) (haD : (γ a : M) ∈ D)
    (hcross : ∃ c : OpenPartialHomeomorph L ℂ, γ a ∈ c.source ∧ c (γ a) = 0 ∧
      c '' ((Subtype.val ⁻¹' E) ∩ c.source) = {z | z.im = 0} ∩ c.target ∧
      c '' ((Subtype.val ⁻¹' D) ∩ c.source) = {z | z.re = 0} ∩ c.target) :
    ∃ (δ : ℝ) (w : ℝ → ℂ) (σ : ℝ), 0 < δ ∧ δ ≤ η ∧ (σ = 1 ∨ σ = -1) ∧
      ContinuousOn w (Icc (a - δ) (a + δ)) ∧ ‖w a‖ = 1 ∧
      ∀ t ∈ Icc (a - δ) (a + δ), w t ∈ bankBand ∧ F.bankMap p (w t) = γ t ∧
        (t ≠ a → 0 < σ * (t - a) * (1 - ‖w t‖)) := by
  obtain ⟨c, hca, hc0, hcE, hcD⟩ := hcross
  rw [MarkedSurface.image_inter_source_eq_iff] at hcE hcD
  obtain ⟨e, het, hes, heD⟩ := F.exists_bankChart hS hp
  obtain ⟨u, hu⟩ := (F.range_bank p hp).ge ⟨haD, (γ a).2⟩
  have huB : (u : ℂ) ∈ bankBand := by
    show ‖(u : ℂ)‖ ∈ Ioo _ _
    rw [Circle.norm_coe]
    constructor <;> norm_num
  have heu : e.symm u = γ a := Subtype.ext (by rw [hes _ huB, F.bankMap_circle, hu])
  have hae : γ a ∈ e.source := heu ▸ e.map_target (het ▸ huB)
  have hea : e (γ a) = u := by rw [← heu, e.right_inv (het ▸ huB)]
  set d := e.symm.trans c
  have hud : (u : ℂ) ∈ d.source := ⟨het ▸ huB, show e.symm u ∈ c.source from heu ▸ hca⟩
  obtain ⟨σ, hσ, hsign⟩ := exists_sign_of_circle_chart d hud (Circle.norm_coe u)
    (show c (e.symm u) = 0 by rw [heu, hc0]) fun x hx => by
      have h1 := heD _ (e.map_target hx.1)
      rw [e.right_inv hx.1] at h1
      exact h1.symm.trans (hcD _ hx.2)
  -- times near the crossing
  have hnear : ∀ᶠ t in 𝓝 a, γ t ∈ e.source ∧ γ t ∈ c.source ∧ t ∈ Icc (a - η) (a + η) ∧
      (‖e (γ t)‖ ≠ 1 → 0 < σ * (d (e (γ t))).re * (1 - ‖e (γ t)‖)) := by
    filter_upwards [hγ.continuousAt.eventually (e.open_source.mem_nhds hae),
      hγ.continuousAt.eventually (c.open_source.mem_nhds hca),
      Icc_mem_nhds (by linarith : a - η < a) (by linarith : a < a + η),
      ((e.continuousAt hae).comp hγ.continuousAt).eventually
        (show ∀ᶠ x in 𝓝 (e (γ a)), _ by rw [hea]; exact hsign)] with t h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Metric.eventually_nhds_iff.1 hnear
  set δ := min (δ₀ / 2) η
  have hδ : 0 < δ := lt_min (half_pos hδ₀) hη
  have hI : ∀ t ∈ Icc (a - δ) (a + δ), _ := fun t ht => hδ₀' (show dist t a < δ₀ by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, min_le_left (δ₀ / 2) η])
  -- the coordinate along the curve is monotone
  set f : ℝ → ℝ := fun t => (c (γ t)).re
  have hfc : ContinuousOn f (Icc (a - δ) (a + δ)) := Complex.continuous_re.comp_continuousOn
    (c.continuousOn.comp hγ.continuousOn fun t ht => (hI t ht).2.1)
  have hfi : InjOn f (Icc (a - δ) (a + δ)) := fun t ht t' ht' h =>
    hinj (hI t ht).2.2.1 (hI t' ht').2.2.1 (c.injOn (hI t ht).2.1 (hI t' ht').2.1
      (Complex.ext h (((hcE _ (hI t ht).2.1).1 (hE t)).trans
        ((hcE _ (hI t' ht').2.1).1 (hE t')).symm)))
  have hfa : f a = 0 := by simp [f, hc0]
  have hmem : a ∈ Icc (a - δ) (a + δ) := ⟨by linarith, by linarith⟩
  obtain ⟨τ, hτ, hmono⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
      ∀ t ∈ Icc (a - δ) (a + δ), t ≠ a → 0 < τ * (t - a) * f t := by
    rcases hfc.strictMonoOn_of_injOn_Icc' (by linarith) hfi with h | h
    · refine ⟨1, Or.inl rfl, fun t ht hta => ?_⟩
      rcases lt_or_gt_of_ne hta with h1 | h1
      · have := h ht hmem h1
        rw [hfa] at this
        nlinarith
      · have := h hmem ht h1
        rw [hfa] at this
        nlinarith
    · refine ⟨-1, Or.inr rfl, fun t ht hta => ?_⟩
      rcases lt_or_gt_of_ne hta with h1 | h1
      · have := h ht hmem h1
        rw [hfa] at this
        nlinarith
      · have := h hmem ht h1
        rw [hfa] at this
        nlinarith
  refine ⟨δ, fun t => e (γ t), σ * τ, hδ, min_le_right _ _,
    by rcases hσ with e | e <;> rcases hτ with e' | e' <;> simp [e, e'],
    e.continuousOn.comp hγ.continuousOn fun t ht => (hI t ht).1,
    by simp only [hea, Circle.norm_coe], fun t ht => ⟨het ▸ e.map_source (hI t ht).1, ?_, ?_⟩⟩
  · rw [← hes _ (het ▸ e.map_source (hI t ht).1), e.left_inv (hI t ht).1]
  · intro hta
    obtain ⟨hte, htc, -, hts⟩ := hI t ht
    have hf : f t ≠ 0 := fun h => hta (hfi ht hmem (h.trans hfa.symm))
    have hne : ‖e (γ t)‖ ≠ 1 := fun h => hf ((hcD _ htc).1 ((heD _ hte).2 h))
    have h1 := hts hne
    rw [show d (e (γ t)) = c (γ t) from congrArg c (e.left_inv hte)] at h1
    have h2 := hmono t ht hta
    have h3 : 0 < f t * f t := mul_self_pos.2 hf
    nlinarith [mul_pos h1 h2]

/-- Near a crossing the coordinates tend to the spot on that side. -/
theorem tendsto_torusPoint_of_sides {p : ℂ} (hp : p ∈ spots) {γ : ℝ → M} {w : ℝ → ℂ} {a : ℝ}
    {l : Filter ℝ} (hw : Tendsto w l (𝓝 (w a))) (hwa : ‖w a‖ = 1)
    (hmem : ∀ᶠ t in l, w t ∈ bankBand ∧ F.bankMap p (w t) = γ t) :
    ((∀ᶠ t in l, ‖w t‖ < 1) → Tendsto (F.torusPoint ∘ γ) l (𝓝 (latticeClass p))) ∧
      ((∀ᶠ t in l, 1 < ‖w t‖) →
        Tendsto (F.torusPoint ∘ γ) l (𝓝 (latticeClass (p + (1 / 2 : ℝ))))) := by
  have hwn : Tendsto (fun t => ‖w t‖) l (𝓝 1) := hwa ▸ (continuous_norm.tendsto _).comp hw
  constructor
  · intro hin
    refine Tendsto.congr' ?_ ((continuous_latticeClass.tendsto p).comp
      (show Tendsto (fun t => p + (‖w t‖⁻¹ - 1 : ℝ) * (w t / (‖w t‖ : ℂ))) l (𝓝 p) by
        rw [show 𝓝 p = 𝓝 (p + 0) by rw [add_zero]]
        refine tendsto_const_nhds.add (squeeze_zero_norm' (a := fun t => |‖w t‖⁻¹ - 1|) ?_ ?_)
        · filter_upwards [hmem] with t ht
          rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm, div_self
            (norm_ne_zero_iff.2 fun e => by have := ht.1.1; rw [e] at this; norm_num at this),
            mul_one, Real.norm_eq_abs]
        · simpa using ((hwn.inv₀ one_ne_zero).sub_const 1).abs))
    filter_upwards [hmem, hin] with t ht h1
    rw [comp_apply, comp_apply, ← ht.2, F.bankMap_inside h1, F.torusPoint_chart]
    exact notMem_inside hp ht.1 h1
  · intro hout
    refine Tendsto.congr' ?_ ((continuous_latticeClass.tendsto (p + (1 / 2 : ℝ))).comp
      (show Tendsto (fun t => p + (1 / 2 : ℝ) + (‖w t‖ - 1 : ℝ) * -conj (w t / (‖w t‖ : ℂ))) l
          (𝓝 (p + (1 / 2 : ℝ))) by
        rw [show 𝓝 (p + (1 / 2 : ℝ)) = 𝓝 (p + (1 / 2 : ℝ) + 0) by rw [add_zero]]
        refine tendsto_const_nhds.add (squeeze_zero_norm' (a := fun t => |‖w t‖ - 1|) ?_ ?_)
        · filter_upwards [hmem] with t ht
          rw [norm_mul, norm_neg, Complex.norm_conj, norm_div, Complex.norm_real, Complex.norm_real,
            norm_norm, div_self
            (norm_ne_zero_iff.2 fun e => by have := ht.1.1; rw [e] at this; norm_num at this),
            mul_one, Real.norm_eq_abs]
        · simpa using (hwn.sub_const 1).abs))
    filter_upwards [hmem, hout] with t ht h1
    rw [comp_apply, comp_apply, ← ht.2, F.bankMap_outside h1, F.torusPoint_chart]
    exact notMem_outside hp ht.1 h1

/-- **The lift of a segment** off the bottom circle with the classes `P`, `Q` of its ends. -/
theorem exists_segment_lift {γ : ℝ → M} (hγ : Continuous γ) {a b : ℝ} (hab : a < b)
    (hL : ∀ t ∈ Ioo a b, γ t ∈ L \ D) {P Q : ℂ} (hQ : Q ∈ spots)
    (ha : Tendsto (F.torusPoint ∘ γ) (𝓝[>] a) (𝓝 (latticeClass P)))
    (hb : Tendsto (F.torusPoint ∘ γ) (𝓝[<] b) (𝓝 (latticeClass Q))) :
    ∃ c : ℝ → ℂ, ContinuousOn c (Icc a b) ∧ c a = P ∧ c b ∈ spots ∧
      latticeClass (c b) = latticeClass Q ∧
      ∀ t ∈ Ioo a b, c t ∉ spots ∧ F.chart (c t) = γ t := by
  classical
  set Ψ : ℝ → UnitAddCircle × UnitAddCircle := fun t =>
    if t ≤ a then latticeClass P else if b ≤ t then latticeClass Q else F.torusPoint (γ t)
  have hmid : ∀ t ∈ Ioo a b, Ψ t = F.torusPoint (γ t) := fun t ht => by
    simp [Ψ, not_le.2 ht.1, not_le.2 ht.2]
  have hΨ : ContinuousOn Ψ (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hat
    · refine continuousWithinAt_Icc_iff_Ici hab |>.2 (continuousWithinAt_Ioi_iff_Ici.1 ?_)
      show Tendsto Ψ _ _
      rw [show Ψ a = latticeClass P by simp [Ψ]]
      exact ha.congr' (eventually_of_mem (Ioo_mem_nhdsGT hab) fun s hs => (hmid s hs).symm)
    rcases ht.2.eq_or_lt with rfl | htb
    · refine continuousWithinAt_Icc_iff_Iic hat |>.2 (continuousWithinAt_Iio_iff_Iic.1 ?_)
      show Tendsto Ψ _ _
      rw [show Ψ t = latticeClass Q by simp [Ψ, not_le.2 hat]]
      exact hb.congr' (eventually_of_mem (Ioo_mem_nhdsLT hat) fun s hs => (hmid s hs).symm)
    refine ContinuousAt.continuousWithinAt ?_
    refine (((F.continuousOn_torusPoint.comp hγ.continuousOn fun s hs => hL s hs).continuousAt
      (Ioo_mem_nhds hat htb))).congr ?_
    filter_upwards [Ioo_mem_nhds hat htb] with s hs using (hmid s hs).symm
  obtain ⟨θ, hθ, hθe⟩ := AddCircle.exists_lift_uIcc (continuous_fst.comp_continuousOn hΨ)
  obtain ⟨η, hη, hηe⟩ := AddCircle.exists_lift_uIcc (continuous_snd.comp_continuousOn hΨ)
  rw [uIcc_of_le hab.le] at hθ hη hθe hηe
  set c₀ : ℝ → ℂ := fun t => (θ t : ℂ) + η t * Complex.I
  have hc₀ : ∀ t ∈ Icc a b, latticeClass (c₀ t) = Ψ t := fun t ht =>
    Prod.ext (by simpa [latticeClass, c₀] using hθe t ht)
      (by simpa [latticeClass, c₀] using hηe t ht)
  obtain ⟨m, n, hmn⟩ := latticeClass_eq_iff.1
    ((hc₀ a (left_mem_Icc.2 hab.le)).trans (by simp [Ψ] : Ψ a = latticeClass P))
  have hclass : ∀ t, latticeClass (c₀ t + (m + n * Complex.I)) = latticeClass (c₀ t) := fun t =>
    (latticeClass_eq_iff.2 ⟨m, n, rfl⟩).symm
  have hQb : Ψ b = latticeClass Q := by simp [Ψ, not_le.2 hab]
  refine ⟨fun t => c₀ t + (m + n * Complex.I),
    (((Complex.continuous_ofReal.comp_continuousOn hθ).add
      ((Complex.continuous_ofReal.comp_continuousOn hη).mul continuousOn_const))).add
      continuousOn_const, hmn.symm,
    mem_spots_of_class hQ (by rw [hclass, hc₀ b (right_mem_Icc.2 hab.le), hQb]),
    by rw [hclass, hc₀ b (right_mem_Icc.2 hab.le), hQb], fun t ht => ?_⟩
  obtain ⟨z, hz, hzt⟩ := F.image_chart.ge (hL t ht)
  have hcl : latticeClass (c₀ t + (m + n * Complex.I)) = latticeClass z := by
    rw [hclass, hc₀ t (Ioo_subset_Icc_self ht), hmid t ht, ← hzt, F.torusPoint_chart hz]
  have hns : c₀ t + (m + n * Complex.I) ∉ spots := fun h => hz (mem_spots_of_class h hcl)
  exact ⟨hns, ((F.chart_eq_iff _ hns z hz).2 (latticeClass_eq_iff.1 hcl)).trans hzt⟩

end LevelFrame

end Manifold3.SeifertIsotopy
