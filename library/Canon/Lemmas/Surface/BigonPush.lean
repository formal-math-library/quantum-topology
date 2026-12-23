/-
Two crossings at the corners of a bigon are removed by an isotopy.
-/
import Canon.Lemmas.Jordan.PushAcross
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.MarkedSurface.CircleOnLine
import Canon.Lemmas.MarkedSurface.DiskTangle.BigonPlane
import Canon.Lemmas.MarkedSurface.DiskTangle.Slide.Plane
import Canon.Lemmas.MarkedSurface.DiskTangle.Tent
import Canon.Lemmas.MarkedSurface.PlanarImplant
import Canon.Lemmas.MarkedSurface.ResolutionCharts
import Canon.Lemmas.MarkedSurface.SphereCharts

/-!
# Pushing a curve across a bigon

Let a chart of a surface show a curve `X` as a Jordan curve `Γ` and let an arc `L` of a second
curve `K` cross `Γ` at its two ends and run inside otherwise, cutting off with an arc `Γ₁` of `Γ`
a cell that holds nothing else of `K`. An isotopy of the surface then moves `X` so that exactly
these two crossings with `K` go away.

A closed set that crosses the bigon in rungs from side to side may be kept in its place.

Route: at a crossing end the arc goes on outside `Γ`, so the plane lemma of the bigon gives a
chart in which `K` is the axis and `X` the tent; the slide along the rungs past the axis is the
move, followed by a drop of the two corners.

## Main results

* `Surface.exists_push_bigon_rungs`
* `Surface.exists_push_bigon`
-/

open Set Function Topology Metric
open scoped unitInterval

namespace Surface

open MarkedSurface

/-- An arc inside a Jordan curve that ends at a crossing goes on outside. -/
private theorem exists_tail {Γ Γ₁ Γ₂ L K : Set ℂ} {u v : ℂ} (hcut : Jordan.IsCut Γ Γ₁ Γ₂ L u v)
    (hσK : L ⊆ K) (c : OpenPartialHomeomorph ℂ ℂ) (hu : u ∈ c.source) (hu0 : c u = 0)
    (hΓ : ∀ x ∈ c.source, x ∈ Γ ↔ (c x).im = 0) (hK : ∀ x ∈ c.source, x ∈ K ↔ (c x).re = 0) :
    ∃ (O t : Set ℂ) (q : ℂ), IsOpen O ∧ u ∈ O ∧ Jordan.IsArc t u q ∧ t ⊆ K ∧
      t ∩ Jordan.cell Γ = {u} ∧ K ∩ O ⊆ L ∪ t := by
  have hJ := hcut.isJordanCurve
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 c.open_target 0 (hu0 ▸ c.map_source hu)
  set U := c.source ∩ c ⁻¹' ball 0 r
  have hU : IsOpen U := c.continuousOn.isOpen_inter_preimage c.open_source isOpen_ball
  have huU : u ∈ U := ⟨hu, by simp [hu0, hr]⟩
  -- each half of the chart disc is on one side
  have hhalf : ∀ s : ℝ, s = 1 ∨ s = -1 →
      c.symm '' (ball 0 r ∩ {z | 0 < s * z.im}) ⊆ Jordan.inside Γ ∨
      c.symm '' (ball 0 r ∩ {z | 0 < s * z.im}) ⊆ Jordan.outside Γ := by
    intro s hs
    refine Jordan.subset_inside_or_subset_outside ?_ ?_
    · have hconv : Convex ℝ (ball (0 : ℂ) r ∩ {z | 0 < s * z.im}) := by
        refine (convex_ball _ _).inter ?_
        rcases hs with rfl | rfl
        · simpa using convex_halfSpace_im_gt (0 : ℝ)
        · simpa using convex_halfSpace_im_lt (0 : ℝ)
      exact hconv.isPreconnected.image _ (c.symm.continuousOn.mono fun z hz => hrt hz.1)
    · refine disjoint_left.2 ?_
      rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩ h
      have := (hΓ _ (c.map_target (hrt hz))).1 h
      rw [c.right_inv (hrt hz)] at this
      simp [this] at hz'
  have hcover : ∀ x ∈ U, x ∈ Γ ∨ x ∈ c.symm '' (ball 0 r ∩ {z | 0 < (1 : ℝ) * z.im}) ∨
      x ∈ c.symm '' (ball 0 r ∩ {z | 0 < (-1 : ℝ) * z.im}) := by
    intro x hx
    rcases lt_trichotomy (c x).im 0 with h | h | h
    · exact Or.inr (Or.inr ⟨c x, ⟨hx.2, show 0 < (-1 : ℝ) * (c x).im by linarith⟩, c.left_inv hx.1⟩)
    · exact Or.inl ((hΓ x hx.1).2 h)
    · exact Or.inr (Or.inl ⟨c x, ⟨hx.2, show 0 < (1 : ℝ) * (c x).im by linarith⟩, c.left_inv hx.1⟩)
  have huΓ : u ∈ Γ := hcut.union_eq ▸ Or.inl hcut.left.left_mem
  obtain ⟨s, hs, hin, hout⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      c.symm '' (ball 0 r ∩ {z | 0 < s * z.im}) ⊆ Jordan.inside Γ ∧
      c.symm '' (ball 0 r ∩ {z | 0 < -s * z.im}) ⊆ Jordan.outside Γ := by
    obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1
      (frontier_subset_closure (hJ.frontier_outside.symm ▸ huΓ)) U hU huU
    obtain ⟨y', hyU', hy'⟩ := mem_closure_iff.1
      (frontier_subset_closure (hJ.frontier_inside.symm ▸ huΓ)) U hU huU
    have hd := (Jordan.disjoint_inside_outside Γ).le_bot
    rcases hhalf 1 (Or.inl rfl) with h1 | h1 <;> rcases hhalf (-1) (Or.inr rfl) with h2 | h2
    · exfalso
      rcases hcover y hyU with h | h | h
      exacts [(Jordan.disjoint_outside Γ).le_bot ⟨hy, h⟩, hd ⟨h1 h, hy⟩, hd ⟨h2 h, hy⟩]
    · exact ⟨1, Or.inl rfl, h1, h2⟩
    · exact ⟨-1, Or.inr rfl, h2, by simpa using h1⟩
    · exfalso
      rcases hcover y' hyU' with h | h | h
      exacts [(Jordan.disjoint_inside Γ).le_bot ⟨hy', h⟩, hd ⟨hy', h1 h⟩, hd ⟨hy', h2 h⟩]
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨g, hg, hgi, hgσ, hg0, hg1⟩ := hcut.arc
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhdsWithin_iff.1
    (hg.continuousWithinAt (left_mem_Icc.2 zero_le_one) |>.preimage_mem_nhdsWithin
      (hU.mem_nhds (hg0.symm ▸ huU)))
  set t₀ := min (δ / 2) (1 / 2)
  have ht₀ : 0 < t₀ := lt_min (half_pos hδ) (by norm_num)
  have ht₀1 : t₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hgU : ∀ t ∈ Icc 0 t₀, g t ∈ U := fun t ht => hδU
    ⟨by simp [abs_of_nonneg ht.1]; linarith [ht.2, min_le_left (δ / 2) (1 / 2)],
      ht.1, ht.2.trans ht₀1.le⟩
  have hgσ' : ∀ t ∈ Icc 0 t₀, g t ∈ L := fun t ht => hgσ ▸ ⟨t, ⟨ht.1, ht.2.trans ht₀1.le⟩, rfl⟩
  have hgre : ∀ t ∈ Icc 0 t₀, (c (g t)).re = 0 := fun t ht =>
    (hK _ (hgU t ht).1).1 (hσK (hgσ' t ht))
  have hgpos : ∀ t ∈ Ioc 0 t₀, 0 < s * (c (g t)).im := by
    intro t ht
    have ht' : t ∈ Icc 0 t₀ := ⟨ht.1.le, ht.2⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans ht₀1.le⟩
    have hins : g t ∈ Jordan.inside Γ := by
      rcases hcut.subset (hgσ' t ht') with h | h | h
      · exact h
      · exact absurd (hgi htI (left_mem_Icc.2 zero_le_one) (h.trans hg0.symm)) ht.1.ne'
      · exact absurd (hgi htI (right_mem_Icc.2 zero_le_one) ((h : g t = v).trans hg1.symm))
          (ht.2.trans_lt ht₀1).ne
    by_contra hcon
    rcases (not_lt.1 hcon).lt_or_eq with h | h
    · exact (Jordan.disjoint_inside_outside Γ).le_bot ⟨hins, hout ⟨_, ⟨(hgU t ht').2,
        show 0 < -s * (c (g t)).im by linarith⟩, c.left_inv (hgU t ht').1⟩⟩
    · refine (Jordan.disjoint_inside Γ).le_bot ⟨hins, (hΓ _ (hgU t ht').1).2 ?_⟩
      rcases mul_eq_zero.1 h with h | h
      · simp [h] at hs2
      · exact h
  set a := s * (c (g t₀)).im
  have ha : 0 < a := hgpos t₀ ⟨ht₀, le_rfl⟩
  let τ : ℝ → ℂ := fun x => c.symm ((-(s * (r / 2) * x) : ℝ) * Complex.I)
  have hτb : ∀ x ∈ Icc (0 : ℝ) 1, ((-(s * (r / 2) * x) : ℝ) : ℂ) * Complex.I ∈ ball (0 : ℂ) r := by
    intro x hx
    have habs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_neg, abs_mul, abs_mul, habs, one_mul, abs_of_pos (half_pos hr), abs_of_nonneg hx.1]
    nlinarith [hx.2]
  have hτ0 : τ 0 = u := by
    simp only [τ, mul_zero, neg_zero, Complex.ofReal_zero, zero_mul]
    rw [← hu0, c.left_inv hu]
  have hτcell : τ '' Icc 0 1 ∩ Jordan.cell Γ = {u} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨⟨0, by simp, hτ0⟩, Or.inr huΓ⟩)
    rintro _ ⟨⟨x, hx, rfl⟩, hc⟩
    rcases hx.1.eq_or_lt with rfl | hx0
    · exact mem_singleton_iff.2 hτ0
    · have ho : τ x ∈ Jordan.outside Γ := hout ⟨_, ⟨hτb x hx, by
        show 0 < -s * _
        simp
        nlinarith [mul_pos (half_pos hr) hx0]⟩, rfl⟩
      rcases hc with h | h
      · exact absurd ho fun ho => (Jordan.disjoint_inside_outside Γ).le_bot ⟨h, ho⟩
      · exact absurd ho fun ho => (Jordan.disjoint_outside Γ).le_bot ⟨ho, h⟩
  refine ⟨c.source ∩ c ⁻¹' ball 0 (min a (r / 2)), τ '' Icc 0 1, τ 1,
    c.continuousOn.isOpen_inter_preimage c.open_source isOpen_ball,
    ⟨hu, by simp [hu0, ha, hr]⟩, ⟨τ, ?_, ?_, rfl, hτ0, rfl⟩, ?_,
    hτcell, ?_⟩
  · exact c.symm.continuousOn.comp (by fun_prop : Continuous fun x : ℝ =>
      ((-(s * (r / 2) * x) : ℝ) : ℂ) * Complex.I).continuousOn fun x hx => hrt (hτb x hx)
  · intro x hx y hy h
    have h' := congrArg Complex.im (c.symm.injOn (hrt (hτb x hx)) (hrt (hτb y hy)) h)
    simp only [Complex.mul_I_im, Complex.ofReal_re, neg_inj] at h'
    exact mul_left_cancel₀ (mul_ne_zero (by rintro rfl; simp at hs2) (half_pos hr).ne') h'
  · rintro _ ⟨x, hx, rfl⟩
    rw [hK _ (c.map_target (hrt (hτb x hx))), c.right_inv (hrt (hτb x hx))]
    simp
  · rintro x ⟨hxK, hxc, hxb⟩
    have hre := (hK x hxc).1 hxK
    have hn : |(c x).im| < min a (r / 2) :=
      (Complex.abs_im_le_norm _).trans_lt (mem_ball_zero_iff.1 hxb)
    rw [lt_min_iff] at hn
    set y := s * (c x).im
    have hy : |y| = |(c x).im| := by
      rw [abs_mul]; rcases hs with rfl | rfl <;> simp
    rcases le_total 0 y with h0 | h0
    · have hc : ContinuousOn (fun t => s * (c (g t)).im) (Icc 0 t₀) :=
        continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (c.continuousOn.comp
          (hg.mono (Icc_subset_Icc_right ht₀1.le)) fun t ht => (hgU t ht).1))
      obtain ⟨t, ht, hty⟩ := intermediate_value_Icc ht₀.le hc (show y ∈ Icc _ a from
        ⟨by simp [hg0, hu0, h0], by rw [← abs_of_nonneg h0, hy]; exact hn.1.le⟩)
      refine Or.inl ?_
      have he : c (g t) = c x := Complex.ext ((hgre t ht).trans hre.symm)
        (mul_left_cancel₀ (by rintro rfl; simp at hs2) hty)
      rw [← c.injOn (hgU t ht).1 hxc he]
      exact hgσ' t ht
    · refine Or.inr ⟨-y / (r / 2), ⟨div_nonneg (neg_nonneg.2 h0) (half_pos hr).le, ?_⟩, ?_⟩
      · rw [div_le_one (half_pos hr), ← abs_of_nonpos h0, hy]
        exact hn.2.le
      · have e : c x = ((-(s * (r / 2) * (-y / (r / 2))) : ℝ) : ℂ) * Complex.I := by
          refine Complex.ext (by rw [hre, Complex.mul_I_re, Complex.ofReal_im, neg_zero]) ?_
          rw [mul_assoc s, mul_div_cancel₀ _ (half_pos hr).ne']
          simp only [Complex.mul_I_im, Complex.ofReal_re, y]
          linear_combination (-(c x).im) * hs2
        simp only [τ, ← e, c.left_inv hxc]

/-- An inner point of an arc on a flat curve has only the arc near it. -/
private theorem exists_line_nhds {K L : Set ℂ} {u v x : ℂ} (hσ : Jordan.IsArc L u v)
    (hσK : L ⊆ K) (hx : x ∈ L) (hxu : x ≠ u) (hxv : x ≠ v) (c : OpenPartialHomeomorph ℂ ℂ)
    (hxc : x ∈ c.source) (hc0 : c x = 0) (hK : ∀ y ∈ c.source, y ∈ K ↔ (c y).im = 0) :
    ∃ O : Set ℂ, IsOpen O ∧ x ∈ O ∧ K ∩ O ⊆ L := by
  obtain ⟨g, hg, hgi, rfl, hg0, hg1⟩ := hσ
  obtain ⟨t, ht, rfl⟩ := hx
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => hxu (h ▸ hg0)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h => hxv (h ▸ hg1)
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.1
    ((hg.continuousAt (Icc_mem_nhds ht0 ht1)).preimage_mem_nhds (c.open_source.mem_nhds hxc))
  set δ := min (η / 2) (min t (1 - t))
  have hδ : 0 < δ := lt_min (half_pos hη) (lt_min ht0 (by linarith))
  have hmem : ∀ y ∈ Icc (-δ) δ, t + y ∈ Icc (0 : ℝ) 1 ∧ g (t + y) ∈ c.source := by
    intro y hy
    have h1 := min_le_left (η / 2) (min t (1 - t))
    have h2 := (min_le_right (η / 2) (min t (1 - t))).trans (min_le_left _ _)
    have h3 := (min_le_right (η / 2) (min t (1 - t))).trans (min_le_right _ _)
    exact ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, hηU (by
      simp [abs_lt]; constructor <;> linarith [hy.1, hy.2])⟩
  have him : ∀ y ∈ Icc (-δ) δ, (c (g (t + y))).im = 0 := fun y hy =>
    (hK _ (hmem y hy).2).1 (hσK ⟨_, (hmem y hy).1, rfl⟩)
  obtain ⟨ε, hε, hεI⟩ := exists_pos_forall_abs_lt_mem_image (h := fun y => (c (g (t + y))).re) hδ
    (Complex.continuous_re.comp_continuousOn (c.continuousOn.comp
      (hg.comp (by fun_prop) fun y hy => (hmem y hy).1) fun y hy => (hmem y hy).2))
    (fun y hy y' hy' h => add_left_cancel (hgi (hmem y hy).1 (hmem y' hy').1
      (c.injOn (hmem y hy).2 (hmem y' hy').2 (Complex.ext h ((him y hy).trans (him y' hy').symm)))))
    (by simp [hc0])
  refine ⟨c.source ∩ c ⁻¹' ball 0 ε, c.continuousOn.isOpen_inter_preimage c.open_source isOpen_ball,
    ⟨hxc, by simp [hc0, hε]⟩, ?_⟩
  rintro z ⟨hzK, hzc, hzb⟩
  obtain ⟨y, hy, hye⟩ := hεI _ ((Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 hzb))
  exact ⟨t + y, (hmem y hy).1,
    c.injOn (hmem y hy).2 hzc (Complex.ext hye ((him y hy).trans ((hK z hzc).1 hzK).symm))⟩

variable {S : Type*} [TopologicalSpace S] [T2Space S]

omit [T2Space S] in
/-- The chart of a bigon: the flat curve is the axis and the Jordan curve the tent. -/
private theorem exists_bigonChart {X K : Set S} {Γ Γ₁ Γ₂ L : Set ℂ} {u v : ℂ}
    (e : OpenPartialHomeomorph S ℂ) (hcut : Jordan.IsCut Γ Γ₁ Γ₂ L u v)
    (hcell : Jordan.cell (Γ₁ ∪ L) ⊆ e.target) (hX : ∀ x ∈ e.source, x ∈ X ↔ e x ∈ Γ)
    (hK : IsClosed K) (hflat : ∀ x ∈ K, PlanarAt K x {w | w.im = 0})
    (hKE : ∀ z ∈ Jordan.cell (Γ₁ ∪ L), e.symm z ∈ K ↔ z ∈ L)
    (hcross : ∀ w ∈ ({u, v} : Set ℂ), ∃ c : OpenPartialHomeomorph S ℂ, e.symm w ∈ c.source ∧
      c (e.symm w) = 0 ∧ c '' (X ∩ c.source) = {z | z.im = 0} ∩ c.target ∧
      c '' (K ∩ c.source) = {z | z.re = 0} ∩ c.target) :
    ∃ (ψ : ℂ ≃ₜ ℂ) (e' : OpenPartialHomeomorph S ℂ), closedBall (0 : ℂ) 3 ⊆ e'.target ∧
      (∀ x ∈ e'.source, x ∈ X ↔ (e' x).im = tent (e' x).re) ∧
      (∀ x ∈ e'.source, x ∈ K ↔ (e' x).im = 0) ∧
      (∀ z ∈ Jordan.cell (Γ₁ ∪ L), e.symm z ∈ e'.source ∧ e' (e.symm z) = ψ z) ∧
      ψ '' L = {z | z.im = 0 ∧ |z.re| ≤ 1} ∧
      ψ '' Γ₁ = {z | |z.re| ≤ 1 ∧ z.im = 1 - |z.re|} := by
  have hσE : L ⊆ Jordan.cell (Γ₁ ∪ L) := fun z hz => Or.inr (Or.inr hz)
  have hEc : IsCompact (Jordan.cell (Γ₁ ∪ L)) := hcut.isJordanCurve_left.isCompact_cell
  obtain ⟨C, hC, hEC, hCt⟩ := exists_compact_between hEc e.open_target hcell
  set Kp : Set ℂ := C ∩ e.symm ⁻¹' K
  have hKp : IsClosed Kp :=
    (e.symm.continuousOn.mono hCt).preimage_isClosed_of_isClosed hC.isClosed hK
  have hKpE : Kp ∩ Jordan.cell (Γ₁ ∪ L) = L := Subset.antisymm
    (fun z hz => (hKE z hz.2).1 hz.1.2)
    fun z hz => ⟨⟨interior_subset (hEC (hσE hz)), (hKE z (hσE hz)).2 hz⟩, hσE hz⟩
  have hσKp : L ⊆ Kp := fun z hz => (hKpE.ge hz).1
  -- a chart of the surface read in the plane
  have hplane : ∀ (c : OpenPartialHomeomorph S ℂ) (z : ℂ), z ∈ L → e.symm z ∈ c.source →
      ∃ d : OpenPartialHomeomorph ℂ ℂ, z ∈ d.source ∧ (∀ y, d y = c (e.symm y)) ∧
        ∀ y ∈ d.source, y ∈ interior C ∧ e.symm y ∈ c.source := by
    intro c z hz hzc
    refine ⟨(e.symm.trans c).restr (interior C), ?_, fun y => rfl, fun y hy => ?_⟩
    · rw [OpenPartialHomeomorph.restr_source' _ _ isOpen_interior]
      exact ⟨⟨hcell (hσE hz), hzc⟩, hEC (hσE hz)⟩
    · rw [OpenPartialHomeomorph.restr_source' _ _ isOpen_interior] at hy
      exact ⟨hy.2, hy.1.2⟩
  have hends : ∀ w ∈ ({u, v} : Set ℂ), w ∈ L := by
    rintro w (rfl | rfl)
    exacts [hcut.arc.left_mem, hcut.arc.right_mem]
  have htail : ∀ {G₁ G₂ : Set ℂ} {p q : ℂ}, Jordan.IsCut Γ G₁ G₂ L p q →
      p ∈ ({u, v} : Set ℂ) → ∃ (O t : Set ℂ) (q' : ℂ), IsOpen O ∧ p ∈ O ∧ Jordan.IsArc t p q' ∧
        t ⊆ Kp ∧ t ∩ Jordan.cell Γ = {p} ∧ Kp ∩ O ⊆ L ∪ t := by
    intro G₁ G₂ p q hc hp
    obtain ⟨c, hpc, hc0, hcX, hcK⟩ := hcross p hp
    rw [image_inter_source_eq_iff] at hcX hcK
    obtain ⟨d, hpd, hd, hdC⟩ := hplane c p (hends p hp) hpc
    refine exists_tail hc hσKp d hpd (by rw [hd, hc0]) (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨hyC, hyc⟩ := hdC y hy
      have hyt := hCt (interior_subset hyC)
      rw [hd, ← e.right_inv hyt, ← hX _ (e.map_target hyt), hcX _ hyc, e.right_inv hyt]
      rfl
    · obtain ⟨hyC, hyc⟩ := hdC y hy
      rw [hd]
      refine ⟨fun h => (hcK _ hyc).1 h.2, fun h => ⟨interior_subset hyC, (hcK _ hyc).2 h⟩⟩
  have hline : ∀ x ∈ L, x ≠ u → x ≠ v → ∃ O : Set ℂ, IsOpen O ∧ x ∈ O ∧ Kp ∩ O ⊆ L := by
    intro x hx hxu hxv
    obtain ⟨c, hxc, hc0, hcK⟩ := hflat _ (hσKp hx).2
    rw [image_inter_source_eq_iff] at hcK
    obtain ⟨d, hxd, hd, hdC⟩ := hplane c x hx hxc
    refine exists_line_nhds hcut.arc hσKp hx hxu hxv d hxd (by rw [hd, hc0]) fun y hy => ?_
    obtain ⟨hyC, hyc⟩ := hdC y hy
    rw [hd]
    exact ⟨fun h => (hcK _ hyc).1 h.2, fun h => ⟨interior_subset hyC, (hcK _ hyc).2 h⟩⟩
  have hflip : Jordan.IsCut Γ Γ₁ Γ₂ L v u := ⟨hcut.isJordanCurve, hcut.left.symm,
    hcut.right.symm, hcut.union_eq, by rw [hcut.inter_eq, pair_comm], hcut.arc.symm,
    by rw [pair_comm]; exact hcut.subset⟩
  obtain ⟨ψ, N, hN, hEN, hNC, hball, hψK, hψΓ, hψB⟩ := exists_homeomorph_bigon hcut hKp hKpE
    hline (htail hcut (mem_insert _ _)) (htail hflip (mem_insert_of_mem _ rfl))
    isOpen_interior hEC
  -- the chart of the bigon
  set e' := (e.transHomeomorph ψ).restr (e.source ∩ e ⁻¹' N)
  have hsrc : e'.source = e.source ∩ (e.source ∩ e ⁻¹' N) :=
    OpenPartialHomeomorph.restr_source' _ _
      (e.continuousOn.isOpen_inter_preimage e.open_source hN)
  have hsub : closedBall (0 : ℂ) 3 ⊆ e'.target := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hball hz
    have hwt : w ∈ e.target := hCt (interior_subset (hNC hw))
    have hs : e.symm w ∈ e'.source :=
      hsrc ▸ ⟨e.map_target hwt, e.map_target hwt, by simp [e.right_inv hwt, hw]⟩
    have hm := e'.map_source hs
    rwa [show e' (e.symm w) = ψ w by
      show ψ (e (e.symm w)) = ψ w
      rw [e.right_inv hwt]] at hm
  have hXe' : ∀ x ∈ e'.source, x ∈ X ↔ (e' x).im = tent (e' x).re := fun x hx => by
    rw [hsrc] at hx
    rw [hX x hx.1, hψΓ _ hx.2.2]
    rfl
  have hKe' : ∀ x ∈ e'.source, x ∈ K ↔ (e' x).im = 0 := fun x hx => by
    rw [hsrc] at hx
    have := hψK (e x) hx.2.2
    rw [show (e' x).im = (ψ (e x)).im from rfl, ← this, show e x ∈ Kp ↔ _ from Iff.rfl,
      mem_inter_iff, mem_preimage, e.left_inv hx.1]
    exact ⟨fun h => ⟨interior_subset (hNC hx.2.2), h⟩, fun h => h.2⟩
  refine ⟨ψ, e', hsub, hXe', hKe', fun z hz => ?_, ?_⟩
  · have hzt : z ∈ e.target := hcell hz
    refine ⟨hsrc ▸ ⟨e.map_target hzt, e.map_target hzt, by simp [e.right_inv hzt, hEN hz]⟩, ?_⟩
    show ψ (e (e.symm z)) = ψ z
    rw [e.right_inv hzt]
  -- the two sides of the bigon in the chart
  have hL0 : ∀ z ∈ L, (ψ z).im = 0 ∧ |(ψ z).re| ≤ 1 := by
    intro z hz
    have h0 := (hψK z (hEN (hσE hz))).1 (hσKp hz)
    have hB : (ψ z).im ≤ tent (ψ z).re := (hψB z (hEN (hσE hz))).1 (by
      rcases hcut.subset hz with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        rcases h with rfl | rfl
        exacts [hcut.union_eq ▸ Or.inl hcut.left.left_mem,
          hcut.union_eq ▸ Or.inl hcut.left.right_mem])
    refine ⟨h0, ?_⟩
    rw [h0, tent] at hB
    rcases le_total (1 - |(ψ z).re|) (-1) with h | h
    · rw [max_eq_right h] at hB; linarith
    · rw [max_eq_left h] at hB; linarith
  have hΓL : ∀ z ∈ ({u, v} : Set ℂ), z ∈ Γ := by
    rintro z (rfl | rfl)
    exacts [hcut.union_eq ▸ Or.inl hcut.left.left_mem,
      hcut.union_eq ▸ Or.inl hcut.left.right_mem]
  have hend : ∀ z ∈ ({u, v} : Set ℂ), ψ z = -1 ∨ ψ z = 1 := by
    intro z hz
    obtain ⟨h0, -⟩ := hL0 z (hends z hz)
    have hT := (hψΓ z (hEN (hσE (hends z hz)))).1 (hΓL z hz)
    rw [h0] at hT
    rcases (abs_eq zero_le_one).1 (tent_eq_zero_iff.1 hT.symm) with h | h
    · exact Or.inr (Complex.ext (by simp [h]) (by simp [h0]))
    · exact Or.inl (Complex.ext (by simp [h]) (by simp [h0]))
  have hpm : ∃ w ∈ ({u, v} : Set ℂ), ψ w = -1 ∧ ∃ w' ∈ ({u, v} : Set ℂ), ψ w' = 1 := by
    rcases hend u (mem_insert _ _) with hu | hu <;>
      rcases hend v (mem_insert_of_mem _ rfl) with hv | hv
    · exact absurd (ψ.injective (hu.trans hv.symm)) hcut.arc.ne
    · exact ⟨u, mem_insert _ _, hu, v, mem_insert_of_mem _ rfl, hv⟩
    · exact ⟨v, mem_insert_of_mem _ rfl, hv, u, mem_insert _ _, hu⟩
    · exact absurd (ψ.injective (hu.trans hv.symm)) hcut.arc.ne
  obtain ⟨w, hw, hwψ, w', hw', hwψ'⟩ := hpm
  have hreach : ∀ A ⊆ Jordan.cell (Γ₁ ∪ L), IsPreconnected A → w ∈ A → w' ∈ A →
      ∀ x ∈ Icc (-1 : ℝ) 1, ∃ z ∈ A, (ψ z).re = x := by
    intro A _ hA h1 h2 x hx
    have := (hA.image _ (Complex.continuous_re.comp ψ.continuous).continuousOn).Icc_subset
      (mem_image_of_mem _ h1) (mem_image_of_mem _ h2)
    simp only [comp_apply, hwψ, hwψ', Complex.neg_re, Complex.one_re] at this
    exact this hx
  refine ⟨Subset.antisymm (image_subset_iff.2 hL0) fun z hz => ?_, ?_⟩
  · obtain ⟨y, hy, hyx⟩ := hreach L hσE hcut.arc.isPreconnected (hends w hw) (hends w' hw')
      z.re (abs_le.1 hz.2)
    exact ⟨y, hy, Complex.ext hyx ((hL0 y hy).1.trans hz.1.symm)⟩
  · have hΓ₁E : Γ₁ ⊆ Jordan.cell (Γ₁ ∪ L) := fun z hz => Or.inr (Or.inl hz)
    have hupper : Jordan.IsArc {z : ℂ | |z.re| ≤ 1 ∧ z.im = 1 - |z.re|} (-1) 1 :=
      MarkedSurface.isArc_graph (φ := fun x => 1 - |x|) (by fun_prop) (by norm_num) (by norm_num)
    have hsub₁ : {z : ℂ | |z.re| ≤ 1 ∧ z.im = 1 - |z.re|} ⊆ ψ '' Γ₁ := by
      intro z hz
      have hmem : ∀ y ∈ ({u, v} : Set ℂ), y ∈ Γ₁ := by
        rintro y (rfl | rfl)
        exacts [hcut.left.left_mem, hcut.left.right_mem]
      obtain ⟨y, hy, hyx⟩ := hreach Γ₁ hΓ₁E hcut.left.isPreconnected (hmem w hw) (hmem w' hw')
        z.re (abs_le.1 hz.1)
      have hT := (hψΓ y (hEN (hΓ₁E hy))).1 (hcut.union_eq ▸ Or.inl hy)
      rw [hyx, tent, max_eq_left (by linarith [hz.1]), ← hz.2] at hT
      exact ⟨y, hy, Complex.ext hyx hT⟩
    have hΓ₁ : Jordan.IsArc (ψ '' Γ₁) (-1) 1 := by
      have := hcut.left.image (f := ψ) ψ.continuous.continuousOn ψ.injective.injOn
      rcases hend u (mem_insert _ _) with hu | hu <;>
        rcases hend v (mem_insert_of_mem _ rfl) with hv | hv
      · exact absurd (hu.trans hv.symm) this.ne
      · rwa [hu, hv] at this
      · rw [hu, hv] at this; exact this.symm
      · exact absurd (hu.trans hv.symm) this.ne
    exact (hupper.eq_of_subset hΓ₁ hsub₁).symm

/-- The plane homeomorphism that is a given map on the closed unit disc and rests outside. -/
private theorem exists_homeomorph_of_disc {G : ℂ → ℂ} (hc : ContinuousOn G (closedBall 0 1))
    (hi : InjOn G (closedBall 0 1)) (him : G '' closedBall 0 1 = closedBall 0 1)
    (hfix : ∀ z ∈ sphere (0 : ℂ) 1, G z = z) :
    ∃ Φ : ℂ ≃ₜ ℂ, EqOn Φ G (closedBall 0 1) ∧ ∀ z, 1 ≤ ‖z‖ → Φ z = z := by
  classical
  set G' := invFunOn G (closedBall 0 1)
  have hG' : ∀ z ∈ closedBall (0 : ℂ) 1, G' z ∈ closedBall (0 : ℂ) 1 ∧ G (G' z) = z :=
    fun z hz => by
      obtain ⟨y, hy, hyz⟩ := him.ge hz
      exact ⟨invFunOn_mem ⟨y, hy, hyz⟩, invFunOn_eq ⟨y, hy, hyz⟩⟩
  have hl : ∀ z ∈ closedBall (0 : ℂ) 1, G' (G z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have hfix' : ∀ z ∈ sphere (0 : ℂ) 1, G' z = z := fun z hz => by
    conv_lhs => rw [← hfix z hz]
    exact hl z (sphere_subset_closedBall hz)
  have hc' : ContinuousOn G' (closedBall 0 1) := by
    have := Jordan.continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hc hi
    rwa [him] at this
  have hfr : ∀ z ∈ frontier {z : ℂ | ‖z‖ ≤ 1}, z ∈ sphere (0 : ℂ) 1 := fun z hz =>
    mem_sphere_zero_iff_norm.2 (frontier_le_subset_eq continuous_norm continuous_const hz)
  have hcl : closure {z : ℂ | ‖z‖ ≤ 1} = closedBall 0 1 := by
    rw [(isClosed_le continuous_norm continuous_const).closure_eq]
    ext z
    simp
  refine ⟨
    { toFun := fun z => if ‖z‖ ≤ 1 then G z else z
      invFun := fun z => if ‖z‖ ≤ 1 then G' z else z
      left_inv := fun z => by
        by_cases h : ‖z‖ ≤ 1
        · have hz : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 h
          simp only [if_pos h,
            if_pos (mem_closedBall_zero_iff.1 (him ▸ mem_image_of_mem G hz)), hl z hz]
        · simp only [if_neg h]
      right_inv := fun z => by
        by_cases h : ‖z‖ ≤ 1
        · obtain ⟨h1, h2⟩ := hG' z (mem_closedBall_zero_iff.2 h)
          simp only [if_pos h, if_pos (mem_closedBall_zero_iff.1 h1), h2]
        · simp only [if_neg h]
      continuous_toFun := continuous_if (fun z hz => hfix z (hfr z hz)) (hcl.symm ▸ hc)
        continuousOn_id
      continuous_invFun := continuous_if (fun z hz => hfix' z (hfr z hz)) (hcl.symm ▸ hc')
        continuousOn_id }, fun z hz => if_pos (mem_closedBall_zero_iff.1 hz), fun z hz => ?_⟩
  show (if ‖z‖ ≤ 1 then G z else z) = z
  split_ifs with h
  exacts [hfix z (mem_sphere_zero_iff_norm.2 (le_antisymm h hz)), rfl]

/-- Halving the heights. -/
private theorem exists_homeomorph_halve :
    ∃ h : ℂ ≃ₜ ℂ, ∀ z, (h z).re = z.re ∧ (h z).im = z.im / 2 :=
  ⟨(Complex.equivRealProdCLM.toHomeomorph.trans ((Homeomorph.refl ℝ).prodCongr
      (Homeomorph.mulRight₀ (2⁻¹ : ℝ) (by norm_num)))).trans
      Complex.equivRealProdCLM.symm.toHomeomorph, fun z => ⟨rfl, (div_eq_mul_inv _ _).symm⟩⟩

/-- Points near `-1` and `1` are pushed downwards, none upwards, and far points rest. -/
private theorem exists_homeomorph_cornerDrop {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ k : ℂ ≃ₜ ℂ, (∀ z, (k z).re = z.re ∧ (k z).im ≤ z.im) ∧
      (∀ z : ℂ, z.im = 0 → |z.re| = 1 → (k z).im < 0) ∧
      ∀ z, ρ ≤ dist z 1 → ρ ≤ dist z (-1) → k z = z := by
  set w : ℝ → ℝ → ℝ := fun x y => max 0 (ρ - abs (|x| - 1) - |y|)
  have hw : Continuous fun p : ℝ × ℝ => w p.1 p.2 := by fun_prop
  have hlip : ∀ x y y', w x y' ≤ w x y + |y' - y| := fun x y y' =>
    max_le (by positivity) (by
      have h1 := abs_sub_abs_le_abs_sub y y'
      have h2 : ρ - abs (|x| - 1) - |y| ≤ w x y := le_max_right _ _
      rw [abs_sub_comm] at h1
      linarith)
  obtain ⟨k, hk⟩ := exists_homeomorph_of_strictMono_im (φ := fun x y => y - w x y / 2) (r := ρ)
    (continuous_snd.sub (hw.div_const 2)) (fun x y y' hyy' => by
      have := hlip x y y'
      rw [abs_of_pos (sub_pos.2 hyy')] at this
      show y - w x y / 2 < y' - w x y' / 2
      linarith)
    (fun x y hy => by
      have : w x y = 0 := max_eq_left (by linarith [abs_nonneg (|x| - 1)])
      simp [this])
  refine ⟨k, fun z => ⟨by rw [hk], ?_⟩, fun z h0 h1 => ?_, fun z hz hz' => ?_⟩
  · rw [hk]
    show z.im - w z.re z.im / 2 ≤ z.im
    linarith [le_max_left 0 (ρ - abs (|z.re| - 1) - |z.im|)]
  · rw [hk]
    show z.im - w z.re z.im / 2 < 0
    simp [w, h0, h1, hρ]
  · rw [hk]
    refine Complex.ext rfl ?_
    show z.im - w z.re z.im / 2 = z.im
    have hw0 : w z.re z.im = 0 := by
      refine max_eq_left ?_
      rcases le_total 0 z.re with h | h
      · have h3 := Complex.norm_le_abs_re_add_abs_im (z - 1)
        rw [← Complex.dist_eq, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          sub_zero] at h3
        rw [abs_of_nonneg h]
        linarith
      · have h3 := Complex.norm_le_abs_re_add_abs_im (z - -1)
        rw [← Complex.dist_eq, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
          Complex.one_re, Complex.one_im, neg_zero, sub_zero, sub_neg_eq_add] at h3
        rw [abs_of_nonpos h, show -z.re - 1 = -(z.re + 1) by ring, abs_neg]
        linarith
    simp [hw0]

omit [T2Space S] in
/-- A crossing read in a plane chart. -/
private theorem crossesAt_chart {Y A : Set S} {Z B O : Set ℂ} (e : OpenPartialHomeomorph S ℂ)
    {w : ℂ} (hO : IsOpen O) (hw : w ∈ O) (hOt : O ⊆ e.target)
    (hZ : ∀ z ∈ O, z ∈ Z ↔ e.symm z ∈ Y) (hB : ∀ z ∈ O, z ∈ B ↔ e.symm z ∈ A)
    (h : CrossesAt Y A (e.symm w)) : CrossesAt Z B w := by
  obtain ⟨c, hwc, hc0, hcY, hcA⟩ := h
  rw [image_inter_source_eq_iff] at hcY hcA
  refine ⟨(e.symm.trans c).restr O, ?_, hc0, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ hO]
    exact ⟨⟨hOt hw, hwc⟩, hw⟩
  all_goals
    rw [image_inter_source_eq_iff]
    intro z hz
    rw [OpenPartialHomeomorph.restr_source' _ _ hO] at hz
  · exact (hZ z hz.2).trans (hcY _ hz.1.2)
  · exact (hB z hz.2).trans (hcA _ hz.1.2)

/-- **The bigon push across rungs.** The two corners of a bigon between `X` and `K` that a closed
set `Y` crosses in rungs from side to side are freed by an isotopy of the surface applied to `X`;
no crossing is added, and at the end `Y` is where it was. -/
theorem exists_push_bigon_rungs {X K Y : Set S} {Γ Γ₁ Γ₂ L : Set ℂ} {u v : ℂ}
    (e : OpenPartialHomeomorph S ℂ) (hcut : Jordan.IsCut Γ Γ₁ Γ₂ L u v)
    (hcell : Jordan.cell (Γ₁ ∪ L) ⊆ e.target) (hX : ∀ x ∈ e.source, x ∈ X ↔ e x ∈ Γ)
    (hK : IsClosed K) (hflat : ∀ x ∈ K, PlanarAt K x {w | w.im = 0})
    (hKE : ∀ z ∈ Jordan.cell (Γ₁ ∪ L), e.symm z ∈ K ↔ z ∈ L)
    (hcross : ∀ w ∈ ({u, v} : Set ℂ), ∃ c : OpenPartialHomeomorph S ℂ, e.symm w ∈ c.source ∧
      c (e.symm w) = 0 ∧ c '' (X ∩ c.source) = {z | z.im = 0} ∩ c.target ∧
      c '' (K ∩ c.source) = {z | z.re = 0} ∩ c.target)
    (hY : IsClosed Y) {n : ℕ} (r : Fin n → Set ℂ) (p q : Fin n → ℂ)
    (hr : ∀ i, Jordan.IsArc (r i) (p i) (q i))
    (hrin : ∀ i, r i ⊆ Jordan.inside (Γ₁ ∪ L) ∪ {p i, q i})
    (hp : ∀ i, p i ∈ Γ₁ \ {u, v}) (hq : ∀ i, q i ∈ L \ {u, v})
    (hdisj : ∀ i j, i ≠ j → Disjoint (r i) (r j))
    (hYE : ∀ z ∈ Jordan.cell (Γ₁ ∪ L), e.symm z ∈ Y ↔ z ∈ ⋃ i, r i)
    (hcp : ∀ i, CrossesAt Y X (e.symm (p i))) (hcq : ∀ i, CrossesAt Y K (e.symm (q i))) :
    ∃ H : I → S ≃ₜ S, Continuous (fun p : I × S => H p.1 p.2) ∧ H 0 = Homeomorph.refl S ∧
      H 1 '' X ∩ K = (X ∩ K) \ {e.symm u, e.symm v} ∧ H 1 '' Y = Y := by
  obtain ⟨ψ, e', hsub, hXe', hKe', hcellψ, hψL, hψΓ₁⟩ :=
    exists_bigonChart e hcut hcell hX hK hflat hKE hcross
  obtain ⟨half, hhalf⟩ := exists_homeomorph_halve
  -- the plane of the flattened bigon
  set f := e'.transHomeomorph half
  have hf : ∀ x, f x = half (e' x) := fun x => rfl
  have hfsrc : f.source = e'.source := rfl
  set Q : ℂ ≃ₜ ℂ := ψ.trans half
  have hnorm : ∀ z : ℂ, ‖z‖ ≤ 3 / 2 → z ∈ f.target := by
    intro z hz
    refine hsub (mem_closedBall_zero_iff.2 ?_)
    set y := half.symm z
    obtain ⟨h1, h2⟩ := hhalf y
    rw [half.apply_symm_apply] at h1 h2
    show ‖y‖ ≤ 3
    rw [show y = (z.re : ℂ) + (z.im : ℂ) * Complex.I + (z.im : ℂ) * Complex.I from
      Complex.ext (by simp [← h1]) (by simp; linarith), Complex.re_add_im]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one]
    linarith [Complex.abs_im_le_norm z]
  have hXf : ∀ z ∈ f.target, f.symm z ∈ X ↔ 2 * z.im = tent z.re := by
    intro z hz
    obtain ⟨h1, h2⟩ := hhalf (e' (f.symm z))
    rw [← hf, f.right_inv hz] at h1 h2
    rw [hXe' _ (f.map_target hz), ← h1, h2]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have hKf : ∀ z ∈ f.target, f.symm z ∈ K ↔ z.im = 0 := by
    intro z hz
    obtain ⟨-, h2⟩ := hhalf (e' (f.symm z))
    rw [← hf, f.right_inv hz] at h2
    rw [hKe' _ (f.map_target hz), h2]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  set α : Set ℂ := {z | |z.re| ≤ 1 ∧ z.im = (1 - |z.re|) / 2}
  set β : Set ℂ := {z | |z.re| ≤ 1 ∧ z.im = 0}
  have hQα : Q '' Γ₁ = α := by
    rw [show ⇑Q = half ∘ ψ from rfl, image_comp, hψΓ₁]
    ext z
    obtain ⟨h1, h2⟩ := hhalf (half.symm z)
    rw [half.apply_symm_apply] at h1 h2
    rw [half.image_eq_preimage_symm]
    simp only [mem_preimage, mem_ofPred_eq, ← h1, α, h2]
    exact ⟨fun h => ⟨h.1, by linarith [h.2]⟩, fun h => ⟨h.1, by linarith [h.2]⟩⟩
  have hQβ : Q '' L = β := by
    rw [show ⇑Q = half ∘ ψ from rfl, image_comp, hψL]
    ext z
    obtain ⟨h1, h2⟩ := hhalf (half.symm z)
    rw [half.apply_symm_apply] at h1 h2
    rw [half.image_eq_preimage_symm]
    simp only [mem_preimage, mem_ofPred_eq, ← h1, β, h2]
    exact ⟨fun h => ⟨h.2, by linarith [h.1]⟩, fun h => ⟨by linarith [h.2], h.1⟩⟩
  have hQsymm : ∀ z ∈ Jordan.cell (Γ₁ ∪ L), f.symm (Q z) = e.symm z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hcellψ z hz
    rw [show Q z = f (e.symm z) by rw [hf, h2]; rfl, f.left_inv (hfsrc ▸ h1)]
  have hcellQ : Jordan.cell (α ∪ β) = Q '' Jordan.cell (Γ₁ ∪ L) := by
    rw [← hQα, ← hQβ, ← image_union, Jordan.cell_image]
  have hcell_iff : ∀ z, z ∈ Jordan.cell (α ∪ β) ↔ 0 ≤ z.im ∧ 2 * z.im ≤ 1 - |z.re| := by
    intro z
    have h := congrArg (image half) cell_upperEdges_union_diagonal
    rw [← Jordan.cell_image, image_union, ← hψΓ₁, ← hψL, ← image_comp, ← image_comp,
      show ⇑half ∘ ⇑ψ = ⇑Q from rfl, hQα, hQβ] at h
    rw [h, half.image_eq_preimage_symm]
    obtain ⟨h1, h2⟩ := hhalf (half.symm z)
    rw [half.apply_symm_apply] at h1 h2
    simp only [mem_preimage, mem_ofPred_eq, ← h1, h2]
    exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hQuv : Q '' {u, v} = {-1, 1} := by
    have hα : Jordan.IsArc α (-1) 1 :=
      MarkedSurface.isArc_graph (φ := fun x => (1 - |x|) / 2) (by fun_prop) (by norm_num)
        (by norm_num)
    have := hcut.left_inter_arc
    rw [← this, image_inter Q.injective, hQα, hQβ]
    ext z
    simp only [α, β, mem_inter_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨-, h2⟩, -, h3⟩
      rcases (abs_eq zero_le_one).1 (show |z.re| = 1 by linarith) with h | h
      · exact Or.inr (Complex.ext (by simp [h]) (by simp [h3]))
      · exact Or.inl (Complex.ext (by simp [h]) (by simp [h3]))
    · rintro (rfl | rfl) <;> norm_num
  -- the part of `Y` in the disc
  set Z : Set ℂ := closedBall 0 1 ∩ f.symm ⁻¹' Y
  have hballt : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 → z ∈ f.target := fun hz =>
    hnorm _ ((mem_closedBall_zero_iff.1 hz).trans (by norm_num))
  have hZc : IsClosed Z :=
    (f.symm.continuousOn.mono fun _ hz => hballt hz).preimage_isClosed_of_isClosed
      isClosed_closedBall hY
  have hlens : Jordan.cell (α ∪ β) ⊆ closedBall 0 1 := fun z hz => by
    obtain ⟨h1, h2⟩ := (hcell_iff z).1 hz
    refine mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im z).trans ?_)
    rw [abs_of_nonneg h1]
    linarith
  have hsphere : ∀ z : ℂ, 0 ≤ z.im → 2 * z.im ≤ 1 - |z.re| → ‖z‖ = 1 → |z.re| = 1 := by
    intro z h1 h2 h3
    have h4 := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg h1, h3] at h4
    linarith
  have hαS : α ∩ sphere 0 1 = {-1, 1} := by
    ext z
    simp only [α, mem_inter_iff, mem_ofPred_eq, mem_sphere_zero_iff_norm, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 := hsphere z (by linarith) (by linarith) h3
      have h5 : z.im = 0 := by rw [h2, h4]; norm_num
      rcases (abs_eq zero_le_one).1 h4 with h | h
      · exact Or.inr (Complex.ext (by simp [h]) (by simp [h5]))
      · exact Or.inl (Complex.ext (by simp [h]) (by simp [h5]))
    · rintro (rfl | rfl) <;> norm_num
  have hβS : β ∩ sphere 0 1 = {-1, 1} := by
    ext z
    simp only [β, mem_inter_iff, mem_ofPred_eq, mem_sphere_zero_iff_norm, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 := hsphere z h2.ge (by linarith) h3
      rcases (abs_eq zero_le_one).1 h4 with h | h
      · exact Or.inr (Complex.ext (by simp [h]) (by simp [h2]))
      · exact Or.inl (Complex.ext (by simp [h]) (by simp [h2]))
    · rintro (rfl | rfl) <;> norm_num
  have hαβ : α ∩ β = {-1, 1} := by
    rw [← hQα, ← hQβ, ← image_inter Q.injective, hcut.left_inter_arc, hQuv]
  have hrcell : ∀ i, r i ⊆ Jordan.cell (Γ₁ ∪ L) := fun i z hz => by
    rcases hrin i hz with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (h ▸ (hp i).1))
    · exact Or.inr (Or.inr (mem_singleton_iff.1 h ▸ (hq i).1))
  have hZY : ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ Z ↔ f.symm z ∈ Y := fun z hz =>
    ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
  -- the crossings at the ends of the rungs
  have hcross' : ∀ i, CrossesAt Z (α ∪ β) (Q (p i)) ∧ CrossesAt Z (α ∪ β) (Q (q i)) := by
    intro i
    have hpm : Q (p i) ∈ α ∧ Q (p i) ∉ ({-1, 1} : Set ℂ) :=
      ⟨hQα ▸ mem_image_of_mem Q (hp i).1,
        fun h => (hp i).2 (Q.injective.mem_set_image.1 (hQuv ▸ h))⟩
    have hqm : Q (q i) ∈ β ∧ Q (q i) ∉ ({-1, 1} : Set ℂ) :=
      ⟨hQβ ▸ mem_image_of_mem Q (hq i).1,
        fun h => (hq i).2 (Q.injective.mem_set_image.1 (hQuv ▸ h))⟩
    have hlt : ∀ z : ℂ, |z.re| ≤ 1 → z.im = 0 ∨ z.im = (1 - |z.re|) / 2 →
        z ∉ ({-1, 1} : Set ℂ) → |z.re| < 1 := by
      intro z h1 h2 h3
      refine lt_of_le_of_ne h1 fun h4 => h3 ?_
      have h5 : z.im = 0 := by
        rcases h2 with h | h
        exacts [h, by rw [h, h4]; norm_num]
      rcases (abs_eq zero_le_one).1 h4 with h | h
      · exact Or.inr (Complex.ext (by simp [h]) (by simp [h5]))
      · exact Or.inl (Complex.ext (by simp [h]) (by simp [h5]))
    set V : Set ℂ := ball 0 1 ∩ {z | |z.re| < 1}
    have hV : IsOpen V := isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const)
    have hVmem : ∀ z : ℂ, 0 ≤ z.im → 2 * z.im ≤ 1 - |z.re| → |z.re| < 1 → z ∈ V :=
      fun z h1 h2 h3 => ⟨mem_ball_zero_iff.2 <| lt_of_le_of_ne
        (mem_closedBall_zero_iff.1 (hlens ((hcell_iff z).2 ⟨h1, h2⟩)))
        fun h => h3.ne (hsphere z h1 h2 h), h3⟩
    refine ⟨?_, ?_⟩
    · have h1 := hlt _ hpm.1.1 (Or.inr hpm.1.2) hpm.2
      refine crossesAt_chart f (Y := Y) (A := X) (O := V ∩ {z | 0 < z.im})
        (hV.inter (isOpen_lt continuous_const Complex.continuous_im))
        ⟨hVmem _ (by linarith [hpm.1.2]) (by linarith [hpm.1.2]) h1,
          show 0 < (Q (p i)).im by linarith [hpm.1.2]⟩
        (fun z hz => hballt (ball_subset_closedBall hz.1.1))
        (fun z hz => hZY z (ball_subset_closedBall hz.1.1)) (fun z hz => ?_)
        (by rw [hQsymm _ (hrcell i (hr i).left_mem)]; exact hcp i)
      obtain ⟨⟨hzb, hz1⟩, hz2⟩ := hz
      rw [hXf z (hballt (ball_subset_closedBall hzb)), tent,
        max_eq_left (by linarith [show |z.re| < 1 from hz1])]
      refine ⟨?_, fun h => Or.inl ⟨hz1.le, by linarith⟩⟩
      rintro (⟨-, h⟩ | ⟨-, h⟩)
      · linarith
      · linarith [show 0 < z.im from hz2]
    · have h1 := hlt _ hqm.1.1 (Or.inl hqm.1.2) hqm.2
      refine crossesAt_chart f (Y := Y) (A := K) (O := V ∩ {z | 2 * z.im < 1 - |z.re|})
        (hV.inter (isOpen_lt (by fun_prop) (by fun_prop)))
        ⟨hVmem _ hqm.1.2.ge (by linarith [hqm.1.2]) h1,
          show 2 * (Q (q i)).im < 1 - |(Q (q i)).re| by linarith [hqm.1.2]⟩
        (fun z hz => hballt (ball_subset_closedBall hz.1.1))
        (fun z hz => hZY z (ball_subset_closedBall hz.1.1)) (fun z hz => ?_)
        (by rw [hQsymm _ (hrcell i (hr i).right_mem)]; exact hcq i)
      obtain ⟨⟨hzb, hz1⟩, hz2⟩ := hz
      rw [hKf z (hballt (ball_subset_closedBall hzb))]
      refine ⟨?_, fun h => Or.inr ⟨hz1.le, h⟩⟩
      rintro (⟨-, h⟩ | ⟨-, h⟩)
      · linarith [show 2 * z.im < 1 - |z.re| from hz2]
      · exact h
  obtain ⟨G, T, hGc, hGi, hGim, hGS, hGZ, hT, hTα, hTball, hβT, hGT⟩ :=
    MarkedSurface.exists_homeomorph_slide_past hZc inter_subset_left
      (MarkedSurface.isArc_graph (φ := fun x => (1 - |x|) / 2) (by fun_prop) (by norm_num)
        (by norm_num))
      (MarkedSurface.isArc_graph (φ := fun _ => 0) continuous_const rfl rfl) hαβ
      (fun z hz => hlens (Or.inr (Or.inl hz))) (fun z hz => hlens (Or.inr (Or.inr hz))) hαS hβS
      (fun i => Q '' r i) (fun i => Q (p i)) (fun i => Q (q i))
      (fun i => (hr i).image Q.continuous.continuousOn Q.injective.injOn)
      (fun i => by
        rintro _ ⟨z, hz, rfl⟩
        have hzc := hrcell i hz
        exact ⟨hlens (hcellQ ▸ mem_image_of_mem Q hzc), by
          rw [mem_preimage, hQsymm z hzc]
          exact (hYE z hzc).2 (mem_iUnion.2 ⟨i, hz⟩)⟩)
      (fun i => by
        refine (image_mono (hrin i)).trans ?_
        rw [image_union, ← Jordan.inside_image, image_union, hQα, hQβ, image_pair])
      (fun i => by
        have h : Q (p i) ∈ α \ {-1, 1} := by
          rw [← hQuv, ← hQα, ← image_sdiff Q.injective]; exact mem_image_of_mem Q (hp i)
        exact h)
      (fun i => by
        have h : Q (q i) ∈ β \ {-1, 1} := by
          rw [← hQuv, ← hQβ, ← image_sdiff Q.injective]; exact mem_image_of_mem Q (hq i)
        exact h)
      (fun i j hij => disjoint_image_of_injective Q.injective (hdisj i j hij))
      (by
        rintro z ⟨hzZ, hzc⟩
        rw [hcellQ] at hzc
        obtain ⟨y, hy, rfl⟩ := hzc
        obtain ⟨i, hi⟩ := mem_iUnion.1 ((hYE y hy).1 (hQsymm y hy ▸ hzZ.2))
        exact Or.inl (mem_iUnion.2 ⟨i, mem_image_of_mem Q hi⟩))
      (fun i => (hcross' i).1) (fun i => (hcross' i).2)
  obtain ⟨Φ, hΦG, hΦid⟩ := exists_homeomorph_of_disc hGc hGi hGim hGS
  -- after the slide the curve lies below the axis, apart from the corners
  have hbelow : ∀ z ∈ G '' α \ {-1, 1}, z.im < 0 := by
    intro z hz
    obtain ⟨hzT, hzc⟩ := hGT hz
    set g : ℂ → ℝ := fun y => 2 * y.im - (1 - |y.re|)
    have hg : ∀ y ∈ T, |y.re| ≤ 1 := fun y hy => (Complex.abs_re_le_norm y).trans
      (mem_ball_zero_iff.1 (hTball hy)).le
    have hneg : ∀ y ∈ T, g y < 0 := by
      intro y hy
      by_contra! hy0
      have h0 : (0 : ℂ) ∈ T := hβT ⟨⟨by simp, rfl⟩, by simp⟩
      obtain ⟨x, hx, hgx⟩ := hT.intermediate_value h0 hy (f := g)
        (by fun_prop : Continuous g).continuousOn (show (0 : ℝ) ∈ Icc (g 0) (g y) from
          ⟨by simp [g], hy0⟩)
      exact disjoint_left.1 hTα hx ⟨hg x hx, by simp only [g] at hgx; linarith⟩
    by_contra! h
    exact hzc ((hcell_iff z).2 ⟨h, by have := hneg z hzT; simp only [g] at this; linarith⟩)
  -- room at the two corners
  have hne : ∀ w ∈ ({-1, 1} : Set ℂ), f.symm w ∉ Y := by
    intro w hw hwY
    rw [← hQuv] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    have hyc : y ∈ Jordan.cell (Γ₁ ∪ L) := by
      rcases hy with rfl | rfl
      exacts [Or.inr (Or.inl hcut.left.left_mem), Or.inr (Or.inl hcut.left.right_mem)]
    obtain ⟨i, hi⟩ := mem_iUnion.1 ((hYE y hyc).1 (hQsymm y hyc ▸ hwY))
    rcases hrin i hi with h | h | h
    · exact h.1 (by
        rcases hy with rfl | rfl
        exacts [Or.inl hcut.left.left_mem, Or.inl hcut.left.right_mem])
    · exact (hp i).2 (h ▸ hy)
    · exact (hq i).2 (mem_singleton_iff.1 h ▸ hy)
  obtain ⟨ρ, hρ, hρ4, hρY⟩ : ∃ ρ > 0, ρ ≤ 1 / 4 ∧
      ∀ z, dist z 1 < ρ ∨ dist z (-1) < ρ → f.symm z ∉ Y := by
    have hnhds : ∀ w ∈ ({-1, 1} : Set ℂ), ∃ ρ > 0, ∀ z, dist z w < ρ → f.symm z ∉ Y := by
      intro w hw
      have hwt : w ∈ f.target := hballt (by rcases hw with rfl | rfl <;> simp)
      exact Metric.eventually_nhds_iff.1 ((f.symm.continuousAt hwt).preimage_mem_nhds
        (hY.isOpen_compl.mem_nhds (hne w hw)))
    obtain ⟨ρ₁, h1, hρ₁⟩ := hnhds (-1) (mem_insert _ _)
    obtain ⟨ρ₂, h2, hρ₂⟩ := hnhds 1 (mem_insert_of_mem _ rfl)
    exact ⟨min (1 / 4) (min ρ₁ ρ₂), by positivity, min_le_left _ _, fun z hz => hz.elim
      (fun h => hρ₂ z (h.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
      fun h => hρ₁ z (h.trans_le ((min_le_right _ _).trans (min_le_left _ _)))⟩
  obtain ⟨k, hk, hkc, hkfix⟩ := exists_homeomorph_cornerDrop hρ
  set P : ℂ ≃ₜ ℂ := Φ.trans k
  have hP : ∀ z, P z = k (Φ z) := fun z => rfl
  have hPout : ∀ z, 3 / 2 ≤ ‖z‖ → P z = z := by
    intro z hz
    rw [hP, hΦid z (by linarith)]
    have hd : ∀ w : ℂ, ‖w‖ = 1 → ρ ≤ dist z w := fun w hw => by
      rw [Complex.dist_eq]
      linarith [norm_sub_norm_le z w]
    exact hkfix z (hd 1 (by simp)) (hd (-1) (by simp))
  -- the isotopy
  let S₂ : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ ((3 / 2 : ℝ) : ℂ) (by norm_num)
  have hnS : ∀ z : ℂ, ‖S₂ z‖ = 3 / 2 * ‖z‖ := fun z => by
    show ‖((3 / 2 : ℝ) : ℂ) * z‖ = _
    rw [norm_mul, Complex.norm_real]
    norm_num
  obtain ⟨Ψ, hΨc, hΨ0, hΨ1, hΨfix⟩ := Jordan.exists_isotopy_of_forall_one_le_norm
    ((S₂.trans P).trans S₂.symm) fun z hz => by
      simp only [Homeomorph.trans_apply]
      rw [hPout _ (by rw [hnS]; linarith), Homeomorph.symm_apply_apply]
  have hscal : ∀ z : ℂ, 3 / 2 < ‖z‖ → 1 ≤ ‖S₂.symm z‖ := fun z hz => by
    have := hnS (S₂.symm z)
    rw [S₂.apply_symm_apply] at this
    linarith
  obtain ⟨H, hHc, hH0, hHout, hHon⟩ := MarkedSurface.exists_isotopy_of_chart f
    (isCompact_closedBall (0 : ℂ) (3 / 2)) (fun z hz => hnorm z (mem_closedBall_zero_iff.1 hz))
    (fun t => (S₂.symm.trans (Ψ t)).trans S₂) (fun t => ((S₂.symm.trans (Ψ t)).trans S₂).symm)
    (S₂.continuous.comp (hΨc.comp (continuous_fst.prodMk (S₂.symm.continuous.comp continuous_snd))))
    (fun t => Homeomorph.continuous _) (fun t z => Homeomorph.symm_apply_apply _ z)
    (fun t z => Homeomorph.apply_symm_apply _ z)
    (fun t z hz => by
      simp only [Homeomorph.trans_apply]
      rw [hΨfix t _ (hscal z (by simpa using hz)), S₂.apply_symm_apply])
    (fun z => by simp [hΨ0])
  set box : Set S := f.symm '' closedBall 0 (3 / 2)
  have hbox : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) (3 / 2) → P z ∈ closedBall (0 : ℂ) (3 / 2) := by
    intro z hz
    by_contra h
    have h' : 3 / 2 ≤ ‖P z‖ := le_of_lt (by simpa using h)
    rw [P.injective (hPout _ h')] at h
    exact h hz
  have hbt : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) (3 / 2) → z ∈ f.target := fun hz =>
    hnorm _ (mem_closedBall_zero_iff.1 hz)
  have hH1 : ∀ z ∈ closedBall (0 : ℂ) (3 / 2), H 1 (f.symm z) = f.symm (P z) := fun z hz => by
    rw [hHon 1 _ (f.map_target (hbt hz)), f.right_inv (hbt hz)]
    simp [hΨ1]
  -- the corners
  have huv : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) (3 / 2) → z.im = 0 → |z.re| = 1 →
      f.symm z ∈ ({e.symm u, e.symm v} : Set S) := by
    intro z _ h0 h1
    have hz : z ∈ Q '' {u, v} := by
      rw [hQuv]
      rcases (abs_eq zero_le_one).1 h1 with h | h
      · exact Or.inr (Complex.ext (by simp [h]) (by simp [h0]))
      · exact Or.inl (Complex.ext (by simp [h]) (by simp [h0]))
    obtain ⟨y, hy, rfl⟩ := hz
    rw [← image_pair]
    refine ⟨y, hy, (hQsymm y ?_).symm⟩
    rcases hy with rfl | rfl
    exacts [Or.inr (Or.inl hcut.left.left_mem), Or.inr (Or.inl hcut.left.right_mem)]
  refine ⟨H, hHc, hH0, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hK1⟩
      by_cases hyb : y ∈ box
      · exfalso
        obtain ⟨z, hz, rfl⟩ := hyb
        rw [hH1 z hz, hKf _ (hbt (hbox z hz)), hP] at hK1
        have hzX := (hXf z (hbt hz)).1 hy
        rcases le_or_gt ‖z‖ 1 with h | h
        · have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 h
          have hzre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans h
          rw [tent, max_eq_left (by linarith)] at hzX
          rw [hΦG hzb] at hK1
          have hzα : G z ∈ G '' α := mem_image_of_mem G ⟨hzre, by linarith⟩
          by_cases hcor : G z ∈ ({-1, 1} : Set ℂ)
          · have : (k (G z)).im < 0 := by
              rcases hcor with h' | h' <;> exact hkc _ (by rw [h']; simp) (by rw [h']; simp)
            linarith
          · linarith [hbelow _ ⟨hzα, hcor⟩, (hk (G z)).2]
        · rw [hΦid z h.le] at hK1
          rcases lt_or_ge 0 z.im with h0 | h0
          · have hlow : tent z.re = 1 - |z.re| := by
              rcases max_choice (1 - |z.re|) (-1) with h' | h'
              · exact h'
              · rw [show tent z.re = -1 from h'] at hzX; linarith
            have := Complex.norm_le_abs_re_add_abs_im z
            rw [abs_of_pos h0] at this
            linarith
          · rcases h0.eq_or_lt with h0 | h0
            · linarith [hkc z h0 (tent_eq_zero_iff.1 (by rw [h0] at hzX; linarith))]
            · linarith [(hk z).2]
      · rw [hHout 1 y hyb] at hK1 ⊢
        refine ⟨⟨hy, hK1⟩, fun hyuv => hyb ?_⟩
        have hmem : ∀ w ∈ ({u, v} : Set ℂ), e.symm w ∈ box := fun w hw => by
          have hwc : w ∈ Jordan.cell (Γ₁ ∪ L) := by
            rcases hw with rfl | rfl
            exacts [Or.inr (Or.inl hcut.left.left_mem), Or.inr (Or.inl hcut.left.right_mem)]
          refine ⟨Q w, ?_, hQsymm w hwc⟩
          have := hQuv ▸ mem_image_of_mem Q hw
          rcases this with h | h <;> rw [h] <;> norm_num
        rcases hyuv with rfl | rfl
        exacts [hmem u (mem_insert _ _), hmem v (mem_insert_of_mem _ rfl)]
    · rintro ⟨⟨hxX, hxK⟩, hxuv⟩
      refine ⟨⟨x, hxX, hHout 1 x ?_⟩, hxK⟩
      rintro ⟨z, hz, rfl⟩
      have h1 := (hXf z (hbt hz)).1 hxX
      have h2 := (hKf z (hbt hz)).1 hxK
      exact hxuv (huv z hz h2 (tent_eq_zero_iff.1 (by rw [h2] at h1; linarith)))
  · have hPY : ∀ z ∈ closedBall (0 : ℂ) (3 / 2), f.symm (P z) ∈ Y ↔ f.symm z ∈ Y := by
      intro z hz
      have hkY : ∀ w, f.symm (k w) ∈ Y ↔ f.symm w ∈ Y := fun w => by
        by_cases h : dist w 1 < ρ ∨ dist w (-1) < ρ
        · refine iff_of_false (fun hkw => hρY (k w) ?_ hkw) (hρY w h)
          by_contra! h'
          rw [k.injective (hkfix (k w) h'.1 h'.2)] at h'
          exact h.elim (not_lt.2 h'.1) (not_lt.2 h'.2)
        · push Not at h
          rw [hkfix w h.1 h.2]
      rw [hP, hkY]
      rcases le_or_gt ‖z‖ 1 with h | h
      · have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 h
        have hGz : G z ∈ closedBall (0 : ℂ) 1 := hGim ▸ mem_image_of_mem G hzb
        rw [hΦG hzb, ← hZY _ hGz, ← hZY z hzb]
        conv_lhs => rw [← hGZ]
        exact hGi.mem_image_iff inter_subset_left hzb
      · rw [hΦid z h.le]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_cases hyb : y ∈ box
      · obtain ⟨z, hz, rfl⟩ := hyb
        rw [hH1 z hz]
        exact (hPY z hz).2 hy
      · rwa [hHout 1 y hyb]
    · intro hx
      by_cases hxb : x ∈ box
      · obtain ⟨z, hz, rfl⟩ := hxb
        have hz' : P.symm z ∈ closedBall (0 : ℂ) (3 / 2) := by
          by_contra h
          have h' := hPout _ (le_of_lt (by simpa using h : 3 / 2 < ‖P.symm z‖))
          rw [P.apply_symm_apply] at h'
          exact h (h' ▸ hz)
        refine ⟨f.symm (P.symm z), (hPY _ hz').1 (by rwa [P.apply_symm_apply]), ?_⟩
        rw [hH1 _ hz', P.apply_symm_apply]
      · exact ⟨x, hx, hHout 1 x hxb⟩

/-- **The bigon push.** The two corners of an empty bigon between `X` and `K` are freed by an
isotopy of the surface applied to `X`, and no crossing is added. -/
theorem exists_push_bigon {X K : Set S} {Γ Γ₁ Γ₂ L : Set ℂ} {u v : ℂ}
    (e : OpenPartialHomeomorph S ℂ) (hcut : Jordan.IsCut Γ Γ₁ Γ₂ L u v)
    (hcell : Jordan.cell (Γ₁ ∪ L) ⊆ e.target) (hX : ∀ x ∈ e.source, x ∈ X ↔ e x ∈ Γ)
    (hK : IsClosed K) (hflat : ∀ x ∈ K, PlanarAt K x {w | w.im = 0})
    (hKE : ∀ z ∈ Jordan.cell (Γ₁ ∪ L), e.symm z ∈ K ↔ z ∈ L)
    (hcross : ∀ w ∈ ({u, v} : Set ℂ), ∃ c : OpenPartialHomeomorph S ℂ, e.symm w ∈ c.source ∧
      c (e.symm w) = 0 ∧ c '' (X ∩ c.source) = {z | z.im = 0} ∩ c.target ∧
      c '' (K ∩ c.source) = {z | z.re = 0} ∩ c.target) :
    ∃ H : I → S ≃ₜ S, Continuous (fun p : I × S => H p.1 p.2) ∧ H 0 = Homeomorph.refl S ∧
      H 1 '' X ∩ K = (X ∩ K) \ {e.symm u, e.symm v} := by
  obtain ⟨H, hc, h0, h1, -⟩ := exists_push_bigon_rungs e hcut hcell hX hK hflat hKE hcross
    isClosed_empty (n := 0) Fin.elim0 Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun z _ => by simp)
    (fun i => i.elim0) (fun i => i.elim0)
  exact ⟨H, hc, h0, h1⟩

end Surface
