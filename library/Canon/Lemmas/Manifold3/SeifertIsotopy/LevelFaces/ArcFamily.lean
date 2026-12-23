/-
The arcs of a level across a periodic strip, all of them spanning.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.Crossings
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.ArcChart

/-!
# The spanning arcs of a level

When every arc of a regular level of a periodic strip joins the two edges, the arcs from the
crossings of the left edge, taken in order, reach those of the right edge moved by a fixed number
`τ`; the height rises along both edges at the two ends of an arc or falls along both, so `τ` is
even when the crossings are up and down alternately on the two edges in step.

## Main definitions

* `Manifold3.SeifertIsotopy.IsSpanningFamily`

## Main results

* `Manifold3.SeifertIsotopy.eventually_mem_image`: near an arc the level is the arc.
* `Manifold3.SeifertIsotopy.exists_isSpanningFamily`
-/

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {g : ℝ × ℝ → ℝ} {t : ℝ} {w w' : ℝ → ℝ × ℝ}

/-- A point of a regular level has a neighbourhood on which the linear functional `v` is injective
along the level, if it is not a multiple of the differential there. -/
theorem exists_injOn_level (hg : ContDiff ℝ ∞ g) {q : ℝ × ℝ} (v : ℝ × ℝ →L[ℝ] ℝ)
    (hv : ∀ u, v u = 0 → fderiv ℝ g q u = 0 → u = 0) :
    ∃ N ∈ 𝓝 q, InjOn v (N ∩ {z | g z = t}) := by
  set L := v.prod (fderiv ℝ g q)
  have hinj : Injective L := (injective_iff_map_eq_zero _).2 fun u hu => by
    simp only [L, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hu
    exact hv u hu.1 hu.2
  set e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, LinearMap.surjective_of_injective hinj⟩).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt (fun z => (v z, g z)) (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) q := by
    rw [show (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) = L from ContinuousLinearMap.ext fun _ => rfl]
    exact v.hasStrictFDerivAt.prodMk (hg.contDiffAt.hasStrictFDerivAt (by simp))
  refine ⟨(hd.toOpenPartialHomeomorph _).source, (hd.toOpenPartialHomeomorph _).open_source.mem_nhds
    hd.mem_toOpenPartialHomeomorph_source, fun a ha b hb hab => ?_⟩
  refine (hd.toOpenPartialHomeomorph _).injOn ha.1 hb.1 ?_
  simp only [HasStrictFDerivAt.toOpenPartialHomeomorph_coe]
  exact Prod.ext hab (ha.2.trans hb.2.symm)

/-- The ends of an arc are its only points on the edges. -/
theorem eq_end (hw : IsBandArc g t w) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (h : |(w y).1| = 1) :
    y = -1 ∨ y = 1 := by
  rcases hy.1.eq_or_lt with h1 | h1
  · exact Or.inl h1.symm
  rcases hy.2.eq_or_lt with h2 | h2
  · exact Or.inr h2
  · exact absurd h (hw.inside y ⟨h1, h2⟩).ne

/-- An arc stays in the strip. -/
theorem abs_fst_le (hw : IsBandArc g t w) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : |(w y).1| ≤ 1 := by
  rcases hy.1.eq_or_lt with rfl | h1
  · exact hw.start.le
  rcases hy.2.eq_or_lt with rfl | h2
  · exact hw.finish.le
  · exact (hw.inside y ⟨h1, h2⟩).le

/-- An arc moved along the strip by an integer is an arc. -/
theorem isBandArc_add_int (hper : ∀ z, g (z + (0, 1)) = g z) (hw : IsBandArc g t w) (k : ℤ) :
    IsBandArc g t fun y => w y + (0, (k : ℝ)) := by
  have hk : ∀ z, g (z + (0, (k : ℝ))) = g z := fun z => by
    have h : Periodic g ((0, 1) : ℝ × ℝ) := hper
    simpa using h.zsmul k z
  exact ⟨hw.smooth.add contDiff_const, fun y hy => (hk _).trans (hw.level y hy),
    fun y hy => by simpa [deriv_add_const] using hw.velocity y hy, by simpa using hw.start,
    by simpa using hw.finish, fun y hy => by simpa using hw.inside y hy,
    fun y hy r hr j he => hw.injOn y hy r hr j (add_right_cancel (b := ((0 : ℝ), (k : ℝ)))
      (he.trans (add_right_comm _ _ _)))⟩

/-- **Near an arc the level is the arc.** -/
theorem eventually_mem_image (hg : IsRegularLevel g t) (hw : IsBandArc g t w) {y : ℝ}
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    ∀ᶠ z in 𝓝 (w y), |z.1| ≤ 1 → g z = t → z ∈ w '' Icc (-1) 1 := by
  set q := w y
  have hqt : g q = t := hw.level y hy
  have hwc := hw.smooth.continuous
  have hinj : InjOn w (Icc (-1) 1) := fun a ha b hb hab =>
    (hw.injOn a ha b hb 0 (by simp [hab])).1
  rcases eq_or_ne |q.1| 1 with hedge | hedge
  · -- at an edge the first coordinate is a parameter
    obtain ⟨N, hN, hNi⟩ := exists_injOn_level (t := t) hg.smooth (q := q)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) fun u hu hu' => by
        have h1 : u.1 = 0 := hu
        rw [fderiv_apply_prod g q u, h1, zero_mul, zero_add] at hu'
        exact Prod.ext h1 ((mul_eq_zero.1 hu').resolve_right (hg.edge q hedge hqt))
    have hnear : ∀ᶠ x in 𝓝 y, w x ∈ N := hwc.continuousAt.preimage_mem_nhds hN
    obtain ⟨x, hx, hxN, hxy⟩ : ∃ x ∈ Ioo (-1 : ℝ) 1, (∀ r ∈ uIcc y x, w r ∈ N) ∧
        uIcc y x ⊆ Icc (-1) 1 := by
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
      have hd : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
      rcases eq_end hw hy hedge with rfl | rfl
      · refine ⟨-1 + min (ε / 2) 1, ⟨by linarith, by linarith [min_le_right (ε / 2) 1]⟩,
          fun r hr => hball ?_, fun r hr => ?_⟩ <;> rw [uIcc_of_le (by linarith)] at hr
        · rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hr.1, hr.2, min_le_left (ε / 2) 1]
        · exact ⟨hr.1, hr.2.trans (by linarith [min_le_right (ε / 2) 1])⟩
      · refine ⟨1 - min (ε / 2) 1, ⟨by linarith [min_le_right (ε / 2) 1], by linarith⟩,
          fun r hr => hball ?_, fun r hr => ?_⟩ <;> rw [uIcc_of_ge (by linarith)] at hr
        · rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hr.1, hr.2, min_le_left (ε / 2) 1]
        · exact ⟨le_trans (by linarith [min_le_right (ε / 2) 1]) hr.1, hr.2⟩
    have hlt := hw.inside x hx
    have hbetween : ∀ᶠ z in 𝓝 q, |z.1| ≤ 1 → z.1 ∈ uIcc q.1 (w x).1 := by
      rcases (abs_eq zero_le_one).1 hedge with he | he <;> rw [he]
      · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
          (show (w x).1 < q.1 by rw [he]; exact (abs_lt.1 hlt).2)] with z hz hz'
        exact mem_uIcc.2 (Or.inr ⟨le_of_lt hz, (abs_le.1 hz').2⟩)
      · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
          (show q.1 < (w x).1 by rw [he]; exact (abs_lt.1 hlt).1)] with z hz hz'
        exact mem_uIcc.2 (Or.inl ⟨(abs_le.1 hz').1, le_of_lt hz⟩)
    filter_upwards [hbetween, hN] with z hz hzN hzs hzt
    obtain ⟨r, hr, hrz⟩ := intermediate_value_uIcc (a := y) (b := x) hwc.fst.continuousOn (hz hzs)
    have hrI := hxy hr
    exact ⟨r, hrI, hNi ⟨hxN r hr, hw.level r hrI⟩ ⟨hzN, hzt⟩ hrz⟩
  · -- inside, a functional that is not a multiple of the differential
    have hlt : |q.1| < 1 := lt_of_le_of_ne (abs_fst_le hw hy) hedge
    have hy' : y ∈ Ioo (-1 : ℝ) 1 := by
      refine ⟨hy.1.lt_of_ne fun h => hedge ?_, hy.2.lt_of_ne fun h => hedge ?_⟩
      · show |(w y).1| = 1
        rw [← h]
        exact hw.start
      · show |(w y).1| = 1
        rw [h]
        exact hw.finish
    set L := fderiv ℝ g q
    obtain ⟨N, hN, hNi⟩ := exists_injOn_level (t := t) hg.smooth (q := q)
      ((-L (0, 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ + L (1, 0) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      fun u hu hu' => by
        rw [fderiv_apply_prod g q u] at hu'
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul] at hu
        have hne : L (1, 0) ^ 2 + L (0, 1) ^ 2 ≠ 0 := fun h => by
          refine hg.regular q hlt.le hqt (ContinuousLinearMap.ext fun v => ?_)
          rw [fderiv_apply_prod g q v,
            show fderiv ℝ g q (1, 0) = 0 from pow_eq_zero_iff two_ne_zero |>.1
              (by nlinarith [sq_nonneg (L (1, 0)), sq_nonneg (L (0, 1))]),
            show fderiv ℝ g q (0, 1) = 0 from pow_eq_zero_iff two_ne_zero |>.1
              (by nlinarith [sq_nonneg (L (1, 0)), sq_nonneg (L (0, 1))])]
          simp
        exact Prod.ext ((mul_eq_zero.1 (show u.1 * (L (1, 0) ^ 2 + L (0, 1) ^ 2) = 0 by
            linear_combination L (1, 0) * hu' - L (0, 1) * hu)).resolve_right hne)
          ((mul_eq_zero.1 (show u.2 * (L (1, 0) ^ 2 + L (0, 1) ^ 2) = 0 by
            linear_combination L (0, 1) * hu' + L (1, 0) * hu)).resolve_right hne)
    set v : ℝ × ℝ →L[ℝ] ℝ :=
      (-L (0, 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ + L (1, 0) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hN' : ∀ᶠ x in 𝓝 y, w x ∈ N := hwc.continuousAt.preimage_mem_nhds hN
    have hI : ∀ᶠ x in 𝓝 y, x ∈ Ioo (-1 : ℝ) 1 := Ioo_mem_nhds hy'.1 hy'.2
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hN'.and hI)
    have hJ : ∀ r ∈ Icc (y - ε / 2) (y + ε / 2), w r ∈ N ∧ r ∈ Ioo (-1 : ℝ) 1 := fun r hr =>
      hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
    have hinjJ : InjOn (v ∘ w) (Icc (y - ε / 2) (y + ε / 2)) := fun a ha b hb hab =>
      hinj (Ioo_subset_Icc_self (hJ a ha).2) (Ioo_subset_Icc_self (hJ b hb).2)
        (hNi ⟨(hJ a ha).1, hw.level a (Ioo_subset_Icc_self (hJ a ha).2)⟩
          ⟨(hJ b hb).1, hw.level b (Ioo_subset_Icc_self (hJ b hb).2)⟩ hab)
    have hvc : Continuous (v ∘ w) := v.continuous.comp hwc
    have hnb : uIcc (v (w (y - ε / 2))) (v (w (y + ε / 2))) ∈ 𝓝 (v q) := by
      have hle : y - ε / 2 ≤ y + ε / 2 := by linarith
      have hmid : y ∈ Icc (y - ε / 2) (y + ε / 2) := ⟨by linarith, by linarith⟩
      rcases hvc.continuousOn.strictMonoOn_of_injOn_Icc' hle hinjJ with hm | hm
      · have h1 := hm (left_mem_Icc.2 hle) hmid (by linarith)
        have h2 := hm hmid (right_mem_Icc.2 hle) (by linarith)
        exact mem_of_superset (Icc_mem_nhds h1 h2) Icc_subset_uIcc
      · have h1 := hm (left_mem_Icc.2 hle) hmid (by linarith)
        have h2 := hm hmid (right_mem_Icc.2 hle) (by linarith)
        exact mem_of_superset (Icc_mem_nhds h2 h1) Icc_subset_uIcc'
    filter_upwards [v.continuous.continuousAt.preimage_mem_nhds hnb, hN] with z hz hzN _ hzt
    obtain ⟨r, hr, hrz⟩ := intermediate_value_uIcc (a := y - ε / 2) (b := y + ε / 2)
      (f := v ∘ w) hvc.continuousOn hz
    rw [uIcc_of_le (by linarith)] at hr
    have hrI := Ioo_subset_Icc_self (hJ r hr).2
    exact ⟨r, hrI, hNi ⟨(hJ r hr).1, hw.level r hrI⟩ ⟨hzN, hzt⟩ hrz⟩

/-- **Two arcs which meet are one.** -/
theorem image_eq_of_meet (hg : IsRegularLevel g t) (hw : IsBandArc g t w) (hw' : IsBandArc g t w')
    {y r : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (hr : r ∈ Icc (-1 : ℝ) 1) (h : w y = w' r) :
    w '' Icc (-1) 1 = w' '' Icc (-1) 1 := by
  suffices key : ∀ {w w' : ℝ → ℝ × ℝ}, IsBandArc g t w → IsBandArc g t w' → ∀ {y r : ℝ},
      y ∈ Icc (-1 : ℝ) 1 → r ∈ Icc (-1 : ℝ) 1 → w y = w' r →
      w '' Icc (-1) 1 ⊆ w' '' Icc (-1) 1 from
    Subset.antisymm (key hw hw' hy hr h) (key hw' hw hr hy h.symm)
  intro w w' hw hw' y r hy hr h
  set A : Set (Icc (-1 : ℝ) 1) := {x | w x ∈ w' '' Icc (-1) 1}
  have hAc : IsClosed A := (isCompact_Icc.image hw'.smooth.continuous).isClosed.preimage
    (hw.smooth.continuous.comp continuous_subtype_val)
  have hAo : IsOpen A := isOpen_iff_eventually.2 fun x ⟨r, hr, hrx⟩ => by
    have h := eventually_mem_image hg hw' hr
    rw [hrx] at h
    filter_upwards [(hw.smooth.continuous.comp continuous_subtype_val).continuousAt.eventually h]
      with x' hx'
    exact hx' (abs_fst_le hw x'.2) (hw.level _ x'.2)
  have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have huniv : A = univ := IsClopen.eq_univ ⟨hAc, hAo⟩ ⟨⟨y, hy⟩, ⟨r, hr, h.symm⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (huniv.ge (mem_univ (⟨x, hx⟩ : Icc (-1 : ℝ) 1)) : _)

/-- An arc from the left edge leaves it inwards; one that arrives at the right edge arrives
outwards. -/
theorem deriv_fst_nonneg (hw : IsBandArc g t w) {y : ℝ} (hy : y = -1 ∧ (w (-1)).1 = -1 ∨
    y = 1 ∧ (w 1).1 = 1) : 0 ≤ (deriv w y).1 := by
  have hd : HasDerivAt (fun x => (w x).1) (deriv w y).1 y :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y
      (hw.smooth.differentiable (by simp) y).hasDerivAt
  rcases hy with ⟨rfl, he⟩ | ⟨rfl, he⟩
  · refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono _ (fun x hx => (ne_of_gt hx : x ≠ -1) : Ioi (-1 : ℝ) ⊆ {-1}ᶜ))) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (-1 : ℝ) < 1 by norm_num)] with x hx
    rw [slope_def_field, he]
    exact div_nonneg (by linarith [(abs_lt.1 (hw.inside x hx)).1]) (by linarith [hx.1])
  · refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono _ (fun x hx => (ne_of_lt hx : x ≠ 1) : Iio (1 : ℝ) ⊆ {1}ᶜ))) ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with x hx
    rw [slope_def_field, he]
    exact div_nonneg_of_nonpos (by linarith [(abs_lt.1 (hw.inside x hx)).2]) (by linarith [hx.2])

/-- **Along an arc across the strip the height moves the same way at both ends.** -/
theorem sign_ends (hg : IsRegularLevel g t) (hw : IsBandArc g t w) (h1 : (w (-1)).1 = -1)
    (h2 : (w 1).1 = 1) :
    0 < fderiv ℝ g (w (-1)) (0, 1) ↔ 0 < fderiv ℝ g (w 1) (0, 1) := by
  have hwd : ∀ y, HasDerivAt w (deriv w y) y := fun y =>
    (hw.smooth.differentiable (by simp) y).hasDerivAt
  have hL : ∀ y ∈ Icc (-1 : ℝ) 1, fderiv ℝ g (w y) (deriv w y) = 0 := fun y hy => by
    have hd := ((hg.smooth.differentiable (by simp) (w y)).hasFDerivAt.comp_hasDerivAt y
      (hwd y)).hasDerivWithinAt (s := Icc (-1) 1)
    exact (uniqueDiffOn_Icc (by norm_num) y hy).eq_deriv _ hd
      ((hasDerivWithinAt_const y (Icc (-1 : ℝ) 1) t).congr (fun x hx => hw.level x hx) (hw.level y hy))
  set ν : ℝ → ℝ := fun y => fderiv ℝ g (w y) (-(deriv w y).2, (deriv w y).1)
  have hν0 : ∀ y ∈ Icc (-1 : ℝ) 1, ν y ≠ 0 := fun y hy h => by
    have h' := hL y hy
    simp only [ν] at h
    rw [fderiv_apply_prod] at h h'
    refine hg.regular (w y) (abs_fst_le hw hy) (hw.level y hy) (ContinuousLinearMap.ext fun v => ?_)
    have hne : (deriv w y).1 ^ 2 + (deriv w y).2 ^ 2 ≠ 0 := fun h0 => hw.velocity y hy (Prod.ext
      (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (deriv w y).1, sq_nonneg (deriv w y).2]))
      (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (deriv w y).1, sq_nonneg (deriv w y).2])))
    have ex : fderiv ℝ g (w y) (1, 0) = 0 := (mul_eq_zero.1 (show fderiv ℝ g (w y) (1, 0) *
      ((deriv w y).1 ^ 2 + (deriv w y).2 ^ 2) = 0 by
        linear_combination (deriv w y).1 * h' - (deriv w y).2 * h)).resolve_right hne
    have eθ : fderiv ℝ g (w y) (0, 1) = 0 := (mul_eq_zero.1 (show fderiv ℝ g (w y) (0, 1) *
      ((deriv w y).1 ^ 2 + (deriv w y).2 ^ 2) = 0 by
        linear_combination (deriv w y).2 * h' + (deriv w y).1 * h)).resolve_right hne
    rw [fderiv_apply_prod, ex, eθ]
    simp
  have hνc : ContinuousOn ν (Icc (-1) 1) := by
    have hdc : Continuous (deriv w) := hw.smooth.continuous_deriv (by simp)
    exact ((hg.smooth.continuous_fderiv (by simp)).comp hw.smooth.continuous).clm_apply
      (hdc.snd.neg.prodMk hdc.fst) |>.continuousOn
  have hsame : 0 < ν (-1) ↔ 0 < ν 1 := by
    constructor <;> intro h <;> by_contra hcon
    · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' (by norm_num) hνc
        (show (0 : ℝ) ∈ Icc (ν 1) (ν (-1)) from ⟨not_lt.1 hcon, h.le⟩)
      exact hν0 y hy hy0
    · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc (by norm_num) hνc
        (show (0 : ℝ) ∈ Icc (ν (-1)) (ν 1) from ⟨not_lt.1 hcon, h.le⟩)
      exact hν0 y hy hy0
  have hend : ∀ y ∈ Icc (-1 : ℝ) 1, |(w y).1| = 1 → 0 ≤ (deriv w y).1 →
      (0 < ν y ↔ 0 < fderiv ℝ g (w y) (0, 1)) := fun y hy hedge hx => by
    have hθ := hg.edge (w y) hedge (hw.level y hy)
    have h := hL y hy
    rw [fderiv_apply_prod] at h
    have hx' : 0 < (deriv w y).1 := hx.lt_of_ne fun h0 => hw.velocity y hy (Prod.ext h0.symm
      ((mul_eq_zero.1 (by rw [← h0, zero_mul, zero_add] at h; exact h)).resolve_right hθ))
    have key : ν y * fderiv ℝ g (w y) (0, 1) = (deriv w y).1 *
        (fderiv ℝ g (w y) (1, 0) ^ 2 + fderiv ℝ g (w y) (0, 1) ^ 2) := by
      simp only [ν]
      rw [fderiv_apply_prod]
      linear_combination -fderiv ℝ g (w y) (1, 0) * h
    have hpos : 0 < ν y * fderiv ℝ g (w y) (0, 1) := key ▸ mul_pos hx' (by positivity)
    exact pos_iff_pos_of_mul_pos hpos
  rw [← hend (-1) (by simp) hw.start (deriv_fst_nonneg hw (Or.inl ⟨rfl, h1⟩)),
    ← hend 1 (by simp) hw.finish (deriv_fst_nonneg hw (Or.inr ⟨rfl, h2⟩))]
  exact hsame

/-- The arcs of a level, numbered along the left edge, the arc `l` ending at the crossing `l + τ`
of the right edge. -/
structure IsSpanningFamily (g : ℝ × ℝ → ℝ) (t : ℝ) (n : ℕ) (τ : ℤ) (θ θ' : ℤ → ℝ)
    (w : ℤ → ℝ → ℝ × ℝ) : Prop where
  arc : ∀ l, IsBandArc g t (w l)
  left : ∀ l, w l (-1) = (-1, θ l)
  right : ∀ l, w l 1 = (1, θ' (l + τ))
  period : ∀ l y, w (l + n) y = w l y + (0, 1)
  eq_of_meet : ∀ l l', ∀ y ∈ Icc (-1 : ℝ) 1, ∀ y' ∈ Icc (-1 : ℝ) 1, w l y = w l' y' → l = l' ∧ y = y'

/-- **When all arcs span, they are a spanning family.** -/
theorem exists_isSpanningFamily (hg : IsRegularLevel g t)
    (hspan : ∀ v, IsBandArc g t v → (v (-1)).1 ≠ (v 1).1) {n : ℕ} (hn : 0 < n) {θ θ' : ℤ → ℝ}
    (hθ : StrictMono θ) (hθz : ∀ s, g (-1, s) = t ↔ ∃ i, θ i = s) (hθp : ∀ i, θ (i + n) = θ i + 1)
    (hθ' : StrictMono θ') (hθ'z : ∀ s, g (1, s) = t ↔ ∃ i, θ' i = s) :
    ∃ (w : ℤ → ℝ → ℝ × ℝ) (τ : ℤ), IsSpanningFamily g t n τ θ θ' w ∧
      ((∀ i j, (0 < fderiv ℝ g (-1, θ i) (0, 1) ↔ 0 < fderiv ℝ g (1, θ' j) (0, 1)) ↔ Even (j - i)) →
        Even τ) := by
  have hspan' : ∀ v, IsBandArc g t v → ((v (-1)).1 = -1 ∧ (v 1).1 = 1) ∨
      ((v (-1)).1 = 1 ∧ (v 1).1 = -1) := fun v hv => by
    rcases (abs_eq zero_le_one).1 hv.start with h | h <;>
      rcases (abs_eq zero_le_one).1 hv.finish with h' | h'
    · exact absurd (h.trans h'.symm) (hspan v hv)
    · exact Or.inr ⟨h, h'⟩
    · exact Or.inl ⟨h, h'⟩
    · exact absurd (h.trans h'.symm) (hspan v hv)
  choose v hv hv0 using fun l : ℤ =>
    exists_isBandArc hg (p := ((-1 : ℝ), θ l)) (by simp) ((hθz _).2 ⟨l, rfl⟩)
  let w : ℤ → ℝ → ℝ × ℝ := fun l y => v (l % n) y + (0, ((l / n : ℤ) : ℝ))
  have hnZ : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hθk : ∀ (k i : ℤ), θ (i + k * n) = θ i + k := fun k i => by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => rw [add_mul, one_mul, ← add_assoc, hθp, ih]; push_cast; ring
    | pred k ih =>
      have h := hθp (i + (-(k : ℤ) - 1) * n)
      rw [show i + (-(k : ℤ) - 1) * n + n = i + -(k : ℤ) * n by ring, ih] at h
      push_cast at h ⊢
      linarith
  have hw : ∀ l, IsBandArc g t (w l) := fun l => isBandArc_add_int hg.period (hv _) _
  have hwl : ∀ l, w l (-1) = (-1, θ l) := fun l => by
    simp only [w, hv0]
    rw [Prod.mk_add_mk, add_zero, ← hθk, show l % n + l / n * n = l from Int.emod_add_ediv_mul l n]
  have hwr : ∀ l, (w l 1).1 = 1 := fun l => by
    rcases hspan' _ (hw l) with h | h
    · exact h.2
    · rw [hwl] at h; norm_num at h
  have hper : ∀ l y, w (l + n) y = w l y + (0, 1) := fun l y => by
    simp only [w, Int.add_emod_right, Int.add_ediv_of_dvd_right (dvd_refl (n : ℤ)),
      Int.ediv_self hnZ, add_assoc, Prod.mk_add_mk, add_zero, Int.cast_add, Int.cast_one]
  have hmeet : ∀ l l', ∀ y ∈ Icc (-1 : ℝ) 1, ∀ y' ∈ Icc (-1 : ℝ) 1,
      w l y = w l' y' → l = l' ∧ y = y' := by
    intro l l' y hy y' hy' he
    obtain ⟨x, hx, hxl⟩ := (image_eq_of_meet hg (hw l) (hw l') hy hy' he).le
      (mem_image_of_mem (w l) (left_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)))
    obtain rfl : l = l' := by
      rcases eq_end (hw l') hx (by rw [hxl]; exact (hw l).start) with rfl | rfl
      · rw [hwl, hwl, Prod.mk.injEq] at hxl
        exact hθ.injective hxl.2.symm
      · have h := congrArg Prod.fst hxl
        rw [hwr, hwl] at h
        norm_num at h
    exact ⟨rfl, ((hw l).injOn y hy y' hy' 0 (by rw [Int.cast_zero, Prod.mk_zero_zero, add_zero]; exact he)).1⟩
  have hwz : ∀ l, ∃ i, θ' i = (w l 1).2 := fun l => (hθ'z _).1 (by
    rw [show ((1 : ℝ), (w l 1).2) = w l 1 from Prod.ext (hwr l).symm rfl]
    exact (hw l).level 1 (by simp))
  choose π hπ using hwz
  have hwπ : ∀ l, w l 1 = (1, θ' (π l)) := fun l => Prod.ext (hwr l) (hπ l).symm
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hmono : StrictMono π := fun l l' hll => by
    rcases lt_trichotomy (π l) (π l') with h | h | h
    · exact h
    · exact absurd (hmeet l l' 1 h1 1 h1 (by rw [hwπ, hwπ, h])).1 hll.ne
    · obtain ⟨y, hy, r, hr, he⟩ := exists_meet_of_crossed (hw l).smooth.continuous.continuousOn
        (hw l').smooth.continuous.continuousOn (fun y hy => abs_fst_le (hw l) hy)
        (fun y hy => abs_fst_le (hw l') hy) (by rw [hwl]) (by rw [hwl]) (hwr l) (hwr l')
        (by rw [hwl, hwl]; exact hθ hll) (by rw [hwπ, hwπ]; exact hθ' h)
      exact absurd (hmeet l l' y hy r hr he).1 hll.ne
  have hsurj : Surjective π := fun i => by
    obtain ⟨u, hu, hu0⟩ := exists_isBandArc hg (p := ((1 : ℝ), θ' i)) (by simp) ((hθ'z _).2 ⟨i, rfl⟩)
    have hu1 : (u 1).1 = -1 := by
      rcases hspan' u hu with h | h
      · rw [hu0] at h; norm_num at h
      · exact h.2
    obtain ⟨l, hl⟩ := (hθz (u 1).2).1 (by
      rw [show ((-1 : ℝ), (u 1).2) = u 1 from Prod.ext hu1.symm rfl]
      exact hu.level 1 h1)
    obtain ⟨x, hx, hxu⟩ := (image_eq_of_meet hg hu (hw l) h1 (y := 1) (r := -1) (by simp)
      (by rw [hwl, hl]; exact Prod.ext hu1 rfl)).le
      (mem_image_of_mem u (left_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)))
    rw [hu0] at hxu
    rcases eq_end (hw l) hx (by rw [hxu]; simp) with rfl | rfl
    · have h := congrArg Prod.fst hxu
      rw [hwl] at h
      norm_num at h
    · exact ⟨l, hθ'.injective (by rw [hπ, hxu])⟩
  have hstep : ∀ l, π (l + 1) = π l + 1 := fun l => by
    obtain ⟨x, hx⟩ := hsurj (π l + 1)
    have h1 : l < x := hmono.lt_iff_lt.1 (by omega)
    have := hmono.monotone (show l + 1 ≤ x by omega)
    have := hmono (show l < l + 1 by omega)
    omega
  have hπτ : ∀ l, π l = l + π 0 := fun l => by
    induction l using Int.induction_on with
    | zero => simp
    | succ l ih => rw [hstep, ih]; ring
    | pred l ih =>
      have h := hstep (-(l : ℤ) - 1)
      rw [sub_add_cancel, ih] at h
      omega
  refine ⟨w, π 0, ⟨hw, hwl, fun l => by rw [hwπ, hπτ], hper, hmeet⟩, fun hpar => ?_⟩
  have h := sign_ends hg (hw 0) (by rw [hwl]) (hwr 0)
  rw [hwl, hwπ] at h
  have := (hpar 0 (π 0)).1 h
  rwa [sub_zero] at this

end Manifold3.SeifertIsotopy

end
