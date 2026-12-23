/-
Closed half-planes of the Riemann sphere as embedded closed discs, by the Cayley transform.
-/
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Half-planes of the sphere are discs

The sphere is `OnePoint ℂ`.  For a complex number `c ≠ 0` the map
`w ↦ c * (1 + w) / (1 - w)`, with `1 ↦ ∞`, embeds the closed unit disc onto the closed half-plane
`{z | 0 ≤ re (z / c)}` together with `∞`, and the unit circle onto the line `{z | re (z / c) = 0}`
together with `∞`.  The tests on curve diagrams on the sphere use these discs: lines through the
origin, completed by `∞`, bound them.

* `MarkedSurface.cayley c`: the map `ℂ → OnePoint ℂ`; continuous and injective for `c ≠ 0`.
* `MarkedSurface.cayleyDisk c`: its restriction to the closed unit disc, an embedding.
* `MarkedSurface.range_cayleyDisk`, `MarkedSurface.image_circle_cayleyDisk`: the image of the
  disc and of its boundary circle.
* `MarkedSurface.range_cayleyDisk_I`, `MarkedSurface.image_circle_cayleyDisk_I` and the same with
  `neg_I`: the closed upper and lower half-planes, bounded by the real axis.
-/

open Set Filter Topology OnePoint

namespace MarkedSurface

/-- The Cayley transform with parameter `c`, as a map from the plane to the sphere:
`w ↦ c * (1 + w) / (1 - w)` for `w ≠ 1`, and `1 ↦ ∞`. -/
noncomputable def cayley (c : ℂ) (w : ℂ) : OnePoint ℂ :=
  if w = 1 then ∞ else ((c * (1 + w) / (1 - w) : ℂ) : OnePoint ℂ)

/-- The value of the Cayley transform at `1` is the point at infinity. -/
theorem cayley_one (c : ℂ) : cayley c 1 = ∞ := by simp [cayley]

/-- The value of the Cayley transform away from `1`. -/
theorem cayley_of_ne (c : ℂ) {w : ℂ} (hw : w ≠ 1) :
    cayley c w = ((c * (1 + w) / (1 - w) : ℂ) : OnePoint ℂ) := by simp [cayley, hw]

/-- The Cayley transform takes the value `∞` only at `1`. -/
theorem cayley_eq_infty_iff (c : ℂ) {w : ℂ} : cayley c w = ∞ ↔ w = 1 := by
  by_cases hw : w = 1
  · simp [hw, cayley_one]
  · simp [cayley_of_ne c hw, hw]

/-- For `c ≠ 0` the Cayley transform is injective. -/
theorem cayley_injective {c : ℂ} (hc : c ≠ 0) : Function.Injective (cayley c) := by
  intro w w' h
  by_cases hw : w = 1
  · rw [hw, cayley_one] at h
    rw [hw, ((cayley_eq_infty_iff c).1 h.symm)]
  · by_cases hw' : w' = 1
    · rw [hw', cayley_one] at h
      exact absurd ((cayley_eq_infty_iff c).1 h) hw
    · rw [cayley_of_ne c hw, cayley_of_ne c hw', OnePoint.coe_eq_coe] at h
      have h1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
      have h2 : (1 : ℂ) - w' ≠ 0 := sub_ne_zero.2 (Ne.symm hw')
      rw [div_eq_div_iff h1 h2] at h
      have h3 : c * (2 * (w - w')) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 hc
      · have : w - w' = 0 := by simpa using h4
        exact sub_eq_zero.1 this

/-- For `c ≠ 0` the Cayley transform is continuous. -/
theorem continuous_cayley {c : ℂ} (hc : c ≠ 0) : Continuous (cayley c) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 1
  · subst hw
    rw [continuousAt_iff_punctured_nhds, cayley_one]
    -- off `1` the map is the coercion of a map that tends to infinity
    have hev : (fun w : ℂ => ((c * (1 + w) / (1 - w) : ℂ) : OnePoint ℂ)) =ᶠ[𝓝[≠] (1 : ℂ)]
        cayley c := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (cayley_of_ne c hw).symm
    refine Tendsto.congr' hev ?_
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    -- the norm is `‖c * (1 + w)‖ * ‖1 - w‖⁻¹`
    have hnum : Tendsto (fun w : ℂ => ‖c * (1 + w)‖) (𝓝[≠] (1 : ℂ)) (𝓝 ‖c * (1 + 1)‖) :=
      ((continuous_const.mul (continuous_const.add continuous_id)).norm.tendsto 1).mono_left
        nhdsWithin_le_nhds
    have hden : Tendsto (fun w : ℂ => ‖1 - w‖) (𝓝[≠] (1 : ℂ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun w : ℂ => ‖1 - w‖) (𝓝 (1 : ℂ)) (𝓝 ‖(1 : ℂ) - 1‖) :=
          ((continuous_const.sub continuous_id).norm.tendsto 1)
        rw [sub_self, norm_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hw))
    have hpos : 0 < ‖c * (1 + 1)‖ := norm_pos_iff.2 (mul_ne_zero hc (by norm_num))
    have := Filter.Tendsto.pos_mul_atTop hpos hnum (tendsto_inv_nhdsGT_zero.comp hden)
    refine this.congr fun w => ?_
    simp only [Function.comp_apply, div_eq_mul_inv, norm_mul, norm_inv]
  · have hopen : {w : ℂ | w ≠ 1} ∈ 𝓝 w := isOpen_ne.mem_nhds hw
    have hev : cayley c =ᶠ[𝓝 w] fun w : ℂ => ((c * (1 + w) / (1 - w) : ℂ) : OnePoint ℂ) := by
      filter_upwards [hopen] with w hw
      exact cayley_of_ne c hw
    refine ContinuousAt.congr_of_eventuallyEq ?_ hev
    refine OnePoint.continuous_coe.continuousAt.comp ?_
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.2 (Ne.symm hw))

/-- The real part of `(1 + w) / (1 - w)` is `(1 - |w|²) / |1 - w|²`. -/
theorem re_one_add_div_one_sub (w : ℂ) :
    ((1 + w) / (1 - w)).re = (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
  rw [Complex.div_re, ← add_div]
  congr 1
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    Complex.sub_im, Complex.normSq_apply]
  ring

/-- A complex number `w ≠ 1` lies in the closed unit disc exactly if `(1 + w) / (1 - w)` has
nonnegative real part. -/
theorem norm_le_one_iff_re_nonneg {w : ℂ} (hw : w ≠ 1) :
    ‖w‖ ≤ 1 ↔ 0 ≤ ((1 + w) / (1 - w)).re := by
  have hpos : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.2 (sub_ne_zero.2 (Ne.symm hw))
  rw [re_one_add_div_one_sub, le_div_iff₀ hpos, zero_mul, sub_nonneg, Complex.normSq_eq_norm_sq]
  constructor
  · intro h
    nlinarith [norm_nonneg w]
  · intro h
    nlinarith [norm_nonneg w]

/-- A complex number `w ≠ 1` lies on the unit circle exactly if `(1 + w) / (1 - w)` has real
part zero. -/
theorem norm_eq_one_iff_re_eq_zero {w : ℂ} (hw : w ≠ 1) :
    ‖w‖ = 1 ↔ ((1 + w) / (1 - w)).re = 0 := by
  have hpos : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.2 (sub_ne_zero.2 (Ne.symm hw))
  rw [re_one_add_div_one_sub, div_eq_zero_iff, Complex.normSq_eq_norm_sq]
  constructor
  · intro h
    left
    rw [h]
    ring
  · rintro (h | h)
    · have h1 : ‖w‖ ^ 2 = 1 := by linarith
      have h2 : (‖w‖ - 1) * (‖w‖ + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · linarith [norm_nonneg w]
    · rw [h] at hpos
      exact absurd hpos (lt_irrefl 0)

/-- The inverse of `w ↦ (1 + w) / (1 - w)`: if `u ≠ -1` then `w = (u - 1) / (u + 1)` is
different from `1` and satisfies `(1 + w) / (1 - w) = u`. -/
theorem one_add_div_one_sub_inverse {u : ℂ} (hu : u + 1 ≠ 0) :
    (u - 1) / (u + 1) ≠ 1 ∧ (1 + (u - 1) / (u + 1)) / (1 - (u - 1) / (u + 1)) = u := by
  have h1 : (u - 1) / (u + 1) ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hu] at h
    have : (-1 : ℂ) = 1 := by linear_combination h
    norm_num at this
  refine ⟨h1, ?_⟩
  have h2 : (1 : ℂ) - (u - 1) / (u + 1) = 2 / (u + 1) := by
    field_simp
    ring
  have h3 : (1 : ℂ) + (u - 1) / (u + 1) = 2 * u / (u + 1) := by
    field_simp
    ring
  rw [h2, h3]
  field_simp

/-- A complex number with nonnegative real part is different from `-1`. -/
theorem add_one_ne_zero_of_re_nonneg {u : ℂ} (hu : 0 ≤ u.re) : u + 1 ≠ 0 := by
  intro h
  have : (u + 1).re = 0 := by rw [h]; rfl
  rw [Complex.add_re, Complex.one_re] at this
  linarith

/-- The restriction of the Cayley transform to the closed unit disc. -/
noncomputable def cayleyDisk (c : ℂ) (w : Metric.closedBall (0 : ℂ) 1) : OnePoint ℂ :=
  cayley c w

/-- For `c ≠ 0` the Cayley transform embeds the closed unit disc in the sphere. -/
theorem isEmbedding_cayleyDisk {c : ℂ} (hc : c ≠ 0) : IsEmbedding (cayleyDisk c) := by
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  exact (((continuous_cayley hc).comp continuous_subtype_val).isClosedEmbedding
    ((cayley_injective hc).comp Subtype.val_injective)).isEmbedding

/-- For `c ≠ 0` and `w ≠ 1`, dividing the value of the Cayley transform by `c` gives
`(1 + w) / (1 - w)`. -/
theorem cayley_value_div {c : ℂ} (hc : c ≠ 0) (w : ℂ) :
    c * (1 + w) / (1 - w) / c = (1 + w) / (1 - w) := by
  rw [mul_div_assoc, mul_div_cancel_left₀ _ hc]

/-- The Cayley transform maps the closed unit disc onto the closed half-plane `0 ≤ re (z / c)`
together with the point at infinity. -/
theorem range_cayleyDisk {c : ℂ} (hc : c ≠ 0) :
    range (cayleyDisk c) = (fun z : ℂ => (z : OnePoint ℂ)) '' {z | 0 ≤ (z / c).re} ∪ {∞} := by
  ext x
  constructor
  · rintro ⟨⟨w, hw⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    by_cases h1 : w = 1
    · right
      simp [cayleyDisk, h1, cayley_one]
    · left
      refine ⟨c * (1 + w) / (1 - w), ?_, (cayley_of_ne c h1).symm⟩
      rw [mem_ofPred_eq, cayley_value_div hc]
      exact (norm_le_one_iff_re_nonneg h1).1 hw
  · rintro (⟨z, hz, rfl⟩ | hx)
    · rw [mem_ofPred_eq] at hz
      obtain ⟨hw1, hval⟩ := one_add_div_one_sub_inverse (add_one_ne_zero_of_re_nonneg hz)
      have hnorm : ‖(z / c - 1) / (z / c + 1)‖ ≤ 1 := by
        rw [norm_le_one_iff_re_nonneg hw1, hval]
        exact hz
      refine ⟨⟨(z / c - 1) / (z / c + 1), mem_closedBall_zero_iff.2 hnorm⟩, ?_⟩
      rw [cayleyDisk, cayley_of_ne c hw1, OnePoint.coe_eq_coe, mul_div_assoc, hval,
        mul_div_cancel₀ _ hc]
    · rw [mem_singleton_iff] at hx
      exact ⟨⟨1, by simp⟩, by rw [hx, cayleyDisk, cayley_one]⟩

/-- The Cayley transform maps the unit circle onto the line `re (z / c) = 0` together with the
point at infinity. -/
theorem image_circle_cayleyDisk {c : ℂ} (hc : c ≠ 0) :
    cayleyDisk c '' {w | ‖(w : ℂ)‖ = 1} =
      (fun z : ℂ => (z : OnePoint ℂ)) '' {z | (z / c).re = 0} ∪ {∞} := by
  ext x
  constructor
  · rintro ⟨⟨w, hw⟩, hw1, rfl⟩
    rw [mem_ofPred_eq] at hw1
    by_cases h1 : w = 1
    · right
      simp [cayleyDisk, h1, cayley_one]
    · left
      refine ⟨c * (1 + w) / (1 - w), ?_, (cayley_of_ne c h1).symm⟩
      rw [mem_ofPred_eq, cayley_value_div hc]
      exact (norm_eq_one_iff_re_eq_zero h1).1 hw1
  · rintro (⟨z, hz, rfl⟩ | hx)
    · rw [mem_ofPred_eq] at hz
      obtain ⟨hw1, hval⟩ := one_add_div_one_sub_inverse (add_one_ne_zero_of_re_nonneg hz.ge)
      have hnorm : ‖(z / c - 1) / (z / c + 1)‖ = 1 := by
        rw [norm_eq_one_iff_re_eq_zero hw1, hval]
        exact hz
      refine ⟨⟨(z / c - 1) / (z / c + 1), mem_closedBall_zero_iff.2 hnorm.le⟩, hnorm, ?_⟩
      rw [cayleyDisk, cayley_of_ne c hw1, OnePoint.coe_eq_coe, mul_div_assoc, hval,
        mul_div_cancel₀ _ hc]
    · rw [mem_singleton_iff] at hx
      exact ⟨⟨1, by simp⟩, by simp, by rw [hx, cayleyDisk, cayley_one]⟩

/-- Dividing by `i` turns the imaginary part into the real part. -/
theorem div_I_re (z : ℂ) : (z / Complex.I).re = z.im := by
  rw [Complex.div_I]
  simp

/-- Dividing by `-i` turns the imaginary part into minus the real part. -/
theorem div_neg_I_re (z : ℂ) : (z / -Complex.I).re = -z.im := by
  rw [div_neg, Complex.neg_re, div_I_re]

/-- The Cayley transform with parameter `i` maps the closed unit disc onto the closed upper
half-plane together with the point at infinity. -/
theorem range_cayleyDisk_I :
    range (cayleyDisk Complex.I) = (fun z : ℂ => (z : OnePoint ℂ)) '' {z | 0 ≤ z.im} ∪ {∞} := by
  rw [range_cayleyDisk Complex.I_ne_zero]
  simp only [div_I_re]

/-- The Cayley transform with parameter `i` maps the unit circle onto the real axis together
with the point at infinity. -/
theorem image_circle_cayleyDisk_I :
    cayleyDisk Complex.I '' {w | ‖(w : ℂ)‖ = 1} =
      (fun z : ℂ => (z : OnePoint ℂ)) '' {z | z.im = 0} ∪ {∞} := by
  rw [image_circle_cayleyDisk Complex.I_ne_zero]
  simp only [div_I_re]

/-- The Cayley transform with parameter `-i` maps the closed unit disc onto the closed lower
half-plane together with the point at infinity. -/
theorem range_cayleyDisk_neg_I :
    range (cayleyDisk (-Complex.I)) =
      (fun z : ℂ => (z : OnePoint ℂ)) '' {z | z.im ≤ 0} ∪ {∞} := by
  rw [range_cayleyDisk (neg_ne_zero.2 Complex.I_ne_zero)]
  simp only [div_neg_I_re, neg_nonneg]

/-- The Cayley transform with parameter `-i` maps the unit circle onto the real axis together
with the point at infinity. -/
theorem image_circle_cayleyDisk_neg_I :
    cayleyDisk (-Complex.I) '' {w | ‖(w : ℂ)‖ = 1} =
      (fun z : ℂ => (z : OnePoint ℂ)) '' {z | z.im = 0} ∪ {∞} := by
  rw [image_circle_cayleyDisk (neg_ne_zero.2 Complex.I_ne_zero)]
  simp only [div_neg_I_re, neg_eq_zero]

end MarkedSurface
