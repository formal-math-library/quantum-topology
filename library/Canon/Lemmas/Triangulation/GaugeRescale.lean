/-
Rescaling the two parts of the barycentric coordinates of the points of a simplicial complex.
-/
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Rescaling the two parts of barycentric coordinates

Fix a set `s` of vertices of a finite simplicial complex.  A point of the realisation has a part
on `s` and a part off `s`.  A *gauge* measures the size of such a part: a continuous function on
the orthant that is positively homogeneous of degree one and comparable with the sum of the
coordinates.  Given two gauges `a` and `b`, multiplying each part of a point by the ratio of its
two gauges and dividing by the sum of the coordinates is a homeomorphism of the standard simplex
that keeps every closed face and carries the points whose part on `s` is at least as large as
the part off `s` in the gauge `a` onto the points for which this holds in the gauge `b`.

## Main results

* `TriangulationB.nonempty_homeomorph_gauge`: the homeomorphism between the two sets.
* `TriangulationB.isOrthantGauge_sum_mul`, `TriangulationB.isOrthantGauge_norm`: linear forms with
  positive coefficients and the largest coordinate are gauges.
* `TriangulationB.sum_abs_indicator_le_iff`: for the linear gauge with coefficients `|f v - t|`
  and `s` the set of the vertices above the level `t`, the comparison of the two parts is the
  inequality `t ≤ ∑ v, x v * f v`.
-/

open Set Filter Topology

namespace TriangulationB

open AbstractSimplicialComplex

variable {ι : Type*} [Fintype ι]

/-- A gauge on the non-negative orthant: a continuous real function that is positively
homogeneous of degree one and is bounded, above and below, by positive multiples of the sum of
the coordinates. -/
structure IsOrthantGauge (g : (ι → ℝ) → ℝ) : Prop where
  /-- A gauge is continuous. -/
  continuous : Continuous g
  /-- A gauge commutes with multiplication by non-negative scalars. -/
  map_smul : ∀ (c : ℝ) (x : ι → ℝ), 0 ≤ c → g (c • x) = c * g x
  /-- A gauge is at least a positive multiple of the sum of the coordinates. -/
  lower : ∃ m : ℝ, 0 < m ∧ ∀ x : ι → ℝ, (∀ v, 0 ≤ x v) → m * ∑ v, x v ≤ g x
  /-- A gauge is at most a multiple of the sum of the coordinates. -/
  upper : ∃ M : ℝ, ∀ x : ι → ℝ, (∀ v, 0 ≤ x v) → g x ≤ M * ∑ v, x v

namespace IsOrthantGauge

variable {a b : (ι → ℝ) → ℝ}

/-- A gauge is non-negative on the orthant. -/
theorem nonneg (ha : IsOrthantGauge a) {x : ι → ℝ} (hx : ∀ v, 0 ≤ x v) : 0 ≤ a x := by
  obtain ⟨m, hm, h⟩ := ha.lower
  exact (mul_nonneg hm.le (Finset.sum_nonneg fun v _ => hx v)).trans (h x hx)

/-- A gauge vanishes at the origin. -/
theorem map_zero (ha : IsOrthantGauge a) : a 0 = 0 := by
  have := ha.map_smul 0 0 le_rfl
  simpa using this

/-- A gauge is positive at the points of the orthant other than the origin. -/
theorem pos (ha : IsOrthantGauge a) {x : ι → ℝ} (hx : ∀ v, 0 ≤ x v) (h0 : x ≠ 0) : 0 < a x := by
  obtain ⟨m, hm, h⟩ := ha.lower
  refine (mul_pos hm ?_).trans_le (h x hx)
  obtain ⟨v, hv⟩ : ∃ v, x v ≠ 0 := by
    by_contra hne
    push Not at hne
    exact h0 (funext hne)
  exact (lt_of_le_of_ne (hx v) (Ne.symm hv)).trans_le
    (Finset.single_le_sum (fun w _ => hx w) (Finset.mem_univ v))

end IsOrthantGauge

/-- The rescaling of the orthant that carries the gauge `a` to the gauge `b`: a point is
multiplied by the ratio of its two gauges. -/
noncomputable def rescale (a b : (ι → ℝ) → ℝ) (z : ι → ℝ) : ι → ℝ := (a z / b z) • z

variable {a b : (ι → ℝ) → ℝ}

omit [Fintype ι] in
/-- The rescaling of the origin is the origin. -/
theorem rescale_zero : rescale a b (0 : ι → ℝ) = 0 := smul_zero _

/-- The rescaling keeps the orthant. -/
theorem rescale_nonneg (ha : IsOrthantGauge a) (hb : IsOrthantGauge b) {z : ι → ℝ}
    (hz : ∀ v, 0 ≤ z v) (v : ι) : 0 ≤ rescale a b z v :=
  mul_nonneg (div_nonneg (ha.nonneg hz) (hb.nonneg hz)) (hz v)

/-- The second gauge of the rescaled point is the first gauge of the point. -/
theorem apply_rescale (ha : IsOrthantGauge a) (hb : IsOrthantGauge b) {z : ι → ℝ}
    (hz : ∀ v, 0 ≤ z v) : b (rescale a b z) = a z := by
  rw [rescale, hb.map_smul _ _ (div_nonneg (ha.nonneg hz) (hb.nonneg hz))]
  by_cases h0 : z = 0
  · rw [h0, ha.map_zero, hb.map_zero, mul_zero]
  · exact div_mul_cancel₀ _ (hb.pos hz h0).ne'

/-- Rescaling back gives the point again. -/
theorem rescale_rescale (ha : IsOrthantGauge a) (hb : IsOrthantGauge b) {z : ι → ℝ}
    (hz : ∀ v, 0 ≤ z v) : rescale b a (rescale a b z) = z := by
  by_cases h0 : z = 0
  · rw [h0, rescale_zero, rescale_zero]
  · have hr : 0 ≤ a z / b z := div_nonneg (ha.nonneg hz) (hb.nonneg hz)
    have hapos := ha.pos hz h0
    have hbpos := hb.pos hz h0
    have h1 := apply_rescale ha hb hz
    have h2 : a (rescale a b z) = a z / b z * a z := ha.map_smul _ _ hr
    rw [rescale, h1, h2]
    rw [rescale, smul_smul]
    have : a z / (a z / b z * a z) * (a z / b z) = 1 := by
      field_simp
    rw [this, one_smul]

/-- Rescaling commutes with multiplication by non-negative scalars. -/
theorem rescale_smul (ha : IsOrthantGauge a) (hb : IsOrthantGauge b) {c : ℝ} (hc : 0 ≤ c)
    (z : ι → ℝ) : rescale a b (c • z) = c • rescale a b z := by
  rcases hc.eq_or_lt with rfl | hc'
  · simp [rescale_zero]
  · rw [rescale, rescale, ha.map_smul _ _ hc, hb.map_smul _ _ hc, mul_div_mul_left _ _ hc'.ne',
      smul_comm]

/-- The rescaling is continuous on the orthant. -/
theorem continuousOn_rescale (ha : IsOrthantGauge a) (hb : IsOrthantGauge b) :
    ContinuousOn (rescale a b) {z : ι → ℝ | ∀ v, 0 ≤ z v} := by
  intro z hz
  by_cases h0 : z = 0
  · subst h0
    obtain ⟨M, hM⟩ := ha.upper
    obtain ⟨m, hm, hlow⟩ := hb.lower
    rw [ContinuousWithinAt, rescale_zero]
    refine squeeze_zero_norm' (a := fun z => M / m * ‖z‖)
      (eventually_nhdsWithin_of_forall fun y hy => ?_) ?_
    · rw [rescale, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (ha.nonneg hy) (hb.nonneg hy))]
      by_cases hy0 : y = 0
      · simp [hy0]
      · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg y)
        have hbpos := hb.pos hy hy0
        have hsum : 0 < ∑ v, y v := by
          by_contra hneg
          have : b y ≤ 0 := by
            obtain ⟨Mb, hMb⟩ := hb.upper
            have h1 := hMb y hy
            have h2 : ∑ v, y v = 0 :=
              le_antisymm (not_lt.1 hneg) (Finset.sum_nonneg fun v _ => hy v)
            rw [h2, mul_zero] at h1
            exact h1
          exact absurd hbpos (not_lt.2 this)
        rw [div_le_div_iff₀ hbpos hm]
        calc a y * m ≤ (M * ∑ v, y v) * m := mul_le_mul_of_nonneg_right (hM y hy) hm.le
          _ = M * (m * ∑ v, y v) := by ring
          _ ≤ M * b y := by
            refine mul_le_mul_of_nonneg_left (hlow y hy) ?_
            by_contra hMneg
            have : a y < 0 := (hM y hy).trans_lt (mul_neg_of_neg_of_pos (not_le.1 hMneg) hsum)
            exact absurd (ha.nonneg hy) (not_le.2 this)
    · have : Tendsto (fun z : ι → ℝ => M / m * ‖z‖) (𝓝 0) (𝓝 0) :=
        (continuous_const.mul continuous_norm).tendsto' 0 0 (by simp)
      exact this.mono_left nhdsWithin_le_nhds
  · exact (((ha.continuous.continuousAt.div hb.continuous.continuousAt
      (hb.pos hz h0).ne').smul continuousAt_id).continuousWithinAt)

/-- The map of the orthant that rescales separately the part of a point on a set `s` of indices
and the part on the complement of `s`. -/
noncomputable def splitRescale (a b : (ι → ℝ) → ℝ) (s : Set ι) (x : ι → ℝ) : ι → ℝ :=
  rescale a b (s.indicator x) + rescale a b (sᶜ.indicator x)

omit [Fintype ι] in
/-- The part on `s` of the split rescaling is the rescaling of the part on `s`. -/
theorem indicator_splitRescale (s : Set ι) (x : ι → ℝ) :
    s.indicator (splitRescale a b s x) = rescale a b (s.indicator x) := by
  funext v
  by_cases hv : v ∈ s <;> simp [splitRescale, rescale, hv]

omit [Fintype ι] in
/-- The part on the complement of `s` of the split rescaling is the rescaling of the part on the
complement. -/
theorem indicator_compl_splitRescale (s : Set ι) (x : ι → ℝ) :
    sᶜ.indicator (splitRescale a b s x) = rescale a b (sᶜ.indicator x) := by
  funext v
  by_cases hv : v ∈ s <;> simp [splitRescale, rescale, hv]

omit [Fintype ι] in
/-- The split rescaling keeps the vanishing coordinates. -/
theorem splitRescale_eq_zero (s : Set ι) {x : ι → ℝ} {v : ι} (hv : x v = 0) :
    splitRescale a b s x v = 0 := by
  by_cases hvs : v ∈ s <;> simp [splitRescale, rescale, hvs, hv]

omit [Fintype ι] in
/-- The parts of a point of the orthant lie in the orthant. -/
theorem indicator_apply_nonneg (s : Set ι) {x : ι → ℝ} (hx : ∀ v, 0 ≤ x v) (v : ι) :
    0 ≤ s.indicator x v :=
  Set.indicator_nonneg (fun w _ => hx w) v

/-- The split rescaling keeps the orthant. -/
theorem splitRescale_nonneg (ha : IsOrthantGauge a) (hb : IsOrthantGauge b) (s : Set ι) {x : ι → ℝ}
    (hx : ∀ v, 0 ≤ x v) (v : ι) : 0 ≤ splitRescale a b s x v :=
  add_nonneg (rescale_nonneg ha hb (indicator_apply_nonneg s hx) v)
    (rescale_nonneg ha hb (indicator_apply_nonneg sᶜ hx) v)

/-- The split rescaling back gives the point again. -/
theorem splitRescale_splitRescale (ha : IsOrthantGauge a) (hb : IsOrthantGauge b) (s : Set ι)
    {x : ι → ℝ} (hx : ∀ v, 0 ≤ x v) : splitRescale b a s (splitRescale a b s x) = x := by
  rw [splitRescale, indicator_splitRescale, indicator_compl_splitRescale,
    rescale_rescale ha hb (indicator_apply_nonneg s hx),
    rescale_rescale ha hb (indicator_apply_nonneg sᶜ hx),
    Set.indicator_self_add_compl]

/-- The split rescaling commutes with multiplication by non-negative scalars. -/
theorem splitRescale_smul (ha : IsOrthantGauge a) (hb : IsOrthantGauge b) (s : Set ι) {c : ℝ}
    (hc : 0 ≤ c) (x : ι → ℝ) : splitRescale a b s (c • x) = c • splitRescale a b s x := by
  have h : ∀ t : Set ι, t.indicator (c • x) = c • t.indicator x := fun t =>
    Set.indicator_const_smul t c x
  rw [splitRescale, h, h, rescale_smul ha hb hc, rescale_smul ha hb hc, splitRescale, smul_add]

omit [Fintype ι] in
/-- Taking the part of a point on a set of indices is continuous. -/
theorem continuous_indicator_pi (s : Set ι) : Continuous fun x : ι → ℝ => s.indicator x := by
  refine continuous_pi fun v => ?_
  by_cases hv : v ∈ s
  · simpa [hv] using continuous_apply v
  · simpa [hv] using continuous_const

/-- The split rescaling is continuous on the orthant. -/
theorem continuousOn_splitRescale (ha : IsOrthantGauge a) (hb : IsOrthantGauge b) (s : Set ι) :
    ContinuousOn (splitRescale a b s) {z : ι → ℝ | ∀ v, 0 ≤ z v} :=
  ((continuousOn_rescale ha hb).comp (continuous_indicator_pi s).continuousOn
      fun _ hx => indicator_apply_nonneg s hx).add
    ((continuousOn_rescale ha hb).comp (continuous_indicator_pi sᶜ).continuousOn
      fun _ hx => indicator_apply_nonneg sᶜ hx)

/-- The split rescaling of a point of the orthant other than the origin has a positive sum of
coordinates. -/
theorem sum_splitRescale_pos (ha : IsOrthantGauge a) (hb : IsOrthantGauge b) (s : Set ι) {x : ι → ℝ}
    (hx : ∀ v, 0 ≤ x v) (h0 : x ≠ 0) : 0 < ∑ v, splitRescale a b s x v := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun v _ => splitRescale_nonneg ha hb s hx v) ?_
  intro h
  have hzero : splitRescale a b s x = 0 := by
    funext v
    exact (Finset.sum_eq_zero_iff_of_nonneg
      fun w _ => splitRescale_nonneg ha hb s hx w).1 h.symm v (Finset.mem_univ v)
  have := splitRescale_splitRescale ha hb s hx
  rw [hzero] at this
  have h00 : splitRescale b a s (0 : ι → ℝ) = 0 := by
    simp [splitRescale, rescale_zero]
  exact h0 (this.symm.trans h00)

/-- The self-map of the standard simplex that carries the gauge `a` to the gauge `b` on the two
parts of a point: the split rescaling followed by the division by the sum of the coordinates. -/
noncomputable def gaugeMap (a b : (ι → ℝ) → ℝ) (s : Set ι) (x : ι → ℝ) : ι → ℝ :=
  (∑ v, splitRescale a b s x v)⁻¹ • splitRescale a b s x

/-- A point of the standard simplex is not the origin. -/
theorem ne_zero_of_mem_stdSimplex {x : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι) : x ≠ 0 := by
  rintro rfl
  have := hx.2
  simp at this

/-- The gauge map keeps the standard simplex. -/
theorem gaugeMap_mem_stdSimplex (ha : IsOrthantGauge a) (hb : IsOrthantGauge b) (s : Set ι)
    {x : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι) : gaugeMap a b s x ∈ stdSimplex ℝ ι := by
  have hpos := sum_splitRescale_pos ha hb s hx.1 (ne_zero_of_mem_stdSimplex hx)
  refine ⟨fun v => mul_nonneg (inv_nonneg.2 hpos.le) (splitRescale_nonneg ha hb s hx.1 v), ?_⟩
  simp only [gaugeMap, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']

/-- The gauge map keeps every closed face of the standard simplex. -/
theorem gaugeMap_mem_closedFace (ha : IsOrthantGauge a) (hb : IsOrthantGauge b) (s : Set ι)
    {t : Finset ι} {x : ι → ℝ} (hx : x ∈ closedFace t) : gaugeMap a b s x ∈ closedFace t :=
  ⟨gaugeMap_mem_stdSimplex ha hb s hx.1, fun v hv => by
    simp [gaugeMap, splitRescale_eq_zero s (hx.2 v hv)]⟩

/-- The gauge map from `b` to `a` undoes the gauge map from `a` to `b`. -/
theorem gaugeMap_gaugeMap (ha : IsOrthantGauge a) (hb : IsOrthantGauge b) (s : Set ι) {x : ι → ℝ}
    (hx : x ∈ stdSimplex ℝ ι) : gaugeMap b a s (gaugeMap a b s x) = x := by
  have hpos := sum_splitRescale_pos ha hb s hx.1 (ne_zero_of_mem_stdSimplex hx)
  have h1 : splitRescale b a s (gaugeMap a b s x) = (∑ v, splitRescale a b s x v)⁻¹ • x := by
    rw [gaugeMap, splitRescale_smul hb ha s (inv_nonneg.2 hpos.le),
      splitRescale_splitRescale ha hb s hx.1]
  rw [gaugeMap, h1]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, hx.2, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- The gauge map is continuous on the standard simplex. -/
theorem continuousOn_gaugeMap (ha : IsOrthantGauge a) (hb : IsOrthantGauge b) (s : Set ι) :
    ContinuousOn (gaugeMap a b s) (stdSimplex ℝ ι) := by
  have hw : ContinuousOn (splitRescale a b s) (stdSimplex ℝ ι) :=
    (continuousOn_splitRescale ha hb s).mono fun x hx => hx.1
  have hsum : ContinuousOn (fun x => ∑ v, splitRescale a b s x v) (stdSimplex ℝ ι) :=
    continuousOn_finsetSum _ fun v _ => (continuous_apply v).comp_continuousOn hw
  exact (hsum.inv₀ fun x hx =>
    (sum_splitRescale_pos ha hb s hx.1 (ne_zero_of_mem_stdSimplex hx)).ne').smul hw

/-- The gauge map carries the comparison of the two parts of a point in the gauge `a` to their
comparison in the gauge `b`. -/
theorem gaugeMap_le_iff (ha : IsOrthantGauge a) (hb : IsOrthantGauge b) (s : Set ι) {x : ι → ℝ}
    (hx : x ∈ stdSimplex ℝ ι) :
    b (sᶜ.indicator (gaugeMap a b s x)) ≤ b (s.indicator (gaugeMap a b s x)) ↔
      a (sᶜ.indicator x) ≤ a (s.indicator x) := by
  have hpos := sum_splitRescale_pos ha hb s hx.1 (ne_zero_of_mem_stdSimplex hx)
  have h : ∀ t : Set ι, t.indicator (gaugeMap a b s x) =
      (∑ v, splitRescale a b s x v)⁻¹ • t.indicator (splitRescale a b s x) := fun t =>
    Set.indicator_const_smul t (∑ v, splitRescale a b s x v)⁻¹ (splitRescale a b s x)
  rw [h, h, indicator_splitRescale, indicator_compl_splitRescale,
    hb.map_smul _ _ (inv_nonneg.2 hpos.le), hb.map_smul _ _ (inv_nonneg.2 hpos.le),
    apply_rescale ha hb (indicator_apply_nonneg s hx.1),
    apply_rescale ha hb (indicator_apply_nonneg sᶜ hx.1)]
  exact mul_le_mul_iff_right₀ (inv_pos.2 hpos)

/-- For two gauges `a` and `b`, a set `s` of indices and a family `F` of sets of indices, the
points of the closed faces spanned by the members of `F` whose part on `s` is at least as large
as the part off `s` in the gauge `a` form a space homeomorphic to the space of the points for
which this holds in the gauge `b`. -/
theorem nonempty_homeomorph_gauge (ha : IsOrthantGauge a) (hb : IsOrthantGauge b) (s : Set ι)
    (F : Set (Finset ι)) : Nonempty (↥{x : ι → ℝ | x ∈ ⋃ t ∈ F, closedFace t ∧
        a (sᶜ.indicator x) ≤ a (s.indicator x)} ≃ₜ
      ↥{x : ι → ℝ | x ∈ ⋃ t ∈ F, closedFace t ∧ b (sᶜ.indicator x) ≤ b (s.indicator x)}) := by
  have hmem : ∀ {a b : (ι → ℝ) → ℝ}, IsOrthantGauge a → IsOrthantGauge b → ∀ x : ι → ℝ,
      (x ∈ ⋃ t ∈ F, closedFace t ∧ a (sᶜ.indicator x) ≤ a (s.indicator x)) →
      (gaugeMap a b s x ∈ ⋃ t ∈ F, closedFace t ∧
        b (sᶜ.indicator (gaugeMap a b s x)) ≤ b (s.indicator (gaugeMap a b s x))) := by
    intro a b ha hb x hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx.1
    exact ⟨mem_iUnion₂.2 ⟨t, ht, gaugeMap_mem_closedFace ha hb s hxt⟩,
      (gaugeMap_le_iff ha hb s hxt.1).2 hx.2⟩
  have hstd : ∀ {a : (ι → ℝ) → ℝ} (x : ι → ℝ),
      (x ∈ ⋃ t ∈ F, closedFace t ∧ a (sᶜ.indicator x) ≤ a (s.indicator x)) →
      x ∈ stdSimplex ℝ ι := by
    intro a x hx
    obtain ⟨t, -, hxt⟩ := mem_iUnion₂.1 hx.1
    exact hxt.1
  exact ⟨{ toFun := fun x => ⟨gaugeMap a b s x, hmem ha hb x x.2⟩
           invFun := fun y => ⟨gaugeMap b a s y, hmem hb ha y y.2⟩
           left_inv := fun x => Subtype.ext (gaugeMap_gaugeMap ha hb s (hstd x x.2))
           right_inv := fun y => Subtype.ext (gaugeMap_gaugeMap hb ha s (hstd y y.2))
           continuous_toFun := Continuous.subtype_mk
             ((continuousOn_gaugeMap ha hb s).comp_continuous continuous_subtype_val
               fun x => hstd x x.2) _
           continuous_invFun := Continuous.subtype_mk
             ((continuousOn_gaugeMap hb ha s).comp_continuous continuous_subtype_val
               fun y => hstd y y.2) _ }⟩

/-- A linear form with positive coefficients is a gauge. -/
theorem isOrthantGauge_sum_mul {c : ι → ℝ} (hc : ∀ v, 0 < c v) :
    IsOrthantGauge fun x : ι → ℝ => ∑ v, c v * x v where
  continuous := continuous_finsetSum _ fun v _ => continuous_const.mul (continuous_apply v)
  map_smul r x _ := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  lower := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun x _ => by simp⟩
    · obtain ⟨v0, hv0⟩ := Finite.exists_min c
      refine ⟨c v0, hc v0, fun x hx => ?_⟩
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hv0 v) (hx v)
  upper := by
    refine ⟨∑ v, c v, fun x hx => ?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun w _ => (hc w).le) (Finset.mem_univ v)) (hx v)

/-- The largest absolute value of a coordinate is a gauge. -/
theorem isOrthantGauge_norm : IsOrthantGauge fun x : ι → ℝ => ‖x‖ where
  continuous := continuous_norm
  map_smul r x hr := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  lower := by
    refine ⟨((Fintype.card ι : ℝ) + 1)⁻¹, by positivity, fun x hx => ?_⟩
    have h1 : ∑ v, x v ≤ Fintype.card ι * ‖x‖ := by
      calc ∑ v, x v ≤ ∑ _v : ι, ‖x‖ :=
            Finset.sum_le_sum fun v _ => (le_abs_self _).trans (norm_le_pi_norm x v)
        _ = Fintype.card ι * ‖x‖ := by simp
    have h2 : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
    rw [inv_mul_le_iff₀ h2]
    nlinarith [norm_nonneg x]
  upper := by
    refine ⟨1, fun x hx => ?_⟩
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun v _ => hx v)).2 fun v => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hx v)]
    exact Finset.single_le_sum (fun w _ => hx w) (Finset.mem_univ v)

/-- For a point of the standard simplex and vertex values `f` that avoid the level `t`, the value
of the piecewise-linear function is at least `t` exactly when, in the gauge with coefficients
`|f v - t|`, the part of the point on the vertices above the level is at least as large as the
part on the vertices below. -/
theorem sum_abs_indicator_le_iff (f : ι → ℝ) (t : ℝ) {x : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι) :
    (∑ v, |f v - t| * ({v | t < f v}ᶜ.indicator x) v ≤
        ∑ v, |f v - t| * ({v | t < f v}.indicator x) v) ↔ t ≤ ∑ v, x v * f v := by
  have h : ∑ v, |f v - t| * ({v | t < f v}.indicator x) v -
      ∑ v, |f v - t| * ({v | t < f v}ᶜ.indicator x) v = ∑ v, x v * f v - t := by
    rw [← Finset.sum_sub_distrib]
    have ht : t = ∑ v, x v * t := by rw [← Finset.sum_mul, hx.2, one_mul]
    conv_rhs => rw [ht, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : t < f v
    · have hv' : v ∈ {v | t < f v} := hv
      rw [Set.indicator_of_mem hv', Set.indicator_of_notMem (Set.notMem_compl_iff.2 hv'),
        abs_of_pos (sub_pos.2 hv)]
      ring
    · have hv' : v ∉ {v | t < f v} := hv
      rw [Set.indicator_of_notMem hv', Set.indicator_of_mem (show v ∈ {v | t < f v}ᶜ from hv'),
        abs_of_nonpos (sub_nonpos.2 (not_lt.1 hv))]
      ring
  rw [← sub_nonneg, h, sub_nonneg]

end TriangulationB
