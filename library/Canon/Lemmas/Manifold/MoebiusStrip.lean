/-
The open Möbius strip as a smooth surface with two explicit charts, and the computation of its
changes of tangent coordinates along the core circle.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The open Möbius strip

The open Möbius strip is the quotient of the plane by the glide reflection
`(x, y) ↦ (x + 1, -y)`.  This file presents it on the fundamental domain `[0, 1) × ℝ`, with the
quotient topology of the projection `Manifold.MoebiusStrip.proj` from the plane, and with two
explicit charts: `chartA`, the identity on the open strip `(0, 1) × ℝ`, and `chartB`, which
covers the seam `x = 0`.  No choice enters the charts, so the changes of tangent coordinates can
be computed: they are the identity, except across the seam from the side `x > 1 / 2`, where
they are the reflection `(a, b) ↦ (a, -b)`.

## Main results

* `Manifold.MoebiusStrip`: the type, with instances `TopologicalSpace`, `ChartedSpace (ℝ × ℝ)` and
  `IsManifold 𝓘(ℝ, ℝ × ℝ) ∞`; it is Hausdorff, second countable and connected.
* `Manifold.MoebiusStrip.proj_eq_proj_iff`: the fibres of the projection are the orbits of the
  glide reflection.
* `Manifold.MoebiusStrip.tangentCoordChange_core_core`,
  `Manifold.MoebiusStrip.tangentCoordChange_core_zero_of_lt`,
  `Manifold.MoebiusStrip.tangentCoordChange_core_zero_of_gt`: the changes of tangent coordinates
  along the core circle.
* `Manifold.MoebiusStrip.not_exists_coherent_orientation`: the strip carries no field of
  orientations of its tangent spaces that is locally constant in charts.
-/

open scoped Manifold Topology ContDiff
open Set Filter

noncomputable section

namespace Manifold

/-- The open Möbius strip, presented on the half-open strip `[0, 1) × ℝ`, a fundamental domain
of the glide reflection `(x, y) ↦ (x + 1, -y)` of the plane.  Its topology is the quotient
topology of `MoebiusStrip.proj`, not the subspace topology of the plane. -/
def MoebiusStrip : Type := {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 < 1}

namespace MoebiusStrip

/-- The `n`-th power of the inverse glide reflection: `(x, y) ↦ (x - n, (-1) ^ n * y)`. -/
def glide (n : ℤ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1 - n, (-1 : ℝ) ^ n * q.2)

/-- The projection of the plane onto the strip: the point `(x, y)` goes to its translate by the
power of the glide reflection that brings `x` into `[0, 1)`. -/
def proj (q : ℝ × ℝ) : MoebiusStrip :=
  ⟨glide ⌊q.1⌋ q, Int.fract_nonneg _, Int.fract_lt_one _⟩

instance : TopologicalSpace MoebiusStrip := TopologicalSpace.coinduced proj inferInstance

/-- On the vertical strip `n ≤ x < n + 1` the projection is the glide `glide n`. -/
theorem proj_eq_of_mem_Ico {n : ℤ} {q : ℝ × ℝ} (h : q.1 ∈ Ico (n : ℝ) (n + 1)) :
    (proj q).1 = glide n q := by
  have : ⌊q.1⌋ = n := Int.floor_eq_iff.2 h
  simp [proj, this]

/-- The glide with exponent zero is the identity. -/
theorem glide_zero (q : ℝ × ℝ) : glide 0 q = q := by
  simp [glide]

/-- The projection restricts to the identity on the fundamental domain. -/
theorem proj_val (p : MoebiusStrip) : proj p.1 = p := by
  apply Subtype.ext
  rw [proj_eq_of_mem_Ico (n := 0) (by simpa using p.2), glide_zero]

/-- The projection of the plane onto the strip is onto. -/
theorem proj_surjective : Function.Surjective proj := fun p => ⟨p.1, proj_val p⟩

/-- The projection of the plane onto the strip is a quotient map. -/
theorem isQuotientMap_proj : Topology.IsQuotientMap proj :=
  ⟨⟨rfl⟩, proj_surjective⟩

/-- The projection of the plane onto the strip is continuous. -/
theorem continuous_proj : Continuous proj := isQuotientMap_proj.continuous

/-- Every glide is a smooth map of the plane. -/
theorem contDiff_glide (n : ℤ) : ContDiff ℝ ∞ (glide n) := by
  unfold glide
  fun_prop

/-- The coordinate of the first chart: the inclusion of the fundamental domain into the plane,
used off the seam `x = 0`. -/
def coordA (p : MoebiusStrip) : ℝ × ℝ := p.1

/-- The coordinate of the second chart, used off the line `x = 1 / 2`: the part `x < 1 / 2` of
the fundamental domain stays in place and the part `x > 1 / 2` is moved by the glide reflection
to the left of the seam. -/
def coordB (p : MoebiusStrip) : ℝ × ℝ := if p.1.1 < 1 / 2 then p.1 else glide 1 p.1

/-- On the open vertical strip `n < x < n + 1` the first coordinate composed with the projection
is the glide `glide n`. -/
theorem coordA_proj {n : ℤ} {q : ℝ × ℝ} (h : q.1 ∈ Ioo (n : ℝ) (n + 1)) :
    coordA (proj q) = glide n q := proj_eq_of_mem_Ico ⟨h.1.le, h.2⟩

/-- On the open vertical strip `m - 1 / 2 < x < m + 1 / 2` the projection avoids the line
`x = 1 / 2` and the second coordinate composed with the projection is the glide `glide m`. -/
theorem coordB_proj {m : ℤ} {q : ℝ × ℝ} (h : q.1 ∈ Ioo (m - 1 / 2 : ℝ) (m + 1 / 2)) :
    (proj q).1.1 ≠ 1 / 2 ∧ coordB (proj q) = glide m q := by
  rcases lt_or_ge q.1 m with hlt | hge
  · have h1 : q.1 ∈ Ico ((m - 1 : ℤ) : ℝ) ((m - 1 : ℤ) + 1) := by
      push_cast; constructor <;> linarith [h.1, h.2]
    have h2 := proj_eq_of_mem_Ico h1
    have h3 : 1 / 2 < (proj q).1.1 := by
      rw [h2]; simp only [glide]; push_cast; linarith [h.1]
    refine ⟨h3.ne', ?_⟩
    rw [coordB, if_neg (not_lt.2 h3.le), h2]
    simp only [glide, zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    push_cast
    ext <;> simp; ring
  · have h1 : q.1 ∈ Ico (m : ℝ) (m + 1) := ⟨hge, by linarith [h.2]⟩
    have h2 := proj_eq_of_mem_Ico h1
    have h3 : (proj q).1.1 < 1 / 2 := by
      rw [h2]; simp only [glide]; linarith [h.2]
    exact ⟨h3.ne, by rw [coordB, if_pos h3, h2]⟩

/-- The first coordinate of the projected point is the fractional part. -/
theorem proj_fst (q : ℝ × ℝ) : (proj q).1.1 = q.1 - ⌊q.1⌋ := rfl

/-- A point of the plane projects off the seam exactly when its abscissa is not an integer. -/
theorem proj_fst_pos_iff (q : ℝ × ℝ) :
    0 < (proj q).1.1 ↔ ∃ n : ℤ, q.1 ∈ Ioo (n : ℝ) (n + 1) := by
  constructor
  · intro h
    rw [proj_fst] at h
    exact ⟨⌊q.1⌋, by linarith, Int.lt_floor_add_one _⟩
  · rintro ⟨n, hn⟩
    rw [proj_eq_of_mem_Ico ⟨hn.1.le, hn.2⟩]
    simp only [glide]; linarith [hn.1]

/-- A point of the plane projects off the line `x = 1 / 2` exactly when its abscissa is not a
half-integer. -/
theorem proj_fst_ne_half_iff (q : ℝ × ℝ) :
    (proj q).1.1 ≠ 1 / 2 ↔ ∃ m : ℤ, q.1 ∈ Ioo (m - 1 / 2 : ℝ) (m + 1 / 2) := by
  constructor
  · intro h
    refine ⟨⌊q.1 + 1 / 2⌋, ?_, by linarith [Int.lt_floor_add_one (q.1 + 1 / 2)]⟩
    have h1 := Int.floor_le (q.1 + 1 / 2)
    rcases h1.lt_or_eq with h2 | h2
    · linarith
    · exfalso
      apply h
      have h3 : ⌊q.1⌋ = ⌊q.1 + 1 / 2⌋ - 1 := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      rw [proj_fst, h3]; push_cast; linarith
  · rintro ⟨m, hm⟩
    exact (coordB_proj hm).1

/-- The complement of the seam is open in the strip. -/
theorem isOpen_sourceA : IsOpen {p : MoebiusStrip | 0 < p.1.1} := by
  rw [← isQuotientMap_proj.isOpen_preimage]
  have : proj ⁻¹' {p : MoebiusStrip | 0 < p.1.1} =
      ⋃ n : ℤ, Prod.fst ⁻¹' Ioo (n : ℝ) (n + 1) := by
    ext q
    rw [mem_preimage, mem_iUnion]
    exact proj_fst_pos_iff q
  rw [this]
  exact isOpen_iUnion fun n => isOpen_Ioo.preimage continuous_fst

/-- The complement of the line `x = 1 / 2` is open in the strip. -/
theorem isOpen_sourceB : IsOpen {p : MoebiusStrip | p.1.1 ≠ 1 / 2} := by
  rw [← isQuotientMap_proj.isOpen_preimage]
  have : proj ⁻¹' {p : MoebiusStrip | p.1.1 ≠ 1 / 2} =
      ⋃ m : ℤ, Prod.fst ⁻¹' Ioo (m - 1 / 2 : ℝ) (m + 1 / 2) := by
    ext q
    rw [mem_preimage, mem_iUnion]
    exact proj_fst_ne_half_iff q
  rw [this]
  exact isOpen_iUnion fun n => isOpen_Ioo.preimage continuous_fst

/-- Near a point of the plane that projects off the seam, the first coordinate composed with
the projection is a glide. -/
theorem eventuallyEq_coordA_proj {q₀ : ℝ × ℝ} (h : 0 < (proj q₀).1.1) :
    ∃ n : ℤ, (fun q => coordA (proj q)) =ᶠ[𝓝 q₀] glide n := by
  obtain ⟨n, hn⟩ := (proj_fst_pos_iff q₀).1 h
  refine ⟨n, ?_⟩
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hn] with q hq
  exact coordA_proj hq

/-- Near a point of the plane that projects off the line `x = 1 / 2`, the second coordinate
composed with the projection is a glide. -/
theorem eventuallyEq_coordB_proj {q₀ : ℝ × ℝ} (h : (proj q₀).1.1 ≠ 1 / 2) :
    ∃ m : ℤ, (fun q => coordB (proj q)) =ᶠ[𝓝 q₀] glide m := by
  obtain ⟨m, hm⟩ := (proj_fst_ne_half_iff q₀).1 h
  refine ⟨m, ?_⟩
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hm] with q hq
  exact (coordB_proj hq).2

/-- The first chart of the strip: the identity from the complement of the seam onto the open
strip `(0, 1) × ℝ` of the plane, with inverse the projection. -/
def chartA : OpenPartialHomeomorph MoebiusStrip (ℝ × ℝ) where
  toFun := coordA
  invFun := proj
  source := {p | 0 < p.1.1}
  target := {q | 0 < q.1 ∧ q.1 < 1}
  map_source' p hp := ⟨hp, p.2.2⟩
  map_target' q hq := (proj_fst_pos_iff q).2 ⟨0, by simpa using hq⟩
  left_inv' p _ := proj_val p
  right_inv' q hq := by
    rw [coordA_proj (n := 0) (by simpa using hq), glide_zero]
  open_source := isOpen_sourceA
  open_target := (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage continuous_fst
  continuousOn_toFun := by
    rw [isQuotientMap_proj.continuousOn_isOpen_iff isOpen_sourceA]
    intro q₀ hq₀
    obtain ⟨n, hn⟩ := eventuallyEq_coordA_proj hq₀
    exact ((contDiff_glide n).continuous.continuousAt.congr hn.symm).continuousWithinAt
  continuousOn_invFun := continuous_proj.continuousOn

/-- The second chart of the strip, from the complement of the line `x = 1 / 2` onto the open
strip `(-1 / 2, 1 / 2) × ℝ` of the plane, with inverse the projection.  It covers the seam. -/
def chartB : OpenPartialHomeomorph MoebiusStrip (ℝ × ℝ) where
  toFun := coordB
  invFun := proj
  source := {p | p.1.1 ≠ 1 / 2}
  target := {q | -(1 / 2) < q.1 ∧ q.1 < 1 / 2}
  map_source' p hp := by
    by_cases h : p.1.1 < 1 / 2
    · simp only [coordB, if_pos h]
      exact ⟨by linarith [p.2.1], h⟩
    · simp only [coordB, if_neg h, glide]
      have := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hp)
      constructor <;> push_cast <;> linarith [p.2.2]
  map_target' q hq := (proj_fst_ne_half_iff q).2 ⟨0, by simpa using hq⟩
  left_inv' p hp := by
    by_cases h : p.1.1 < 1 / 2
    · simp only [coordB, if_pos h]; exact proj_val p
    · simp only [coordB, if_neg h]
      have := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hp)
      apply Subtype.ext
      rw [proj_eq_of_mem_Ico (n := -1)]
      · simp [glide]
      · simp only [glide]; push_cast; constructor <;> linarith [p.2.2]
  right_inv' q hq := by
    rw [(coordB_proj (m := 0) (by simpa using hq)).2, glide_zero]
  open_source := isOpen_sourceB
  open_target := (isOpen_Ioo (a := (-(1 / 2) : ℝ)) (b := 1 / 2)).preimage continuous_fst
  continuousOn_toFun := by
    rw [isQuotientMap_proj.continuousOn_isOpen_iff isOpen_sourceB]
    intro q₀ hq₀
    obtain ⟨n, hn⟩ := eventuallyEq_coordB_proj hq₀
    exact ((contDiff_glide n).continuous.continuousAt.congr hn.symm).continuousWithinAt
  continuousOn_invFun := continuous_proj.continuousOn

instance : ChartedSpace (ℝ × ℝ) MoebiusStrip where
  atlas := {chartA, chartB}
  chartAt p := if 0 < p.1.1 then chartA else chartB
  mem_chart_source p := by
    by_cases h : 0 < p.1.1
    · rw [if_pos h]; exact h
    · rw [if_neg h]
      show p.1.1 ≠ 1 / 2
      linarith
  chart_mem_atlas p := by
    by_cases h : 0 < p.1.1
    · rw [if_pos h]; exact mem_insert _ _
    · rw [if_neg h]; exact mem_insert_of_mem _ rfl

/-- Off the seam the preferred chart is the first chart. -/
theorem chartAt_of_pos {p : MoebiusStrip} (h : 0 < p.1.1) : chartAt (ℝ × ℝ) p = chartA :=
  if_pos h

/-- On the seam the preferred chart is the second chart. -/
theorem chartAt_of_not_pos {p : MoebiusStrip} (h : ¬ 0 < p.1.1) : chartAt (ℝ × ℝ) p = chartB :=
  if_neg h

/-- Read in either chart of the atlas, the projection is locally a glide. -/
theorem eventuallyEq_chart_proj {e : OpenPartialHomeomorph MoebiusStrip (ℝ × ℝ)}
    (he : e ∈ atlas (ℝ × ℝ) MoebiusStrip) {q₀ : ℝ × ℝ} (h : proj q₀ ∈ e.source) :
    ∃ n : ℤ, (fun q => e (proj q)) =ᶠ[𝓝 q₀] glide n := by
  rcases he with rfl | rfl
  · exact eventuallyEq_coordA_proj h
  · exact eventuallyEq_coordB_proj h

/-- The inverse of either chart of the atlas is the projection. -/
theorem symm_eq_proj {e : OpenPartialHomeomorph MoebiusStrip (ℝ × ℝ)}
    (he : e ∈ atlas (ℝ × ℝ) MoebiusStrip) : (e.symm : ℝ × ℝ → MoebiusStrip) = proj := by
  rcases he with rfl | rfl <;> rfl

instance : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ MoebiusStrip := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, ℝ × ℝ) ∞ MoebiusStrip fun e e' he he' => ?_
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id_eq, id_eq, range_id, inter_univ]
  intro q₀ hq₀
  have h1 : proj q₀ ∈ e'.source := by
    have := hq₀.2
    simp only [OpenPartialHomeomorph.symm_symm, mem_preimage] at this
    rwa [symm_eq_proj he] at this
  obtain ⟨n, hn⟩ := eventuallyEq_chart_proj he' h1
  refine ContDiffAt.contDiffWithinAt ?_
  refine ((contDiff_glide n).contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hn] with q hq
  rw [← hq]
  simp [symm_eq_proj he]

/-- Two points of the plane have the same image in the strip exactly when they differ by a
power of the glide reflection `(x, y) ↦ (x + 1, -y)`. -/
theorem proj_eq_proj_iff {q q' : ℝ × ℝ} :
    proj q = proj q' ↔ ∃ n : ℤ, q' = (q.1 + n, (-1 : ℝ) ^ n * q.2) := by
  have hsq : ∀ k : ℤ, (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := fun k => by
    rw [← mul_zpow]; norm_num
  constructor
  · intro h
    have h' : glide ⌊q.1⌋ q = glide ⌊q'.1⌋ q' := congrArg Subtype.val h
    simp only [glide, Prod.mk.injEq] at h'
    obtain ⟨h1, h2⟩ := h'
    refine ⟨⌊q'.1⌋ - ⌊q.1⌋, Prod.ext ?_ ?_⟩
    · push_cast; linarith
    · show q'.2 = (-1 : ℝ) ^ (⌊q'.1⌋ - ⌊q.1⌋) * q.2
      rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      have h3 : q'.2 = (-1 : ℝ) ^ ⌊q'.1⌋ * ((-1 : ℝ) ^ ⌊q.1⌋ * q.2) := by
        rw [h2, ← mul_assoc, hsq, one_mul]
      have h4 : ((-1 : ℝ) ^ ⌊q.1⌋)⁻¹ = (-1 : ℝ) ^ ⌊q.1⌋ :=
        inv_eq_of_mul_eq_one_left (hsq _)
      rw [h3, div_eq_mul_inv, h4]; ring
  · rintro ⟨n, rfl⟩
    apply Subtype.ext
    have hfl : ⌊q.1 + (n : ℝ)⌋ = ⌊q.1⌋ + n := Int.floor_add_intCast _ _
    simp only [proj, glide, hfl]
    refine Prod.ext (by push_cast; ring) ?_
    show (-1 : ℝ) ^ ⌊q.1⌋ * q.2 = (-1 : ℝ) ^ (⌊q.1⌋ + n) * ((-1 : ℝ) ^ n * q.2)
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), mul_assoc, ← mul_assoc ((-1 : ℝ) ^ n), hsq,
      one_mul]

/-- The projection identifies each point of the plane with its image under the glide
reflection. -/
theorem proj_glideReflection (q : ℝ × ℝ) : proj (q.1 + 1, -q.2) = proj q :=
  (proj_eq_proj_iff.2 ⟨1, by simp⟩).symm

/-- Two distinct points in the source of one chart into a Hausdorff space have disjoint open
neighbourhoods. -/
theorem exists_disjoint_open_of_mem_source {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] (e : OpenPartialHomeomorph X Y) {x y : X} (hx : x ∈ e.source) (hy : y ∈ e.source)
    (hxy : x ≠ y) : ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧ Disjoint u v := by
  obtain ⟨u', v', hu', hv', hxu', hyv', huv'⟩ := t2_separation (e.injOn.ne hx hy hxy)
  refine ⟨e.source ∩ e ⁻¹' u', e.source ∩ e ⁻¹' v', e.isOpen_inter_preimage hu',
    e.isOpen_inter_preimage hv', ⟨hx, hxu'⟩, ⟨hy, hyv'⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro z ⟨-, hzu⟩ ⟨-, hzv⟩
  exact Set.disjoint_left.1 huv' hzu hzv

/-- A point of the seam and a point of the line `x = 1 / 2` have disjoint open
neighbourhoods. -/
theorem exists_disjoint_open_of_seam_of_half {x y : MoebiusStrip} (hx : x.1.1 = 0)
    (hy : y.1.1 = 1 / 2) : ∃ u v : Set MoebiusStrip, IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧
      Disjoint u v := by
  refine ⟨chartB.source ∩ chartB ⁻¹' (Prod.fst ⁻¹' Ioo (-(1 / 4) : ℝ) (1 / 4)),
    chartA.source ∩ chartA ⁻¹' (Prod.fst ⁻¹' Ioo (1 / 4 : ℝ) (3 / 4)),
    chartB.isOpen_inter_preimage (isOpen_Ioo.preimage continuous_fst),
    chartA.isOpen_inter_preimage (isOpen_Ioo.preimage continuous_fst), ?_, ?_, ?_⟩
  · refine ⟨show x.1.1 ≠ 1 / 2 by rw [hx]; norm_num, ?_⟩
    show (coordB x).1 ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)
    rw [coordB, if_pos (by rw [hx]; norm_num), hx]
    constructor <;> norm_num
  · refine ⟨show 0 < y.1.1 by rw [hy]; norm_num, ?_⟩
    show y.1.1 ∈ Ioo (1 / 4 : ℝ) (3 / 4)
    rw [hy]
    constructor <;> norm_num
  · rw [Set.disjoint_left]
    rintro z ⟨-, hzB⟩ ⟨-, hzA⟩
    have hA : z.1.1 ∈ Ioo (1 / 4 : ℝ) (3 / 4) := hzA
    have hB : (coordB z).1 ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := hzB
    by_cases h : z.1.1 < 1 / 2
    · rw [coordB, if_pos h] at hB
      linarith [hA.1, hB.2]
    · rw [coordB, if_neg h] at hB
      simp only [glide] at hB
      have := hB.1
      push_cast at this
      linarith [hA.2]

instance : T2Space MoebiusStrip := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases hx : 0 < x.1.1
  · by_cases hy : 0 < y.1.1
    · exact exists_disjoint_open_of_mem_source chartA hx hy hxy
    · have hy0 : y.1.1 = 0 := le_antisymm (not_lt.1 hy) y.2.1
      by_cases hx' : x.1.1 = 1 / 2
      · obtain ⟨u, v, hu, hv, hyu, hxv, huv⟩ := exists_disjoint_open_of_seam_of_half hy0 hx'
        exact ⟨v, u, hv, hu, hxv, hyu, huv.symm⟩
      · exact exists_disjoint_open_of_mem_source chartB hx'
          (show y.1.1 ≠ 1 / 2 by rw [hy0]; norm_num) hxy
  · have hx0 : x.1.1 = 0 := le_antisymm (not_lt.1 hx) x.2.1
    by_cases hy' : y.1.1 = 1 / 2
    · exact exists_disjoint_open_of_seam_of_half hx0 hy'
    · exact exists_disjoint_open_of_mem_source chartB
        (show x.1.1 ≠ 1 / 2 by rw [hx0]; norm_num) hy' hxy

instance : ConnectedSpace MoebiusStrip :=
  proj_surjective.connectedSpace continuous_proj

/-- The derivative of the glide `glide n`: the linear map `(a, b) ↦ (a, (-1) ^ n * b)`. -/
def glideDeriv (n : ℤ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (((-1 : ℝ) ^ n) • ContinuousLinearMap.id ℝ ℝ)

/-- The formula for the derivative of a glide. -/
theorem glideDeriv_apply (n : ℤ) (v : ℝ × ℝ) : glideDeriv n v = (v.1, (-1 : ℝ) ^ n * v.2) := by
  apply Prod.ext <;> simp [glideDeriv]

/-- Every glide is differentiable, with derivative `glideDeriv n` at every point. -/
theorem hasFDerivAt_glide (n : ℤ) (q : ℝ × ℝ) : HasFDerivAt (glide n) (glideDeriv n) q := by
  have h : glide n = fun q => glideDeriv n q - ((n : ℝ), 0) := by
    funext q
    simp [glide, glideDeriv_apply]
  rw [h]
  exact (glideDeriv n).hasFDerivAt.sub_const _

/-- The derivative of the glide with exponent zero is the identity. -/
theorem glideDeriv_zero : glideDeriv 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  ext <;> simp [glideDeriv_apply]

/-- The derivative of the glide reflection is the reflection `(a, b) ↦ (a, -b)`. -/
theorem glideDeriv_one_apply (v : ℝ × ℝ) : glideDeriv 1 v = (v.1, -v.2) := by
  simp [glideDeriv_apply]

/-- The derivative of the glide reflection has determinant `-1`. -/
theorem det_glideDeriv_one :
    LinearMap.det ((glideDeriv 1 : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = -1 := by
  have : ((glideDeriv 1 : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      LinearMap.prodMap LinearMap.id ((-1 : ℝ) • LinearMap.id) := by
    ext <;> simp [glideDeriv_apply]
  rw [this, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id]
  simp

/-- The change of tangent coordinates between two preferred charts of the strip is the
derivative of the glide that relates them. -/
theorem tangentCoordChange_eq_glideDeriv {x y : MoebiusStrip} {n : ℤ}
    (h : (fun q => chartAt (ℝ × ℝ) y (proj q)) =ᶠ[𝓝 (chartAt (ℝ × ℝ) x x)] glide n) :
    tangentCoordChange 𝓘(ℝ, ℝ × ℝ) x y x = glideDeriv n := by
  rw [tangentCoordChange_def]
  simp only [mfld_simps]
  rw [fderivWithin_univ, symm_eq_proj (chart_mem_atlas (ℝ × ℝ) x)]
  exact (Filter.EventuallyEq.fderiv_eq h).trans (hasFDerivAt_glide n _).fderiv

/-- The core circle of the strip, parametrised by the real line with period one: the image of
the horizontal axis. -/
def core (t : ℝ) : MoebiusStrip := proj (t, 0)

/-- The core circle is a continuous curve. -/
theorem continuous_core : Continuous core := continuous_proj.comp (by fun_prop)

/-- For a parameter in `[0, 1)` the point of the core circle is `(t, 0)`. -/
theorem core_val {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : (core t).1 = (t, 0) := by
  rw [core, proj_eq_of_mem_Ico (n := 0) (by simpa using ht), glide_zero]

/-- The core circle closes up: its points with parameters `1` and `0` agree. -/
theorem core_one : core 1 = core 0 := by
  apply Subtype.ext
  rw [core_val (t := 0) (by simp), core, proj_eq_of_mem_Ico (n := 1) (by simp)]
  simp [glide]

/-- At a point of the core circle off the seam the preferred chart is the first chart. -/
theorem chartAt_core {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : chartAt (ℝ × ℝ) (core t) = chartA :=
  chartAt_of_pos (by rw [core_val ⟨ht.1.le, ht.2⟩]; exact ht.1)

/-- At the point of the core circle on the seam the preferred chart is the second chart. -/
theorem chartAt_core_zero : chartAt (ℝ × ℝ) (core 0) = chartB :=
  chartAt_of_not_pos (by rw [core_val (by simp)]; simp)

/-- The preferred chart at a point of the core circle off the seam sends it to `(t, 0)`. -/
theorem chartAt_core_apply {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    chartAt (ℝ × ℝ) (core t) (core t) = (t, 0) := by
  rw [chartAt_core ht]
  exact core_val ⟨ht.1.le, ht.2⟩

instance : SecondCountableTopology MoebiusStrip := by
  refine ChartedSpace.secondCountable_of_countable_cover (ℝ × ℝ) (s := {core 0, core (1 / 2)})
    ?_ (Set.to_countable _)
  rw [Set.eq_univ_iff_forall]
  intro p
  simp only [mem_iUnion, exists_prop]
  by_cases hp : 0 < p.1.1
  · refine ⟨core (1 / 2), by simp, ?_⟩
    rw [chartAt_core ⟨by norm_num, by norm_num⟩]
    exact hp
  · refine ⟨core 0, by simp, ?_⟩
    rw [chartAt_core_zero]
    show p.1.1 ≠ 1 / 2
    linarith

/-- Between two points of the core circle off the seam the change of tangent coordinates is
the identity. -/
theorem tangentCoordChange_core_core {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    tangentCoordChange 𝓘(ℝ, ℝ × ℝ) (core s) (core t) (core s) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  rw [← glideDeriv_zero]
  apply tangentCoordChange_eq_glideDeriv
  rw [chartAt_core_apply hs, chartAt_core ht]
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
    (show ((s, 0) : ℝ × ℝ) ∈ Prod.fst ⁻¹' Ioo (0 : ℝ) 1 from hs)] with q hq
  exact coordA_proj (n := 0) (by simpa using hq)

/-- From a point of the core circle just after the seam to the seam point the change of
tangent coordinates is the identity. -/
theorem tangentCoordChange_core_zero_of_lt {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    tangentCoordChange 𝓘(ℝ, ℝ × ℝ) (core s) (core 0) (core s) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  rw [← glideDeriv_zero]
  apply tangentCoordChange_eq_glideDeriv
  rw [chartAt_core_apply ⟨hs.1, by linarith [hs.2]⟩, chartAt_core_zero]
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
    (show ((s, 0) : ℝ × ℝ) ∈ Prod.fst ⁻¹' Ioo (0 : ℝ) (1 / 2) from hs)] with q hq
  exact (coordB_proj (m := 0) (by constructor <;> simp <;> linarith [hq.1, hq.2])).2

/-- From a point of the core circle just before the seam to the seam point the change of
tangent coordinates is the reflection `glideDeriv 1`, of determinant `-1`. -/
theorem tangentCoordChange_core_zero_of_gt {s : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) :
    tangentCoordChange 𝓘(ℝ, ℝ × ℝ) (core s) (core 0) (core s) = glideDeriv 1 := by
  apply tangentCoordChange_eq_glideDeriv
  rw [chartAt_core_apply ⟨by linarith [hs.1], hs.2⟩, chartAt_core_zero]
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
    (show ((s, 0) : ℝ × ℝ) ∈ Prod.fst ⁻¹' Ioo (1 / 2 : ℝ) 1 from hs)] with q hq
  exact (coordB_proj (m := 1) (by constructor <;> push_cast <;> linarith [hq.1, hq.2])).2

/-- An orientation of a vector space pushed forward by a linear equivalence that is the
identity map is unchanged. -/
theorem eq_of_map_of_eq_id {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o₁ o₂ : _root_.Orientation ℝ E ι} {L : E →L[ℝ] E}
    (h : ∃ A : E ≃ₗ[ℝ] E, (∀ v, A v = L v) ∧ _root_.Orientation.map ι A o₁ = o₂)
    (hL : L = ContinuousLinearMap.id ℝ E) : o₁ = o₂ := by
  obtain ⟨A, hA, rfl⟩ := h
  have : A = LinearEquiv.refl ℝ E := by
    ext v
    simp [hA, hL]
  rw [this, _root_.Orientation.map_refl]
  rfl

/-- An orientation of a vector space pushed forward by a linear equivalence of negative
determinant is reversed. -/
theorem eq_neg_of_map_of_det_neg {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o₁ o₂ : _root_.Orientation ℝ E ι} {L : E →L[ℝ] E}
    (h : ∃ A : E ≃ₗ[ℝ] E, (∀ v, A v = L v) ∧ _root_.Orientation.map ι A o₁ = o₂)
    (hcard : Fintype.card ι = Module.finrank ℝ E)
    (hL : LinearMap.det (L : E →ₗ[ℝ] E) < 0) : o₂ = -o₁ := by
  obtain ⟨A, hA, rfl⟩ := h
  rw [_root_.Orientation.map_eq_neg_iff_det_neg _ _ hcard]
  have : (A : E →ₗ[ℝ] E) = L := LinearMap.ext hA
  rw [this]
  exact hL

/-- The strip carries no coherent field of orientations: there is no choice of an orientation
of the tangent plane at every point such that, near each point `x₀`, the change of tangent
coordinates to the preferred chart at `x₀` carries the orientation at `x` to the orientation at
`x₀`.  Going once around the core circle reverses any such field. -/
theorem not_exists_coherent_orientation :
    ¬ ∃ f : MoebiusStrip → _root_.Orientation ℝ (ℝ × ℝ) (Fin (Module.finrank ℝ (ℝ × ℝ))),
      ∀ x₀ : MoebiusStrip, ∀ᶠ x in 𝓝 x₀, ∃ A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ),
        (∀ v, A v = tangentCoordChange 𝓘(ℝ, ℝ × ℝ) x x₀ x v) ∧
          _root_.Orientation.map (Fin (Module.finrank ℝ (ℝ × ℝ))) A (f x) = f x₀ := by
  rintro ⟨f, hf⟩
  -- the field along the core circle is locally constant on `(0, 1)`
  have hloc : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ s in 𝓝 t, f (core s) = f (core t) := by
    intro t ht
    filter_upwards [(continuous_core.tendsto t).eventually (hf (core t)),
      isOpen_Ioo.mem_nhds ht] with s hs hs'
    exact eq_of_map_of_eq_id hs (tangentCoordChange_core_core hs' ht)
  -- hence constant on `(0, 1)`
  have hconst : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, f (core s) = f (core t) := by
    intro s hs t ht
    have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
    have hlc : IsLocallyConstant fun u : Ioo (0 : ℝ) 1 => f (core u) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro u
      exact (continuous_subtype_val.tendsto u).eventually (hloc u u.2)
    exact hlc.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨t, ht⟩
  -- compare with the seam point `core 0 = core 1` from both sides
  have hseam := hf (core 0)
  have h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), f (core s) = f (core 0) := by
    filter_upwards [((continuous_core.tendsto 0).eventually hseam).filter_mono
      nhdsWithin_le_nhds, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs hs'
    exact eq_of_map_of_eq_id hs (tangentCoordChange_core_zero_of_lt hs')
  have h1 : ∀ᶠ s in 𝓝[<] (1 : ℝ), f (core 0) = -f (core s) := by
    have hcore : Tendsto core (𝓝 1) (𝓝 (core 0)) := by
      rw [← core_one]
      exact continuous_core.tendsto 1
    filter_upwards [(hcore.eventually hseam).filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with s hs hs'
    refine eq_neg_of_map_of_det_neg hs (Fintype.card_fin _) ?_
    rw [tangentCoordChange_core_zero_of_gt hs', det_glideDeriv_one]
    norm_num
  obtain ⟨s₀, hs₀, hs₀'⟩ := (h0.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  obtain ⟨s₁, hs₁, hs₁'⟩ := (h1.and (Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num))).exists
  have h2 : f (core s₀) = f (core s₁) :=
    hconst s₀ ⟨hs₀'.1, by linarith [hs₀'.2]⟩ s₁ ⟨by linarith [hs₁'.1], hs₁'.2⟩
  exact Module.Ray.ne_neg_self _ (h2.symm.trans (hs₀.trans hs₁))

end MoebiusStrip

end Manifold
