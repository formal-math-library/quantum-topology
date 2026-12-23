/-
The thickened surface with a dent under a disc: a 2-handle attachment homeomorphic to the
thickened surface.
-/
import Canon.Skein.Relative
import Canon.Lemmas.Skein.SlabBand
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The thickened surface with a dent under a disc

Let `D` be a smooth embedding of the plane in a surface `F`.  In the thickened surface
`F × [0, 1]` consider the complement `N₁` of the open disc times `[0, 1]` and the handle `h`,
the closed disc times `[3/4, 1]`.  Their union is `F × [0, 1]` without the open disc times
`[0, 3/4)`: the thickened surface with a dent in its bottom face under the disc.  This file shows
that `h` is a 2-handle attached to `N₁` along the boundary circle of the disc at height `7/8`,
that the union is homeomorphic to `F × [0, 1]`, and that framed points of `N₁` on the boundary
circle of the disc below height `5/8` are framed points of the union.

The homeomorphism fills the dent.  In the coordinates of the plane it is a rescaling along the
rays from the point `(0, -1)` below the bottom face: the ray of slope `a = ‖v‖ / (t + 1)` meets
the dented region in the heights from `1 / max (4/7) (min 1 a) - 1` to `1`, and this interval is
stretched linearly onto `[0, 1]`, keeping the top.  Where `t + 1 ≤ ‖v‖` nothing moves, so the map
is the identity outside the image of the disc of radius `2`.

## Main definitions

* `Skein.Dent.fill`, `Skein.Dent.dig`: the rescaling along the rays in the plane times the line
  and its inverse.
* `Skein.Dent.fillMap D`, `Skein.Dent.digMap D`: the same maps of `F × [0, 1]`, through `D`.

## Main results

* `Manifold.IsImmersion.isOpenMap_of_finrank_eq`: an immersion of a manifold without boundary in
  a manifold of the same dimension is an open map.
* `Skein.isTwoHandleAttachment_dent`: the handle attachment.
* `Skein.nonempty_homeomorph_dent`: the dented thickened surface is homeomorphic to the
  thickened surface.
* `Skein.isFramedPoints_dent`: framed points on the circle below height `5/8`.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

/-- An immersion of a manifold without boundary in a manifold of the same finite dimension is an
open map: in the charts of the immersion it is a linear isomorphism of the model spaces. -/
theorem Manifold.IsImmersion.isOpenMap_of_finrank_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ E'' G}
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {n : ℕ∞ω} {f : M → N}
    (hf : Manifold.IsImmersion 𝓘(ℝ, E) J n f)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E'') : IsOpenMap f := by
  refine IsOpenMap.of_nhds_le fun x => Filter.le_map fun s hs => ?_
  obtain ⟨F, _, _, hF⟩ := hf.isImmersionAt x
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E'' := FiniteDimensional.complete ℝ E''
  let A : E →L[ℝ] E'' := (hF.equiv : E × F →L[ℝ] E'').comp (ContinuousLinearMap.inl ℝ E F)
  have hAinj : Injective A := fun u u' h => (Prod.mk.inj (hF.equiv.injective h)).1
  have hAopen : IsOpenMap A :=
    A.isOpenMap ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hAinj)
  have hx : x ∈ hF.domChart.source := hF.mem_domChart_source
  have hfx : f x ∈ hF.codChart.source := hF.mem_codChart_source
  have hw : ∀ u ∈ hF.domChart.source,
      hF.codChart.extend J (f u) = A (hF.domChart.extend 𝓘(ℝ, E) u) := by
    intro u hu
    have h := hF.writtenInCharts ((hF.domChart.extend 𝓘(ℝ, E)).map_source
      (by rwa [OpenPartialHomeomorph.extend_source]))
    rw [Function.comp_apply, Function.comp_apply,
      OpenPartialHomeomorph.extend_left_inv _ hu] at h
    exact h
  have h1 : hF.domChart.extend 𝓘(ℝ, E) '' (s ∩ hF.domChart.source) ∈
      𝓝 (hF.domChart.extend 𝓘(ℝ, E) x) :=
    hF.domChart.extend_image_nhds_mem_nhds_of_boundaryless hx
      (Filter.inter_mem hs (hF.domChart.open_source.mem_nhds hx))
  have h2 := hAopen.image_mem_nhds h1
  rw [← hw x hx] at h2
  filter_upwards [(hF.codChart.continuousAt_extend hfx).preimage_mem_nhds h2,
    hF.codChart.open_source.mem_nhds hfx] with y hy hys
  obtain ⟨_, ⟨u, hu, rfl⟩, hAu⟩ := hy
  refine ⟨u, hu.1, (hF.codChart.extend J).injOn ?_ ?_ ((hw u hu.2).trans hAu)⟩
  · rw [OpenPartialHomeomorph.extend_source]
    exact hF.source_subset_preimage_source hu.2
  · rwa [OpenPartialHomeomorph.extend_source]

namespace Skein

namespace Dent

variable {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ}

/-- The slope `‖v‖ / (t + 1)` of the ray from the point `(0, -1)` through `(v, t)`, cut off to the
interval `[4/7, 1]`. -/
def slope (v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  max (4 / 7) (min 1 (‖v‖ / (t + 1)))

/-- The cut-off slope is at least `4/7`. -/
theorem le_slope : 4 / 7 ≤ slope v t := le_max_left _ _

/-- The cut-off slope is at most `1`. -/
theorem slope_le : slope v t ≤ 1 := max_le (by norm_num) (min_le_left _ _)

/-- The cut-off slope is positive. -/
theorem slope_pos : 0 < slope v t := lt_of_lt_of_le (by norm_num) le_slope

/-- Twice the cut-off slope exceeds `1`: the denominator `2 * slope v t - 1` of the filling
height is positive. -/
theorem two_mul_slope_sub_one_pos : 0 < 2 * slope v t - 1 := by
  have := le_slope (v := v) (t := t)
  linarith

/-- Where `t + 1 ≤ ‖v‖` the slope is cut off to `1`. -/
theorem slope_eq_one (ht : 0 < t + 1) (h : t + 1 ≤ ‖v‖) : slope v t = 1 := by
  have h1 : 1 ≤ ‖v‖ / (t + 1) := (one_le_div ht).2 h
  rw [slope, min_eq_left h1]
  exact max_eq_right (by norm_num)

/-- The cut-off slope times `t + 1` is at least `1` at the points of the dented region: those
over the complement of the open unit disc and those at height at least `3/4`. -/
theorem one_le_slope_mul (ht : 0 ≤ t) (h : 1 ≤ ‖v‖ ∨ 3 / 4 ≤ t) : 1 ≤ slope v t * (t + 1) := by
  have ht1 : 0 < t + 1 := by linarith
  rcases h with h | h
  · rcases le_total 1 (‖v‖ / (t + 1)) with h1 | h1
    · rw [slope, min_eq_left h1, max_eq_right (by norm_num)]
      linarith
    · have h2 : ‖v‖ / (t + 1) ≤ slope v t := by
        rw [slope, min_eq_right h1]
        exact le_max_right _ _
      calc (1 : ℝ) ≤ ‖v‖ := h
        _ = ‖v‖ / (t + 1) * (t + 1) := by field_simp
        _ ≤ slope v t * (t + 1) := mul_le_mul_of_nonneg_right h2 ht1.le
  · have := le_slope (v := v) (t := t)
    nlinarith

/-- Conversely, a point with cut-off slope times `t + 1` at least `1` lies over the complement of
the open unit disc or at height at least `3/4`. -/
theorem one_le_norm_or_of_one_le_slope_mul (ht : 0 < t + 1) (h : 1 ≤ slope v t * (t + 1)) :
    1 ≤ ‖v‖ ∨ 3 / 4 ≤ t := by
  by_cases hc : slope v t = 4 / 7
  · right
    rw [hc] at h
    linarith
  · left
    have h1 : slope v t ≤ ‖v‖ / (t + 1) := by
      rcases max_choice (4 / 7 : ℝ) (min 1 (‖v‖ / (t + 1))) with h2 | h2
      · exact absurd h2 hc
      · rw [slope, h2]
        exact min_le_right _ _
    calc (1 : ℝ) ≤ slope v t * (t + 1) := h
      _ ≤ ‖v‖ / (t + 1) * (t + 1) := mul_le_mul_of_nonneg_right h1 ht.le
      _ = ‖v‖ := by field_simp

/-- The slope does not change along a ray from the point `(0, -1)`. -/
theorem slope_smul {t' : ℝ} (ht : 0 < t + 1) (ht' : 0 < t' + 1) :
    slope (((t' + 1) / (t + 1)) • v) t' = slope v t := by
  have h : ‖((t' + 1) / (t + 1)) • v‖ / (t' + 1) = ‖v‖ / (t + 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht' ht)]
    field_simp
  rw [slope, h, slope]

/-- The height to which the point `(v, t)` of the dented region is moved when the dent is
filled. -/
def fillHeight (v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  1 - (1 - t) * slope v t / (2 * slope v t - 1)

/-- The height from which the point `(v, t)` comes when the dent is filled. -/
def digHeight (v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  1 - (1 - t) * (2 * slope v t - 1) / slope v t

/-- The map that fills the dent, in the coordinates of the plane: a rescaling along the rays from
the point `(0, -1)`. -/
def fill (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (((fillHeight p.1 p.2 + 1) / (p.2 + 1)) • p.1, fillHeight p.1 p.2)

/-- The inverse of the map that fills the dent, in the coordinates of the plane. -/
def dig (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (((digHeight p.1 p.2 + 1) / (p.2 + 1)) • p.1, digHeight p.1 p.2)

/-- Filling moves no point of height at most `1` above the top face. -/
theorem fillHeight_le_one (ht : t ≤ 1) : fillHeight v t ≤ 1 := by
  have h : 0 ≤ (1 - t) * slope v t / (2 * slope v t - 1) :=
    div_nonneg (mul_nonneg (by linarith) slope_pos.le) two_mul_slope_sub_one_pos.le
  rw [fillHeight]
  linarith

/-- Filling moves the points of the dented region, those over the complement of the open unit
disc and those at height at least `3/4`, to nonnegative heights. -/
theorem fillHeight_nonneg (ht : 0 ≤ t) (h : 1 ≤ ‖v‖ ∨ 3 / 4 ≤ t) : 0 ≤ fillHeight v t := by
  have h1 := one_le_slope_mul ht h
  have h2 : (1 - t) * slope v t / (2 * slope v t - 1) ≤ 1 := by
    rw [div_le_one two_mul_slope_sub_one_pos]
    linarith
  rw [fillHeight]
  linarith

/-- Digging moves no point of height at most `1` above the top face. -/
theorem digHeight_le_one (ht : t ≤ 1) : digHeight v t ≤ 1 := by
  have h : 0 ≤ (1 - t) * (2 * slope v t - 1) / slope v t :=
    div_nonneg (mul_nonneg (by linarith) two_mul_slope_sub_one_pos.le) slope_pos.le
  rw [digHeight]
  linarith

/-- Digging moves the points of nonnegative height to nonnegative heights. -/
theorem digHeight_nonneg (ht : 0 ≤ t) : 0 ≤ digHeight v t := by
  have h2 : (1 - t) * (2 * slope v t - 1) / slope v t ≤ 1 := by
    rw [div_le_one slope_pos]
    have := slope_le (v := v) (t := t)
    have := two_mul_slope_sub_one_pos (v := v) (t := t)
    nlinarith
  rw [digHeight]
  linarith

/-- The cut-off slope times the height plus one is at least `1` after digging. -/
theorem one_le_slope_mul_digHeight (ht : 0 ≤ t) :
    1 ≤ slope v t * (digHeight v t + 1) := by
  have h1 := slope_pos (v := v) (t := t)
  have h2 := two_mul_slope_sub_one_pos (v := v) (t := t)
  have h3 : slope v t * (digHeight v t + 1) = 2 * slope v t - (1 - t) * (2 * slope v t - 1) := by
    rw [digHeight]
    field_simp
    ring
  rw [h3]
  nlinarith

/-- The height from which digging brings the filled point `Skein.Dent.fill (v, t)` is `t`: on
each ray from the point `(0, -1)` the two rescalings of the heights undo each other. -/
theorem digHeight_fillHeight (ht : 0 < t + 1) (ht' : 0 < fillHeight v t + 1) :
    digHeight (((fillHeight v t + 1) / (t + 1)) • v) (fillHeight v t) = t := by
  have h1 := (slope_pos (v := v) (t := t)).ne'
  have h2 := (two_mul_slope_sub_one_pos (v := v) (t := t)).ne'
  rw [digHeight, slope_smul ht ht', fillHeight]
  generalize slope v t = c at h1 h2
  have h3 : (1 - (1 - (1 - t) * c / (2 * c - 1))) * (2 * c - 1) / c = 1 - t := by
    rw [sub_sub_cancel, div_mul_cancel₀ _ h2, mul_div_cancel_right₀ _ h1]
  rw [h3]
  ring

/-- The height to which filling moves the dug point `Skein.Dent.dig (v, t)` is `t`. -/
theorem fillHeight_digHeight (ht : 0 < t + 1) (ht' : 0 < digHeight v t + 1) :
    fillHeight (((digHeight v t + 1) / (t + 1)) • v) (digHeight v t) = t := by
  have h1 := (slope_pos (v := v) (t := t)).ne'
  have h2 := (two_mul_slope_sub_one_pos (v := v) (t := t)).ne'
  rw [fillHeight, slope_smul ht ht', digHeight]
  generalize slope v t = c at h1 h2
  field_simp
  ring

/-- Digging after filling is the identity, at the points whose height and filled height exceed
`-1`. -/
theorem dig_fill (ht : 0 < t + 1) (ht' : 0 < fillHeight v t + 1) : dig (fill (v, t)) = (v, t) := by
  have h : (t + 1) / (fillHeight v t + 1) * ((fillHeight v t + 1) / (t + 1)) = 1 := by
    field_simp
  simp only [dig, fill, digHeight_fillHeight ht ht', smul_smul, h, one_smul]

/-- Filling after digging is the identity, at the points whose height and dug height exceed
`-1`. -/
theorem fill_dig (ht : 0 < t + 1) (ht' : 0 < digHeight v t + 1) : fill (dig (v, t)) = (v, t) := by
  have h : (t + 1) / (digHeight v t + 1) * ((digHeight v t + 1) / (t + 1)) = 1 := by
    field_simp
  simp only [dig, fill, fillHeight_digHeight ht ht', smul_smul, h, one_smul]

/-- Filling moves nothing where `t + 1 ≤ ‖v‖`. -/
theorem fill_eq_self (ht : 0 < t + 1) (h : t + 1 ≤ ‖v‖) : fill (v, t) = (v, t) := by
  have h1 : fillHeight v t = t := by
    rw [fillHeight, slope_eq_one ht h]
    ring
  simp only [fill, h1, div_self ht.ne', one_smul]

/-- Digging moves nothing where `t + 1 ≤ ‖v‖`. -/
theorem dig_eq_self (ht : 0 < t + 1) (h : t + 1 ≤ ‖v‖) : dig (v, t) = (v, t) := by
  have h1 : digHeight v t = t := by
    rw [digHeight, slope_eq_one ht h]
    ring
  simp only [dig, h1, div_self ht.ne', one_smul]


/-- The cut-off slope is continuous on the plane times `[0, 1]`. -/
theorem continuous_slope :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) × unitInterval => slope p.1 (p.2 : ℝ) :=
  continuous_const.max (continuous_const.min ((continuous_norm.comp continuous_fst).div
    ((continuous_subtype_val.comp continuous_snd).add continuous_const) fun p =>
      (add_pos_of_nonneg_of_pos p.2.2.1 one_pos).ne'))

/-- The filling height is continuous on the plane times `[0, 1]`. -/
theorem continuous_fillHeight :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) × unitInterval => fillHeight p.1 (p.2 : ℝ) :=
  continuous_const.sub (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
    continuous_slope).div ((continuous_const.mul continuous_slope).sub continuous_const)
    fun _ => two_mul_slope_sub_one_pos.ne')

/-- The digging height is continuous on the plane times `[0, 1]`. -/
theorem continuous_digHeight :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) × unitInterval => digHeight p.1 (p.2 : ℝ) :=
  continuous_const.sub (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
    ((continuous_const.mul continuous_slope).sub continuous_const)).div continuous_slope
    fun _ => slope_pos.ne')

/-- The map that fills the dent is continuous on the plane times `[0, 1]`. -/
theorem continuous_fill :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) × unitInterval => fill (p.1, (p.2 : ℝ)) :=
  (((continuous_fillHeight.add continuous_const).div
    ((continuous_subtype_val.comp continuous_snd).add continuous_const) fun p =>
      (add_pos_of_nonneg_of_pos p.2.2.1 one_pos).ne').smul continuous_fst).prodMk
    continuous_fillHeight

/-- The map that digs the dent is continuous on the plane times `[0, 1]`. -/
theorem continuous_dig :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) × unitInterval => dig (p.1, (p.2 : ℝ)) :=
  (((continuous_digHeight.add continuous_const).div
    ((continuous_subtype_val.comp continuous_snd).add continuous_const) fun p =>
      (add_pos_of_nonneg_of_pos p.2.2.1 one_pos).ne').smul continuous_fst).prodMk
    continuous_digHeight

variable {F : Type*} {D : EuclideanSpace ℝ (Fin 2) → F}

open Classical in
/-- The map of the thickened surface `F × [0, 1]` that fills the dent under the disc: over the
image of the plane under `D` it is the rescaling `Skein.Dent.fill` along the rays from the point
`(0, -1)`, read through `D`, and elsewhere it is the identity. -/
def fillMap (D : EuclideanSpace ℝ (Fin 2) → F) (x : F × unitInterval) : F × unitInterval :=
  if x.1 ∈ range D then
    (D (fill (invFun D x.1, (x.2 : ℝ))).1,
      projIcc 0 1 zero_le_one (fill (invFun D x.1, (x.2 : ℝ))).2)
  else x

open Classical in
/-- The map of the thickened surface `F × [0, 1]` that digs the dent under the disc: over the
image of the plane under `D` it is the rescaling `Skein.Dent.dig`, read through `D`, and
elsewhere it is the identity. -/
def digMap (D : EuclideanSpace ℝ (Fin 2) → F) (x : F × unitInterval) : F × unitInterval :=
  if x.1 ∈ range D then
    (D (dig (invFun D x.1, (x.2 : ℝ))).1,
      projIcc 0 1 zero_le_one (dig (invFun D x.1, (x.2 : ℝ))).2)
  else x

/-- For an injective `D`, filling at a point `(D v, t)` over the image of the plane is the
rescaling `Skein.Dent.fill (v, t)` read through `D`, with its height projected to `[0, 1]`. -/
theorem fillMap_apply (hD : Injective D) (v : EuclideanSpace ℝ (Fin 2)) (t : unitInterval) :
    fillMap D (D v, t) =
      (D (fill (v, (t : ℝ))).1, projIcc 0 1 zero_le_one (fill (v, (t : ℝ))).2) := by
  rw [fillMap, if_pos (mem_range_self v), leftInverse_invFun hD v]

/-- For an injective `D`, digging at a point `(D v, t)` over the image of the plane is the
rescaling `Skein.Dent.dig (v, t)` read through `D`, with its height projected to `[0, 1]`. -/
theorem digMap_apply (hD : Injective D) (v : EuclideanSpace ℝ (Fin 2)) (t : unitInterval) :
    digMap D (D v, t) =
      (D (dig (v, (t : ℝ))).1, projIcc 0 1 zero_le_one (dig (v, (t : ℝ))).2) := by
  rw [digMap, if_pos (mem_range_self v), leftInverse_invFun hD v]

/-- Where the filling height lies in `[0, 1]` the projection does nothing: filling at
`(D v, t)` has the height `Skein.Dent.fillHeight v t` itself. -/
theorem fillMap_apply_of_mem (hD : Injective D) {v : EuclideanSpace ℝ (Fin 2)}
    {t : unitInterval} (h : fillHeight v t ∈ Icc (0 : ℝ) 1) :
    fillMap D (D v, t) = (D (fill (v, (t : ℝ))).1, ⟨fillHeight v t, h⟩) := by
  rw [fillMap_apply hD]
  exact congrArg (Prod.mk _) (projIcc_of_mem zero_le_one h)

/-- Where the digging height lies in `[0, 1]` the projection does nothing: digging at
`(D v, t)` has the height `Skein.Dent.digHeight v t` itself. -/
theorem digMap_apply_of_mem (hD : Injective D) {v : EuclideanSpace ℝ (Fin 2)}
    {t : unitInterval} (h : digHeight v t ∈ Icc (0 : ℝ) 1) :
    digMap D (D v, t) = (D (dig (v, (t : ℝ))).1, ⟨digHeight v t, h⟩) := by
  rw [digMap_apply hD]
  exact congrArg (Prod.mk _) (projIcc_of_mem zero_le_one h)

/-- Filling moves no point outside the image of the plane under `D`. -/
theorem fillMap_of_notMem {x : F × unitInterval} (hx : x.1 ∉ range D) : fillMap D x = x := by
  rw [fillMap, if_neg hx]

/-- Digging moves no point outside the image of the plane under `D`. -/
theorem digMap_of_notMem {x : F × unitInterval} (hx : x.1 ∉ range D) : digMap D x = x := by
  rw [digMap, if_neg hx]

/-- The dented thickened surface: the points over the complement of the open unit disc and the
points at height at least `3/4`. -/
theorem mem_dent_iff {x : F × unitInterval} :
    x ∈ (D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval) ∪
        (D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)} ↔
      x.1 ∉ D '' Metric.ball 0 1 ∨ 3 / 4 ≤ (x.2 : ℝ) := by
  simp only [mem_union, mem_prod, mem_compl_iff, mem_univ, and_true, mem_ofPred_eq]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr h.2
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hx : x.1 ∈ D '' Metric.ball 0 1
      · exact Or.inr ⟨image_mono Metric.ball_subset_closedBall hx, h⟩
      · exact Or.inl hx

/-- For an injective `D`, the point `D v` lies outside the image of the open unit disc exactly
when `1 ≤ ‖v‖`. -/
theorem notMem_image_ball_iff (hD : Injective D) {v : EuclideanSpace ℝ (Fin 2)} :
    D v ∉ D '' Metric.ball 0 1 ↔ 1 ≤ ‖v‖ := by
  rw [hD.mem_set_image, mem_ball_zero_iff, not_lt]

/-- Digging the dent maps the thickened surface into the dented thickened surface. -/
theorem digMap_mem (hD : Injective D) (y : F × unitInterval) :
    digMap D y ∈ (D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval) ∪
      (D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)} := by
  rw [mem_dent_iff]
  by_cases hy : y.1 ∈ range D
  · obtain ⟨w, hw⟩ := hy
    obtain ⟨y1, u⟩ := y
    subst hw
    have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    have hd0 := digHeight_nonneg (v := w) hu0
    have hd1 := digHeight_le_one (v := w) hu1
    rw [digMap_apply_of_mem hD ⟨hd0, hd1⟩, notMem_image_ball_iff hD]
    have h := one_le_slope_mul_digHeight (v := w) hu0
    rw [← slope_smul (v := w) (t := (u : ℝ)) (t' := digHeight w u) (by linarith) (by linarith)]
      at h
    exact one_le_norm_or_of_one_le_slope_mul (by linarith) h
  · rw [digMap_of_notMem hy]
    exact Or.inl fun h => hy (image_subset_range _ _ h)

/-- Filling after digging is the identity of the thickened surface `F × [0, 1]`, for an
injective `D`. -/
theorem fillMap_digMap (hD : Injective D) (y : F × unitInterval) :
    fillMap D (digMap D y) = y := by
  by_cases hy : y.1 ∈ range D
  · obtain ⟨w, hw⟩ := hy
    obtain ⟨y1, u⟩ := y
    subst hw
    have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    have hd0 := digHeight_nonneg (v := w) hu0
    have hd1 := digHeight_le_one (v := w) hu1
    have h : fill ((dig (w, (u : ℝ))).1, digHeight w u) = (w, (u : ℝ)) :=
      fill_dig (by linarith) (by linarith)
    rw [digMap_apply_of_mem hD ⟨hd0, hd1⟩, fillMap_apply hD, h, projIcc_val]
  · rw [digMap_of_notMem hy, fillMap_of_notMem hy]

/-- Digging after filling is the identity on the dented thickened surface, for an injective
`D`. -/
theorem digMap_fillMap (hD : Injective D) {x : F × unitInterval}
    (hx : x ∈ (D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval) ∪
      (D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)}) :
    digMap D (fillMap D x) = x := by
  rw [mem_dent_iff] at hx
  by_cases hy : x.1 ∈ range D
  · obtain ⟨v, hv⟩ := hy
    obtain ⟨x1, t⟩ := x
    subst hv
    rw [notMem_image_ball_iff hD] at hx
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hf0 := fillHeight_nonneg (v := v) ht0 hx
    have hf1 := fillHeight_le_one (v := v) ht1
    have h : dig ((fill (v, (t : ℝ))).1, fillHeight v t) = (v, (t : ℝ)) :=
      dig_fill (by linarith) (by linarith)
    rw [fillMap_apply_of_mem hD ⟨hf0, hf1⟩, digMap_apply hD, h, projIcc_val]
  · rw [fillMap_of_notMem hy, digMap_of_notMem hy]


/-- Filling moves nothing outside the image of the closed disc of radius `2`. -/
theorem fillMap_eq_self (hD : Injective D) {x : F × unitInterval}
    (hx : x.1 ∉ D '' Metric.closedBall 0 2) : fillMap D x = x := by
  by_cases hy : x.1 ∈ range D
  · obtain ⟨v, hv⟩ := hy
    obtain ⟨x1, t⟩ := x
    subst hv
    rw [hD.mem_set_image, mem_closedBall_zero_iff, not_le] at hx
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    rw [fillMap_apply hD, fill_eq_self (by linarith) (by linarith), projIcc_val]
  · exact fillMap_of_notMem hy

/-- Digging moves nothing outside the image of the closed disc of radius `2`. -/
theorem digMap_eq_self (hD : Injective D) {x : F × unitInterval}
    (hx : x.1 ∉ D '' Metric.closedBall 0 2) : digMap D x = x := by
  by_cases hy : x.1 ∈ range D
  · obtain ⟨v, hv⟩ := hy
    obtain ⟨x1, t⟩ := x
    subst hv
    rw [hD.mem_set_image, mem_closedBall_zero_iff, not_le] at hx
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    rw [digMap_apply hD, dig_eq_self (by linarith) (by linarith), projIcc_val]
  · exact digMap_of_notMem hy

variable [TopologicalSpace F]

/-- The inverse of an embedding is continuous on its range. -/
theorem continuousOn_invFun (hD : Topology.IsEmbedding D) : ContinuousOn (invFun D) (range D) := by
  rw [hD.isInducing.continuousOn_iff]
  exact continuousOn_id.congr fun x hx => invFun_eq hx

/-- A map of `F × [0, 1]` which over the image of the plane is a continuous map of the plane times
`[0, 1]` read through `D`, and which is the identity outside the image of a closed disc, is
continuous. -/
theorem continuous_of_eqOn [T2Space F] (hD : Topology.IsOpenEmbedding D)
    {g : EuclideanSpace ℝ (Fin 2) × unitInterval → F × unitInterval} (hg : Continuous g)
    {Φ : F × unitInterval → F × unitInterval}
    (h1 : ∀ x : F × unitInterval, x.1 ∈ range D → Φ x = g (invFun D x.1, x.2))
    (h2 : ∀ x : F × unitInterval, x.1 ∉ D '' Metric.closedBall 0 2 → Φ x = x) :
    Continuous Φ := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x.1 ∈ range D
  · have hU : IsOpen {y : F × unitInterval | y.1 ∈ range D} :=
      hD.isOpen_range.preimage continuous_fst
    have h3 : ContinuousOn (fun y : F × unitInterval => (invFun D y.1, y.2))
        {y | y.1 ∈ range D} :=
      ((continuousOn_invFun hD.isEmbedding).comp continuousOn_fst fun y hy => hy).prodMk
        continuousOn_snd
    have h4 : ContinuousOn Φ {y | y.1 ∈ range D} :=
      (hg.comp_continuousOn h3).congr fun y hy => h1 y hy
    exact h4.continuousAt (hU.mem_nhds hx)
  · have hU : IsOpen {y : F × unitInterval | y.1 ∉ D '' Metric.closedBall 0 2} :=
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).image
        hD.continuous).isClosed.isOpen_compl.preimage continuous_fst
    have h4 : ContinuousOn Φ {y | y.1 ∉ D '' Metric.closedBall 0 2} :=
      continuousOn_id.congr fun y hy => h2 y hy
    exact h4.continuousAt (hU.mem_nhds fun h => hx (image_subset_range _ _ h))

/-- Filling the dent is a continuous map of `F × [0, 1]`, for an open embedding `D` of the
plane in a Hausdorff space `F`. -/
theorem continuous_fillMap [T2Space F] (hD : Topology.IsOpenEmbedding D) :
    Continuous (fillMap D) :=
  continuous_of_eqOn hD
    (g := fun p => (D (fill (p.1, (p.2 : ℝ))).1,
      projIcc 0 1 zero_le_one (fill (p.1, (p.2 : ℝ))).2))
    ((hD.continuous.comp (continuous_fst.comp continuous_fill)).prodMk
      (continuous_projIcc.comp (continuous_snd.comp continuous_fill)))
    (fun x hx => by rw [fillMap, if_pos hx]) fun _ hx => fillMap_eq_self hD.injective hx

/-- Digging the dent is a continuous map of `F × [0, 1]`, for an open embedding `D` of the
plane in a Hausdorff space `F`. -/
theorem continuous_digMap [T2Space F] (hD : Topology.IsOpenEmbedding D) :
    Continuous (digMap D) :=
  continuous_of_eqOn hD
    (g := fun p => (D (dig (p.1, (p.2 : ℝ))).1,
      projIcc 0 1 zero_le_one (dig (p.1, (p.2 : ℝ))).2))
    ((hD.continuous.comp (continuous_fst.comp continuous_dig)).prodMk
      (continuous_projIcc.comp (continuous_snd.comp continuous_dig)))
    (fun x hx => by rw [digMap, if_pos hx]) fun _ hx => digMap_eq_self hD.injective hx

/-- The dented thickened surface is homeomorphic to the thickened surface, for an open embedding
`D` of the plane in a Hausdorff space `F`: filling the dent is a homeomorphism, with inverse
digging the dent. -/
def homeomorph [T2Space F] (hD : Topology.IsOpenEmbedding D) :
    ↥((D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval) ∪
      (D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)}) ≃ₜ
      F × unitInterval where
  toFun x := fillMap D x.1
  invFun y := ⟨digMap D y, digMap_mem hD.injective y⟩
  left_inv x := Subtype.ext (digMap_fillMap hD.injective x.2)
  right_inv y := fillMap_digMap hD.injective y
  continuous_toFun := (continuous_fillMap hD).comp continuous_subtype_val
  continuous_invFun := (continuous_digMap hD).subtype_mk _

end Dent

section Surface

open DiscHandle

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {D : EuclideanSpace ℝ (Fin 2) → F}

/-- A smooth embedding of the plane in a surface is an open embedding. -/
theorem isOpenEmbedding_of_isSmoothEmbedding_plane (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) :
    Topology.IsOpenEmbedding D := by
  have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by omega)
  exact .of_isEmbedding_isOpenMap hD.isEmbedding
    (hD.isImmersion.isOpenMap_of_finrank_eq (by rw [finrank_euclideanSpace_fin, hJ]))

/-- The heights `7/8 + z/8` with `z` in `[-1, 1]` are the heights from `3/4` on. -/
theorem setOf_exists_mem_Icc_eq :
    {t : unitInterval | ∃ z ∈ Icc (-1 : ℝ) 1, (t : ℝ) = 7 / 8 + z / 8} =
      {t : unitInterval | 3 / 4 ≤ (t : ℝ)} := by
  ext t
  constructor
  · rintro ⟨z, hz, h⟩
    have := hz.1
    exact le_of_le_of_eq (by linarith) h.symm
  · intro h
    have h' : (3 / 4 : ℝ) ≤ t := h
    exact ⟨8 * (t : ℝ) - 7, ⟨by linarith, by linarith [t.2.2]⟩, by ring⟩

/-- The projection of a point `p` of space to the plane has norm `1` exactly when
`p 0 * p 0 + p 1 * p 1 = 1`. -/
theorem norm_planeProj_eq_one_iff (p : EuclideanSpace ℝ (Fin 3)) :
    ‖planeProj p‖ = 1 ↔ p 0 * p 0 + p 1 * p 1 = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, planeProj_apply_zero, planeProj_apply_one]
  constructor <;> intro h <;> nlinarith

/-- The map `Skein.DiscHandle.discHandleMap D` of the standard handle presents the disc times
`[3/4, 1]` as a 2-handle attached to the complement of the open disc times `[0, 1]` along the
boundary circle of the disc at height `7/8`. -/
theorem isHandleParam_discHandleMap [T2Space F] [IsManifold J ∞ F]
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) :
    IsHandleParam (J.prod (𝓡∂ 1)) ((D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval))
      ((D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)})
      ((D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) = 7 / 8}) (discHandleMap D) := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hS : ∀ p ∈ standardHandle, |p 2| ≤ 1 := fun p hp => hp.2
  have h1 : standardHandle =
      {p | planeProj p ∈ Metric.closedBall 0 1 ∧ p 2 ∈ Icc (-1 : ℝ) 1} := by
    ext p
    simp only [standardHandle, mem_ofPred_eq, mem_closedBall_zero_iff,
      norm_planeProj_le_one_iff, mem_Icc, abs_le]
  have h2 : {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 = 1 ∧ |p 2| ≤ 1} =
      {p | planeProj p ∈ Metric.sphere 0 1 ∧ p 2 ∈ Icc (-1 : ℝ) 1} := by
    ext p
    simp only [mem_ofPred_eq, mem_sphere_zero_iff_norm, norm_planeProj_eq_one_iff, mem_Icc,
      abs_le]
  have h3 : {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 = 1 ∧ p 2 = 0} =
      {p | planeProj p ∈ Metric.sphere 0 1 ∧ p 2 ∈ ({0} : Set ℝ)} := by
    ext p
    simp only [mem_ofPred_eq, mem_sphere_zero_iff_norm, norm_planeProj_eq_one_iff,
      mem_singleton_iff]
  refine ⟨contMDiffOn_discHandleMap hS hD.contMDiff, fun p hp =>
    injective_mfderivWithin_discHandleMap hS hD.contMDiff
      (injective_mfderiv_of_isImmersion (by simp) hD.isImmersion) hp
      (SlabBand.uniqueMDiffOn_solidCylinder p hp),
    discHandleMap_injOn hS hinj, ?_, ?_, ?_⟩
  · rw [h1, image_discHandleMap D _ subset_rfl, setOf_exists_mem_Icc_eq]
  · rw [h2, image_discHandleMap D _ subset_rfl, setOf_exists_mem_Icc_eq,
      ← Metric.closedBall_sdiff_ball, image_sdiff hinj]
    ext x
    simp only [mem_inter_iff, mem_prod, mem_ofPred_eq, mem_compl_iff, mem_univ, and_true,
      mem_sdiff]
    tauto
  · rw [h3, image_discHandleMap D _ (by simp)]
    congr 1
    ext t
    simp

/-- For a smooth embedding `D` of the plane in a surface `F`, the closed disc times `[3/4, 1]`
is a 2-handle attached to the complement of the open disc times `[0, 1]` along the boundary
circle of the disc at height `7/8`: it is the image of the standard handle under
`Skein.DiscHandle.discHandleMap D`. -/
theorem isTwoHandle_dent [T2Space F] [IsManifold J ∞ F] (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) :
    IsTwoHandle (J.prod (𝓡∂ 1)) ((D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval))
      ((D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)})
      ((D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) = 7 / 8}) := by
  have : Module.Finite ℝ E' := Module.finite_of_finrank_pos (by omega)
  have hdim : Module.finrank ℝ (E' × EuclideanSpace ℝ (Fin 1)) = 3 := by
    rw [Module.finrank_prod, hJ, finrank_euclideanSpace_fin]
  exact ⟨hdim, discHandleMap D, isHandleParam_discHandleMap hD⟩

/-- **The handle attachment of the dent.**  For a smooth embedding `D` of the plane in a surface
`F`, the thickened surface with a dent under the disc, the union of the complement of the open
disc times `[0, 1]` and of the closed disc times `[3/4, 1]`, is obtained from the first of them
by attaching the second as a 2-handle along the boundary circle of the disc at height `7/8`. -/
theorem isTwoHandleAttachment_dent [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) :
    IsTwoHandleAttachment (J.prod (𝓡∂ 1))
      ((D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval))
      ((D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)})
      ((D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) = 7 / 8})
      ((D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval) ∪
        (D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)}) :=
  ⟨isTwoHandle_dent hJ hD, rfl⟩

/-- **The dented thickened surface is a thickened surface.**  For a smooth embedding `D` of the
plane in a surface `F`, the thickened surface `F × [0, 1]` without the open disc times
`[0, 3/4)` is homeomorphic to `F × [0, 1]`. -/
theorem nonempty_homeomorph_dent [T2Space F] (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) :
    Nonempty (↥((D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval) ∪
        (D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)}) ≃ₜ
      F × unitInterval) :=
  ⟨Dent.homeomorph (isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD)⟩

/-- The boundary circle of the disc at a height below `3/4` lies on the boundary of the dented
thickened surface: its points are limits of points of the dent. -/
theorem circle_prod_subset_regionBoundary_dent (hD : Continuous D) (hinj : Injective D)
    {x : F × unitInterval} (hx : x.1 ∈ D '' Metric.sphere 0 1) (ht : (x.2 : ℝ) < 3 / 4) :
    x ∈ regionBoundary (J.prod (𝓡∂ 1)) ((D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval) ∪
      (D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)}) := by
  obtain ⟨x1, t⟩ := x
  obtain ⟨u, hu, rfl⟩ := hx
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
  refine Or.inl ⟨subset_closure (Dent.mem_dent_iff.2 (Or.inl ?_)), fun hint => ?_⟩
  · rw [Dent.notMem_image_ball_iff hinj, hu1]
  · have hc : Continuous fun r : ℝ => ((D (r • u), t) : F × unitInterval) :=
      (hD.comp (continuous_id.smul continuous_const)).prodMk continuous_const
    have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), ((D (r • u), t) : F × unitInterval) ∈
        (D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval) ∪
          (D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)} := by
      have h2 : Filter.Tendsto (fun r : ℝ => ((D (r • u), t) : F × unitInterval)) (𝓝[<] 1)
          (𝓝 (D u, t)) := by
        have := hc.continuousAt (x := (1 : ℝ))
        rw [ContinuousAt, one_smul] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact h2.eventually (mem_interior_iff_mem_nhds.1 hint)
    have h3 : ∀ᶠ r in 𝓝[<] (1 : ℝ), |r| < 1 := by
      have : Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
      filter_upwards [this] with r hr
      exact abs_lt.2 hr
    obtain ⟨r, hr, hr'⟩ := (h1.and h3).exists
    rw [Dent.mem_dent_iff, Dent.notMem_image_ball_iff hinj, norm_smul, hu1, mul_one,
      Real.norm_eq_abs] at hr
    rcases hr with hr | hr
    · exact absurd hr' (not_lt.2 hr)
    · exact absurd ht (not_lt.2 hr)

/-- **Framed points of the dent.**  Framed points of the complement of the open disc times
`[0, 1]` which lie on the boundary circle of the disc below height `5/8` are framed points of the
dented thickened surface. -/
theorem isFramedPoints_dent [T2Space F] [IsManifold J ∞ F]
    (hD : Continuous D) (hinj : Injective D) {k : ℕ} {ξ : Fin k → ℝ → F × unitInterval}
    (hξ : IsFramedPoints (J.prod (𝓡∂ 1))
      ((D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval)) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8) :
    IsFramedPoints (J.prod (𝓡∂ 1)) ((D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval) ∪
      (D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)}) ξ :=
  ⟨hξ.1, hξ.2.1, hξ.2.2.1, fun i t ht => circle_prod_subset_regionBoundary_dent hD hinj
    (hc i t ht).1 (by linarith [(hc i t ht).2])⟩

end Surface

end Skein
