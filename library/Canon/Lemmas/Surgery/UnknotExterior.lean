/-
The exterior of the unknot of the 3-sphere and the new solid torus, as closed subsets of `S¹ × S²`.
-/
import Canon.Lemmas.Surgery.UnknotCharts

/-!
# The exterior of the unknot inside `S¹ × S²`

The exterior of the radial tube of the great circle `x₂ = x₃ = 0` of `S³` is the solid torus
`x₂² + x₃² ≥ 1/2`, with boundary torus `x₂² + x₃² = 1/2`, and the longitude of the tube is the
curve `u ↦ (u, 1)/√2`.  The charts of `Canon.Lemmas.Surgery.UnknotCharts` restrict to closed
embeddings of this exterior and of the solid torus `D² × S¹` into `S¹ × S²`, onto the lower and
the upper hemisphere times the circle; they agree along the boundary torus, and the boundary
circle `∂D² × {1}` of the solid torus is glued onto the longitude.

## Main results

* `Surgery.Unknot.extEmb`, `Surgery.Unknot.torusEmb`: the two closed embeddings, with their
  ranges `range_extEmb`, `range_torusEmb` and the images of the boundary tori.
* `Surgery.Unknot.torusEmb_circle_one`: the meridian of the solid torus goes onto the longitude.
* `Surgery.Unknot.hemisphereDisc`: the disc `x₃ = 0`, `x₂ ≥ 0` spanned by the great circle;
  `extEmb_image_union_torusEmb_image`: its part in the exterior together with the meridian disc
  `D² × {1}` of the solid torus is the sphere `{1} × S²`.
* `Surgery.Unknot.exists_tubeFun_eq`, `tubeFun_radSq_lt_iff`, `tubeFun_radSq_eq_iff`: the radial
  tube covers the complement of the other great circle, and the radius of its points.
-/

open Metric

noncomputable section

namespace Surgery.Unknot

/-- The exterior of the radial tube of the great circle: the solid torus `x₂² + x₃² ≥ 1/2` of
`S³`. -/
abbrev Exterior : Type :=
  {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 // 1 / 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2}

/-- The exterior of the radial tube is compact. -/
theorem compactSpace_exterior : CompactSpace Exterior := by
  have hc : Continuous (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 2 ^ 2 + x.1 3 ^ 2) := by
    fun_prop
  have : IsClosed {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 1 / 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2} :=
    isClosed_le continuous_const hc
  exact isCompact_iff_compactSpace.1 this.isCompact

/-- The exterior as a part of the complement of the great circle. -/
def Exterior.toCompl (x : Exterior) : Compl := ⟨x.1, lt_of_lt_of_le (by norm_num) x.2⟩

/-- The longitude of the radial tube: `u ↦ (u, 1)/√2`. -/
def longitude (u : Circle) : Exterior :=
  ⟨tubeFun u 1, by rw [tubeFun_radSq]; norm_num [nsq]⟩

/-- The inclusion of the exterior into the complement of the great circle is continuous. -/
lemma continuous_toCompl : Continuous Exterior.toCompl :=
  Continuous.subtype_mk continuous_subtype_val _

/-- The inclusion of the exterior into the complement of the great circle is injective. -/
lemma injective_toCompl : Function.Injective Exterior.toCompl := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : Compl => z.1) h)

/-- The exterior chart: the restriction of `complEmb` to the exterior of the tube. -/
def extEmb (x : Exterior) : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := complEmb x.toCompl

/-- The closed solid torus chart: the restriction of `fillEmb` to `D² × S¹`. -/
def torusEmb (cv : closedBall (0 : ℂ) 1 × Circle) :
    Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fillEmb (cv.1.1, cv.2)

/-- The exterior chart is a closed embedding into `S¹ × S²`. -/
lemma isClosedEmbedding_extEmb : Topology.IsClosedEmbedding extEmb :=
  have := compactSpace_exterior
  (isOpenEmbedding_complEmb.continuous.comp continuous_toCompl).isClosedEmbedding
    (isOpenEmbedding_complEmb.injective.comp injective_toCompl)

/-- The closed solid torus chart is a closed embedding into `S¹ × S²`. -/
lemma isClosedEmbedding_torusEmb : Topology.IsClosedEmbedding torusEmb := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  have hc : Continuous (fun cv : closedBall (0 : ℂ) 1 × Circle => ((cv.1.1, cv.2) : ℂ × Circle)) := by
    fun_prop
  have hi : Function.Injective
      (fun cv : closedBall (0 : ℂ) 1 × Circle => ((cv.1.1, cv.2) : ℂ × Circle)) := by
    intro a b h
    have h' := Prod.ext_iff.1 h
    exact Prod.ext (Subtype.ext h'.1) h'.2
  exact (isOpenEmbedding_fillEmb.continuous.comp hc).isClosedEmbedding
    (isOpenEmbedding_fillEmb.injective.comp hi)

/-- The exterior chart covers exactly the lower hemisphere times the circle. -/
lemma range_extEmb : Set.range extEmb = {q | q.2.1 2 ≤ 0} := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    show (complEmb x.toCompl).2.1 2 ≤ 0
    rw [complEmb_height]
    have := x.2
    show 1 - 2 * (x.1.1 2 ^ 2 + x.1.1 3 ^ 2) ≤ 0
    linarith
  · intro hq
    have hq' : q.2.1 2 < 1 := lt_of_le_of_lt hq (by norm_num)
    have hx : complEmb (complInv ⟨q, hq'⟩) = q := congrArg Subtype.val (complFun_complInv ⟨q, hq'⟩)
    have hh := complEmb_height (complInv ⟨q, hq'⟩)
    rw [hx] at hh
    refine ⟨⟨(complInv ⟨q, hq'⟩).1, ?_⟩, hx⟩
    have hq0 : q.2.1 2 ≤ 0 := hq
    linarith

/-- The closed solid torus chart covers exactly the upper hemisphere times the circle. -/
lemma range_torusEmb : Set.range torusEmb = {q | 0 ≤ q.2.1 2} := by
  ext q
  constructor
  · rintro ⟨cv, rfl⟩
    exact (fillEmb_height_nonneg_iff _).2 (mem_closedBall_zero_iff.1 cv.1.2)
  · intro hq
    have hq' : -1 < q.2.1 2 := lt_of_lt_of_le (by norm_num) hq
    have hx : fillEmb (fillInv ⟨q, hq'⟩) = q := congrArg Subtype.val (fillFun_fillInv ⟨q, hq'⟩)
    have hn : ‖(fillInv ⟨q, hq'⟩).1‖ ≤ 1 := by
      rw [← fillEmb_height_nonneg_iff, hx]; exact hq
    exact ⟨(⟨(fillInv ⟨q, hq'⟩).1, mem_closedBall_zero_iff.2 hn⟩, (fillInv ⟨q, hq'⟩).2), hx⟩

/-- The boundary torus of the solid torus goes onto the equator times the circle. -/
lemma torusEmb_image_boundary :
    torusEmb '' {x | ‖(x.1 : ℂ)‖ = 1} = {q | q.2.1 2 = 0} := by
  ext q
  constructor
  · rintro ⟨cv, hcv, rfl⟩
    exact (fillEmb_height_eq_zero_iff _).2 hcv
  · intro hq
    have hq0 : q.2.1 2 = 0 := hq
    have hq' : q ∈ Set.range torusEmb := by rw [range_torusEmb]; exact hq0.ge
    obtain ⟨cv, rfl⟩ := hq'
    exact ⟨cv, (fillEmb_height_eq_zero_iff _).1 hq0, rfl⟩

/-- The boundary point `(u, 1)` of the solid torus `D² × S¹`, for `u` on the unit circle, is glued
onto the point `(u, 1)/√2` of the longitude of the radial tube. -/
lemma torusEmb_circle_one (u : Circle) :
    torusEmb (⟨(u : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe u).le⟩, 1) =
      extEmb (longitude u) := by
  have h := fillEmb_eq_complEmb_tubeFun u 1 (r := 1) one_pos
  have e1 : torusEmb (⟨(u : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe u).le⟩, 1) =
      fillEmb (((1 : ℝ) : ℂ) * (u : ℂ), 1) := by
    show fillEmb ((u : ℂ), 1) = _
    simp
  rw [e1, h]
  show complEmb _ = complEmb _
  congr 1
  apply Subtype.ext
  show tubeFun u (((1 : ℝ) : ℂ) * ((1 : Circle) : ℂ)) = tubeFun u 1
  simp

/-- The boundary torus of the exterior of the radial tube: the torus `x₂² + x₃² = 1/2`. -/
def boundaryTorus : Set Exterior := {x | x.1.1 2 ^ 2 + x.1.1 3 ^ 2 = 1 / 2}

/-- The exterior chart maps the boundary torus onto the equator times the circle. -/
lemma extEmb_image_boundaryTorus : extEmb '' boundaryTorus = {q | q.2.1 2 = 0} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    show (complEmb x.toCompl).2.1 2 = 0
    rw [complEmb_height]
    have hx' : x.1.1 2 ^ 2 + x.1.1 3 ^ 2 = 1 / 2 := hx
    show 1 - 2 * (x.1.1 2 ^ 2 + x.1.1 3 ^ 2) = 0
    linarith
  · intro hq
    have hq0 : q.2.1 2 = 0 := hq
    have hq' : q ∈ Set.range extEmb := by rw [range_extEmb]; exact hq0.le
    obtain ⟨x, rfl⟩ := hq'
    refine ⟨x, ?_, rfl⟩
    have hh : (complEmb x.toCompl).2.1 2 = 0 := hq0
    rw [complEmb_height] at hh
    have hh' : 1 - 2 * (x.1.1 2 ^ 2 + x.1.1 3 ^ 2) = 0 := hh
    show x.1.1 2 ^ 2 + x.1.1 3 ^ 2 = 1 / 2
    linarith

/-- A point of `S³` off the great circle `x₀ = x₁ = 0` lies on the radial tube. -/
lemma exists_tubeFun_eq {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y.1 2 ^ 2 + y.1 3 ^ 2 < 1) : ∃ (z : Circle) (w : ℂ), tubeFun z w = y := by
  have h4 := sphere4_sq y
  set a : ℝ := y.1 0 ^ 2 + y.1 1 ^ 2 with ha
  have hapos : 0 < a := by linarith
  set s : ℝ := Real.sqrt a with hs
  have hspos : 0 < s := Real.sqrt_pos.2 hapos
  have hs2 : s ^ 2 = a := Real.sq_sqrt hapos.le
  have hzmem : (⟨y.1 0 / s, y.1 1 / s⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
    rw [mem_circle_iff]
    show (y.1 0 / s) ^ 2 + (y.1 1 / s) ^ 2 = 1
    rw [div_pow, div_pow, ← add_div, hs2, ← ha]
    exact div_self hapos.ne'
  have hn : nsq (⟨y.1 2 / s, y.1 3 / s⟩ : ℂ) = (y.1 2 ^ 2 + y.1 3 ^ 2) / a := by
    show (y.1 2 / s) ^ 2 + (y.1 3 / s) ^ 2 = _
    rw [div_pow, div_pow, ← add_div, hs2]
  have hhyp : hyp (⟨y.1 2 / s, y.1 3 / s⟩ : ℂ) = 1 / s := by
    unfold hyp
    rw [hn]
    have : 1 + (y.1 2 ^ 2 + y.1 3 ^ 2) / a = (1 / s) ^ 2 := by
      rw [div_pow, hs2]; field_simp; linarith
    rw [this, Real.sqrt_sq (by positivity)]
  refine ⟨⟨⟨y.1 0 / s, y.1 1 / s⟩, hzmem⟩, ⟨y.1 2 / s, y.1 3 / s⟩, ?_⟩
  apply Subtype.ext
  ext i
  fin_cases i
  · show (y.1 0 / s) / hyp (⟨y.1 2 / s, y.1 3 / s⟩ : ℂ) = y.1 0
    rw [hhyp]; field_simp
  · show (y.1 1 / s) / hyp (⟨y.1 2 / s, y.1 3 / s⟩ : ℂ) = y.1 1
    rw [hhyp]; field_simp
  · show (y.1 2 / s) / hyp (⟨y.1 2 / s, y.1 3 / s⟩ : ℂ) = y.1 2
    rw [hhyp]; field_simp
  · show (y.1 3 / s) / hyp (⟨y.1 2 / s, y.1 3 / s⟩ : ℂ) = y.1 3
    rw [hhyp]; field_simp

/-- The squared radius of a point of the tube is below `1/2` exactly when `|w| < 1`. -/
lemma tubeFun_radSq_lt_iff (z : Circle) (w : ℂ) :
    (tubeFun z w).1 2 ^ 2 + (tubeFun z w).1 3 ^ 2 < 1 / 2 ↔ ‖w‖ < 1 := by
  have hn := nsq_nonneg w
  rw [tubeFun_radSq, div_lt_div_iff₀ (by positivity) (by norm_num), nsq_eq_norm_sq]
  have h0 := norm_nonneg w
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- The squared radius of a point of the tube is `1/2` exactly when `|w| = 1`. -/
lemma tubeFun_radSq_eq_iff (z : Circle) (w : ℂ) :
    (tubeFun z w).1 2 ^ 2 + (tubeFun z w).1 3 ^ 2 = 1 / 2 ↔ ‖w‖ = 1 := by
  have hn := nsq_nonneg w
  rw [tubeFun_radSq, div_eq_div_iff (by positivity) (by norm_num), nsq_eq_norm_sq]
  have h0 := norm_nonneg w
  constructor
  · intro h; nlinarith
  · intro h; rw [h]; norm_num

/-- The hemisphere disc spanned by the great circle `x₂ = x₃ = 0` of `S³`: the points with
`x₃ = 0` and `x₂ ≥ 0`, a closed disc whose boundary is the great circle. -/
def hemisphereDisc : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := {x | x.1 3 = 0 ∧ 0 ≤ x.1 2}

/-- The chart of the complement of the great circle sends a point to the circle coordinate `1`
exactly when the point lies on the hemisphere disc. -/
lemma complEmb_fst_eq_one_iff (x : Compl) : (complEmb x).1 = 1 ↔ x.1 ∈ hemisphereDisc := by
  have h := rad_pos x.2
  have h2 := rad_sq x.1.1
  have hc : ((complEmb x).1 : ℂ) = ⟨x.1.1 2 / rad x.1.1, x.1.1 3 / rad x.1.1⟩ := rfl
  constructor
  · intro h1
    rw [h1] at hc
    have hre : (1 : ℝ) = x.1.1 2 / rad x.1.1 := by
      simpa using congrArg Complex.re hc
    have him : (0 : ℝ) = x.1.1 3 / rad x.1.1 := by
      simpa using congrArg Complex.im hc
    have h3 : x.1.1 3 = 0 := by
      have := him.symm
      rw [div_eq_zero_iff] at this
      exact this.resolve_right h.ne'
    have h2' : x.1.1 2 = rad x.1.1 := by
      field_simp at hre
      exact hre.symm
    exact ⟨h3, by rw [h2']; exact h.le⟩
  · rintro ⟨h3, h2'⟩
    have h3' : x.1.1 3 = 0 := h3
    have hr : rad x.1.1 = x.1.1 2 := by
      have : rad x.1.1 ^ 2 = x.1.1 2 ^ 2 := by rw [h2, h3']; ring
      exact (sq_eq_sq₀ h.le h2').1 this
    apply Circle.ext
    rw [hc]
    apply Complex.ext
    · show x.1.1 2 / rad x.1.1 = 1
      rw [hr]
      exact div_self (by rw [← hr]; exact h.ne')
    · show x.1.1 3 / rad x.1.1 = 0
      rw [h3', zero_div]

/-- The chart of the exterior carries the part of the hemisphere disc in the exterior onto the
lower hemisphere of the sphere `{1} × S²`. -/
lemma extEmb_image_hemisphereDisc :
    extEmb '' {x | x.1 ∈ hemisphereDisc} = {q | q.1 = 1 ∧ q.2.1 2 ≤ 0} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(complEmb_fst_eq_one_iff x.toCompl).2 hx, ?_⟩
    have : extEmb x ∈ Set.range extEmb := ⟨x, rfl⟩
    rw [range_extEmb] at this
    exact this
  · rintro ⟨h1, h2⟩
    have hq : q ∈ Set.range extEmb := by rw [range_extEmb]; exact h2
    obtain ⟨x, rfl⟩ := hq
    exact ⟨x, (complEmb_fst_eq_one_iff x.toCompl).1 h1, rfl⟩

/-- The chart of the solid torus carries the meridian disc `D² × {1}` onto the upper hemisphere of
the sphere `{1} × S²`. -/
lemma torusEmb_image_meridianDisc :
    torusEmb '' {x | x.2 = 1} = {q | q.1 = 1 ∧ 0 ≤ q.2.1 2} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    have : torusEmb x ∈ Set.range torusEmb := ⟨x, rfl⟩
    rw [range_torusEmb] at this
    exact ⟨hx, this⟩
  · rintro ⟨h1, h2⟩
    have hq : q ∈ Set.range torusEmb := by rw [range_torusEmb]; exact h2
    obtain ⟨x, rfl⟩ := hq
    exact ⟨x, h1, rfl⟩

/-- The part of the hemisphere disc in the exterior of the great circle, capped off by the
meridian disc `D² × {1}` of the new solid torus, is the sphere `{1} × S²` of `S¹ × S²`. -/
lemma extEmb_image_union_torusEmb_image :
    extEmb '' {x | x.1 ∈ hemisphereDisc} ∪ torusEmb '' {x | x.2 = 1} = {q | q.1 = 1} := by
  rw [extEmb_image_hemisphereDisc, torusEmb_image_meridianDisc]
  ext q
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    rcases le_total (q.2.1 2) 0 with h0 | h0
    · exact Or.inl ⟨h, h0⟩
    · exact Or.inr ⟨h, h0⟩

end Surgery.Unknot

end
