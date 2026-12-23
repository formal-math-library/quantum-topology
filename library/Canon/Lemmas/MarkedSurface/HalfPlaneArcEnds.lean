/-
The end points of the unit interval and the strands at the ends of the model arcs of the closed
half-plane.
-/
import Canon.Lemmas.Manifold.IccInterior
import Canon.Lemmas.MarkedSurface.HalfPlaneDiscPreimage
import Canon.Skein.MulticurveStrand

/-!
# The ends of the model arcs of the closed half-plane

For tests about the ends of an arc: the two boundary points of the unit interval with their
labels, and the strands at the ends of two arcs in the closed half-plane. The tangent arc is the
circle of radius one about `(1, 0)`, run once from `origin` back to `origin`; near `origin` it has
two strands, one at each end of the interval. The half circle from `south` to `north` has one
strand near `north`.

## Main results

* `Manifold.HalfPlane.iccEnds`: the two boundary points of the unit interval, `0` labelled `0`
  and `1` labelled `1`.
* `Manifold.HalfPlane.isCurve_tangentArc`: the tangent arc is a curve in the closed half-plane
  with the one marked point `origin`.
* `Manifold.HalfPlane.isStrand_tangentArc_bot`, `Manifold.HalfPlane.isStrand_tangentArc_top`: for
  the half-disc of radius `1` about `origin`, the strands of the tangent arc near `origin` are its
  first sixth and its last sixth.
* `Manifold.HalfPlane.dist_semicircle_north_le_one_iff`: the part of the half circle within
  distance `1` of `north` is its last third.
-/

open Set
open scoped Manifold ContDiff Real

namespace Manifold.HalfPlane

open Skein.MulticurveStrand

attribute [local instance] HalfPlane.t2Space

/-- The least point of the unit interval is a boundary point. -/
theorem bot_mem_boundary_Icc : (⊥ : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
  rw [boundary_Icc]
  exact mem_insert _ _

/-- The greatest point of the unit interval is a boundary point. -/
theorem top_mem_boundary_Icc : (⊤ : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
  rw [boundary_Icc]
  exact mem_insert_of_mem _ rfl

/-- The two end points of the unit interval are different. -/
theorem Icc_bot_ne_top : (⊥ : Icc (0 : ℝ) 1) ≠ ⊤ := fun h => by
  have := congrArg Subtype.val h
  rw [Icc.coe_bot, Icc.coe_top] at this
  exact zero_ne_one this

/-- The two boundary points of the unit interval with their labels: the point `0` has the label
`0` and the point `1` has the label `1`. -/
noncomputable def iccEnds : Fin 2 ≃ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) where
  toFun i := if i = 0 then ⟨⊥, bot_mem_boundary_Icc⟩ else ⟨⊤, top_mem_boundary_Icc⟩
  invFun t := if (t : Icc (0 : ℝ) 1) = ⊥ then 0 else 1
  left_inv i := by
    fin_cases i
    · simp
    · simp [Icc_bot_ne_top.symm]
  right_inv t := by
    obtain ⟨t, ht⟩ := t
    have ht' := ht
    rw [boundary_Icc] at ht'
    rcases ht' with rfl | rfl
    · simp
    · simp [Icc_bot_ne_top.symm]

/-- The boundary point with the label `0` is the point `0` of the unit interval. -/
theorem iccEnds_zero : (iccEnds 0 : Icc (0 : ℝ) 1) = ⊥ := by
  simp [iccEnds]

/-- The boundary point with the label `1` is the point `1` of the unit interval. -/
theorem iccEnds_one : (iccEnds 1 : Icc (0 : ℝ) 1) = ⊤ := by
  simp [iccEnds]

/-- The square of the distance from a point of the tangent arc to `origin`. -/
theorem dist_tangentArc_origin_sq (t : Icc (0 : ℝ) 1) :
    dist (tangentArc t).val origin.val ^ 2 = 2 - 2 * Real.cos (2 * π * t) := by
  rw [dist_sq_eq]
  change (tangentPath t 0 - origin.val 0) ^ 2 + (tangentPath t 1 - origin.val 1) ^ 2 = _
  rw [tangentPath_apply_zero, tangentPath_apply_one]
  simp only [origin, PiLp.zero_apply]
  nlinarith [Real.sin_sq_add_cos_sq (2 * π * t)]

/-- The points of the tangent arc within distance `1` of `origin` are those with parameter at
most `1 / 6` or at least `5 / 6`. -/
theorem dist_tangentArc_origin_le_one_iff (t : Icc (0 : ℝ) 1) :
    dist (tangentArc t).val origin.val ≤ 1 ↔ (t : ℝ) ≤ 1 / 6 ∨ 5 / 6 ≤ (t : ℝ) := by
  have h := dist_tangentArc_origin_sq t
  have hd := dist_nonneg (x := (tangentArc t).val) (y := origin.val)
  have hpi := Real.pi_pos
  have h3 : π / 3 ∈ Icc 0 π := ⟨by positivity, by linarith⟩
  have hle : dist (tangentArc t).val origin.val ≤ 1 ↔ 1 / 2 ≤ Real.cos (2 * π * t) := by
    constructor
    · intro h1
      nlinarith
    · intro h1
      nlinarith
  rw [hle]
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · have hmem : 2 * π * (t : ℝ) ∈ Icc 0 π := ⟨by nlinarith [t.2.1], by nlinarith⟩
    have hcos : (1 / 2 ≤ Real.cos (2 * π * t)) ↔ 2 * π * (t : ℝ) ≤ π / 3 := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.le_iff_ge h3 hmem
    rw [hcos]
    constructor
    · intro h1
      left
      nlinarith
    · rintro (h1 | h1)
      · nlinarith
      · linarith
  · have hmem : 2 * π * (1 - (t : ℝ)) ∈ Icc 0 π := ⟨by nlinarith [t.2.2], by nlinarith⟩
    have hflip : Real.cos (2 * π * t) = Real.cos (2 * π * (1 - (t : ℝ))) := by
      rw [show 2 * π * (1 - (t : ℝ)) = 2 * π - 2 * π * t by ring, Real.cos_two_pi_sub]
    have hcos : (1 / 2 ≤ Real.cos (2 * π * (1 - (t : ℝ)))) ↔ 2 * π * (1 - (t : ℝ)) ≤ π / 3 := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.le_iff_ge h3 hmem
    rw [hflip, hcos]
    constructor
    · intro h1
      right
      nlinarith
    · rintro (h1 | h1)
      · linarith
      · nlinarith

/-- The part of the tangent arc within distance `1` of `origin` consists of its first sixth and
its last sixth. -/
theorem preimage_tangentArc_origin_one :
    tangentArc ⁻¹' {q : EuclideanHalfSpace 2 | dist q.val origin.val ≤ 1} =
      {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 6} ∪ {t : Icc (0 : ℝ) 1 | 5 / 6 ≤ (t : ℝ)} :=
  ext fun t => dist_tangentArc_origin_le_one_iff t

/-- The first sixth of the unit interval is connected. -/
theorem isPreconnected_setOf_le_one_sixth :
    IsPreconnected {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 6} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  convert isPreconnected_Icc (a := (0 : ℝ)) (b := 1 / 6) using 1
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t.2.1, ht⟩
  · rintro ⟨h0, h1⟩
    exact ⟨⟨u, h0, h1.trans (by norm_num)⟩, h1, rfl⟩

/-- The last sixth of the unit interval is connected. -/
theorem isPreconnected_setOf_five_sixths_le :
    IsPreconnected {t : Icc (0 : ℝ) 1 | 5 / 6 ≤ (t : ℝ)} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  convert isPreconnected_Icc (a := (5 / 6 : ℝ)) (b := 1) using 1
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨ht, t.2.2⟩
  · rintro ⟨h0, h1⟩
    exact ⟨⟨u, le_trans (by norm_num) h0, h1⟩, h0, rfl⟩

/-- The last third of the unit interval is connected. -/
theorem isPreconnected_setOf_two_thirds_le :
    IsPreconnected {t : Icc (0 : ℝ) 1 | 2 / 3 ≤ (t : ℝ)} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  convert isPreconnected_Icc (a := (2 / 3 : ℝ)) (b := 1) using 1
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨ht, t.2.2⟩
  · rintro ⟨h0, h1⟩
    exact ⟨⟨u, le_trans (by norm_num) h0, h1⟩, h0, rfl⟩

/-- In the union of the first and the last sixth of the unit interval, the connected component
of the point `0` is the first sixth. -/
theorem connectedComponentIn_sixths_bot :
    connectedComponentIn ({t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 6} ∪
      {t : Icc (0 : ℝ) 1 | 5 / 6 ≤ (t : ℝ)}) ⊥ = {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 6} := by
  have hbot : (⊥ : Icc (0 : ℝ) 1) ∈ {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 6} := by
    change ((⊥ : Icc (0 : ℝ) 1) : ℝ) ≤ 1 / 6
    rw [Icc.coe_bot]
    norm_num
  refine subset_antisymm ?_
    (isPreconnected_setOf_le_one_sixth.subset_connectedComponentIn hbot subset_union_left)
  have hopen1 : IsOpen {t : Icc (0 : ℝ) 1 | (t : ℝ) < 1 / 2} :=
    isOpen_lt continuous_subtype_val continuous_const
  have hopen2 : IsOpen {t : Icc (0 : ℝ) 1 | 1 / 2 < (t : ℝ)} :=
    isOpen_lt continuous_const continuous_subtype_val
  have hsub : ({t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 6} ∪ {t : Icc (0 : ℝ) 1 | 5 / 6 ≤ (t : ℝ)}) ⊆
      {t : Icc (0 : ℝ) 1 | (t : ℝ) < 1 / 2} ∪ {t : Icc (0 : ℝ) 1 | 1 / 2 < (t : ℝ)} := by
    rintro t (ht | ht)
    · exact Or.inl (show (t : ℝ) < 1 / 2 from
        lt_of_le_of_lt (show (t : ℝ) ≤ 1 / 6 from ht) (by norm_num))
    · exact Or.inr (show 1 / 2 < (t : ℝ) from
        lt_of_lt_of_le (by norm_num) (show 5 / 6 ≤ (t : ℝ) from ht))
  have hleft := isPreconnected_connectedComponentIn.subset_left_of_subset_union hopen1 hopen2
    (disjoint_left.2 fun t (h1 : (t : ℝ) < 1 / 2) (h2 : 1 / 2 < (t : ℝ)) => lt_asymm h1 h2)
    ((connectedComponentIn_subset _ _).trans hsub)
    ⟨⊥, mem_connectedComponentIn (Or.inl hbot), show ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 / 2 from
      lt_of_le_of_lt (show ((⊥ : Icc (0 : ℝ) 1) : ℝ) ≤ 1 / 6 from hbot) (by norm_num)⟩
  intro t ht
  rcases connectedComponentIn_subset _ _ ht with h | h
  · exact h
  · have h1 : (t : ℝ) < 1 / 2 := hleft ht
    have h2 : 5 / 6 ≤ (t : ℝ) := h
    linarith

/-- In the union of the first and the last sixth of the unit interval, the connected component
of the point `1` is the last sixth. -/
theorem connectedComponentIn_sixths_top :
    connectedComponentIn ({t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 6} ∪
      {t : Icc (0 : ℝ) 1 | 5 / 6 ≤ (t : ℝ)}) ⊤ = {t : Icc (0 : ℝ) 1 | 5 / 6 ≤ (t : ℝ)} := by
  have htop : (⊤ : Icc (0 : ℝ) 1) ∈ {t : Icc (0 : ℝ) 1 | 5 / 6 ≤ (t : ℝ)} := by
    change 5 / 6 ≤ ((⊤ : Icc (0 : ℝ) 1) : ℝ)
    rw [Icc.coe_top]
    norm_num
  refine subset_antisymm ?_
    (isPreconnected_setOf_five_sixths_le.subset_connectedComponentIn htop subset_union_right)
  have hopen1 : IsOpen {t : Icc (0 : ℝ) 1 | (t : ℝ) < 1 / 2} :=
    isOpen_lt continuous_subtype_val continuous_const
  have hopen2 : IsOpen {t : Icc (0 : ℝ) 1 | 1 / 2 < (t : ℝ)} :=
    isOpen_lt continuous_const continuous_subtype_val
  have hsub : ({t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 6} ∪ {t : Icc (0 : ℝ) 1 | 5 / 6 ≤ (t : ℝ)}) ⊆
      {t : Icc (0 : ℝ) 1 | (t : ℝ) < 1 / 2} ∪ {t : Icc (0 : ℝ) 1 | 1 / 2 < (t : ℝ)} := by
    rintro t (ht | ht)
    · exact Or.inl (show (t : ℝ) < 1 / 2 from
        lt_of_le_of_lt (show (t : ℝ) ≤ 1 / 6 from ht) (by norm_num))
    · exact Or.inr (show 1 / 2 < (t : ℝ) from
        lt_of_lt_of_le (by norm_num) (show 5 / 6 ≤ (t : ℝ) from ht))
  have hright := isPreconnected_connectedComponentIn.subset_right_of_subset_union hopen1 hopen2
    (disjoint_left.2 fun t (h1 : (t : ℝ) < 1 / 2) (h2 : 1 / 2 < (t : ℝ)) => lt_asymm h1 h2)
    ((connectedComponentIn_subset _ _).trans hsub)
    ⟨⊤, mem_connectedComponentIn (Or.inr htop), show 1 / 2 < ((⊤ : Icc (0 : ℝ) 1) : ℝ) from
      lt_of_lt_of_le (by norm_num) (show 5 / 6 ≤ ((⊤ : Icc (0 : ℝ) 1) : ℝ) from htop)⟩
  intro t ht
  rcases connectedComponentIn_subset _ _ ht with h | h
  · have h1 : 1 / 2 < (t : ℝ) := hright ht
    have h2 : (t : ℝ) ≤ 1 / 6 := h
    linarith
  · exact h

/-- In the closed half-plane with the one marked point `origin`, the tangent arc is a curve: an
arc from `origin` to `origin`. -/
theorem isCurve_tangentArc : IsCurve (𝓡∂ 2) {origin} (𝓡∂ 1) tangentArc := by
  refine ⟨by simp, contMDiff_tangentArc, injective_mfderiv_tangentArc, fun t ht => ?_,
    fun t ht h => ?_⟩
  · rw [boundary_Icc] at ht
    rcases ht with rfl | rfl
    · exact tangentArc_bot
    · exact tangentArc_top
  · obtain ⟨h0, h1⟩ := (mem_interior_Icc_iff t).1 ht
    rcases (tangentArc_eq_origin_iff t).1 h with rfl | rfl
    · rw [Icc.coe_bot] at h0
      exact lt_irrefl _ h0
    · rw [Icc.coe_top] at h1
      exact lt_irrefl _ h1

/-- The half-disc of radius `1` about `origin` is small for the tangent arc: the component of an
end point of the interval in the part of the arc over the half-disc does not contain the other
end point. -/
theorem eq_of_mem_connectedComponentIn_tangentArc (c : Icc (0 : ℝ) 1)
    (hc : tangentArc c = origin) :
    ∀ c' ∈ connectedComponentIn
      (tangentArc ⁻¹' {q : EuclideanHalfSpace 2 | dist q.val origin.val ≤ 1}) c,
      tangentArc c' = origin → c' = c := by
  intro c' hc' hc'o
  rw [preimage_tangentArc_origin_one] at hc'
  rcases (tangentArc_eq_origin_iff c).1 hc with rfl | rfl
  · rcases (tangentArc_eq_origin_iff c').1 hc'o with rfl | rfl
    · rfl
    · rw [connectedComponentIn_sixths_bot] at hc'
      have h : ((⊤ : Icc (0 : ℝ) 1) : ℝ) ≤ 1 / 6 := hc'
      rw [Icc.coe_top] at h
      norm_num at h
  · rcases (tangentArc_eq_origin_iff c').1 hc'o with rfl | rfl
    · rw [connectedComponentIn_sixths_top] at hc'
      have h : 5 / 6 ≤ ((⊥ : Icc (0 : ℝ) 1) : ℝ) := hc'
      rw [Icc.coe_bot] at h
      norm_num at h
    · rfl

/-- In the closed half-plane the set of the points within distance `r > 0` of a point `p` is a
closed coordinate disc about `p`. -/
theorem isCoordinateDisc_dist_le (p : EuclideanHalfSpace 2) {r : ℝ} (hr : 0 < r) :
    IsCoordinateDisc (𝓡∂ 2) p {q : EuclideanHalfSpace 2 | dist q.val p.val ≤ r} := by
  obtain ⟨e, he, hp, hsub, hD⟩ := exists_chart_dist_le p r
  exact ⟨e, he, hp, r, hr, hsub, hD⟩

/-- For the half-disc of radius `1` about `origin`, the first sixth of the tangent arc is a strand
near `origin`: the strand through the point `0` of the interval. -/
theorem isStrand_tangentArc_bot :
    IsStrand (𝓡∂ 2) {origin} (fun _ : Unit => 𝓡∂ 1) (fun _ => tangentArc) origin
      {q : EuclideanHalfSpace 2 | dist q.val origin.val ≤ 1} ()
      {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 6} := by
  refine ⟨by simp, fun _ => isCurve_tangentArc, isCoordinateDisc_dist_le origin one_pos,
    fun _ c hc => eq_of_mem_connectedComponentIn_tangentArc c hc, ⊥, tangentArc_bot, ?_⟩
  rw [preimage_tangentArc_origin_one, connectedComponentIn_sixths_bot]

/-- For the half-disc of radius `1` about `origin`, the last sixth of the tangent arc is a strand
near `origin`: the strand through the point `1` of the interval. -/
theorem isStrand_tangentArc_top :
    IsStrand (𝓡∂ 2) {origin} (fun _ : Unit => 𝓡∂ 1) (fun _ => tangentArc) origin
      {q : EuclideanHalfSpace 2 | dist q.val origin.val ≤ 1} ()
      {t : Icc (0 : ℝ) 1 | 5 / 6 ≤ (t : ℝ)} := by
  refine ⟨by simp, fun _ => isCurve_tangentArc, isCoordinateDisc_dist_le origin one_pos,
    fun _ c hc => eq_of_mem_connectedComponentIn_tangentArc c hc, ⊤, tangentArc_top, ?_⟩
  rw [preimage_tangentArc_origin_one, connectedComponentIn_sixths_top]

/-- The square of the distance from a point of the half circle to `north`. -/
theorem dist_semicircle_north_sq (t : Icc (0 : ℝ) 1) :
    dist (semicircle t).val north.val ^ 2 = 2 + 2 * Real.cos (π * t) := by
  rw [dist_sq_eq]
  change (semicirclePath t 0 - north.val 0) ^ 2 + (semicirclePath t 1 - north.val 1) ^ 2 = _
  rw [semicirclePath_apply_zero, semicirclePath_apply_one]
  simp only [north, PiLp.single_apply]
  norm_num
  nlinarith [Real.sin_sq_add_cos_sq (π * t)]

/-- The points of the half circle within distance `1` of `north` are those with parameter at
least `2 / 3`. -/
theorem dist_semicircle_north_le_one_iff (t : Icc (0 : ℝ) 1) :
    dist (semicircle t).val north.val ≤ 1 ↔ 2 / 3 ≤ (t : ℝ) := by
  have h := dist_semicircle_north_sq t
  have hd := dist_nonneg (x := (semicircle t).val) (y := north.val)
  have hpi := Real.pi_pos
  have ht : π * (t : ℝ) ∈ Icc 0 π := ⟨mul_nonneg hpi.le t.2.1, by nlinarith [t.2.2]⟩
  have h3 : 2 * π / 3 ∈ Icc 0 π := ⟨by positivity, by linarith⟩
  have hval : Real.cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hcos : (Real.cos (π * t) ≤ -(1 / 2)) ↔ 2 * π / 3 ≤ π * (t : ℝ) := by
    rw [← hval]
    exact Real.strictAntiOn_cos.le_iff_ge ht h3
  have hle : dist (semicircle t).val north.val ≤ 1 ↔ Real.cos (π * t) ≤ -(1 / 2) := by
    constructor
    · intro h1
      nlinarith
    · intro h1
      nlinarith
  rw [hle, hcos]
  constructor
  · intro h1
    nlinarith
  · intro h1
    nlinarith

/-- The part of the half circle within distance `1` of `north` is its last third. -/
theorem preimage_semicircle_north_one :
    semicircle ⁻¹' {q : EuclideanHalfSpace 2 | dist q.val north.val ≤ 1} =
      {t : Icc (0 : ℝ) 1 | 2 / 3 ≤ (t : ℝ)} :=
  ext fun t => dist_semicircle_north_le_one_iff t

end Manifold.HalfPlane
