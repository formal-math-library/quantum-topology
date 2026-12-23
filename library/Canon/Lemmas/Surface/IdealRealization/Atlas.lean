/-
The charts of the glued space of ideal triangles as partial homeomorphisms, and its atlas.
-/
import Canon.Lemmas.Surface.IdealRealization.Chart

/-!
# The atlas of the glued space of ideal triangles

For a labelling `side : F → Fin 3 → E` in which no edge is a side three times, the chart maps of
`Canon.Lemmas.Surface.IdealRealization.Chart` are partial homeomorphisms from the glued space
`Surface.IdealRealization side` to the half-plane, and their sources cover the glued space.  This
makes the glued space a space with charts in `EuclideanHalfSpace 2`.

## Main definitions

* `Surface.IdealRealization.edgeChart hs f k`: the chart around the side `k` of the face `f`.
* `Surface.IdealRealization.faceChart hs f`: the chart of the interior of the face `f`.
* `Surface.IdealRealization.atlasSet hs`: the set of these charts.
* the instance `ChartedSpace (EuclideanHalfSpace 2) (Surface.IdealRealization side)`, under the
  assumption `Fact (Surface.SideLeTwo side)`.
-/

open Topology Set
open scoped Manifold

noncomputable section

namespace Surface

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-! ### The model half-plane -/

/-- A point of the plane of non-negative height is a point of the half-plane. -/
theorem coe_modelSymm {v : EuclideanSpace ℝ (Fin 2)} (h : 0 ≤ v 0) :
    ((𝓡∂ 2).symm v).1 = v :=
  (𝓡∂ 2).right_inv ⟨⟨v, h⟩, rfl⟩

/-- A point of the half-plane is the point of the half-plane given by its coordinates. -/
theorem modelSymm_coe (y : EuclideanHalfSpace 2) : (𝓡∂ 2).symm y.1 = y :=
  (𝓡∂ 2).left_inv y

/-- The heights of the points of `Surface.edgeRegion` are between `-1` and `1`. -/
theorem edgeRegion_height {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ edgeRegion) :
    -1 < v 0 ∧ v 0 < 1 := by
  obtain ⟨a, b, c, d⟩ := hv
  constructor <;> linarith

/-! ### The chart around a side -/

/-- At a point of the neighbourhood of an edge, the chart map around a side carrying that edge
takes its value in the shifted region `Surface.edgeRegion`, at non-negative height. -/
theorem edgeChartMap_mem (hs : SideLeTwo side) (f : F) (k : Fin 3) {z : IdealRealization side}
    (hz : z ∈ edgeNhd side (side f k)) :
    edgeChartMap hs f k z - edgeShift side f k ∈ edgeRegion ∧ 0 ≤ edgeChartMap hs f k z 0 := by
  obtain ⟨g, x, j, rfl, hj, he⟩ := hz
  rw [edgeChartMap_mk, edgeChartFun_of_nearSide hj he]
  obtain ⟨h1, h2⟩ := sideCoord_mem_edgeRegion x.2 hj
  have h3 := edgeShift_zero_nonneg (side := side) f k
  split_ifs with h
  · refine ⟨by simpa using h1, ?_⟩
    rw [PiLp.add_apply]
    linarith
  · rw [edgeShift_of_ne h he]
    refine ⟨by simpa using edgeFlip_mem_edgeRegion h1, ?_⟩
    have h4 := (edgeRegion_height (edgeFlip_mem_edgeRegion h1)).1
    rw [PiLp.add_apply]
    simp only [Matrix.cons_val_zero]
    linarith

/-- Two points of the two sides of an edge, given by coordinates exchanged by the half-turn, are
the same point of the glued space. -/
theorem mkOfPlane_sidePoint_eq {f g : F} {k j : Fin 3} (hne : (g, j) ≠ (f, k))
    (he : side g j = side f k) {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ edgeRegion)
    (h0 : w 0 = 0) :
    mkOfPlane side f (sidePoint k w) = mkOfPlane side g (sidePoint j (edgeFlip w)) := by
  have h1 := sidePoint_mem_idealTriangle hw h0.ge k
  have h2 := sidePoint_mem_idealTriangle (edgeFlip_mem_edgeRegion hw) (by simp [h0]) j
  rw [mkOfPlane_of_mem f h1.1, mkOfPlane_of_mem g h2.1]
  refine mk_eq_mk_of_glued ⟨k, j, fun h => hne h.symm, he.symm, ?_, ?_, ?_, ?_⟩
  · simp [h0]
  · simp [h0]
  · simp [h0]
  · simp [h0]

/-- The partner of a side that is not a boundary side, as a pair different from that side. -/
theorem partner_spec' {f : F} {k : Fin 3} (h : ¬ IsBoundarySide side f k) :
    ((partner side f k).1, (partner side f k).2) ≠ (f, k) ∧
      side (partner side f k).1 (partner side f k).2 = side f k :=
  partner_spec h

/-- The inverse chart around a side at a point at or above the edge. -/
theorem edgeChartInv_of_le {f : F} {k : Fin 3} {v : EuclideanSpace ℝ (Fin 2)}
    (h : edgeShift side f k 0 ≤ v 0) :
    edgeChartInv side f k v = mkOfPlane side f (sidePoint k (v - edgeShift side f k)) := by
  unfold edgeChartInv
  rw [if_pos (Or.inr h)]

/-- The inverse chart around a side at a point below the edge. -/
theorem edgeChartInv_of_lt (hs : SideLeTwo side) {f g : F} {k j : Fin 3}
    (hne : (g, j) ≠ (f, k)) (he : side g j = side f k) {v : EuclideanSpace ℝ (Fin 2)}
    (h : v 0 < edgeShift side f k 0) :
    edgeChartInv side f k v
      = mkOfPlane side g (sidePoint j (edgeFlip (v - edgeShift side f k))) := by
  have hb : ¬ IsBoundarySide side f k := fun hb => hne (hb (g, j) he)
  unfold edgeChartInv
  rw [if_neg (by push Not; exact ⟨hb, h⟩), ← eq_partner hs hne he]

/-- The inverse chart around a side, on the whole region, in terms of another side with the same
label. -/
theorem edgeChartInv_of_ne (hs : SideLeTwo side) {f g : F} {k j : Fin 3}
    (hne : (g, j) ≠ (f, k)) (he : side g j = side f k) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v - edgeShift side f k ∈ edgeRegion) (h : v 0 ≤ edgeShift side f k 0) :
    edgeChartInv side f k v
      = mkOfPlane side g (sidePoint j (edgeFlip (v - edgeShift side f k))) := by
  rcases h.lt_or_eq with h | h
  · exact edgeChartInv_of_lt hs hne he h
  · rw [edgeChartInv_of_le h.ge]
    exact mkOfPlane_sidePoint_eq hne he hv (by rw [PiLp.sub_apply, h, sub_self])

/-- The inverse chart around a boundary side. -/
theorem edgeChartInv_of_boundary {f : F} {k : Fin 3} (hb : IsBoundarySide side f k)
    (v : EuclideanSpace ℝ (Fin 2)) :
    edgeChartInv side f k v = mkOfPlane side f (sidePoint k (v - edgeShift side f k)) := by
  unfold edgeChartInv
  rw [if_pos (Or.inl hb)]

/-- The inverse chart around a side takes its values in the neighbourhood of the edge. -/
theorem edgeChartInv_mem (hs : SideLeTwo side) (f : F) (k : Fin 3)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v - edgeShift side f k ∈ edgeRegion) (h0 : 0 ≤ v 0) :
    edgeChartInv side f k v ∈ edgeNhd side (side f k) := by
  by_cases h : edgeShift side f k 0 ≤ v 0
  · rw [edgeChartInv_of_le h]
    have h1 := sidePoint_mem_idealTriangle hv (by rw [PiLp.sub_apply]; linarith) k
    rw [mkOfPlane_of_mem f h1.1]
    exact ⟨f, _, k, rfl, h1.2, rfl⟩
  · push Not at h
    by_cases hb : IsBoundarySide side f k
    · rw [edgeShift_of_boundary hb] at h
      exact absurd h (not_lt.2 (by simpa using h0))
    · obtain ⟨hp1, hp2⟩ := partner_spec' hb
      rw [edgeChartInv_of_lt hs hp1 hp2 h]
      have h1 := sidePoint_mem_idealTriangle (edgeFlip_mem_edgeRegion hv)
        (by rw [edgeFlip_zero, PiLp.sub_apply]; linarith) (partner side f k).2
      rw [mkOfPlane_of_mem _ h1.1]
      exact ⟨_, _, _, rfl, h1.2, hp2⟩

/-- The inverse chart around a side is a right inverse of the chart map. -/
theorem edgeChartMap_edgeChartInv (hs : SideLeTwo side) (f : F) (k : Fin 3)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v - edgeShift side f k ∈ edgeRegion) (h0 : 0 ≤ v 0) :
    edgeChartMap hs f k (edgeChartInv side f k v) = v := by
  by_cases h : edgeShift side f k 0 ≤ v 0
  · rw [edgeChartInv_of_le h]
    have h1 := sidePoint_mem_idealTriangle hv (by rw [PiLp.sub_apply]; linarith) k
    rw [mkOfPlane_of_mem f h1.1, edgeChartMap_mk, edgeChartFun_self h1.2]
    simp
  · push Not at h
    by_cases hb : IsBoundarySide side f k
    · rw [edgeShift_of_boundary hb] at h
      exact absurd h (not_lt.2 (by simpa using h0))
    · obtain ⟨hp1, hp2⟩ := partner_spec' hb
      rw [edgeChartInv_of_lt hs hp1 hp2 h]
      have h1 := sidePoint_mem_idealTriangle (edgeFlip_mem_edgeRegion hv)
        (by rw [edgeFlip_zero, PiLp.sub_apply]; linarith) (partner side f k).2
      rw [mkOfPlane_of_mem _ h1.1, edgeChartMap_mk, edgeChartFun_of_ne h1.2 hp2 hp1,
        ← edgeShift_of_not_boundary hb]
      simp

/-- The inverse chart around a side is a left inverse of the chart map. -/
theorem edgeChartInv_edgeChartMap (hs : SideLeTwo side) (f : F) (k : Fin 3)
    {z : IdealRealization side} (hz : z ∈ edgeNhd side (side f k)) :
    edgeChartInv side f k (edgeChartMap hs f k z) = z := by
  have hmem := edgeChartMap_mem hs f k hz
  obtain ⟨g, x, j, rfl, hj, he⟩ := hz
  have hx := idealTriangle_sum x.2 j
  rw [edgeChartMap_mk] at hmem ⊢
  by_cases h : (g, j) = (f, k)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [edgeChartFun_self hj, edgeChartInv_of_le]
    · rw [add_sub_cancel_right, sidePoint_sideCoord j hx, mkOfPlane_coe]
    · rw [PiLp.add_apply, sideCoord_zero]
      have := idealTriangle_nonneg x.2 (j + 2)
      linarith
  · rw [edgeChartFun_of_ne hj he h] at hmem ⊢
    have hsh := edgeShift_of_ne h he
    rw [edgeChartInv_of_ne hs h he hmem.1, hsh, add_sub_cancel_right, edgeFlip_edgeFlip,
      sidePoint_sideCoord j hx, mkOfPlane_coe]
    rw [hsh, PiLp.add_apply, edgeFlip_zero, sideCoord_zero]
    have := idealTriangle_nonneg x.2 (j + 2)
    simp only [Matrix.cons_val_zero]
    linarith

open Classical in
/-- The chart map around a side is continuous on the neighbourhood of the edge. -/
theorem continuousOn_edgeChartMap (hs : SideLeTwo side) (f : F) (k : Fin 3) :
    ContinuousOn (edgeChartMap hs f k) (edgeNhd side (side f k)) := by
  refine continuousOn_of_isOpen (isOpen_edgeNhd hs _) fun g => ?_
  have hopen : IsOpen {x : idealTriangle | mk side g x ∈ edgeNhd side (side f k)} :=
    isOpen_iff.1 (isOpen_edgeNhd hs _) g
  rw [hopen.continuousOn_iff]
  intro x hx
  obtain ⟨j, hj, he⟩ := (mk_mem_edgeNhd_iff hs).1 hx
  have hev : (fun y : idealTriangle => edgeChartMap hs f k (mk side g y)) =ᶠ[𝓝 x]
      fun y : idealTriangle =>
        (if (g, j) = (f, k) then sideCoord j y else edgeFlip (sideCoord j y))
          + edgeShift side f k := by
    filter_upwards [(isOpen_nearSide j).mem_nhds hj] with y hy
    rw [edgeChartMap_mk, edgeChartFun_of_nearSide hy he]
  refine ContinuousAt.congr ?_ hev.symm
  have hc : Continuous fun y : idealTriangle => sideCoord j (y : Fin 3 → ℝ) :=
    (continuous_sideCoord j).comp continuous_subtype_val
  split_ifs
  · exact (hc.add continuous_const).continuousAt
  · exact ((continuous_edgeFlip.comp hc).add continuous_const).continuousAt

/-- The target of the chart around a side is open in the half-plane. -/
theorem isOpen_edgeTarget (side : F → Fin 3 → E) (f : F) (k : Fin 3) :
    IsOpen {y : EuclideanHalfSpace 2 |
      y.1 - edgeShift side f k ∈ edgeRegion} :=
  isOpen_edgeRegion.preimage (continuous_subtype_val.sub continuous_const)

/-- The inverse chart around a side is continuous on the target. -/
theorem continuousOn_edgeChartInv (hs : SideLeTwo side) (f : F) (k : Fin 3) :
    ContinuousOn (fun y : EuclideanHalfSpace 2 => edgeChartInv side f k y.1)
      {y : EuclideanHalfSpace 2 |
        y.1 - edgeShift side f k ∈ edgeRegion} := by
  have hsub : Continuous fun y : EuclideanHalfSpace 2 =>
      y.1 - edgeShift side f k :=
    continuous_subtype_val.sub continuous_const
  have h0 : Continuous fun y : EuclideanHalfSpace 2 => y.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
  by_cases hb : IsBoundarySide side f k
  · have : (fun y : EuclideanHalfSpace 2 => edgeChartInv side f k y.1)
        = fun y : EuclideanHalfSpace 2 =>
          mkOfPlane side f (sidePoint k (y.1 - edgeShift side f k)) :=
      funext fun y => edgeChartInv_of_boundary hb _
    rw [this]
    refine (continuousOn_mkOfPlane side f).comp
      ((continuous_sidePoint k).comp hsub).continuousOn fun y hy => ?_
    refine (sidePoint_mem_idealTriangle hy ?_ k).1
    rw [edgeShift_of_boundary hb, sub_zero]
    exact y.2
  · obtain ⟨hp1, hp2⟩ := partner_spec' hb
    have : (fun y : EuclideanHalfSpace 2 => edgeChartInv side f k y.1)
        = fun y : EuclideanHalfSpace 2 =>
          if edgeShift side f k 0 ≤ y.1 0 then
            mkOfPlane side f (sidePoint k (y.1 - edgeShift side f k))
          else mkOfPlane side (partner side f k).1 (sidePoint (partner side f k).2
            (edgeFlip (y.1 - edgeShift side f k))) := by
      funext y
      split_ifs with h
      · exact edgeChartInv_of_le h
      · exact edgeChartInv_of_lt hs hp1 hp2 (not_le.1 h)
    rw [this]
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro y ⟨hy, hfr⟩
      have : edgeShift side f k 0 = y.1 0 :=
        frontier_le_subset_eq continuous_const h0 hfr
      exact mkOfPlane_sidePoint_eq hp1 hp2 hy (by rw [PiLp.sub_apply, this, sub_self])
    · refine (continuousOn_mkOfPlane side f).comp
        ((continuous_sidePoint k).comp hsub).continuousOn fun y hy => ?_
      have hcl : edgeShift side f k 0 ≤ y.1 0 := by
        have := hy.2
        rw [closure_le_eq continuous_const h0] at this
        exact this
      exact (sidePoint_mem_idealTriangle hy.1 (by rw [PiLp.sub_apply]; linarith) k).1
    · refine (continuousOn_mkOfPlane side _).comp
        ((continuous_sidePoint _).comp (continuous_edgeFlip.comp hsub)).continuousOn
        fun y hy => ?_
      have hcl : y.1 0 ≤ edgeShift side f k 0 := by
        have := closure_lt_subset_le h0 continuous_const
          (by simpa only [not_le] using hy.2 :
            y ∈ closure {y : EuclideanHalfSpace 2 |
              y.1 0 < edgeShift side f k 0})
        exact this
      exact (sidePoint_mem_idealTriangle (edgeFlip_mem_edgeRegion hy.1)
        (by rw [edgeFlip_zero, PiLp.sub_apply]; linarith) _).1

/-- The chart of the glued space around the side `k` of the face `f`, with values in the
half-plane; its source is the set of points near a side carrying the same label. -/
def edgeChart (hs : SideLeTwo side) (f : F) (k : Fin 3) :
    OpenPartialHomeomorph (IdealRealization side) (EuclideanHalfSpace 2) where
  toFun z := (𝓡∂ 2).symm (edgeChartMap hs f k z)
  invFun y := edgeChartInv side f k y.1
  source := edgeNhd side (side f k)
  target := {y | y.1 - edgeShift side f k ∈ edgeRegion}
  map_source' z hz := by
    obtain ⟨h1, h2⟩ := edgeChartMap_mem hs f k hz
    change ((𝓡∂ 2).symm (edgeChartMap hs f k z)).1 - edgeShift side f k ∈ edgeRegion
    rw [coe_modelSymm h2]
    exact h1
  map_target' y hy := edgeChartInv_mem hs f k hy y.2
  left_inv' z hz := by
    obtain ⟨h1, h2⟩ := edgeChartMap_mem hs f k hz
    rw [coe_modelSymm h2]
    exact edgeChartInv_edgeChartMap hs f k hz
  right_inv' y hy := by
    rw [edgeChartMap_edgeChartInv hs f k hy y.2]
    exact modelSymm_coe y
  open_source := isOpen_edgeNhd hs _
  open_target := isOpen_edgeTarget side f k
  continuousOn_toFun := (𝓡∂ 2).continuous_symm.comp_continuousOn (continuousOn_edgeChartMap hs f k)
  continuousOn_invFun := continuousOn_edgeChartInv hs f k

/-! ### The chart of the interior of a face -/

/-- The open triangle of the plane formed by the coordinates, adapted to the side `0`, of the
interior points of the ideal triangle. -/
def faceRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | 0 < v 0 ∧ v 1 < 0 ∧ v 0 - v 1 < 1}

/-- The region `Surface.IdealRealization.faceRegion` is open. -/
theorem isOpen_faceRegion : IsOpen faceRegion := by
  have h0 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 0 := by fun_prop
  have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 1 := by fun_prop
  exact (isOpen_lt continuous_const h0).inter ((isOpen_lt h1 continuous_const).inter
    (isOpen_lt (h0.sub h1) continuous_const))

/-- The coordinates of an interior point of the ideal triangle lie in the face region. -/
theorem sideCoord_mem_faceRegion {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle)
    (hpos : ∀ i, 0 < x i) : sideCoord 0 x ∈ faceRegion := by
  have hs := idealTriangle_sum hx 0
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  simp only [zero_add] at hs
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith

/-- A point of the face region gives an interior point of the ideal triangle. -/
theorem sidePoint_mem_of_faceRegion {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ faceRegion) :
    sidePoint 0 v ∈ idealTriangle ∧ ∀ i, 0 < sidePoint 0 v i := by
  obtain ⟨a, b, c⟩ := hv
  have e0 : sidePoint 0 v 0 = 1 - v 0 + v 1 := sidePoint_self 0 v
  have e1 : sidePoint 0 v 1 = -v 1 := sidePoint_add_one 0 v
  have e2 : sidePoint 0 v 2 = v 0 := sidePoint_add_two 0 v
  have hpos : ∀ i, 0 < sidePoint 0 v i := by
    intro i
    fin_cases i
    · change 0 < sidePoint 0 v 0
      rw [e0]; linarith
    · change 0 < sidePoint 0 v 1
      rw [e1]; linarith
    · change 0 < sidePoint 0 v 2
      rw [e2]; linarith
  refine ⟨⟨⟨fun i => (hpos i).le, ?_⟩, fun i => ?_⟩, hpos⟩
  · rw [Fin.sum_univ_three, e0, e1, e2]; ring
  · fin_cases i
    · change sidePoint 0 v 0 ≠ 1
      rw [e0]; intro h; linarith
    · change sidePoint 0 v 1 ≠ 1
      rw [e1]; intro h; linarith
    · change sidePoint 0 v 2 ≠ 1
      rw [e2]; intro h; linarith

/-- The chart map of the interior of a face at an interior point of that face. -/
theorem faceChartFun_of_pos {f : F} {x : idealTriangle} (hpos : ∀ i, 0 < (x : Fin 3 → ℝ) i) :
    faceChartFun f f x = sideCoord 0 x := by
  unfold faceChartFun
  rw [if_pos ⟨rfl, hpos⟩]

/-- The chart map of the interior of a face is continuous on that interior. -/
theorem continuousOn_faceChartMap (hs : SideLeTwo side) (f : F) :
    ContinuousOn (faceChartMap side f) (faceNhd side f) := by
  refine continuousOn_of_isOpen (isOpen_faceNhd hs f) fun g => ?_
  refine ((continuous_sideCoord 0).comp continuous_subtype_val).continuousOn.congr fun x hx => ?_
  obtain ⟨rfl, hpos⟩ := (mk_mem_faceNhd_iff hs).1 hx
  rw [faceChartMap_mk, faceChartFun_of_pos hpos]
  rfl

/-- The chart of the glued space on the interior of the face `f`, with values in the half-plane:
the coordinates adapted to the side `0` of that face. -/
def faceChart (hs : SideLeTwo side) (f : F) :
    OpenPartialHomeomorph (IdealRealization side) (EuclideanHalfSpace 2) where
  toFun z := (𝓡∂ 2).symm (faceChartMap side f z)
  invFun y := mkOfPlane side f (sidePoint 0 y.1)
  source := faceNhd side f
  target := {y | y.1 ∈ faceRegion}
  map_source' z hz := by
    obtain ⟨x, rfl, hpos⟩ := hz
    have h := sideCoord_mem_faceRegion x.2 hpos
    change ((𝓡∂ 2).symm (faceChartMap side f (mk side f x))).1 ∈ faceRegion
    rw [faceChartMap_mk, faceChartFun_of_pos hpos, coe_modelSymm h.1.le]
    exact h
  map_target' y hy := by
    have h := sidePoint_mem_of_faceRegion hy
    rw [mkOfPlane_of_mem f h.1]
    exact ⟨_, rfl, h.2⟩
  left_inv' z hz := by
    obtain ⟨x, rfl, hpos⟩ := hz
    have h := sideCoord_mem_faceRegion x.2 hpos
    change mkOfPlane side f
      (sidePoint 0 ((𝓡∂ 2).symm (faceChartMap side f (mk side f x))).1) = _
    rw [faceChartMap_mk, faceChartFun_of_pos hpos, coe_modelSymm h.1.le,
      sidePoint_sideCoord 0 (idealTriangle_sum x.2 0), mkOfPlane_coe]
  right_inv' y hy := by
    have h := sidePoint_mem_of_faceRegion hy
    change (𝓡∂ 2).symm (faceChartMap side f (mkOfPlane side f (sidePoint 0 y.1))) = y
    rw [mkOfPlane_of_mem f h.1, faceChartMap_mk, faceChartFun_of_pos h.2, sideCoord_sidePoint]
    exact modelSymm_coe y
  open_source := isOpen_faceNhd hs f
  open_target := isOpen_faceRegion.preimage continuous_subtype_val
  continuousOn_toFun := (𝓡∂ 2).continuous_symm.comp_continuousOn (continuousOn_faceChartMap hs f)
  continuousOn_invFun := (continuousOn_mkOfPlane side f).comp
    ((continuous_sidePoint 0).comp continuous_subtype_val).continuousOn
    fun _ hy => (sidePoint_mem_of_faceRegion hy).1

/-! ### The atlas -/

/-- The charts of the glued space: the charts of the interiors of the faces and the charts around
the sides. -/
def atlasSet (hs : SideLeTwo side) :
    Set (OpenPartialHomeomorph (IdealRealization side) (EuclideanHalfSpace 2)) :=
  {c | (∃ f, c = faceChart hs f) ∨ ∃ f k, c = edgeChart hs f k}

/-- Every point of the glued space is in the source of a chart. -/
theorem exists_chart (hs : SideLeTwo side) (z : IdealRealization side) :
    ∃ c ∈ atlasSet hs, z ∈ c.source := by
  obtain ⟨g, x, rfl⟩ := exists_rep z
  by_cases h : ∀ i, 0 < (x : Fin 3 → ℝ) i
  · exact ⟨faceChart hs g, Or.inl ⟨g, rfl⟩, x, rfl, h⟩
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hi0 : (x : Fin 3 → ℝ) i = 0 := le_antisymm hi (idealTriangle_nonneg x.2 i)
    obtain ⟨k, hk⟩ := exists_side_of_eq_zero hi0
    exact ⟨edgeChart hs g k, Or.inr ⟨g, k, rfl⟩, g, x, k, rfl, nearSide_of_side x.2 hk, rfl⟩

/-- The glued space of ideal triangles, for a labelling in which no edge is a side three times,
has charts in the half-plane: the charts of the interiors of the faces and the charts around the
sides. -/
instance instChartedSpace [hs : Fact (SideLeTwo side)] :
    ChartedSpace (EuclideanHalfSpace 2) (IdealRealization side) where
  atlas := atlasSet hs.out
  chartAt z := (exists_chart hs.out z).choose
  mem_chart_source z := (exists_chart hs.out z).choose_spec.2
  chart_mem_atlas z := (exists_chart hs.out z).choose_spec.1

/-- The preferred chart at a point is one of the charts of the faces and of the sides. -/
theorem chartAt_mem_atlasSet [hs : Fact (SideLeTwo side)] (z : IdealRealization side) :
    chartAt (EuclideanHalfSpace 2) z ∈ atlasSet hs.out :=
  (exists_chart hs.out z).choose_spec.1

end IdealRealization

end Surface
