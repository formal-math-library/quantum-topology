/-
Two tetrahedra with a common edge, and the link of a vertex of that edge, which is no surface.
-/
import Canon.Lemmas.NormalSurface.Tetrahedron
import Canon.Manifold3.ProperSurface
import Mathlib.Tactic

/-!
# Two tetrahedra hinged along an edge

The complex `NormalSurface.hingedTetrahedra` has the two tetrahedra `{0, 1, 2, 3}` and
`{1, 2, 4, 5}`, which share only the edge `{1, 2}`; its realisation is not a manifold along that
edge.  The set `x 1 = 1 / 2` meets each tetrahedron in a flat triangle that cuts off the vertex
`1`, and the two triangles have exactly one point in common, their corner on the shared edge.
Removing this point disconnects every small neighbourhood of it, which cannot happen in a surface:
the set is not a compact surface (`NormalSurface.not_isProperSurface_hingedLink`).

This is the support for a test of `TriangulationB.IsNormalSurface`: a set that meets every
tetrahedron in one elementary disc need not be a properly embedded surface.
-/

open Set Topology Metric AbstractSimplicialComplex

namespace NormalSurface


/-- A ball of the closed half-plane around a point `q`, with `q` removed, is preconnected. -/
theorem isPreconnected_halfPlane_ball_diff (q : EuclideanHalfSpace 2) {ε : ℝ} (hε : 0 < ε) :
    IsPreconnected ((Subtype.val ⁻¹' ball q.1 ε : Set (EuclideanHalfSpace 2)) \ {q}) := by
  have hind : IsInducing (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) :=
    Topology.IsInducing.subtypeVal
  rw [← hind.isPreconnected_image]
  set W : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 ≤ y 0} ∩ ball q.1 ε with hW
  have hWconv : Convex ℝ W := by
    refine Convex.inter ?_ (convex_ball _ _)
    intro x hx y hy a b ha hb hab
    have hx' : 0 ≤ x 0 := hx
    have hy' : 0 ≤ y 0 := hy
    change 0 ≤ (a • x + b • y) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    positivity
  have himg : Subtype.val '' ((Subtype.val ⁻¹' ball q.1 ε : Set (EuclideanHalfSpace 2)) \ {q}) =
      W \ {q.1} := by
    ext y
    constructor
    · rintro ⟨z, ⟨hz, hzq⟩, rfl⟩
      exact ⟨⟨z.2, hz⟩, fun h => hzq (Subtype.ext h)⟩
    · rintro ⟨⟨hy0, hy⟩, hyq⟩
      exact ⟨⟨y, hy0⟩, ⟨hy, fun h => hyq (congrArg Subtype.val h)⟩, rfl⟩
  rw [himg]
  set c₁ : EuclideanSpace ℝ (Fin 2) := q.1 + (ε / 3) • EuclideanSpace.single 0 1 with hc₁
  set c₂ : EuclideanSpace ℝ (Fin 2) := c₁ + (ε / 3) • EuclideanSpace.single 1 1 with hc₂
  have hq0 : 0 ≤ q.1 0 := q.2
  have hn0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  have hn1 : ‖(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  have h10 : c₁ 0 = q.1 0 + ε / 3 := by simp [hc₁]
  have h11 : c₁ 1 = q.1 1 := by simp [hc₁]
  have h20 : c₂ 0 = q.1 0 + ε / 3 := by simp [hc₂, hc₁]
  have h21 : c₂ 1 = q.1 1 + ε / 3 := by simp [hc₂, hc₁]
  have hc₁W : c₁ ∈ W := by
    refine ⟨by change 0 ≤ c₁ 0; rw [h10]; positivity, ?_⟩
    rw [mem_ball, dist_eq_norm, hc₁, add_sub_cancel_left, norm_smul, hn0, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hc₂W : c₂ ∈ W := by
    refine ⟨by change 0 ≤ c₂ 0; rw [h20]; positivity, ?_⟩
    rw [mem_ball, dist_eq_norm, hc₂, hc₁, add_assoc, add_sub_cancel_left]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_smul, norm_smul, hn0, hn1, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  have hseg : segment ℝ c₁ c₂ ⊆ W \ {q.1} := by
    intro y hy
    refine ⟨hWconv.segment_subset hc₁W hc₂W hy, ?_⟩
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hy
    intro h
    have h0 := congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z.ofLp) h) 0
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    have h10' : c₁.ofLp 0 = q.1 0 + ε / 3 := h10
    have h20' : c₂.ofLp 0 = q.1 0 + ε / 3 := h20
    rw [h10', h20'] at h0
    have : (u + v) * (q.1 0 + ε / 3) = q.1.ofLp 0 := by linarith
    rw [huv, one_mul] at this
    have h3 : q.1.ofLp 0 = q.1 0 := rfl
    linarith
  -- every point of the punctured set is joined to `c₁` inside it
  have key : ∀ a ∈ W \ {q.1}, ∃ T : Set (EuclideanSpace ℝ (Fin 2)),
      T ⊆ W \ {q.1} ∧ a ∈ T ∧ c₁ ∈ T ∧ IsPreconnected T := by
    rintro a ⟨haW, haq⟩
    have haq' : a ≠ q.1 := haq
    by_cases h1 : a 1 = q.1 1
    · -- the segment from `a` to `c₂` avoids `q`
      refine ⟨segment ℝ a c₂ ∪ segment ℝ c₁ c₂, union_subset ?_ hseg,
        Or.inl (left_mem_segment ℝ a c₂), Or.inr (left_mem_segment ℝ c₁ c₂),
        (convex_segment a c₂).isPreconnected.union c₂ (right_mem_segment ℝ a c₂)
          (right_mem_segment ℝ c₁ c₂) (convex_segment c₁ c₂).isPreconnected⟩
      intro y hy
      refine ⟨hWconv.segment_subset haW hc₂W hy, ?_⟩
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := hy
      intro h
      have hc1 := congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z.ofLp) h) 1
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hc1
      have ha1 : a.ofLp 1 = q.1.ofLp 1 := h1
      have h21' : c₂.ofLp 1 = q.1.ofLp 1 + ε / 3 := h21
      rw [ha1, h21'] at hc1
      have hv0 : v * (ε / 3) = 0 := by
        have h' : (u + v) * q.1.ofLp 1 + v * (ε / 3) = q.1.ofLp 1 := by linarith
        rw [huv, one_mul] at h'
        linarith
      have hv0' : v = 0 := by
        rcases mul_eq_zero.mp hv0 with h | h
        · exact h
        · linarith
      have hu1 : u = 1 := by linarith
      rw [hv0', hu1, one_smul, zero_smul, add_zero] at h
      exact haq' h
    · -- the segment from `a` to `c₁` avoids `q`
      refine ⟨segment ℝ a c₁, ?_, left_mem_segment ℝ a c₁, right_mem_segment ℝ a c₁,
        (convex_segment a c₁).isPreconnected⟩
      intro y hy
      refine ⟨hWconv.segment_subset haW hc₁W hy, ?_⟩
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := hy
      intro h
      have hc1 := congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z.ofLp) h) 1
      have hc0 := congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z.ofLp) h) 0
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hc1 hc0
      have h11' : c₁.ofLp 1 = q.1.ofLp 1 := h11
      have h10' : c₁.ofLp 0 = q.1.ofLp 0 + ε / 3 := h10
      rw [h11'] at hc1
      rw [h10'] at hc0
      have hu0 : u * (a.ofLp 1 - q.1.ofLp 1) = 0 := by
        have h' : u * a.ofLp 1 + (1 - u) * q.1.ofLp 1 = q.1.ofLp 1 := by
          rw [← hc1]
          congr 2
          linarith
        rw [mul_sub]
        linarith
      have hu0' : u = 0 := by
        rcases mul_eq_zero.mp hu0 with h' | h'
        · exact h'
        · exact absurd (sub_eq_zero.mp h') h1
      have hv1 : v = 1 := by linarith
      rw [hu0', hv1, zero_mul, one_mul, zero_add] at hc0
      linarith
  choose! T hTsub haT hcT hTpre using key
  have hU : W \ {q.1} = ⋃ a : ↥(W \ {q.1}), T a.1 := by
    ext y
    simp only [mem_iUnion]
    constructor
    · intro hy
      exact ⟨⟨y, hy⟩, haT y hy⟩
    · rintro ⟨a, hy⟩
      exact hTsub a.1 a.2 hy
  rw [hU]
  by_cases hne : (W \ {q.1}).Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    refine isPreconnected_iUnion ⟨c₁, mem_iInter.mpr fun a => hcT a.1 a.2⟩ fun a => hTpre a.1 a.2
  · rw [← hU, not_nonempty_iff_eq_empty.mp hne]
    exact isPreconnected_empty

/-! ### The complex -/

/-- Two tetrahedra `{0, 1, 2, 3}` and `{1, 2, 4, 5}` that share only the edge `{1, 2}`. -/
def hingedTetrahedra : AbstractSimplicialComplex (Fin 6) :=
  facetComplex {{0, 1, 2, 3}, {1, 2, 4, 5}}

/-- The tetrahedra of `hingedTetrahedra`. -/
theorem mem_hingedTetrahedra_card_four {s : Finset (Fin 6)} :
    s ∈ hingedTetrahedra ∧ s.card = 4 ↔ s = {0, 1, 2, 3} ∨ s = {1, 2, 4, 5} := by
  unfold hingedTetrahedra
  rw [mem_facetComplex_card_four (by decide)]
  simp

/-- The first tetrahedron of `hingedTetrahedra`. -/
def hingeA : {s : Finset (Fin 6) // s ∈ hingedTetrahedra ∧ s.card = 4} :=
  ⟨{0, 1, 2, 3}, mem_hingedTetrahedra_card_four.mpr (Or.inl rfl)⟩

/-- The second tetrahedron of `hingedTetrahedra`. -/
def hingeB : {s : Finset (Fin 6) // s ∈ hingedTetrahedra ∧ s.card = 4} :=
  ⟨{1, 2, 4, 5}, mem_hingedTetrahedra_card_four.mpr (Or.inr rfl)⟩

/-- `hingedTetrahedra` has exactly the two tetrahedra `hingeA` and `hingeB`. -/
theorem eq_hingeA_or_hingeB (s : {s : Finset (Fin 6) // s ∈ hingedTetrahedra ∧ s.card = 4}) :
    s = hingeA ∨ s = hingeB := by
  rcases mem_hingedTetrahedra_card_four.mp s.2 with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- The realisation of `hingedTetrahedra`: the points of the standard simplex that vanish at the
vertices `4` and `5`, or at the vertices `0` and `3`. -/
theorem mem_realization_hingedTetrahedra {x : Fin 6 → ℝ} :
    x ∈ hingedTetrahedra.stdRealization ↔
      x ∈ stdSimplex ℝ (Fin 6) ∧ ((x 4 = 0 ∧ x 5 = 0) ∨ (x 0 = 0 ∧ x 3 = 0)) := by
  simp only [stdRealization, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, hs, hx, h0⟩
    refine ⟨hx, ?_⟩
    rcases hs with ⟨-, ⟨t, ht, hst⟩ | ⟨v, rfl⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Or.inl ⟨h0 4 fun h => absurd (hst h) (by decide),
          h0 5 fun h => absurd (hst h) (by decide)⟩
      · exact Or.inr ⟨h0 0 fun h => absurd (hst h) (by decide),
          h0 3 fun h => absurd (hst h) (by decide)⟩
    · by_cases hv : v = 4 ∨ v = 5
      · refine Or.inr ⟨h0 0 ?_, h0 3 ?_⟩ <;> rcases hv with rfl | rfl <;> decide
      · refine Or.inl ⟨h0 4 ?_, h0 5 ?_⟩
        · simpa using fun h : (4 : Fin 6) = v => hv (Or.inl h.symm)
        · simpa using fun h : (5 : Fin 6) = v => hv (Or.inr h.symm)
  · rintro ⟨hx, h | h⟩
    · refine ⟨{0, 1, 2, 3}, (mem_hingedTetrahedra_card_four.mpr (Or.inl rfl)).1, hx, fun i hi => ?_⟩
      fin_cases i <;> first | exact h.1 | exact h.2 | exact absurd (by decide) hi
    · refine ⟨{1, 2, 4, 5}, (mem_hingedTetrahedra_card_four.mpr (Or.inr rfl)).1, hx, fun i hi => ?_⟩
      fin_cases i <;> first | exact h.1 | exact h.2 | exact absurd (by decide) hi

/-! ### The link of the vertex `1` -/

/-- The set `x 1 = 1 / 2` lies in the union of the two tetrahedra. -/
theorem hingedLink_subset :
    ({x | x.1 1 = 1 / 2} : Set ↥hingedTetrahedra.stdRealization) ⊆
      ⋃ s : {s : Finset (Fin 6) // s ∈ hingedTetrahedra ∧ s.card = 4},
        (TriangulationB.ofComplex hingedTetrahedra).simplex s.1 := by
  intro x _
  rw [mem_iUnion]
  rcases (mem_realization_hingedTetrahedra.mp x.2).2 with h | h
  · refine ⟨hingeA, ?_⟩
    rw [simplex_ofComplex]
    refine ⟨(mem_realization_hingedTetrahedra.mp x.2).1, fun i hi => ?_⟩
    fin_cases i <;> first | exact h.1 | exact h.2 | exact absurd (by decide) hi
  · refine ⟨hingeB, ?_⟩
    rw [simplex_ofComplex]
    refine ⟨(mem_realization_hingedTetrahedra.mp x.2).1, fun i hi => ?_⟩
    fin_cases i <;> first | exact h.1 | exact h.2 | exact absurd (by decide) hi

/-- The part of the set `x 1 = 1 / 2` in the closed simplex spanned by `s` is the flat section of
that simplex by the linear form with coefficient `-1 / 2` at the vertex `1` and `1 / 2` at the
other vertices. -/
theorem hingedLink_inter_simplex (s : Finset (Fin 6)) :
    ({x | x.1 1 = 1 / 2} : Set ↥hingedTetrahedra.stdRealization) ∩
        (TriangulationB.ofComplex hingedTetrahedra).simplex s =
      (TriangulationB.ofComplex hingedTetrahedra).toHomeomorph '' (Subtype.val ⁻¹'
        (id '' {x | x ∈ closedFace s ∧
          ∑ i, (if i = 1 then -(1 - 1 / 2 : ℝ) else 1 / 2) * x i = 0})) := by
  rw [simplex_ofComplex]
  ext x
  simp only [Homeomorph.refl_apply, id_eq, image_id', mem_preimage, mem_ofPred_eq,
    mem_inter_iff]
  have hsum : ∀ y : Fin 6 → ℝ, y ∈ stdSimplex ℝ (Fin 6) →
      ∑ i, (if i = 1 then -(1 - 1 / 2 : ℝ) else 1 / 2) * y i = 1 / 2 - y 1 :=
    fun y hy => sum_ite_mul_eq (1 : Fin 6) (1 / 2) hy.2
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨hx, by rw [hsum _ hx.1, h]; ring⟩
  · rintro ⟨hx, h⟩
    rw [hsum _ hx.1] at h
    exact ⟨by linarith, hx⟩

/-- The corner of the two triangles on the shared edge: the midpoint of the edge `{1, 2}`. -/
theorem hingePoint_mem : (![0, 1 / 2, 1 / 2, 0, 0, 0] : Fin 6 → ℝ) ∈
    hingedTetrahedra.stdRealization := by
  refine mem_realization_hingedTetrahedra.mpr ⟨⟨fun i => ?_, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
  · fin_cases i <;> simp
  · simp [Fin.sum_univ_six]
    norm_num

/-- The part of the set `x 1 = 1 / 2` in each tetrahedron is connected and not empty. -/
theorem isConnected_hingedLink_inter
    (s : {s : Finset (Fin 6) // s ∈ hingedTetrahedra ∧ s.card = 4}) :
    IsConnected (({x | x.1 1 = 1 / 2} : Set ↥hingedTetrahedra.stdRealization) ∩
      (TriangulationB.ofComplex hingedTetrahedra).simplex s.1) := by
  rw [hingedLink_inter_simplex, image_id]
  have hsub : flatSection s.1 (fun i : Fin 6 => if i = 1 then -(1 - 1 / 2 : ℝ) else 1 / 2) ⊆
      (TriangulationB.ofComplex hingedTetrahedra).complex.stdRealization := fun x hx =>
    closedFace_subset_realization _ s.2.1 hx.1
  refine ⟨?_, isPreconnected_image_preimage _ hsub (convex_flatSection _ _).isPreconnected⟩
  rw [image_preimage_nonempty_iff _ hsub]
  refine ⟨![0, 1 / 2, 1 / 2, 0, 0, 0], ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩, ?_⟩
  · fin_cases i <;> simp
  · simp [Fin.sum_univ_six]
    norm_num
  · rcases eq_hingeA_or_hingeB s with rfl | rfl <;>
      fin_cases i <;> first | rfl | exact absurd (by decide) hi
  · simp [Fin.sum_univ_six]
    norm_num

/-- The set `x 1 = 1 / 2` is compact. -/
theorem isCompact_hingedLink :
    IsCompact ({x | x.1 1 = 1 / 2} : Set ↥hingedTetrahedra.stdRealization) := by
  rw [Subtype.isCompact_iff]
  have h : Subtype.val '' ({x | x.1 1 = 1 / 2} : Set ↥hingedTetrahedra.stdRealization) =
      stdSimplex ℝ (Fin 6) ∩ ({x | (x 4 = 0 ∧ x 5 = 0) ∨ (x 0 = 0 ∧ x 3 = 0)} ∩
        {x | x 1 = 1 / 2}) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(mem_realization_hingedTetrahedra.mp y.2).1,
        (mem_realization_hingedTetrahedra.mp y.2).2, hy⟩
    · rintro ⟨hx, h, h1⟩
      exact ⟨⟨x, mem_realization_hingedTetrahedra.mpr ⟨hx, h⟩⟩, h1, rfl⟩
  rw [h]
  refine (isCompact_stdSimplex ℝ (Fin 6)).inter_right (IsClosed.inter ?_ ?_)
  · refine IsClosed.union (IsClosed.inter ?_ ?_) (IsClosed.inter ?_ ?_) <;>
      exact isClosed_eq (continuous_apply _) continuous_const
  · exact isClosed_eq (continuous_apply _) continuous_const

/-- The set `x 1 = 1 / 2` is not a compact surface: no neighbourhood of the corner on the shared
edge is a chart domain, because removing the corner disconnects the set near it, the two
triangles lying on the two sides of the function `x 0 + x 3 - x 4 - x 5`. -/
theorem not_isProperSurface_hingedLink :
    ¬ Manifold3.IsProperSurface
      ({x | x.1 1 = 1 / 2} : Set ↥hingedTetrahedra.stdRealization) := by
  rintro ⟨-, -, hchart, -⟩
  set S : Set ↥hingedTetrahedra.stdRealization := {x | x.1 1 = 1 / 2} with hS
  have hpS : (⟨![0, 1 / 2, 1 / 2, 0, 0, 0], hingePoint_mem⟩ :
      ↥hingedTetrahedra.stdRealization) ∈ S := by
    simp [hS]
  set p : ↥S := ⟨⟨![0, 1 / 2, 1 / 2, 0, 0, 0], hingePoint_mem⟩, hpS⟩ with hp_def
  obtain ⟨φ, hp⟩ := hchart p
  -- a half-disc around `φ p` inside the target of the chart
  obtain ⟨U, hU, hUφ⟩ := isOpen_induced_iff.mp φ.open_target
  have hpU : (φ p).1 ∈ U := by
    have h : φ p ∈ Subtype.val ⁻¹' U := by
      rw [hUφ]
      exact φ.map_source hp
    exact h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ hpU
  set B : Set (EuclideanHalfSpace 2) := Subtype.val ⁻¹' ball (φ p).1 ε with hB
  have hBt : B ⊆ φ.target := fun y hy => by
    rw [← hUφ]
    exact hball hy
  have hBo : IsOpen B := isOpen_ball.preimage continuous_subtype_val
  have hC : IsPreconnected (φ.symm '' (B \ {φ p})) :=
    (isPreconnected_halfPlane_ball_diff (φ p) hε).image _
      (φ.continuousOn_symm.mono (sdiff_subset.trans hBt))
  -- the function that separates the two triangles
  set f : ↥S → ℝ := fun x => x.1.1 0 + x.1.1 3 - x.1.1 4 - x.1.1 5 with hf_def
  have hf : Continuous f := by
    have h : ∀ i : Fin 6, Continuous fun x : ↥S => x.1.1 i := fun i =>
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (((h 0).add (h 3)).sub (h 4)).sub (h 5)
  have hf0 : ∀ x : ↥S, f x = 0 → x = p := by
    intro x hx
    have hx1 : x.1.1 1 = 1 / 2 := x.2
    obtain ⟨⟨hnn, hsum⟩, h⟩ := mem_realization_hingedTetrahedra.mp x.1.2
    rw [Fin.sum_univ_six] at hsum
    have h0 := hnn 0
    have h3 := hnn 3
    have h4 := hnn 4
    have h5 := hnn 5
    have hx' : x.1.1 0 + x.1.1 3 - x.1.1 4 - x.1.1 5 = 0 := hx
    apply Subtype.ext
    apply Subtype.ext
    funext i
    rcases h with ⟨h4', h5'⟩ | ⟨h0', h3'⟩
    · fin_cases i <;> simp [hp_def] <;> linarith
    · fin_cases i <;> simp [hp_def] <;> linarith
  -- the open neighbourhood of `p` that the chart maps into the half-disc
  obtain ⟨W₁, hW₁, hW₁V⟩ := isOpen_induced_iff.mp (φ.isOpen_inter_preimage hBo)
  obtain ⟨W, hW, hWW₁⟩ := isOpen_induced_iff.mp hW₁
  have hmemV : ∀ x : ↥S, x.1.1 ∈ W → x ∈ φ.source ∩ φ ⁻¹' B := fun x hx => by
    rw [← hW₁V, ← hWW₁]
    exact hx
  have hpW : (![0, 1 / 2, 1 / 2, 0, 0, 0] : Fin 6 → ℝ) ∈ W := by
    have h : p ∈ Subtype.val ⁻¹' W₁ := by
      rw [hW₁V]
      exact ⟨hp, mem_ball_self hε⟩
    rw [← hWW₁] at h
    exact h
  have small : ∀ g : ℝ → Fin 6 → ℝ, Continuous g → g 0 ∈ W →
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ g t ∈ W := by
    intro g hg h0
    obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.mp (hW.preimage hg) 0 h0
    refine ⟨min (δ / 2) (1 / 2), by positivity, min_le_right _ _, hδW ?_⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- every point near `p` other than `p` lies in the preconnected set
  have hmemC : ∀ x : ↥S, x.1.1 ∈ W → f x ≠ 0 → x ∈ φ.symm '' (B \ {φ p}) := by
    intro x hx hfx
    obtain ⟨hxs, hxB⟩ := hmemV x hx
    refine ⟨φ x, ⟨hxB, fun h => hfx ?_⟩, φ.left_inv hxs⟩
    rw [φ.injOn hxs hp h]
    simp [hf_def, hp_def]
  -- a point of the first triangle near `p`
  obtain ⟨t, ht0, ht, htW⟩ := small (fun t => ![t, 1 / 2, 1 / 2 - t, 0, 0, 0])
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop) (by simpa using hpW)
  have htR : (![t, 1 / 2, 1 / 2 - t, 0, 0, 0] : Fin 6 → ℝ) ∈ hingedTetrahedra.stdRealization := by
    refine mem_realization_hingedTetrahedra.mpr ⟨⟨fun i => ?_, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
    · fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_six]
      ring
  have htC := hmemC ⟨⟨_, htR⟩, by simp [hS]⟩ htW (by simp [hf_def]; exact ht0.ne')
  -- a point of the second triangle near `p`
  obtain ⟨u, hu0, hu, huW⟩ := small (fun t => ![0, 1 / 2, 1 / 2 - t, 0, t, 0])
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop) (by simpa using hpW)
  have huR : (![0, 1 / 2, 1 / 2 - u, 0, u, 0] : Fin 6 → ℝ) ∈ hingedTetrahedra.stdRealization := by
    refine mem_realization_hingedTetrahedra.mpr ⟨⟨fun i => ?_, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
    · fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_six]
      ring
  have huC := hmemC ⟨⟨_, huR⟩, by simp [hS]⟩ huW (by simp [hf_def]; exact hu0.ne')
  -- between them the function vanishes, at a point that is not `p`
  have h0 : (0 : ℝ) ∈ f '' (φ.symm '' (B \ {φ p})) :=
    (hC.image f hf.continuousOn).Icc_subset (mem_image_of_mem f huC) (mem_image_of_mem f htC)
      ⟨by simp [hf_def]; exact hu0.le, by simp [hf_def]; exact ht0.le⟩
  obtain ⟨y, ⟨d, ⟨hdB, hdp⟩, rfl⟩, hy0⟩ := h0
  refine hdp ?_
  rw [mem_singleton_iff, ← φ.right_inv (hBt hdB), hf0 _ hy0]

end NormalSurface
