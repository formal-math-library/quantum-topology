import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.SideValue
import Mathlib.Topology.DiscreteSubset

/-!
# The function of a side

Values at the lifted vertices telling a set of tetrahedra from the rest extend linearly on the
lifted simplices, and by one or zero on the components over the outside, to a continuous function
on the covering. Its middle levels are compact and locally connected, and if the set is large a
superlevel set is non-compact or reaches the boundary.
-/

open Set Topology Geometry Filter
open scoped Manifold Classical

noncomputable section

namespace Canon.SphereTheorem

variable {M X E : Type*} [TopologicalSpace M] [TopologicalSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {p : X → M} {K K₂ : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}
  {A : Set (Finset X)} {f : X → ℝ}

/-- The linear extension to the lifted simplices of values at their vertices, and elsewhere one on
the components with a vertex of a tetrahedron in the set and zero on the others. -/
def sideMap (p : X → M) (K : SimplicialComplex ℝ E) (ρ : E → M) (A : Set (Finset X)) (f : X → ℝ)
    (z : X) : ℝ :=
  if hz : ∃ P : Finset E × (E → X) × E, P.1 ∈ K.faces ∧ IsSimplexLift p ρ P.1 P.2.1 ∧
      P.2.2 ∈ openFace P.1 ∧ P.2.1 P.2.2 = z then
    ∑ u ∈ hz.choose.1, bary K u hz.choose.2.2 * f (hz.choose.2.1 u)
  else if ∃ q ∈ tetrahedra p K ρ, q ∈ A ∧ ∃ v ∈ q, v ∈ connectedComponentIn (p ⁻¹' outside K ρ) z
    then 1 else 0

variable [ChartedSpace (EuclideanHalfSpace 3) M]

namespace IsCoveredPolyhedron

variable (h : IsCoveredPolyhedron p K K₂ ρ coord)

include h

/-- On a lifted simplex the function is the mean of the values at the vertices. -/
theorem sideMap_lift {s : Finset E} (hs : s ∈ K.faces) {σ : E → X} (hσ : IsSimplexLift p ρ s σ)
    {y : E} (hy : y ∈ convexHull ℝ (s : Set E)) :
    sideMap p K ρ A f (σ y) = ∑ u ∈ s, bary K u y * f (σ u) := by
  obtain ⟨s', hs's, hs'ne, hy'⟩ := exists_mem_openFace hy
  have hs' := K.down_closed hs hs's hs'ne
  have hz : ∃ P : Finset E × (E → X) × E, P.1 ∈ K.faces ∧ IsSimplexLift p ρ P.1 P.2.1 ∧
      P.2.2 ∈ openFace P.1 ∧ P.2.1 P.2.2 = σ y := ⟨(s', σ, y), hs', hσ.mono hs's, hy', rfl⟩
  rw [sideMap, dif_pos hz]
  obtain ⟨ht, hτ, hb, he⟩ := hz.choose_spec
  have hb' := openFace_subset_convexHull _ hb
  have hby : hz.choose.2.2 = y := by
    rw [← h.coord_lift (h.subset ht) hτ hb', he, h.coord_lift (h.subset hs) hσ hy]
  rw [hby] at hb hb' he
  have hts : hz.choose.1 = s' := face_eq_of_mem_openFace ht hs' hb hy'
  rw [hts] at hτ
  rw [hts, hby, ← Finset.sum_subset hs's fun u _ hu ↦ by
    rw [(bary_spec hs' (openFace_subset_convexHull s' hy')).2.1 u hu, zero_mul]]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [h.eqOn_lift hτ (hσ.mono hs's) (openFace_subset_convexHull s' hy') he
    (subset_convexHull ℝ _ hu)]

/-- At a lifted vertex the function has the given value. -/
theorem sideMap_vertex {s : Finset E} (hs : s ∈ K.faces) {σ : E → X} (hσ : IsSimplexLift p ρ s σ)
    {u : E} (hu : u ∈ s) : sideMap p K ρ A f (σ u) = f (σ u) := by
  rw [h.sideMap_lift hs hσ (subset_convexHull ℝ _ hu)]
  exact (vertexMap_eq_sum hs (subset_convexHull ℝ _ hu) _).symm.trans
    (vertexMap_vertex hs hu fun u ↦ f (σ u))

/-- Near a point over the polyhedron the function is a vertex map of the polyhedron. -/
theorem exists_vertexMap_sideMap {z : X} (hz : p z ∈ ρ '' K.space) :
    ∃ P : E → ℝ, ∀ᶠ w in 𝓝 z, p w ∈ ρ '' K.space →
      sideMap p K ρ A f w = vertexMap K P (coord (p w)) := by
  obtain ⟨s, hs, σ, hσ, y, hy, rfl⟩ := h.exists_lift_through hz
  have hy' := openFace_subset_convexHull s hy
  obtain ⟨W, hW, hWl⟩ := h.exists_nhds_lift_through hs hσ hy
  let P : E → ℝ := fun u ↦
    if hu : ∃ T : Finset E × (E → X), T.1 ∈ K.faces ∧ s ⊆ T.1 ∧ u ∈ T.1 ∧
        IsSimplexLift p ρ T.1 T.2 ∧ T.2 y = σ y then f (hu.choose.2 u) else 0
  refine ⟨P, mem_of_superset hW fun w hw hwK ↦ ?_⟩
  obtain ⟨t, ht, hst, τ, hτ, hτy, -, y', hy't, rfl⟩ := hWl w hw hwK
  have hy't' := openFace_subset_convexHull t hy't
  rw [h.sideMap_lift ht hτ hy't', h.coord_lift (h.subset ht) hτ hy't', vertexMap_eq_sum ht hy't']
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hex : ∃ T : Finset E × (E → X), T.1 ∈ K.faces ∧ s ⊆ T.1 ∧ u ∈ T.1 ∧
      IsSimplexLift p ρ T.1 T.2 ∧ T.2 y = σ y := ⟨(t, τ), ht, hst, hu, hτ, hτy⟩
  simp only [P, dif_pos hex, smul_eq_mul]
  obtain ⟨ht₁, hst₁, hu₁, hτ₁, hτy₁⟩ := hex.choose_spec
  rw [h.eqOn_lift (hτ.mono (Finset.insert_subset hu hst))
    (hτ₁.mono (Finset.insert_subset hu₁ hst₁))
    (convexHull_mono (Finset.coe_subset.2 (Finset.subset_insert u s)) hy')
    (hτy.trans hτy₁.symm) (subset_convexHull ℝ _ (Finset.mem_insert_self u s))]

/-- Near a point of a level on a lifted simplex the level is connected to it. -/
theorem eventually_mem_component_sideMap [FiniteDimensional ℝ E] {z : X} {c : ℝ}
    (hz : p z ∈ ρ '' K.space) (hzc : sideMap p K ρ A f z = c) :
    ∀ᶠ w in 𝓝 z, p w ∈ ρ '' K.space → sideMap p K ρ A f w = c →
      w ∈ connectedComponentIn {x | sideMap p K ρ A f x = c} z := by
  obtain ⟨s, hs, σ, hσ, y, hy, rfl⟩ := h.exists_lift_through hz
  obtain ⟨W, hW, hWl⟩ := h.exists_nhds_lift_through hs hσ hy
  refine mem_of_superset hW fun w hw hwK hwc ↦ ?_
  obtain ⟨t, ht, hst, τ, hτ, hτy, -, y', hy't, rfl⟩ := hWl w hw hwK
  obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep ht) fun u ↦ f (τ u)
  have hlin : ∀ x ∈ convexHull ℝ (t : Set E), sideMap p K ρ A f (τ x) = g x := fun x hx ↦ by
    rw [h.sideMap_lift ht hτ hx, ← vertexMap_eq_affine ht hx hg, vertexMap_eq_sum ht hx]
    rfl
  set C := convexHull ℝ (t : Set E) ∩ (g : E →ᵃ[ℝ] ℝ) ⁻¹' {c}
  have hC : IsPreconnected C :=
    ((convex_convexHull ℝ _).inter ((convex_singleton c).affine_preimage _)).isPreconnected
  have hyt : y ∈ convexHull ℝ (t : Set E) :=
    convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hy)
  have hyC : y ∈ C := ⟨hyt, ((hlin y hyt).symm.trans (by rw [hτy, hzc]) : g y = c)⟩
  have hy'C : y' ∈ C := ⟨openFace_subset_convexHull t hy't,
    ((hlin y' (openFace_subset_convexHull t hy't)).symm.trans hwc : g y' = c)⟩
  refine (hC.image τ (hτ.1.mono inter_subset_left)).subset_connectedComponentIn ⟨y, hyC, hτy⟩ ?_
    ⟨y', hy'C, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hlin x hx.1).trans hx.2

variable [FiniteDimensional ℝ E] (hA : IsCut p K ρ A) (hf : IsSideValue p K ρ A f)

include hA hf

/-- Over the outside the function is one on the components with a vertex of a tetrahedron in the
set and zero on the others. -/
theorem sideMap_of_outside {z : X} (hz : p z ∈ outside K ρ) :
    sideMap p K ρ A f z = if ∃ q ∈ tetrahedra p K ρ, q ∈ A ∧
      ∃ v ∈ q, v ∈ connectedComponentIn (p ⁻¹' outside K ρ) z then 1 else 0 := by
  by_cases hzK : p z ∈ ρ '' K.space
  · obtain ⟨s, hs, σ, hσ, y, hy, rfl⟩ := h.exists_lift_through hzK
    have hy' := openFace_subset_convexHull s hy
    have hcomp : ∀ u ∈ s, σ u ∈ connectedComponentIn (p ⁻¹' outside K ρ) (σ y) :=
      fun u hu ↦ h.vertex_mem_component hs hσ hy hz hu
    have hout : ∀ u ∈ s, p (σ u) ∈ outside K ρ :=
      fun u hu ↦ (connectedComponentIn_subset (p ⁻¹' outside K ρ) _ (hcomp u hu) :)
    obtain ⟨q, hq, hsq⟩ := h.exists_mem_tetrahedra ⟨s, hs, σ, hσ, rfl⟩
    have hmem : ∀ u ∈ s, σ u ∈ q := fun u hu ↦ hsq (Finset.mem_image_of_mem σ hu)
    rw [h.sideMap_lift hs hσ hy']
    by_cases hqA : q ∈ A
    · obtain ⟨u₀, hu₀⟩ := SimplicialComplex.nonempty_of_mem_faces hs
      rw [if_pos ⟨q, hq, hqA, σ u₀, hmem u₀ hu₀, hcomp u₀ hu₀⟩,
        Finset.sum_congr rfl fun u hu ↦ by
          rw [hf.eq_one q hq hqA _ (hmem u hu) (hout u hu), mul_one]]
      exact (bary_spec hs hy').2.2.1
    · rw [if_neg, Finset.sum_eq_zero fun u hu ↦ by
        rw [hf.eq_zero q hq hqA _ (hmem u hu) (hout u hu), mul_zero]]
      rintro ⟨q', hq', hq'A, v, hv, hvz⟩
      obtain ⟨u₀, hu₀⟩ := SimplicialComplex.nonempty_of_mem_faces hs
      rw [connectedComponentIn_eq (hcomp u₀ hu₀)] at hvz
      exact hqA ((hA.mem_iff q hq q' hq' _ (hmem u₀ hu₀) v hv (hout u₀ hu₀) hvz).2 hq'A)
  · rw [sideMap, dif_neg]
    rintro ⟨⟨s, σ, y⟩, hs, hσ, hy, e⟩
    refine hzK ⟨y, openFace_subset_space hs hy, ?_⟩
    rw [← e]
    exact (hσ.2 y (openFace_subset_convexHull s hy)).symm

/-- Over the outside the function takes no value strictly between zero and one. -/
theorem sideMap_eq_zero_or_eq_one {z : X} (hz : p z ∈ outside K ρ) :
    sideMap p K ρ A f z = 0 ∨ sideMap p K ρ A f z = 1 := by
  rw [h.sideMap_of_outside hA hf hz]
  exact (ite_eq_or_eq _ _ _).symm

variable [T2Space M]

/-- The function of the remaining tetrahedra is the complementary one. -/
theorem sideMap_sdiff [PreconnectedSpace X] (hne : A.Nonempty)
    (hA' : IsCut p K ρ (tetrahedra p K ρ \ A)) (z : X) : sideMap p K ρ (tetrahedra p K ρ \ A)
      (fun v ↦ 1 - f v) z =
      1 - sideMap p K ρ A f z := by
  by_cases hz : p z ∈ outside K ρ
  · obtain ⟨q₀, hq₀⟩ := hne
    obtain ⟨q, hq, v, hv, hvz⟩ := h.exists_vertex_mem_component
      ⟨_, h.image_coord_mem (hA.subset hq₀).1⟩ hz
    have key : ∀ {B}, IsCut p K ρ B → ((∃ q ∈ tetrahedra p K ρ, q ∈ B ∧
        ∃ v ∈ q, v ∈ connectedComponentIn (p ⁻¹' outside K ρ) z) ↔ q ∈ B) := fun {B} hB ↦
      ⟨fun ⟨q', hq', hq'B, v', hv', hv'z⟩ ↦ (hB.mem_iff q hq q' hq' v hv v' hv'
        (connectedComponentIn_subset (p ⁻¹' outside K ρ) _ hvz :)
        (by rwa [← connectedComponentIn_eq hvz])).2 hq'B, fun hqB ↦ ⟨q, hq, hqB, v, hv, hvz⟩⟩
    rw [h.sideMap_of_outside hA' hf.sdiff hz, h.sideMap_of_outside hA hf hz]
    simp only [key hA, key hA']
    by_cases hqA : q ∈ A
    · rw [if_pos hqA, if_neg (fun h ↦ h.2 hqA), sub_self]
    · rw [if_neg hqA, if_pos ⟨hq, hqA⟩, sub_zero]
  · obtain ⟨s, hs, σ, hσ, y, hy, rfl⟩ := h.exists_lift_through
      (by_contra fun hzK ↦ hz (mem_outside_of_notMem hzK))
    have hy' := openFace_subset_convexHull s hy
    rw [h.sideMap_lift hs hσ hy', h.sideMap_lift hs hσ hy']
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, (bary_spec hs hy').2.2.1]

/-- The function is continuous. -/
theorem continuous_sideMap : Continuous (sideMap p K ρ A f) := by
  have hK : IsClosed (p ⁻¹' (ρ '' K.space)) :=
    h.isCompact_image_space.isClosed.preimage h.isCoveringMap.continuous
  have hO : IsClosed (p ⁻¹' outside K ρ) :=
    h.isClosed_outside.preimage h.isCoveringMap.continuous
  rw [← continuousOn_univ, show (univ : Set X) = p ⁻¹' (ρ '' K.space) ∪ p ⁻¹' outside K ρ from
    (eq_univ_of_forall fun z ↦ (em (p z ∈ ρ '' K.space)).imp id mem_outside_of_notMem).symm]
  refine ContinuousOn.union_of_isClosed (fun z hz ↦ ?_) (fun z hz ↦ ?_) hK hO
  · obtain ⟨P, hP⟩ := h.exists_vertexMap_sideMap (A := A) (f := f) hz
    have hmaps : MapsTo (coord ∘ p) (p ⁻¹' (ρ '' K.space)) K.space := fun w hw ↦ by
      obtain ⟨x, hx, hxw⟩ := hw
      rwa [Function.comp_apply, ← hxw, h.coord_apply x (h.space_subset hx)]
    have hc : ContinuousWithinAt (vertexMap K P ∘ (coord ∘ p)) (p ⁻¹' (ρ '' K.space)) z :=
      ((isPiecewiseAffineOn_vertexMap h.finite_K P).1 _ (hmaps hz)).comp
        (h.continuous_coord.comp h.isCoveringMap.continuous).continuousWithinAt hmaps
    refine hc.congr_of_eventuallyEq ?_ (hP.self_of_nhds hz)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hP, self_mem_nhdsWithin] with w hw hwK
    exact hw hwK
  · refine continuousWithinAt_const (b := sideMap p K ρ A f z) |>.congr_of_eventuallyEq ?_ rfl
    filter_upwards [h.component_mem_nhdsWithin (mem_connectedComponentIn hz)] with w hw
    rw [h.sideMap_of_outside hA hf (connectedComponentIn_subset (p ⁻¹' outside K ρ) _ hw :),
      h.sideMap_of_outside hA hf hz, ← connectedComponentIn_eq hw]

/-- The middle levels are compact and off the outside. -/
theorem isCompact_sideMap_mem_Icc {a b : ℝ} (ha : 3 / 8 ≤ a) (hb : b ≤ 5 / 8) :
    IsCompact {z | sideMap p K ρ A f z ∈ Icc a b} := by
  have hfin : (⋃ v ∈ mixedVertices p K ρ A, {c ∈ liftedFaces p K ρ | v ∈ c}).Finite :=
    (h.finite_mixedVertices hA).biUnion fun v _ ↦ h.finite_liftedFaces_mem v
  set F := ⋃ v ∈ mixedVertices p K ρ A, {c ∈ liftedFaces p K ρ | v ∈ c}
  have hFsub : ∀ c : F, ∃ s ∈ K.faces, ∃ σ, IsSimplexLift p ρ s σ ∧ (c : Finset X) = s.image σ := by
    rintro ⟨c, hc⟩
    obtain ⟨v, -, hc, -⟩ := mem_iUnion₂.1 hc
    exact hc
  choose s hs σ hσ hc using hFsub
  have := hfin.to_subtype
  refine (isCompact_iUnion fun c : F ↦ ((s c).finite_toSet.isCompact_convexHull ℝ
    ).image_of_continuousOn (hσ c).1).of_isClosed_subset
      (isClosed_Icc.preimage (h.continuous_sideMap hA hf)) fun z hz ↦ ?_
  obtain ⟨hza, hzb⟩ := hz
  have hzo : p z ∉ outside K ρ := fun hzo ↦ by
    rcases h.sideMap_eq_zero_or_eq_one hA hf hzo with e | e <;> linarith
  obtain ⟨t, ht, τ, hτ, y, hy, rfl⟩ := h.exists_lift_through
    (by_contra fun hzK ↦ hzo (mem_outside_of_notMem hzK))
  have hy' := openFace_subset_convexHull t hy
  rw [h.sideMap_lift ht hτ hy'] at hza hzb
  obtain ⟨u, hu, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt (lt_of_lt_of_le (by norm_num)
    (h.one_fourth_le_sum_mixedVertices hf ht hτ (fun u _ ↦ (bary_spec ht hy').1 u)
      (bary_spec ht hy').2.2.1 ⟨ha.trans hza, hzb.trans hb⟩)))
  obtain ⟨hut, hum⟩ := Finset.mem_filter.1 hu
  obtain ⟨c, hceq⟩ : ∃ c : F, (c : Finset X) = t.image τ :=
    ⟨⟨t.image τ, mem_iUnion₂.2 ⟨τ u, hum, ⟨t, ht, τ, hτ, rfl⟩,
      Finset.mem_image_of_mem τ hut⟩⟩, rfl⟩
  rw [hc c] at hceq
  have hts : s c = t := by
    rw [← h.image_coord (h.subset (hs c)) (hσ c), hceq]
    exact h.image_coord (h.subset ht) hτ
  obtain ⟨u', hu', e⟩ := Finset.mem_image.1
    (show τ u ∈ (s c).image (σ c) by rw [hceq]; exact Finset.mem_image_of_mem τ hut)
  have hu'u : u' = u := by
    rw [← h.coord_lift (h.subset (hs c)) (hσ c) (subset_convexHull ℝ _ hu'), e,
      h.coord_lift (h.subset ht) hτ (subset_convexHull ℝ _ hut)]
  subst hu'u
  refine mem_iUnion.2 ⟨c, y, hts.symm ▸ hy', ?_⟩
  exact h.eqOn_lift (hts ▸ hσ c) hτ (subset_convexHull ℝ _ hut) e hy'

/-- A superlevel set of the function of a set which is not small is non-compact or has a point over
the boundary. -/
theorem exists_mem_boundary_of_isCompact_le (hns : ¬ IsSmall p K ρ A) {c : ℝ} (hc : c ≤ 7 / 8)
    (hC : IsCompact {z | c ≤ sideMap p K ρ A f z}) :
    ∃ z, c ≤ sideMap p K ρ A f z ∧ p z ∈ (𝓡∂ 3).boundary M := by
  by_cases hout : ∃ q ∈ A, ∃ v ∈ q, p v ∈ outside K ρ
  · obtain ⟨q, hqA, v, hv, hvo⟩ := hout
    have hone : ∀ w ∈ connectedComponentIn (p ⁻¹' outside K ρ) v, c ≤ sideMap p K ρ A f w := by
      intro w hw
      rw [h.sideMap_of_outside hA hf (connectedComponentIn_subset (p ⁻¹' outside K ρ) _ hw :),
        ← connectedComponentIn_eq hw,
        if_pos ⟨q, hA.subset hqA, hqA, v, hv, mem_connectedComponentIn hvo⟩]
      linarith
    obtain ⟨w, hw, hwb⟩ := h.exists_mem_boundary_of_isCompact hvo
      (hC.of_isClosed_subset (h.isClosed_component v) hone)
    exact ⟨w, hone w hw, hwb⟩
  push Not at hout
  refine absurd ⟨?_, hout⟩ hns
  have hverts : (⋃ t ∈ K.faces, (t : Set E)).Finite :=
    h.finite_K.biUnion fun t _ ↦ t.finite_toSet
  have hfib : ∀ x : M, ({z | c ≤ sideMap p K ρ A f z} ∩ p ⁻¹' {x}).Finite := by
    intro x
    have := (h.isCoveringMap x).discreteTopology_fiber
    exact (hC.inter_right (isClosed_singleton.preimage h.isCoveringMap.continuous)).finite
      ((isDiscrete_iff_discreteTopology.2 this).mono inter_subset_right)
  have hV : (⋃ q ∈ A, (q : Set X)).Finite := by
    refine ((h.finite_mixedVertices hA).union
      (hverts.biUnion fun x _ ↦ hfib (ρ x))).subset fun v hv ↦ ?_
    obtain ⟨q, hqA, hvq⟩ := mem_iUnion₂.1 hv
    by_cases hvm : v ∈ mixedVertices p K ρ A
    · exact .inl hvm
    obtain ⟨s, hs, σ, hσ, rfl⟩ := (hA.subset hqA).1
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hvq
    refine .inr (mem_iUnion₂.2 ⟨u, mem_iUnion₂.2 ⟨s, hs, hu⟩, ?_,
      hσ.2 u (subset_convexHull ℝ _ hu)⟩)
    rw [mem_ofPred_eq, h.sideMap_vertex hs hσ hu]
    exact hc.trans (hf.le_of_mem _ (hA.subset hqA) hqA _ hvq hvm)
  exact hV.toFinset.powerset.finite_toSet.subset fun q hq ↦ Finset.mem_powerset.2 fun v hv ↦
    hV.mem_toFinset.2 (mem_iUnion₂.2 ⟨q, hq, hv⟩)

end IsCoveredPolyhedron

end Canon.SphereTheorem
