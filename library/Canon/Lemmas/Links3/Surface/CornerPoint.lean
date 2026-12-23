/-
The faces of an ideal triangulation tend to marked points at their corners.
-/
import Canon.Lemmas.Surface.IdealRealization.ClosedFaces
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The corners of ideal triangles in a compact surface

Let finitely many points be removed from a compact Hausdorff space, and let the rest be cut into
ideal triangles.  At each of its three corners a face tends to one of the removed points.  The
reason is that the points near a corner form a connected set and leave every compact part of the
triangulated space.

* `Published3.Links.CornerPoint.exists_tendsto_faceMap`: the limit of a face at a corner.
* `Published3.Links.CornerPoint.exists_tendsto_faceMap_of_mem`: every removed point that is not
  isolated is the limit of a face at a corner.
-/

open Filter Topology Set Surface

namespace Published3.Links.CornerPoint

variable {M F E : Type*} [TopologicalSpace M] {P : Set M} (T : IdealTriangulation ↥Pᶜ F E)

/-- There are points of the ideal triangle as near a vertex as one likes. -/
theorem neBot_corner (k : Fin 3) :
    NeBot (comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single k 1 : Fin 3 → ℝ))) := by
  refine mem_closure_iff_comap_neBot.1 ?_
  have hc : Continuous (sideAt k) := by
    refine continuous_pi fun i => ?_
    unfold sideAt
    split_ifs <;> fun_prop
  have h0 : sideAt k 0 = (Pi.single k 1 : Fin 3 → ℝ) := by
    funext i
    fin_cases k <;> fin_cases i <;> simp [sideAt]
  rw [← h0]
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using sideAt_mem k ht.1 ht.2

/-- The points of the ideal triangle near a vertex form a connected set. -/
theorem isPreconnected_corner (k : Fin 3) {ε : ℝ} (hε : ε ≤ 1) :
    IsPreconnected {z : idealTriangle | (z : Fin 3 → ℝ) ∈ Metric.ball (Pi.single k 1) ε} := by
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have h : Subtype.val '' {z : idealTriangle | (z : Fin 3 → ℝ) ∈ Metric.ball (Pi.single k 1) ε} =
      stdSimplex ℝ (Fin 3) ∩ ({x | x k < 1} ∩ Metric.ball (Pi.single k 1) ε) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z.2.1, lt_of_le_of_ne ?_ (z.2.2 k), hz⟩
      have h1 := z.2.1.2
      rw [← h1]
      exact Finset.single_le_sum (fun i _ => z.2.1.1 i) (Finset.mem_univ k)
    · rintro ⟨hx, hk, hb⟩
      refine ⟨⟨x, hx, fun i => ?_⟩, hb, rfl⟩
      rcases eq_or_ne i k with rfl | hi
      · exact ne_of_lt hk
      · have h1 : dist (x i) ((Pi.single k 1 : Fin 3 → ℝ) i) < ε :=
          (dist_le_pi_dist x _ i).trans_lt hb
        rw [Pi.single_eq_of_ne hi, Real.dist_eq, sub_zero] at h1
        exact ne_of_lt ((le_abs_self _).trans_lt (h1.trans_le hε))
  rw [h]
  exact ((convex_stdSimplex ℝ (Fin 3)).inter ((convex_halfSpace_lt
    (IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl) 1).inter (convex_ball _ _))).isPreconnected

/-- A point is the image of finitely many points of a face. -/
theorem finite_fibre (f : F) (s : ↥Pᶜ) : {z | T.faceMap f z = s}.Finite := by
  by_contra h
  obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq h 3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hc
  have hx : T.faceMap f x = s := ht (by simp)
  have hy : T.faceMap f y = s := ht (by simp)
  have hz : T.faceMap f z = s := ht (by simp)
  rcases T.preimage_le_two (p := ⟨f, x⟩) (q := ⟨f, y⟩) (r := ⟨f, z⟩) (hx.trans hy.symm)
    (hy.trans hz.symm) with h1 | h1 | h1
  · exact hxy (by simpa using h1)
  · exact hyz (by simpa using h1)
  · exact hxz (by simpa using h1)

/-- Near a corner a face accumulates only at removed points. -/
theorem mem_of_mapClusterPt [T1Space M] (hP : P.Finite) {f : F} {k : Fin 3} {p : M}
    (h : MapClusterPt p (comap Subtype.val (𝓝 (Pi.single k 1 : Fin 3 → ℝ)))
      fun z => (T.faceMap f z : M)) : p ∈ P := by
  by_contra hp
  -- a closed neighbourhood of the corner misses the fibre over `p`
  have hfin := (finite_fibre T f ⟨p, hp⟩).image (Subtype.val : idealTriangle → Fin 3 → ℝ)
  have hk : (Pi.single k 1 : Fin 3 → ℝ) ∈
      (Subtype.val '' {z | T.faceMap f z = (⟨p, hp⟩ : ↥Pᶜ)})ᶜ := by
    rintro ⟨z, -, hz⟩
    exact z.2.2 k (by rw [hz, Pi.single_eq_same])
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hfin.isClosed.isOpen_compl.mem_nhds hk)
  have hA := T.isClosedMap_faceMap f _
    ((Metric.isClosed_closedBall (x := (Pi.single k 1 : Fin 3 → ℝ)) (ε := ε)).preimage
      continuous_subtype_val)
  have hs : (⟨p, hp⟩ : ↥Pᶜ) ∈ (T.faceMap f '' (Subtype.val ⁻¹'
      Metric.closedBall (Pi.single k 1 : Fin 3 → ℝ) ε))ᶜ := by
    rintro ⟨z, hz, hzp⟩
    exact hball hz ⟨z, hzp, rfl⟩
  have hU := hP.isClosed.isOpen_compl.isOpenMap_subtype_val.image_mem_nhds
    (hA.isOpen_compl.mem_nhds hs)
  have h1 := h.frequently hU
  have h2 : ∀ᶠ z : idealTriangle in comap Subtype.val (𝓝 (Pi.single k 1 : Fin 3 → ℝ)),
      (z : Fin 3 → ℝ) ∈ Metric.closedBall (Pi.single k 1 : Fin 3 → ℝ) ε :=
    preimage_mem_comap (Metric.closedBall_mem_nhds _ hε)
  obtain ⟨z, ⟨s, hs1, hs2⟩, hz⟩ := (h1.and_eventually h2).exists
  exact hs1 ⟨z, hz, Subtype.ext hs2.symm⟩

/-- **The corners of a face are marked points.**  At each corner a face tends to one of the removed
points. -/
theorem exists_tendsto_faceMap [CompactSpace M] [T2Space M] (hP : P.Finite) (f : F) (k : Fin 3) :
    ∃ p ∈ P, Tendsto (fun z => (T.faceMap f z : M))
      (comap Subtype.val (𝓝 (Pi.single k 1 : Fin 3 → ℝ))) (𝓝 p) := by
  have hne := neBot_corner k
  have hc : Continuous fun z => (T.faceMap f z : M) :=
    continuous_subtype_val.comp (T.continuous_faceMap f)
  obtain ⟨p, hp⟩ := exists_clusterPt_of_compactSpace
    (map (fun z => (T.faceMap f z : M)) (comap Subtype.val (𝓝 (Pi.single k 1 : Fin 3 → ℝ))))
  refine ⟨p, mem_of_mapClusterPt T hP hp, tendsto_nhds_of_unique_mapClusterPt fun q hq => ?_⟩
  by_contra hqp
  -- the point `p` and the other removed points have disjoint open neighbourhoods `U` and `V`
  obtain ⟨U, V, hU, hV, hpU, hPV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := p)) (hP.subset (Set.sdiff_subset (t := {p}))).isCompact
    disjoint_sdiff_right
  have hPUV : P ⊆ U ∪ V := fun x hx => by
    rcases eq_or_ne x p with rfl | h
    · exact Or.inl (hpU rfl)
    · exact Or.inr (hPV ⟨hx, h⟩)
  have h1 : ∀ᶠ z in comap Subtype.val (𝓝 (Pi.single k 1 : Fin 3 → ℝ)),
      (T.faceMap f z : M) ∈ U ∪ V := by
    by_contra h
    obtain ⟨x, hx, hx'⟩ :=
      (hU.union hV).isClosed_compl.isCompact.exists_mapClusterPt_of_frequently (not_eventually.1 h)
    exact hx (hPUV (mem_of_mapClusterPt T hP hx'))
  obtain ⟨ε, hε, hb⟩ := (Metric.nhds_basis_ball.comap _).mem_iff.1 h1
  have h2 : ∀ z : idealTriangle, (z : Fin 3 → ℝ) ∈ Metric.ball (Pi.single k 1) (min ε 1) →
      (T.faceMap f z : M) ∈ U ∪ V := fun z hz =>
    hb (Metric.ball_subset_ball (min_le_left _ _) hz)
  have h3 : ∀ᶠ z : idealTriangle in comap Subtype.val (𝓝 (Pi.single k 1 : Fin 3 → ℝ)),
      (z : Fin 3 → ℝ) ∈ Metric.ball (Pi.single k 1 : Fin 3 → ℝ) (min ε 1) :=
    preimage_mem_comap (Metric.ball_mem_nhds _ (lt_min hε one_pos))
  rcases ((isPreconnected_corner k (min_le_right ε 1)).image _ hc.continuousOn).subset_or_subset
    hU hV hUV (by rintro _ ⟨z, hz, rfl⟩; exact h2 z hz) with h | h
  · obtain ⟨z, hz, hz'⟩ := ((hq.frequently (hV.mem_nhds
      (hPV ⟨mem_of_mapClusterPt T hP hq, hqp⟩))).and_eventually h3).exists
    exact Set.disjoint_left.1 hUV (h ⟨z, hz', rfl⟩) hz
  · obtain ⟨z, hz, hz'⟩ := (((show MapClusterPt p _ _ from hp).frequently
      (hU.mem_nhds (hpU rfl))).and_eventually h3).exists
    exact Set.disjoint_left.1 hUV hz (h ⟨z, hz', rfl⟩)

/-- Every removed point in the closure of the triangulated space is the limit of a face at a corner.
-/
theorem exists_tendsto_faceMap_of_mem [CompactSpace M] [T2Space M] (hP : P.Finite) {p : M}
    (hp : p ∈ P) (hcl : p ∈ closure Pᶜ) :
    ∃ f k, Tendsto (fun z => (T.faceMap f z : M))
      (comap Subtype.val (𝓝 (Pi.single k 1 : Fin 3 → ℝ))) (𝓝 p) := by
  have := T.finite_faces
  have hcover : Pᶜ = ⋃ f, Set.range fun z => (T.faceMap f z : M) := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨f, z, hz⟩ := T.exists_faceMap_eq ⟨x, hx⟩
      exact ⟨f, z, congrArg Subtype.val hz⟩
    · rintro ⟨f, z, rfl⟩
      exact (T.faceMap f z).2
  rw [hcover, closure_iUnion_of_finite, Set.mem_iUnion] at hcl
  obtain ⟨f, hf⟩ := hcl
  have hc : Continuous fun z => (T.faceMap f z : M) :=
    continuous_subtype_val.comp (T.continuous_faceMap f)
  have hne : NeBot (comap (fun z => (T.faceMap f z : M)) (𝓝 p)) :=
    comap_neBot fun s hs => by
      obtain ⟨_, hx, z, rfl⟩ := mem_closure_iff_nhds.1 hf s hs
      exact ⟨z, hx⟩
  -- the points of the face that tend to `p` accumulate in the closed triangle
  obtain ⟨x, hx, hx'⟩ := (isCompact_stdSimplex ℝ (Fin 3)).exists_mapClusterPt
    (f := comap (fun z => (T.faceMap f z : M)) (𝓝 p))
    (u := (Subtype.val : idealTriangle → Fin 3 → ℝ))
    (le_principal_iff.2 (mem_map.2 (univ_mem' fun z => z.2.1)))
  have hne' : NeBot (comap Subtype.val (𝓝 x) ⊓ comap (fun z => (T.faceMap f z : M)) (𝓝 p)) := by
    have h1 := hx'.neBot
    rw [← Filter.push_pull'] at h1
    exact h1.of_map
  by_cases h : ∃ k, x k = 1
  · obtain ⟨k, hk⟩ := h
    have hxk : x = Pi.single k 1 := by
      have h1 := hx.2
      rw [Fin.sum_univ_three] at h1
      have h0 := hx.1
      have := h0 0
      have := h0 1
      have := h0 2
      funext i
      fin_cases k <;> fin_cases i <;> simp at hk ⊢ <;> linarith
    obtain ⟨q, -, hq⟩ := exists_tendsto_faceMap T hP f k
    rw [hxk] at hne'
    have h1 : q = p := tendsto_nhds_unique' hne' (hq.mono_left inf_le_left)
      (tendsto_comap.mono_left inf_le_right)
    exact ⟨f, k, h1 ▸ hq⟩
  · have h1 : (T.faceMap f ⟨x, hx, not_exists.1 h⟩ : M) = p := tendsto_nhds_unique' hne'
      ((hc.tendsto ⟨x, hx, not_exists.1 h⟩).mono_left (by rw [nhds_subtype]; exact inf_le_left))
      (tendsto_comap.mono_left inf_le_right)
    exact absurd hp (h1 ▸ (T.faceMap f ⟨x, hx, not_exists.1 h⟩).2)

end Published3.Links.CornerPoint
