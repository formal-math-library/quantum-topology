/-
Piecewise-linear charts of the polyhedron of a simplicial complex.
-/
import Canon.Lemmas.PL.CodimensionTwo
import Canon.Lemmas.PL.SimplexMap
import Mathlib.Analysis.Convex.SimplicialComplex.Basic

/-!
# Piecewise-linear charts of a polyhedron

`PL.IsChartAt F P p` says that `F` is near the point `p` of the polyhedron `P` a piecewise-linear
chart with values in a space `E` with corners: an injective continuous selection among finitely many
affine maps, whose inverse is defined and continuous on convex sets with interior points.

## Main results

* `PL.IsChartAt.card_le`, `PL.IsChartAt.exists_face`: a finite complex with a chart at `p` has no
  simplex of higher dimension than `E` at `p`, and has one of the dimension of `E`.
* `PL.IsChartAt.exists_isPreconnected_diff`: small neighbourhoods of `p` stay preconnected without
  the simplices of codimension at least two.
-/

open Set Filter Topology Module

namespace PL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- Near the point `p` of `P` the map `F` is a piecewise-linear chart with values in convex sets
with interior points. -/
structure IsChartAt (F : V → E) (P : Set V) (p : V) : Prop where
  /-- Near `p` the map is an injective continuous selection among finitely many affine maps. -/
  exists_selection : ∃ u ∈ 𝓝[P] p, ContinuousOn F u ∧ InjOn F u ∧
    ∃ A : Finset (V →ᵃ[ℝ] E), ∀ q ∈ u, ∃ a ∈ A, F q = a q
  /-- Small neighbourhoods of `p` are the images of convex sets under continuous inverses. -/
  exists_inverse : ∀ u ∈ 𝓝[P] p, ∃ D : Set E, Convex ℝ D ∧ (interior D).Nonempty ∧
    ∃ r : E → V, ContinuousOn r D ∧ r '' D ∈ 𝓝[P] p ∧ r '' D ⊆ u ∧ ∀ z ∈ D, F (r z) = z

section Affine

/-- The image of a simplex under an affine map spans a space of at most the dimension of the
simplex. -/
theorem finrank_direction_add_one_le (a : V →ᵃ[ℝ] E) {s : Finset V} (hs : s.Nonempty) :
    finrank ℝ (affineSpan ℝ (a '' s)).direction + 1 ≤ s.card := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, s.card = m + 1 := Nat.exists_eq_succ_of_ne_zero hs.card_pos.ne'
  have h := finrank_vectorSpan_image_finset_le ℝ a s hm
  rw [direction_affineSpan, hm, ← Finset.coe_image]
  omega

/-- An affine map takes a simplex into the span of the images of the vertices. -/
theorem map_mem_affineSpan (a : V →ᵃ[ℝ] E) {s : Set V} {p : V} (hp : p ∈ convexHull ℝ s) :
    a p ∈ affineSpan ℝ (a '' s) :=
  convexHull_subset_affineSpan _ (a.image_convexHull s ▸ mem_image_of_mem a hp)

variable [FiniteDimensional ℝ E]

/-- An injective continuous selection among finitely many affine maps does not lower the
dimension. -/
theorem finrank_le_of_injOn_of_selection {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {C : Set E'} (hC : Convex ℝ C) (hCi : (interior C).Nonempty)
    {f : E' → E} (hf : ContinuousOn f C) (hinj : InjOn f C) (A : Finset (E' →ᵃ[ℝ] E))
    (hsel : ∀ y ∈ C, ∃ a ∈ A, f y = a y) : finrank ℝ E' ≤ finrank ℝ E := by
  classical
  by_contra! h
  obtain ⟨j, hj⟩ := Free.exists_linearMap_injective_of_lift_rank_lt (R := ℝ) (M := E) (N' := E')
    (by
      rw [← finrank_eq_rank, ← finrank_eq_rank, Cardinal.lift_natCast, Cardinal.lift_natCast]
      exact_mod_cast h)
  -- followed by an embedding, the map would be a selection among affine maps of determinant `0`
  obtain ⟨ε, hε⟩ := exists_sign_of_injOn_of_selection hC hCi (f := j ∘ f)
    (j.continuous_of_finiteDimensional.comp_continuousOn hf) (hj.comp_injOn hinj)
    (A.image fun a => j.toAffineMap.comp a) fun y hy => by
      obtain ⟨a, ha, hay⟩ := hsel y hy
      exact ⟨_, Finset.mem_image_of_mem _ ha, congrArg j hay⟩
  obtain ⟨y, hy⟩ := hCi
  obtain ⟨a, ha, hdet, -⟩ := hε y (interior_subset hy)
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 ha
  have h1 : IsUnit (LinearMap.det (j ∘ₗ c.linear)) :=
    isUnit_iff_ne_zero.2 (right_ne_zero_of_mul hdet.ne')
  have h2 := ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 h1)).2
  exact h.not_ge (LinearMap.finrank_le_finrank_of_surjective (f := j)
    (Function.Surjective.of_comp h2))

/-- Finitely many proper affine subspaces do not cover a set with interior points. -/
theorem exists_notMem_of_forall_ne_top {U : Set E} (hU : (interior U).Nonempty)
    {𝒜 : Set (AffineSubspace ℝ E)} (h𝒜 : 𝒜.Finite) (h : ∀ a ∈ 𝒜, a ≠ ⊤) :
    ∃ z ∈ U, ∀ a ∈ 𝒜, z ∉ a := by
  have hd : ∀ a ∈ 𝒜, Dense ((a : Set E)ᶜ) := fun a ha => by
    refine interior_eq_empty_iff_dense_compl.1 (not_nonempty_iff_eq_empty.1 fun hne => h a ha ?_)
    rw [← AffineSubspace.affineSpan_coe (k := ℝ) a]
    refine affineSpan_eq_top_of_nonempty_interior ?_
    rwa [a.convex.convexHull_eq]
  have ho : ∀ a ∈ 𝒜, IsOpen ((a : Set E)ᶜ) := fun a _ =>
    (AffineSubspace.closed_of_finiteDimensional a).isOpen_compl
  obtain ⟨z, hz, hza⟩ := (dense_biInter_of_isOpen ho h𝒜.countable hd).inter_open_nonempty _
    isOpen_interior hU
  exact ⟨z, interior_subset hz, fun a ha => mem_iInter₂.1 hza a ha⟩

end Affine

variable {K : Geometry.SimplicialComplex ℝ V} {F : V → E} {p : V}

/-- The vertices of a face can be listed. -/
theorem exists_range_eq {n : ℕ} {s : Finset V} (hs : s ∈ K.faces) (hn : s.card = n + 1) :
    ∃ v : Fin (n + 1) → V, AffineIndependent ℝ v ∧ range v = s := by
  refine ⟨fun i => (s.equivFinOfCardEq hn).symm i,
    (affineIndependent_equiv (s.equivFinOfCardEq hn).symm).2 (K.indep hs), ?_⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ((s.equivFinOfCardEq hn).symm i).2
  · exact fun hx => ⟨s.equivFinOfCardEq hn ⟨x, hx⟩, by simp⟩

/-- The faces of a finite complex that contain points close to `p` contain `p`. -/
theorem eventually_mem_convexHull (hK : K.faces.Finite) (p : V) :
    ∀ᶠ q in 𝓝 p, ∀ s ∈ K.faces, q ∈ convexHull ℝ (s : Set V) → p ∈ convexHull ℝ (s : Set V) :=
  (hK.eventually_all).2 fun s _ => by
    by_cases hp : p ∈ convexHull ℝ (s : Set V)
    · exact Eventually.of_forall fun _ _ => hp
    · filter_upwards [(s.finite_toSet.isClosed_convexHull ℝ).isOpen_compl.mem_nhds hp] with q hq h
      exact absurd h hq

namespace IsChartAt

variable [FiniteDimensional ℝ E]

/-- At a point with a chart no simplex has a higher dimension than the chart. -/
theorem card_le (hF : IsChartAt F K.space p) {s : Finset V} (hs : s ∈ K.faces)
    (hp : p ∈ convexHull ℝ (s : Set V)) : s.card ≤ finrank ℝ E + 1 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, s.card = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (K.nonempty_of_mem_faces hs).card_pos.ne'
  obtain ⟨v, hv, hvs⟩ := exists_range_eq hs hm
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (k := ℝ) (ι := Fin (m + 1))
    (P := Fin m → ℝ) (by simp)
  obtain ⟨u, hu, hFc, hFi, A, hA⟩ := hF.exists_selection
  replace hu := nhdsWithin_mono _ (hvs ▸ K.convexHull_subset_space hs) hu
  rw [← hvs, ← image_simplexMap (b := b)] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  rw [← map_nhdsWithin_simplexMap hv, mem_map] at hu
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhdsWithin_iff.1 hu
  have h := finrank_le_of_injOn_of_selection ((convex_ball x r).inter (convex_convexHull ℝ _))
    (nonempty_interior_ball_inter (convex_convexHull ℝ _)
      ⟨_, b.centroid_mem_interior_convexHull⟩ hx hr)
    ((hFc.comp (simplexMap b v).continuous_of_finiteDimensional.continuousOn
      (mapsTo_preimage _ _)).mono hru)
    ((hFi.comp (injective_simplexMap hv).injOn (mapsTo_preimage _ _)).mono hru)
    (A.image fun a => a.comp (simplexMap b v)) fun y hy => by
      obtain ⟨a, ha, hay⟩ := hA _ (hru hy)
      exact ⟨_, Finset.mem_image_of_mem _ ha, hay⟩
  rw [finrank_fin_fun] at h
  omega

/-- A point with a chart lies in a simplex of the dimension of the chart. -/
theorem exists_face (hK : K.faces.Finite) (hF : IsChartAt F K.space p) :
    ∃ s ∈ K.faces, s.card = finrank ℝ E + 1 ∧ p ∈ convexHull ℝ (s : Set V) := by
  by_contra! h
  obtain ⟨u, hu, -, -, A, hA⟩ := hF.exists_selection
  obtain ⟨D, -, hDi, r, -, -, hru, hr⟩ := hF.exists_inverse _ (inter_mem hu
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (eventually_mem_convexHull hK p))))
  obtain ⟨z, hz, hz'⟩ := exists_notMem_of_forall_ne_top hDi
    ((A.finite_toSet.prod (hK.subset (sep_subset K.faces
      fun s => p ∈ convexHull ℝ (s : Set V)))).image
      fun x => affineSpan ℝ (x.1 '' (x.2 : Set V))) (by
    rintro _ ⟨⟨a, s⟩, ⟨-, hs, hps⟩, rfl⟩ htop
    have h1 := finrank_direction_add_one_le a (K.nonempty_of_mem_faces hs)
    rw [show affineSpan ℝ (a '' (s : Set V)) = ⊤ from htop, AffineSubspace.direction_top,
      finrank_top] at h1
    exact h s hs (le_antisymm (hF.card_le hs hps) h1) hps)
  obtain ⟨h1, h2, h3⟩ := hru (mem_image_of_mem r hz)
  obtain ⟨s, hs, hzs⟩ := K.mem_space_iff.1 h2
  obtain ⟨a, ha, haz⟩ := hA _ h1
  refine hz' _ ⟨(a, s), ⟨ha, hs, h3 s hs hzs⟩, rfl⟩ ?_
  rw [← hr z hz, haz]
  exact map_mem_affineSpan a hzs

/-- Small neighbourhoods of a point with a chart stay preconnected without the simplices of
codimension at least two. -/
theorem exists_isPreconnected_diff (hK : K.faces.Finite) (hF : IsChartAt F K.space p) {u : Set V}
    (hu : u ∈ 𝓝[K.space] p) : ∃ N ∈ 𝓝[K.space] p, N ⊆ u ∧ IsPreconnected
      (N \ {q | ∃ s ∈ K.faces, s.card < finrank ℝ E ∧ q ∈ convexHull ℝ (s : Set V)}) := by
  obtain ⟨u', hu', -, -, A, hA⟩ := hF.exists_selection
  obtain ⟨D, hD, hDi, r, hrc, hrD, hru, hr⟩ := hF.exists_inverse _ (inter_mem hu hu')
  refine ⟨r '' D, hrD, hru.trans inter_subset_left, ?_⟩
  rw [← image_sdiff_preimage]
  refine IsPreconnected.image (isPreconnected_diff_of_affineSubspace hD hDi
    ((A.finite_toSet.prod (hK.subset (sep_subset K.faces fun s => s.card < finrank ℝ E))).image
      fun x => affineSpan ℝ (x.1 '' (x.2 : Set V))) ?_ ?_) r (hrc.mono sdiff_subset)
  · rintro _ ⟨⟨a, s⟩, ⟨-, hs, hc⟩, rfl⟩
    exact (finrank_direction_add_one_le a (K.nonempty_of_mem_faces hs)).trans_lt hc
  · rintro z ⟨⟨s, hs, hc, hzs⟩, hz⟩
    obtain ⟨a, ha, haz⟩ := hA _ (hru (mem_image_of_mem r hz)).2
    refine mem_biUnion ⟨(a, s), ⟨ha, hs, hc⟩, rfl⟩ ?_
    rw [← hr z hz, haz]
    exact map_mem_affineSpan a hzs

end IsChartAt

end PL
