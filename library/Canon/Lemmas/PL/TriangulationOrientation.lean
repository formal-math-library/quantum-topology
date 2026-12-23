/-
Orientability of a triangulated piecewise-linear manifold.
-/
import Canon.Lemmas.PL.CoherentSign
import Canon.PL.Map
import Canon.PL.Orientable
import Canon.Topology.PiecewiseLinear.PiecewiseLinearManifold
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Orientability of a triangulated piecewise-linear manifold

A piecewise-linear manifold `M` with a finite triangulation `φ : |K| ≃ M` is orientable, in the
sense that the charts of its piecewise-linear structure can be signed coherently, if and only if the
top-dimensional simplices of `K` can be oriented so that the two orientations induced on each common
facet are opposite.

## Main results

* `PL.isOrientableB_iff_exists_orientation_of_simplices`: this equivalence, written out.
* `PL.isOrientableB_iff_nonempty_orientation`: the same with the orientations of a complex,
  `Geometry.SimplicialComplex.Orientation`.
* `PL.isOrientableB_iff_of_piecewiseLinearManifold`: the same for a piecewise-linear manifold given
  as a triple of a space, a combinatorial manifold and a homeomorphism.
-/

open Set Filter Topology Module
open scoped Manifold

namespace PL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Type*} [NormedAddCommGroup V]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]

section Coord

variable {P : Set V}

open Classical in
/-- The coordinates in the chart `e` of the points of a polyhedron `P` that `φ` identifies with a
manifold, with the value `0` off `P`. -/
noncomputable def polyhedronCoord (I : ModelWithCorners ℝ E H) (φ : P ≃ₜ M)
    (e : OpenPartialHomeomorph M H) (p : V) : E :=
  if h : p ∈ P then I (e (φ ⟨p, h⟩)) else 0

variable {I : ModelWithCorners ℝ E H} {φ : P ≃ₜ M} {e e' : OpenPartialHomeomorph M H} {p : P}

/-- The coordinates of a point of the polyhedron. -/
theorem polyhedronCoord_coe (p : P) : polyhedronCoord I φ e p = I (e (φ p)) :=
  dif_pos p.2

/-- Neighbourhoods of a point within a set are neighbourhoods in the set. -/
theorem eventually_nhdsWithin_coe {Q : V → Prop} :
    (∀ᶠ q in 𝓝[P] (p : V), Q q) ↔ ∀ᶠ q : P in 𝓝 p, Q q := by
  rw [nhdsWithin_eq_map_subtype_coe p.2, eventually_map]

variable [ChartedSpace H M]

/-- The coordinates in two charts differ near a point by a selection among finitely many affine maps
whose determinants have the sign of the coordinate change. -/
theorem exists_forall_det_pos_of_mem_maximalAtlas [FiniteDimensional ℝ E]
    (he : e ∈ (plGroupoid I).maximalAtlas M) (he' : e' ∈ (plGroupoid I).maximalAtlas M)
    (hp : φ p ∈ e.source) (hp' : φ p ∈ e'.source) :
    ∃ A : Finset (E →ᵃ[ℝ] E),
      (∀ a ∈ A, 0 < ((transitionSign I e e' (φ p) : ℤ) : ℝ) * LinearMap.det a.linear) ∧
        ∀ᶠ q in 𝓝[P] (p : V), ∃ a ∈ A,
          polyhedronCoord I φ e' q = a (polyhedronCoord I φ e q) := by
  obtain ⟨u, hu, A, hA, hsel⟩ := transitionSign_spec he he' ⟨hp, hp'⟩
  refine ⟨A, hA, eventually_nhdsWithin_coe.2 ?_⟩
  filter_upwards [φ.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hp),
    ((e.continuousAt hp).comp φ.continuous.continuousAt).preimage_mem_nhds hu] with q h1 h2
  obtain ⟨a, ha, h⟩ := hsel _ h2
  refine ⟨a, ha, ?_⟩
  rw [polyhedronCoord_coe, polyhedronCoord_coe, ← Function.comp_apply (f := e) (g := φ), ← h]
  simp [e.left_inv h1]

variable [NormedSpace ℝ V] [HasGroupoid M (plGroupoid I)]

/-- The charts of a triangulated piecewise-linear manifold are charts of the triangulation. -/
theorem isChartAt_polyhedronCoord (hφ : IsPLMap I φ) (he : e ∈ (plGroupoid I).maximalAtlas M)
    (hp : φ p ∈ e.source) : IsChartAt (polyhedronCoord I φ e) P p where
  exists_selection := by
    obtain ⟨u, hu, A, hA⟩ := hφ.2 e he p hp
    refine ⟨Subtype.val '' (u ∩ φ ⁻¹' e.source), ?_, ?_, ?_, A, ?_⟩
    · rw [nhdsWithin_eq_map_subtype_coe p.2]
      exact image_mem_map (inter_mem hu (φ.continuous.continuousAt (e.open_source.mem_nhds hp)))
    · rintro _ ⟨q, hq, rfl⟩
      rw [ContinuousWithinAt, ← IsEmbedding.subtypeVal.map_nhdsWithin_eq, tendsto_map'_iff,
        polyhedronCoord_coe,
        show polyhedronCoord I φ e ∘ Subtype.val = fun q => I (e (φ q)) from
          funext polyhedronCoord_coe]
      exact (I.continuous.continuousAt.comp ((e.continuousAt hq.2).comp
        φ.continuous.continuousAt)).continuousWithinAt
    · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ h
      rw [polyhedronCoord_coe, polyhedronCoord_coe] at h
      exact congrArg _ (φ.injective (e.injOn hq.2 hq'.2 (I.injective h)))
    · rintro _ ⟨q, hq, rfl⟩
      rw [polyhedronCoord_coe]
      exact hA q hq.1
  exists_inverse := by
    intro u hu
    have hN : {m | (φ.symm m : V) ∈ u} ∩ e.source ∈ 𝓝 (φ p) := by
      refine inter_mem ?_ (e.open_source.mem_nhds hp)
      rw [nhdsWithin_eq_map_subtype_coe p.2, mem_map] at hu
      refine φ.symm.continuous.continuousAt.preimage_mem_nhds (t := Subtype.val ⁻¹' u) ?_
      rwa [φ.symm_apply_apply]
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1
      (I.image_mem_nhdsWithin (e.image_mem_nhds hp hN))
    refine ⟨Metric.ball (I (e (φ p))) r ∩ range I, (convex_ball _ _).inter I.convex_range,
      nonempty_interior_ball_inter I.convex_range I.nonempty_interior (mem_range_self _) hr,
      fun z => φ.symm (e.symm (I.symm z)), ?_, ?_, ?_, ?_⟩
    · refine (continuous_subtype_val.comp φ.symm.continuous).comp_continuousOn
        (e.continuousOn_symm.comp I.continuous_symm.continuousOn fun z hz => ?_)
      obtain ⟨_, ⟨m, hm, rfl⟩, rfl⟩ := hball hz
      rw [I.left_inv]
      exact e.map_source hm.2
    · have hc : ContinuousAt (fun q => I (e (φ q))) p :=
        I.continuous.continuousAt.comp ((e.continuousAt hp).comp φ.continuous.continuousAt)
      refine eventually_nhdsWithin_coe.2 ?_
      filter_upwards [hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hr),
        φ.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hp)] with q h1 h2
      exact ⟨_, ⟨h1, mem_range_self _⟩, by rw [I.left_inv, e.left_inv h2, φ.symm_apply_apply]⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨_, ⟨m, hm, rfl⟩, rfl⟩ := hball hz
      simpa [e.left_inv hm.2] using hm.1
    · intro z hz
      obtain ⟨_, ⟨m, hm, rfl⟩, rfl⟩ := hball hz
      rw [polyhedronCoord_coe, I.left_inv, e.left_inv hm.2, φ.apply_symm_apply]

end Coord

section Orientation

variable [FiniteDimensional ℝ E] [NormedSpace ℝ V] [DecidableEq V] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [HasGroupoid M (plGroupoid I)]
  {K : Geometry.SimplicialComplex ℝ V} {φ : K.space ≃ₜ M} {n : ℕ} {o : (Fin (n + 1) → V) → ℤˣ}

/-- An orientation of the triangulation makes the manifold orientable: each chart gets its sign in
the oriented complex. -/
theorem IsCoherentSign.isOrientable (b : AffineBasis (Fin (n + 1)) ℝ E) (ho : IsCoherentSign K o)
    (hK : K.faces.Finite) (hφ : IsPLMap I φ) : IsOrientableB I M := by
  have hchart : ∀ e ∈ (plGroupoid I).maximalAtlas M, ∀ m ∈ e.source,
      IsChartAt (polyhedronCoord I φ e) K.space (φ.symm m) := fun e he m hm =>
    isChartAt_polyhedronCoord hφ he (by rwa [φ.apply_symm_apply])
  have hex : ∀ e : OpenPartialHomeomorph M H, ∀ m,
      e ∈ (plGroupoid I).maximalAtlas M ∧ m ∈ e.source →
        ∃ t, HasOrientationSign b K o t (polyhedronCoord I φ e) (φ.symm m) := fun e m he =>
    ho.exists_hasOrientationSign hK (eventually_nhdsWithin_coe.2 (by
      filter_upwards [φ.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds
        (by rw [φ.apply_symm_apply]; exact he.2))] with q hq
      exact isChartAt_polyhedronCoord hφ he.1 hq)) (φ.symm m).2
  choose! σ hσ using hex
  refine ⟨σ, fun e he m hm => ?_, fun e he e' he' m hm => ?_⟩
  · filter_upwards [(continuous_subtype_val.comp φ.symm.continuous).continuousAt.eventually
      ((hσ e m ⟨he, hm⟩).eventually hK), e.open_source.mem_nhds hm] with m' h1 h2
    exact (hσ e m' ⟨he, h2⟩).unique h1 hK (hchart e he m' h2)
  · obtain ⟨A, hA, h⟩ := exists_forall_det_pos_of_mem_maximalAtlas (φ := φ) (p := φ.symm m) he he'
      (by rw [φ.apply_symm_apply]; exact hm.1) (by rw [φ.apply_symm_apply]; exact hm.2)
    rw [φ.apply_symm_apply] at hA
    rw [(hσ e' m ⟨he', hm.2⟩).unique ((hσ e m ⟨he, hm.1⟩).comp hA h) hK (hchart e' he' m hm.2),
      mul_comm, mul_assoc, Int.units_mul_self, mul_one]
    exact transitionSign_spec he he' hm

/-- In an oriented triangulated manifold the charts give each listing of the vertices of a top
simplex one sign. -/
theorem exists_sign_of_isOrderedFace (b : AffineBasis (Fin (n + 1)) ℝ E) (hφ : IsPLMap I φ)
    {σ : OpenPartialHomeomorph M H → M → ℤˣ}
    (h1 : ∀ e ∈ (plGroupoid I).maximalAtlas M, ∀ x ∈ e.source, ∀ᶠ y in 𝓝 x, σ e y = σ e x)
    (h2 : ∀ e ∈ (plGroupoid I).maximalAtlas M, ∀ e' ∈ (plGroupoid I).maximalAtlas M,
      ∀ x ∈ e.source ∩ e'.source, transitionSign I e e' x = σ e x * σ e' x)
    {v : Fin (n + 1) → V} (hv : K.IsOrderedFace v) :
    ∃ s : ℤˣ, ∀ p : K.space, (p : V) ∈ convexHull ℝ (range v) →
      ∀ e ∈ (plGroupoid I).maximalAtlas M, φ p ∈ e.source →
        HasSimplexSign b (σ e (φ p) * s) (polyhedronCoord I φ e) v p := by
  have hvi := hv.affineIndependent
  have hsub := hv.convexHull_subset
  have hchart : ∀ p : K.space, ∃ c ∈ (plGroupoid I).maximalAtlas M, φ p ∈ c.source := fun p =>
    ⟨chartAt H (φ p), (plGroupoid I).chart_mem_maximalAtlas _, mem_chart_source H _⟩
  -- the sign at a point of the simplex
  have hex : ∀ p : V, p ∈ convexHull ℝ (range v) → ∃ s : ℤˣ, ∀ hp : p ∈ K.space,
      ∀ e ∈ (plGroupoid I).maximalAtlas M, φ ⟨p, hp⟩ ∈ e.source →
        HasSimplexSign b (σ e (φ ⟨p, hp⟩) * s) (polyhedronCoord I φ e) v p := by
    intro p hpv
    obtain ⟨c, hc, hpc⟩ := hchart ⟨p, hsub hpv⟩
    obtain ⟨ε, hε⟩ := (isChartAt_polyhedronCoord hφ hc hpc).exists_hasSimplexSign (b := b) hv hpv
    refine ⟨σ c (φ ⟨p, hsub hpv⟩) * ε, fun hp e he hpe => ?_⟩
    obtain ⟨A, hA, h⟩ := exists_forall_det_pos_of_mem_maximalAtlas hc he hpc hpe
    rw [h2 c hc e he _ ⟨hpc, hpe⟩] at hA
    rw [← mul_assoc, mul_comm (σ e _)]
    exact hε.comp hvi hA (nhdsWithin_mono _ hsub h)
  choose! S hS using hex
  -- it is locally constant
  have hSc : ContinuousOn S (convexHull ℝ (range v)) := by
    intro p hpv
    obtain ⟨c, hc, hpc⟩ := hchart ⟨p, hsub hpv⟩
    have h3 : ∀ᶠ q in 𝓝[K.space] p, ∀ hq : q ∈ K.space, φ ⟨q, hq⟩ ∈ c.source ∧
        σ c (φ ⟨q, hq⟩) = σ c (φ ⟨p, hsub hpv⟩) := by
      refine (eventually_nhdsWithin_coe (p := ⟨p, hsub hpv⟩)).2 ?_
      filter_upwards [φ.continuous.continuousAt.eventually (h1 c hc _ hpc),
        φ.continuous.continuousAt.eventually (c.open_source.mem_nhds hpc)] with q h4 h5 hq
      exact ⟨h5, h4⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hS p hpv (hsub hpv) c hc hpc).eventually hvi, nhdsWithin_mono _ hsub h3,
      self_mem_nhdsWithin] with q h4 h5 hqv
    obtain ⟨h6, h7⟩ := h5 (hsub hqv)
    exact mul_left_cancel (h4.unique hvi (h7 ▸ hS q hqv (hsub hqv) c hc h6))
  refine ⟨S (v 0), fun p hp e he hpe => ?_⟩
  rw [(convex_convexHull ℝ (range v)).isPreconnected.constant hSc
    (subset_convexHull ℝ _ (mem_range_self 0)) hp]
  exact hS p hp p.2 e he hpe

/-- The charts of an orientable triangulated manifold orient the triangulation. -/
theorem IsOrientableB.exists_isCoherentSign (b : AffineBasis (Fin (n + 1)) ℝ E)
    (h : IsOrientableB I M) (hφ : IsPLMap I φ) :
    ∃ o : (Fin (n + 1) → V) → ℤˣ, IsCoherentSign K o := by
  obtain ⟨σ, h1, h2⟩ := h
  have hex := fun (v : Fin (n + 1) → V) (hv : K.IsOrderedFace v) =>
    exists_sign_of_isOrderedFace b hφ h1 (fun e he e' he' x hx =>
      transitionSign_eq_of I (h2 e he e' he' x hx)) hv
  choose! o ho using hex
  have hchart : ∀ p : K.space, ∃ c ∈ (plGroupoid I).maximalAtlas M, φ p ∈ c.source := fun p =>
    ⟨chartAt H (φ p), (plGroupoid I).chart_mem_maximalAtlas _, mem_chart_source H _⟩
  refine ⟨o, fun v hv π => ?_, fun a a' g haa hg ha ha' => ?_⟩
  · have hv0 : v 0 ∈ convexHull ℝ (range v) := subset_convexHull ℝ _ (mem_range_self 0)
    obtain ⟨c, hc, hpc⟩ := hchart ⟨v 0, hv.convexHull_subset hv0⟩
    have h3 := (ho v hv ⟨v 0, _⟩ hv0 c hc hpc).comp_perm π
    rw [mul_assoc] at h3
    exact mul_left_cancel ((ho _ (hv.comp_perm π) ⟨v 0, _⟩
      (by rwa [π.surjective.range_comp]) c hc hpc).unique (hv.comp_perm π).affineIndependent h3)
  · -- the centre of the facet
    have hne : (Finset.univ.erase (0 : Fin (n + 1))).Nonempty := by
      obtain ⟨i, -⟩ := Finset.image_nonempty.1 (K.nonempty_of_mem_faces hg)
      exact ⟨i.succ, Finset.mem_erase.2 ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩⟩
    obtain ⟨x, hx0, hx⟩ : ∃ x, b.coord 0 x = 0 ∧ ∀ i, i ≠ 0 → 0 < b.coord i x := by
      refine ⟨(Finset.univ.erase 0).centroid ℝ b, b.coord_apply_combination_of_notMem
        (Finset.notMem_erase _ _) (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ hne),
        fun i hi => ?_⟩
      rw [b.coord_apply_centroid (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)]
      exact inv_pos.2 (Nat.cast_pos.2 hne.card_pos)
    have hxC : x ∈ convexHull ℝ (range b) := by
      rw [b.convexHull_eq_nonneg_coord]
      exact fun i => (eq_or_ne i 0).elim (fun hi => by rw [hi, hx0]) fun hi => (hx i hi).le
    have hp := simplexMap_mem_convexHull (v := Fin.cons a g) hxC
    have hp' := simplexMap_mem_convexHull (v := Fin.cons a' g) hxC
    rw [← simplexMap_cons_of_coord_eq_zero (a := a) hx0] at hp'
    obtain ⟨c, hc, hpc⟩ := hchart ⟨_, ha.convexHull_subset hp⟩
    obtain ⟨η, h3, h4⟩ :=
      (isChartAt_polyhedronCoord hφ hc hpc).exists_hasSimplexSign_facet haa ha ha' hx0 hx
    have h5 := (ho _ ha ⟨_, _⟩ hp c hc hpc).unique ha.affineIndependent h3
    have h6 := (ho _ ha' ⟨_, _⟩ hp' c hc hpc).unique ha'.affineIndependent h4
    rw [← h5, ← mul_neg] at h6
    rw [mul_left_cancel h6, neg_neg]

/-- **Orientability of a triangulated manifold.**  Let the finite simplicial complex `K` triangulate
the piecewise-linear `n`-manifold `M` by the piecewise-linear homeomorphism `φ`.  Then `M` is
orientable if and only if the `n`-simplices of `K` can be oriented so that the two orientations
induced on every common face of dimension `n - 1` are opposite.

The orientation of an `n`-simplex is a sign for each listing of its vertices without repetition,
which changes with the sign of a permutation.  If `g` lists the vertices of an `(n - 1)`-simplex
that lies in the `n`-simplices with the further vertices `a` and `a'`, then the signs of `a, g` and
of `a', g` are the orientations that the two induce on it. -/
theorem isOrientableB_iff_exists_orientation_of_simplices (hn : finrank ℝ E = n)
    (hK : K.faces.Finite) (φ : K.space ≃ₜ M) (hφ : IsPLMap I φ) :
    IsOrientableB I M ↔ ∃ o : (Fin (n + 1) → V) → ℤˣ,
      (∀ v, Function.Injective v → Finset.univ.image v ∈ K.faces →
        ∀ π : Equiv.Perm (Fin (n + 1)), o (v ∘ π) = Equiv.Perm.sign π * o v) ∧
      ∀ (g : Fin n → V) (a a' : V), Function.Injective g → Finset.univ.image g ∈ K.faces →
        a ∉ range g → a' ∉ range g → a ≠ a' → insert a (Finset.univ.image g) ∈ K.faces →
        insert a' (Finset.univ.image g) ∈ K.faces → o (Fin.cons a g) = -o (Fin.cons a' g) := by
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (k := ℝ) (P := E)
    (ι := Fin (n + 1)) (by simp [hn])
  have himage : ∀ (c : V) (g : Fin n → V),
      Finset.univ.image (Fin.cons c g : Fin (n + 1) → V) = insert c (Finset.univ.image g) :=
    fun c g => Finset.coe_injective (by simp [Fin.range_cons])
  constructor
  · intro h
    obtain ⟨o, ho⟩ := h.exists_isCoherentSign b hφ
    refine ⟨o, fun v hv hvK π => (ho.comp_perm v ⟨hv, hvK⟩ π).trans (mul_comm _ _),
      fun g a a' hg hgK ha ha' haa haK haK' => ho.opposite a a' g haa hgK
        ⟨Fin.cons_injective_iff.2 ⟨ha, hg⟩, (himage a g).symm ▸ haK⟩
        ⟨Fin.cons_injective_iff.2 ⟨ha', hg⟩, (himage a' g).symm ▸ haK'⟩⟩
  · rintro ⟨o, h1, h2⟩
    refine IsCoherentSign.isOrientable b ⟨fun v hv π => (h1 v hv.1 hv.2 π).trans (mul_comm _ _),
      fun a a' g haa hg ha ha' => ?_⟩ hK hφ
    obtain ⟨h3, h4⟩ := Fin.cons_injective_iff.1 ha.1
    exact h2 g a a' h4 hg h3 (Fin.cons_injective_iff.1 ha'.1).1 haa (himage a g ▸ ha.2)
      (himage a' g ▸ ha'.2)

/-- A triangulated piecewise-linear manifold is orientable if and only if the triangulation has an
orientation. -/
theorem isOrientableB_iff_nonempty_orientation (hn : finrank ℝ E = n) (hK : K.faces.Finite)
    (φ : K.space ≃ₜ M) (hφ : IsPLMap I φ) : IsOrientableB I M ↔ Nonempty (K.Orientation n) := by
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (k := ℝ) (P := E)
    (ι := Fin (n + 1)) (by simp [hn])
  rw [← exists_isCoherentSign_iff]
  exact ⟨fun h => h.exists_isCoherentSign b hφ, fun ⟨_, ho⟩ => ho.isOrientable b hK hφ⟩

end Orientation

/-- Let the piecewise-linear manifold `M` be presented as the triple `(M, K, φ)` of a space, a
combinatorial manifold with boundary and a homeomorphism `φ : |K| → M` that is piecewise linear in
the charts of `M`.  Then `M` is orientable if and only if `K` has an orientation. -/
theorem isOrientableB_iff_of_piecewiseLinearManifold {n : ℕ} [NeZero n]
    [ChartedSpace (EuclideanHalfSpace n) M] [HasGroupoid M (plGroupoid (𝓡∂ n))]
    (X : PiecewiseLinearManifold n M) (hX : IsPLMap (𝓡∂ n) X.homeo) :
    IsOrientableB (𝓡∂ n) M ↔ Nonempty ((Geometry.SimplicialComplex.standardRealization
      X.complex.toPreAbstractSimplicialComplex).Orientation n) :=
  isOrientableB_iff_nonempty_orientation finrank_euclideanSpace_fin
    X.isCombinatorialManifoldWithBoundary.1 X.homeo hX

end PL
