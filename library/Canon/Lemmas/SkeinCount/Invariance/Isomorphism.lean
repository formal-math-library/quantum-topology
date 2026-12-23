/-
Lemmas only: isomorphisms of curves and what they keep.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.RiemannSurface.Bordered
import Canon.Lemmas.SingularHomology.EulerOpenUnion

/-!
# Isomorphisms of curves

Isomorphism of curves is an equivalence relation.  It keeps interior and boundary points and the
Euler characteristic of the smoothed domain.

## Main results

* `BorderedRiemannSurface.IsBiholomorphism.trans`: biholomorphisms compose.
* `SkeinsOnBranes.NodalMap.Isomorphic.refl`, `symm`, `trans`.
* `SkeinsOnBranes.NodalMap.Isomorphic.smoothedEuler_eq`, `nodes_eq_empty_iff`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace BorderedRiemannSurface

open EuclideanHalfSpace

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  [BorderedRiemannSurface Y] [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 2) Z]

omit [BorderedRiemannSurface X] [BorderedRiemannSurface Y] in
/-- A diffeomorphism of surfaces with boundary maps exactly the interior points to interior
points. -/
theorem apply_mem_interior_iff [IsManifold (𝓡∂ 2) ∞ X] [IsManifold (𝓡∂ 2) ∞ Y]
    (e : X ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y) (p : X) :
    e p ∈ (𝓡∂ 2).interior Y ↔ p ∈ (𝓡∂ 2).interior X :=
  Set.ext_iff.1 (e.isLocalDiffeomorph.preimage_interior (by simp)) p

omit [BorderedRiemannSurface X] [BorderedRiemannSurface Y] in
/-- A diffeomorphism of surfaces with boundary maps exactly the boundary points to boundary
points. -/
theorem apply_mem_boundary_iff [IsManifold (𝓡∂ 2) ∞ X] [IsManifold (𝓡∂ 2) ∞ Y]
    (e : X ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y) (p : X) :
    e p ∈ (𝓡∂ 2).boundary Y ↔ p ∈ (𝓡∂ 2).boundary X :=
  Set.ext_iff.1 (e.isLocalDiffeomorph.preimage_boundary (by simp)) p

omit [BorderedRiemannSurface Y] [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 2) Z] in
/-- A chart takes interior points to the open upper half-plane. -/
theorem toComplex_chart_im_pos {c : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (hc : c ∈ atlas (EuclideanHalfSpace 2) X) {p : X} (hp : p ∈ c.source)
    (hi : p ∈ (𝓡∂ 2).interior X) : 0 < (toComplex (c p)).im := by
  have h := interior_mono (OpenPartialHomeomorph.extend_target_subset_range (I := 𝓡∂ 2) c)
    (((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) hc hp).1 hi)
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at h
  exact h

omit [BorderedRiemannSurface Y] [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 2) Z] in
/-- A point which a chart takes to the open upper half-plane is an interior point. -/
theorem symm_ofComplex_mem_interior {c : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (hc : c ∈ atlas (EuclideanHalfSpace 2) X) {z : ℂ} (hz : 0 < z.im)
    (hzt : ofComplex z ∈ c.target) : c.symm (ofComplex z) ∈ (𝓡∂ 2).interior X := by
  refine ((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) hc (c.map_target hzt)).2 ?_
  rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply, c.right_inv hzt,
    OpenPartialHomeomorph.extend_target, interior_inter, interior_range_modelWithCornersEuclideanHalfSpace]
  refine ⟨?_, by
    show 0 < (ofComplex z).val 0
    rw [(ofComplex_val hz.le).1]; exact hz⟩
  refine mem_interior.2 ⟨(𝓡∂ 2).symm ⁻¹' c.target, Subset.rfl,
    c.open_target.preimage (𝓡∂ 2).continuous_symm, ?_⟩
  show (𝓡∂ 2).symm ((𝓡∂ 2) (ofComplex z)) ∈ c.target
  rwa [(𝓡∂ 2).left_inv]

/-- Holomorphic diffeomorphisms compose: the composite is holomorphic. -/
theorem IsHolomorphic.comp_diffeomorph {g : Y → Z} (hg : IsHolomorphic g)
    {e : X ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y} (he : IsHolomorphic e) : IsHolomorphic (g ∘ e) := by
  refine ⟨hg.1.comp he.1, fun c hc c' hc' z hz => ?_⟩
  obtain ⟨hzim, hzt, hzg⟩ := hz
  set p := c.symm (ofComplex z) with hp
  set d := chartAt (EuclideanHalfSpace 2) (e p) with hd
  have hd' : d ∈ atlas (EuclideanHalfSpace 2) Y := chart_mem_atlas _ _
  have hde : e p ∈ d.source := mem_chart_source _ _
  have hwim : 0 < (toComplex (d (e p))).im :=
    toComplex_chart_im_pos hd' hde
      ((apply_mem_interior_iff e p).2 (symm_ofComplex_mem_interior hc hzim hzt))
  set F : ℂ → ℂ := toComplex ∘ (d ∘ e ∘ c.symm) ∘ ofComplex with hF
  set G : ℂ → ℂ := toComplex ∘ (c' ∘ g ∘ d.symm) ∘ ofComplex with hG
  have hopen : ∀ {V : Set (EuclideanHalfSpace 2)}, IsOpen V →
      IsOpen {u : ℂ | 0 < u.im ∧ ofComplex u ∈ V} := fun hV =>
    (isOpen_lt continuous_const Complex.continuous_im).inter (hV.preimage continuous_ofComplex)
  have hFd : DifferentiableAt ℂ F z := by
    refine (he.2 c hc d hd' z ⟨hzim, hzt, hde⟩).differentiableAt ?_
    exact (hopen (c.continuousOn_symm.isOpen_inter_preimage c.open_target
      (d.open_source.preimage he.1))).mem_nhds ⟨hzim, hzt, hde⟩
  have hFz : F z = toComplex (d (e p)) := rfl
  have hw : ofComplex (F z) = d (e p) := by rw [hFz, ofComplex_toComplex]
  have hGd : DifferentiableAt ℂ G (F z) := by
    have hmem : (0 : ℝ) < (F z).im ∧
        ofComplex (F z) ∈ d.target ∩ d.symm ⁻¹' (g ⁻¹' c'.source) := by
      refine ⟨hFz ▸ hwim, ?_⟩
      rw [hw]
      refine ⟨d.map_source hde, ?_⟩
      show g (d.symm (d (e p))) ∈ c'.source
      rw [d.left_inv hde]
      exact hzg
    refine (hg.2 d hd' c' hc' (F z) hmem).differentiableAt ?_
    exact (hopen (d.continuousOn_symm.isOpen_inter_preimage d.open_target
      (c'.open_source.preimage hg.1))).mem_nhds hmem
  refine ((hGd.comp z hFd).congr_of_eventuallyEq ?_).differentiableWithinAt
  have hev : ∀ᶠ u in 𝓝 z, ofComplex u ∈ c.target ∩ c.symm ⁻¹' (e ⁻¹' d.source) :=
    continuous_ofComplex.continuousAt.eventually
      ((c.continuousOn_symm.isOpen_inter_preimage c.open_target
        (d.open_source.preimage he.1)).mem_nhds ⟨hzt, hde⟩)
  filter_upwards [hev] with u hu
  simp only [hF, hG, Function.comp_apply, ofComplex_toComplex]
  rw [d.left_inv hu.2]

/-- The identity is a biholomorphism. -/
theorem isBiholomorphism_refl : IsBiholomorphism (Diffeomorph.refl (𝓡∂ 2) X ∞) := by
  refine ⟨?_, ?_⟩
  all_goals exact ⟨continuous_id, fun c hc c' hc' =>
    (BorderedRiemannSurface.isHolomorphicInside c hc c' hc').mono fun z hz => ⟨hz.1, hz.2.1, hz.2.2⟩⟩

omit [BorderedRiemannSurface X] [BorderedRiemannSurface Y] [TopologicalSpace Z]
  [ChartedSpace (EuclideanHalfSpace 2) Z] in
/-- The inverse of a biholomorphism is one. -/
theorem IsBiholomorphism.symm {e : X ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y} (he : IsBiholomorphism e) :
    IsBiholomorphism e.symm :=
  ⟨he.2, he.1⟩

/-- Biholomorphisms compose. -/
theorem IsBiholomorphism.trans [BorderedRiemannSurface Z] {e : X ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y}
    {e' : Y ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Z} (he : IsBiholomorphism e) (he' : IsBiholomorphism e') :
    IsBiholomorphism (e.trans e') :=
  ⟨he'.1.comp_diffeomorph he.1, he.2.comp_diffeomorph he'.2⟩

end BorderedRiemannSurface

namespace SkeinsOnBranes.NodalMap

open BorderedRiemannSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {u v w : NodalMap E X}

/-- A curve is isomorphic to itself. -/
@[refl]
theorem Isomorphic.refl (u : NodalMap E X) : u.Isomorphic u :=
  ⟨Diffeomorph.refl (𝓡∂ 2) u.carrier ∞, isBiholomorphism_refl, fun _ => rfl, by simp⟩

/-- Isomorphism of curves is symmetric. -/
@[symm]
theorem Isomorphic.symm (h : u.Isomorphic v) : v.Isomorphic u := by
  obtain ⟨e, he, hu, hn⟩ := h
  refine ⟨e.symm, he.symm, fun p => by rw [← hu (e.symm p), e.apply_symm_apply], ?_⟩
  rw [← hn, image_image]
  simp [Sym2.map_map]

/-- Isomorphism of curves is transitive. -/
@[trans]
theorem Isomorphic.trans (h : u.Isomorphic v) (h' : v.Isomorphic w) : u.Isomorphic w := by
  obtain ⟨e, he, hu, hn⟩ := h
  obtain ⟨e', he', hv, hn'⟩ := h'
  refine ⟨e.trans e', he.trans he', fun p => ?_, ?_⟩
  · show w.toFun (e' (e p)) = u.toFun p
    rw [hv, hu]
  · rw [← hn', ← hn, image_image]
    exact image_congr fun q _ => by rw [Sym2.map_map]; rfl

/-- Isomorphic curves have isomorphic normalisations. -/
theorem Isomorphic.normalisation (h : u.Isomorphic v) :
    u.normalisation.Isomorphic v.normalisation := by
  obtain ⟨e, he, hu, -⟩ := h
  refine ⟨e, he, hu, ?_⟩
  show Sym2.map e '' ((∅ : Finset (Sym2 u.carrier)) : Set (Sym2 u.carrier)) =
    ((∅ : Finset (Sym2 v.carrier)) : Set (Sym2 v.carrier))
  simp

open Classical in
/-- Isomorphic curves have as many nodes of each kind and homeomorphic domains, so one smoothed
Euler characteristic. -/
theorem Isomorphic.smoothedEuler_eq (h : u.Isomorphic v) :
    u.smoothedEuler = v.smoothedEuler := by
  obtain ⟨e, -, -, hn⟩ := h
  have hv : v.nodes = u.nodes.image (Sym2.map e) := Finset.coe_injective (by rw [Finset.coe_image, hn])
  rw [smoothedEuler, smoothedEuler,
    AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph e.toHomeomorph, hv,
    Finset.sum_image fun a _ b _ hab =>
      Sym2.map.injective (f := (e : u.carrier → v.carrier)) e.injective hab]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  have hd : (Sym2.map e q).IsDiag ↔ q.IsDiag :=
    Sym2.isDiag_map (f := (e : u.carrier → v.carrier)) e.injective
  simp [hd, Sym2.mem_map, apply_mem_interior_iff]

/-- A curve with nodes has smaller smoothed Euler characteristic than its normalisation. -/
theorem smoothedEuler_lt_normalisation (h : u.nodes ≠ ∅) :
    u.smoothedEuler < u.normalisation.smoothedEuler := by
  simp only [smoothedEuler, NodalMap.normalisation, Finset.sum_empty, sub_zero]
  exact sub_lt_self _ (Finset.sum_pos (fun q _ => by split_ifs <;> norm_num)
    (Finset.nonempty_iff_ne_empty.2 h))

/-- Isomorphic curves are both without nodes or both with some. -/
theorem Isomorphic.nodes_eq_empty_iff (h : u.Isomorphic v) : u.nodes = ∅ ↔ v.nodes = ∅ := by
  obtain ⟨e, -, -, hn⟩ := h
  rw [← Finset.coe_eq_empty, ← Finset.coe_eq_empty, ← hn, image_eq_empty]

/-- The nodes carried to another domain are nodes there. -/
theorem IsomorphicWithNodes.isNodeSet {N : Finset (Sym2 v.carrier)}
    (h : u.IsomorphicWithNodes v N) : IsNodeSet v.toFun N := by
  obtain ⟨e, -, hu, hn⟩ := h
  have hmem : ∀ {a b}, s(a, b) ∈ N → s(e.symm a, e.symm b) ∈ u.nodes := fun {a b} hab => by
    rw [← Finset.mem_coe, ← hn] at hab
    obtain ⟨z, hz, hzab⟩ := hab
    rwa [show s(e.symm a, e.symm b) = z by
      rw [← Sym2.map_mk (f := e.symm) a b, ← hzab, Sym2.map_map]
      exact (Sym2.map_congr fun x _ => e.symm_apply_apply x).trans (congrFun Sym2.map_id z)]
  intro p q hpq
  obtain ⟨h1, h2, h3, h4⟩ := u.isNodeSet _ _ (hmem hpq)
  refine ⟨?_, ?_, fun hd => ?_, fun q' hq' => e.symm.injective (h4 _ (hmem hq'))⟩
  · rw [← e.apply_symm_apply p, ← e.apply_symm_apply q, hu, hu]
    exact h1
  · rw [← apply_mem_interior_iff e.symm p, ← apply_mem_interior_iff e.symm q]
    exact h2
  · exact (apply_mem_interior_iff e.symm p).1 (h3 (congrArg e.symm hd))

/-- A curve which is `v` with nodes `N` is isomorphic to the curve so made. -/
theorem IsomorphicWithNodes.isomorphic {N : Finset (Sym2 v.carrier)}
    (h : u.IsomorphicWithNodes v N) :
    u.Isomorphic { v with nodes := N, isNodeSet := h.isNodeSet } :=
  h

end SkeinsOnBranes.NodalMap

end
