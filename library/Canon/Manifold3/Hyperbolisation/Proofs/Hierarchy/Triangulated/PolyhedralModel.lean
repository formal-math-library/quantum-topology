/-
Polyhedral manifolds modelled on unit vectors.
-/
import Canon.Manifold3.Hierarchy.Proofs.HomeoComplete.Bijection
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.FlatPolyhedra

/-!
# Polyhedral manifolds

A finite complex is the image of a complex on unit vectors under a linear map that is injective
there, so homeomorphic polyhedral 3-manifolds correspond under a piecewise-affine bijection.

## Main results

* `Manifold3.Hyperbolisation.exists_linearMap_bijOn_spanComplex`.
* `Manifold3.Hyperbolisation.exists_piecewiseAffine_bijOn_polyhedra`.
-/

open Set Geometry NormalSurface NormalSurfaces NormalSurfaces.Retriangulate TetrahedralGluing
open NormalSurfaces.Haken Canon

namespace Manifold3.Hyperbolisation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite complex is the linear image of a complex on unit vectors. -/
theorem exists_linearMap_bijOn_spanComplex {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    ∃ (N : ℕ) (_ : NeZero N) (F : Set (Finset (Fin N))) (L : (Fin N → ℝ) →ₗ[ℝ] E),
      BijOn L (spanComplex F).space K.space := by
  classical
  obtain ⟨N, v, hN, hv⟩ : ∃ (N : ℕ) (v : Fin N ↪ E), NeZero N ∧
      ∀ t ∈ K.faces, (t : Set E) ⊆ range v := by
    let vs : Finset E := insert 0 (hK.toFinset.biUnion id)
    refine ⟨vs.card, vs.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _),
      ⟨Finset.card_ne_zero.2 (Finset.insert_nonempty _ _)⟩, fun t ht x hx => ?_⟩
    have hxv : x ∈ vs := Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨t, hK.mem_toFinset.2 ht, hx⟩)
    exact ⟨vs.equivFin ⟨x, hxv⟩, by simp⟩
  refine ⟨N, hN, {s | s.map v ∈ K.faces}, Fintype.linearCombination ℝ v, ?_⟩
  set L := Fintype.linearCombination ℝ v
  have hu : ∀ i, L (unitVertex i) = v i := fun i => by
    show L (Pi.single i 1) = v i
    simp [L]
  have hL : ∀ s : Finset (Fin N),
      L '' convexHull ℝ ↑(s.map unitVertex) = convexHull ℝ ↑(s.map v) := fun s => by
    rw [LinearMap.image_convexHull, Finset.coe_map, Finset.coe_map, image_image]
    simp only [hu]
  have hmem : ∀ t ∈ K.faces, ∃ s : Finset (Fin N), s.map v = t := fun t ht => by
    refine ⟨t.preimage v v.injective.injOn, Finset.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
      exact Finset.mem_preimage.1 hi
    · obtain ⟨i, rfl⟩ := hv t ht hx
      exact Finset.mem_map_of_mem v (Finset.mem_preimage.2 hx)
  have hface : ∀ z ∈ (spanComplex {s | s.map v ∈ K.faces}).space,
      ∃ s : Finset (Fin N), s.map v ∈ K.faces ∧ z ∈ convexHull ℝ ↑(s.map unitVertex) := by
    intro z hz
    obtain ⟨_, ⟨s, ⟨hne, t, ht, hst⟩, rfl⟩, hzs⟩ := SimplicialComplex.mem_space_iff.1 hz
    exact ⟨s, K.down_closed ht (Finset.map_subset_map.2 hst) hne.map, hzs⟩
  -- weights on a face are determined by the point
  have huniq : ∀ s : Finset (Fin N), s.map v ∈ K.faces →
      InjOn L (convexHull ℝ ↑(s.map unitVertex)) := by
    intro s hs z hz z' hz' he
    rw [convexHull_map_unitVertex] at hz hz'
    have hind : AffineIndependent ℝ fun i : s => v i := by
      let ι : s ↪ ((s.map v : Finset E) : Set E) := ⟨fun i => ⟨v i, Finset.mem_map_of_mem v i.2⟩,
        fun i j h => Subtype.ext (v.injective (congrArg Subtype.val h))⟩
      exact (K.indep hs).comp_embedding ι
    have hoff : ∀ i ∉ s, (z - z') i = 0 := fun i hi => by simp [hz.2 i hi, hz'.2 i hi]
    have h1 : ∑ i : s, (z - z') i = 0 := by
      rw [Finset.sum_coe_sort s (fun i => (z - z') i), Finset.sum_subset (Finset.subset_univ s)
        fun i _ hi => hoff i hi]
      simp [hz.1.2, hz'.1.2]
    have h2 : ∑ i : s, (z - z') i • v i = 0 := by
      rw [Finset.sum_coe_sort s (fun i => (z - z') i • v i), Finset.sum_subset
        (Finset.subset_univ s) fun i _ hi => by rw [hoff i hi, zero_smul]]
      simpa [L, Fintype.linearCombination_apply, sub_smul, sub_eq_zero] using he
    have h := affineIndependent_iff.1 hind Finset.univ (fun i => (z - z') i) h1 h2
    funext i
    by_cases hi : i ∈ s
    · exact sub_eq_zero.1 (h ⟨i, hi⟩ (Finset.mem_univ _))
    · exact sub_eq_zero.1 (hoff i hi)
  refine ⟨fun z hz => ?_, fun z hz z' hz' he => ?_, fun y hy => ?_⟩
  · obtain ⟨s, hs, hzs⟩ := hface z hz
    exact K.convexHull_subset_space hs (hL s ▸ mem_image_of_mem L hzs)
  · obtain ⟨s, hs, hzs⟩ := hface z hz
    obtain ⟨t, ht, hzt⟩ := hface z' hz'
    have hy : L z ∈ convexHull ℝ ↑((s ∩ t).map v) := by
      rw [Finset.map_inter, Finset.coe_inter]
      exact K.inter_subset_convexHull hs ht
        ⟨hL s ▸ mem_image_of_mem L hzs, he ▸ hL t ▸ mem_image_of_mem L hzt⟩
    rw [← hL] at hy
    obtain ⟨w, hw, hwy⟩ := hy
    have hmono : ∀ {a b : Finset (Fin N)}, a ⊆ b →
        convexHull ℝ (↑(a.map unitVertex) : Set (Fin N → ℝ)) ⊆
          convexHull ℝ ↑(b.map unitVertex) := fun h =>
      convexHull_mono (Finset.coe_subset.2 (Finset.map_subset_map.2 h))
    exact (huniq s hs hzs (hmono Finset.inter_subset_left hw) hwy.symm).trans
      (huniq t ht (hmono Finset.inter_subset_right hw) hzt (hwy.trans he))
  · obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
    obtain ⟨s, rfl⟩ := hmem t ht
    rw [← hL] at hyt
    obtain ⟨z, hz, rfl⟩ := hyt
    exact ⟨z, SimplicialComplex.mem_space_iff.2 ⟨_, map_mem_faces_spanComplex.2
      ⟨Finset.map_nonempty.1 (K.nonempty_of_mem_faces ht), s, ht, subset_rfl⟩, hz⟩, rfl⟩

/-- Homeomorphic polyhedral 3-manifolds correspond piecewise affinely, with piecewise-affine
inverse. -/
theorem exists_piecewiseAffine_bijOn_polyhedra {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {A : Set E} {B : Set F}
    (hA : SimplicialComplex.IsCompactPolyhedron A) (hB : SimplicialComplex.IsCompactPolyhedron B)
    (hM : TopManifold.IsTopologicalManifold 3 A) (e : A ≃ₜ B) :
    ∃ (f : E → F) (g : F → E), IsPiecewiseAffineBijOn f A B ∧ IsPiecewiseAffineBijOn g B A ∧
      InvOn g f A B := by
  classical
  obtain ⟨K, hK, rfl⟩ := hA
  obtain ⟨K', hK', rfl⟩ := hB
  obtain ⟨N, _, F₁, L₁, hL₁⟩ := exists_linearMap_bijOn_spanComplex hK
  obtain ⟨N', _, F₂, L₂, hL₂⟩ := exists_linearMap_bijOn_spanComplex hK'
  have hcpt : ∀ {n : ℕ} (G : Set (Finset (Fin n))), CompactSpace (spanComplex G).space := fun G =>
    isCompact_iff_compactSpace.1 (finite_faces_spanComplex.isCompact_biUnion fun t _ =>
      t.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  have := hcpt F₁
  have := hcpt F₂
  let h₁ : (spanComplex F₁).space ≃ₜ K.space :=
    Continuous.homeoOfEquivCompactToT2 (f := hL₁.equiv L₁)
      ((L₁.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)
  let h₂ : (spanComplex F₂).space ≃ₜ K'.space :=
    Continuous.homeoOfEquivCompactToT2 (f := hL₂.equiv L₂)
      ((L₂.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)
  obtain ⟨f₀, hf₀⟩ := exists_piecewiseAffine_bijOn
    (isPLManifoldSet_of_isTopologicalManifoldWithBoundary finite_faces_spanComplex
      (hM.toOther.of_homeomorph h₁.symm))
    (isPLManifoldSet_of_isTopologicalManifoldWithBoundary finite_faces_spanComplex
      (hM.toOther.of_homeomorph (e.trans h₂.symm))) (h₁.trans (e.trans h₂.symm))
  -- the inverse of the parametrisation of the source is piecewise affine
  let L₁' := Function.invFunOn L₁ (spanComplex F₁).space
  have hinv₁ := hL₁.invOn_invFunOn
  have hL₁' : IsPiecewiseAffineBijOn L₁' K.space (spanComplex F₁).space := by
    refine ⟨?_, hinv₁.symm.bijOn hL₁.surjOn.mapsTo_invFunOn hL₁.mapsTo⟩
    rw [← hL₁.image_eq]
    exact Canon.GluingSpines.isPiecewiseAffineOn_of_comp_polyhedron (u := id)
      ⟨_, finite_faces_spanComplex, rfl⟩
      (isPiecewiseAffineOn_continuousAffineMap L₁.toContinuousLinearMap.toContinuousAffineMap _)
      (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _) fun x hx =>
        hinv₁.1 hx
  have hf : IsPiecewiseAffineBijOn (L₂ ∘ f₀ ∘ L₁') K.space K'.space :=
    (IsPiecewiseAffineBijOn.of_affine L₂.toContinuousLinearMap.toContinuousAffineMap hL₂).comp
      (hf₀.comp hL₁')
  have hinv := hf.bijOn.invOn_invFunOn
  refine ⟨L₂ ∘ f₀ ∘ L₁', Function.invFunOn (L₂ ∘ f₀ ∘ L₁') K.space, hf, ⟨?_, ?_⟩, hinv⟩
  · rw [← hf.bijOn.image_eq]
    exact Canon.GluingSpines.isPiecewiseAffineOn_of_comp_polyhedron (u := id) ⟨K, hK, rfl⟩
      hf.isPiecewiseAffineOn
      (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _) fun x hx =>
        hinv.1 hx
  · exact hinv.symm.bijOn hf.bijOn.surjOn.mapsTo_invFunOn hf.bijOn.mapsTo

end Manifold3.Hyperbolisation
