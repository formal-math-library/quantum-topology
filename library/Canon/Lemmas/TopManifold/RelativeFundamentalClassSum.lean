/-
The disjoint union of two intervals modulo its boundary, in singular homology.
-/
import Canon.Lemmas.TopManifold.RelativeFundamentalClassInterval

/-!
# Classes of the disjoint union of two intervals modulo its boundary

The disjoint union `I ⊔ I` of two copies of the unit interval is a compact manifold of dimension
one with two components.  The image in `H_1(I ⊔ I, ∂(I ⊔ I); R)` of a class of the first copy
restricts to zero at the interior points of the second copy, and the sum of the images of a
generator of `H_1(I, ∂I; R)` under the two inclusions restricts to a generator at every interior
point.

## Main results

* `AlgebraicTopology.relativeHomology.map_id_map_eq_zero_of_notMem_range`: a class which comes
  from a subspace restricts to zero at the points off the subspace.
* `TopManifold.map_id_map_inl_unitInterval_eq_zero`: the case of the two intervals.
* `TopManifold.exists_rOrientation_sum_unitInterval`: an `R`-orientation of the interior of
  `I ⊔ I` and a class of the first interval whose image restricts to this orientation at the
  interior points of the first interval.
-/

open CategoryTheory Limits Set

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]

/-- **A class carried by a subspace restricts to zero off the subspace.**  Let `f : X → Z` be a
continuous map which sends `B` into `B'`, and `z` a point of `Z` outside the range of `f` and
outside `B'`.  The image in `H_k(Z, B'; R)` of a class of `H_k(X, B; R)` restricts to zero in
`H_k(Z | z; R)`: the composite factors through `H_k(X, X; R) = 0`. -/
theorem relativeHomology.map_id_map_eq_zero_of_notMem_range (f : C(X, Z)) {B : Set X}
    {B' : Set Z} (hB : MapsTo f B B') {z : Z} (hz : z ∉ range f)
    (hm : MapsTo (ContinuousMap.id Z) B' ({z}ᶜ : Set Z)) (k : ℕ)
    (w : relativeHomology R (univ : Set X) B (subset_univ _) k) :
    (relativeHomology.map R (ContinuousMap.id Z) (subset_univ B') (subset_univ ({z}ᶜ : Set Z))
      (mapsTo_univ _ _) hm k).hom
      ((relativeHomology.map R f (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hB k).hom w) =
      0 := by
  have hf : MapsTo f (univ : Set X) ({z}ᶜ : Set Z) := fun x _ hx =>
    hz ⟨x, mem_singleton_iff.1 hx⟩
  have e := congrArg (fun φ => φ.hom w) (relativeHomology.map_comp_map_eq R f
    (ContinuousMap.id Z) (ContinuousMap.id X) f rfl (subset_univ B) (subset_univ B')
    (subset_univ (univ : Set X)) (subset_univ ({z}ᶜ : Set Z)) (mapsTo_univ _ _) hB
    (mapsTo_univ _ _) hm (mapsTo_univ _ _) (mapsTo_univ _ _) (mapsTo_univ _ _) hf k)
  have := relativeHomology.subsingleton_of_subset R (subset_univ (univ : Set X)) (subset_univ _) k
  have h0 : (relativeHomology.map R (ContinuousMap.id X) (subset_univ B)
      (subset_univ (univ : Set X)) (mapsTo_univ _ _) (mapsTo_univ _ _) k).hom w = 0 :=
    Subsingleton.elim _ _
  exact e.trans ((congrArg _ h0).trans
    (map_zero (relativeHomology.map R f (subset_univ (univ : Set X))
      (subset_univ ({z}ᶜ : Set Z)) (mapsTo_univ _ _) hf k).hom))

end AlgebraicTopology

namespace TopManifold

open AlgebraicTopology

section Sum

/-- The inclusion of the first interval sends boundary points to boundary points. -/
theorem mapsTo_inl_boundary_unitInterval :
    MapsTo (⟨Sum.inl, continuous_inl⟩ : C(unitInterval, unitInterval ⊕ unitInterval))
      (boundary 1 unitInterval) (boundary 1 (unitInterval ⊕ unitInterval)) :=
  fun x hx => (mem_boundary_iff_of_isOpenEmbedding Topology.IsOpenEmbedding.inl x).2 hx

/-- The inclusion of the second interval sends boundary points to boundary points. -/
theorem mapsTo_inr_boundary_unitInterval :
    MapsTo (⟨Sum.inr, continuous_inr⟩ : C(unitInterval, unitInterval ⊕ unitInterval))
      (boundary 1 unitInterval) (boundary 1 (unitInterval ⊕ unitInterval)) :=
  fun x hx => (mem_boundary_iff_of_isOpenEmbedding Topology.IsOpenEmbedding.inr x).2 hx

/-- The boundary of the disjoint union of two intervals is closed. -/
theorem isClosed_boundary_sum_unitInterval :
    IsClosed (boundary 1 (unitInterval ⊕ unitInterval)) := by
  rw [isClosed_sum_iff]
  constructor
  · have h : Sum.inl ⁻¹' boundary 1 (unitInterval ⊕ unitInterval) = boundary 1 unitInterval := by
      ext x
      exact mem_boundary_iff_of_isOpenEmbedding Topology.IsOpenEmbedding.inl x
    rw [h]
    exact isClosed_boundary_unitInterval
  · have h : Sum.inr ⁻¹' boundary 1 (unitInterval ⊕ unitInterval) = boundary 1 unitInterval := by
      ext x
      exact mem_boundary_iff_of_isOpenEmbedding Topology.IsOpenEmbedding.inr x
    rw [h]
    exact isClosed_boundary_unitInterval

/-- The midpoint of the first interval is an interior point of the disjoint union. -/
theorem inl_half_mem_compl_boundary_sum_unitInterval :
    (Sum.inl (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) :
      unitInterval ⊕ unitInterval) ∈ (boundary 1 (unitInterval ⊕ unitInterval))ᶜ :=
  fun h => half_mem_compl_boundary_unitInterval
    ((mem_boundary_iff_of_isOpenEmbedding Topology.IsOpenEmbedding.inl _).1 h)

/-- The midpoint of the second interval is an interior point of the disjoint union. -/
theorem inr_half_mem_compl_boundary_sum_unitInterval :
    (Sum.inr (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) :
      unitInterval ⊕ unitInterval) ∈ (boundary 1 (unitInterval ⊕ unitInterval))ᶜ :=
  fun h => half_mem_compl_boundary_unitInterval
    ((mem_boundary_iff_of_isOpenEmbedding Topology.IsOpenEmbedding.inr _).1 h)

/-- Every point of the disjoint union of two intervals lies in the domain of a chart with values
in the half-line. -/
theorem exists_halfSpace_chart_sum_unitInterval (p : unitInterval ⊕ unitInterval) :
    ∃ Φ : OpenPartialHomeomorph (unitInterval ⊕ unitInterval) (EuclideanHalfSpace 1),
      p ∈ Φ.source := by
  rcases p with x | x
  · obtain ⟨Φ, hΦ⟩ := isTopologicalManifold_unitInterval.exists_halfSpace_chart x
    refine ⟨((Topology.IsOpenEmbedding.inl (X := unitInterval)
      (Y := unitInterval)).toOpenPartialHomeomorph Sum.inl).symm.trans Φ, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨⟨x, mem_univ x, rfl⟩, ?_⟩
    rw [mem_preimage]
    have h := (Topology.IsOpenEmbedding.inl (X := unitInterval)
      (Y := unitInterval)).toOpenPartialHomeomorph_left_inv (f := Sum.inl) (x := x)
    rw [h]
    exact hΦ
  · obtain ⟨Φ, hΦ⟩ := isTopologicalManifold_unitInterval.exists_halfSpace_chart x
    refine ⟨((Topology.IsOpenEmbedding.inr (X := unitInterval)
      (Y := unitInterval)).toOpenPartialHomeomorph Sum.inr).symm.trans Φ, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨⟨x, mem_univ x, rfl⟩, ?_⟩
    rw [mem_preimage]
    have h := (Topology.IsOpenEmbedding.inr (X := unitInterval)
      (Y := unitInterval)).toOpenPartialHomeomorph_left_inv (f := Sum.inr) (x := x)
    rw [h]
    exact hΦ

variable (R : Type v) [CommRing R]

/-- **A class of one component.**  In the disjoint union of two intervals, the image of a class
of `H_1(I, ∂I; R)` under the inclusion of the first interval restricts to zero at every point
of the second interval which is off the boundary. -/
theorem map_id_map_inl_unitInterval_eq_zero (y : ↥(boundary 1 (unitInterval ⊕ unitInterval))ᶜ)
    (hy : (y : unitInterval ⊕ unitInterval) ∈ range Sum.inr)
    (w : relativeHomology R (univ : Set unitInterval) (boundary 1 unitInterval)
      (subset_univ _) 1) :
    (relativeHomology.map R (ContinuousMap.id (unitInterval ⊕ unitInterval))
      (subset_univ (boundary 1 (unitInterval ⊕ unitInterval)))
      (subset_univ ({(y : unitInterval ⊕ unitInterval)}ᶜ : Set (unitInterval ⊕ unitInterval)))
      (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val y) 1).hom
      ((relativeHomology.map R
        (⟨Sum.inl, continuous_inl⟩ : C(unitInterval, unitInterval ⊕ unitInterval))
        (subset_univ (boundary 1 unitInterval))
        (subset_univ (boundary 1 (unitInterval ⊕ unitInterval))) (mapsTo_univ _ _)
        mapsTo_inl_boundary_unitInterval 1).hom w) = 0 := by
  refine relativeHomology.map_id_map_eq_zero_of_notMem_range R _ _ ?_ _ 1 w
  rintro ⟨x, hx⟩
  obtain ⟨x', hx'⟩ := hy
  have h : (Sum.inl x : unitInterval ⊕ unitInterval) = Sum.inr x' := hx.trans hx'.symm
  exact Sum.inl_ne_inr h

/-- **The orientation of two intervals.**  There are an `R`-orientation `μ` of the interior of
the disjoint union of two intervals and a generator `w` of `H_1(I, ∂I; R)` such that the sum of
the images of `w` under the two inclusions restricts to `μ_p` at every interior point `p`, and
the image of `w` under the first inclusion restricts to `μ_p` at the interior points `p` of the
first interval. -/
theorem exists_rOrientation_sum_unitInterval :
    ∃ (μ : ROrientation R 1 ↥(boundary 1 (unitInterval ⊕ unitInterval))ᶜ)
      (w : relativeHomology R (univ : Set unitInterval) (boundary 1 unitInterval)
        (subset_univ _) 1),
      Submodule.span R {w} = ⊤ ∧
      (∀ p : ↥(boundary 1 (unitInterval ⊕ unitInterval))ᶜ,
        (relativeHomology.map R (ContinuousMap.id (unitInterval ⊕ unitInterval))
          (subset_univ (boundary 1 (unitInterval ⊕ unitInterval)))
          (subset_univ ({(p : unitInterval ⊕ unitInterval)}ᶜ : Set (unitInterval ⊕ unitInterval)))
          (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val p) 1).hom
          ((relativeHomology.map R
            (⟨Sum.inl, continuous_inl⟩ : C(unitInterval, unitInterval ⊕ unitInterval))
            (subset_univ (boundary 1 unitInterval))
            (subset_univ (boundary 1 (unitInterval ⊕ unitInterval))) (mapsTo_univ _ _)
            mapsTo_inl_boundary_unitInterval 1).hom w +
          (relativeHomology.map R
            (⟨Sum.inr, continuous_inr⟩ : C(unitInterval, unitInterval ⊕ unitInterval))
            (subset_univ (boundary 1 unitInterval))
            (subset_univ (boundary 1 (unitInterval ⊕ unitInterval))) (mapsTo_univ _ _)
            mapsTo_inr_boundary_unitInterval 1).hom w) =
        (relativeHomology.map R (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥(boundary 1 (unitInterval ⊕ unitInterval))ᶜ, unitInterval ⊕ unitInterval))
          (subset_univ ({p}ᶜ : Set ↥(boundary 1 (unitInterval ⊕ unitInterval))ᶜ))
          (subset_univ ({(p : unitInterval ⊕ unitInterval)}ᶜ : Set (unitInterval ⊕ unitInterval)))
          (mapsTo_univ _ _) (mapsTo_val_compl_singleton p) 1).hom (μ.toFun p).val) ∧
      ∀ p : ↥(boundary 1 (unitInterval ⊕ unitInterval))ᶜ,
        (p : unitInterval ⊕ unitInterval) ∈ range Sum.inl →
        (relativeHomology.map R (ContinuousMap.id (unitInterval ⊕ unitInterval))
          (subset_univ (boundary 1 (unitInterval ⊕ unitInterval)))
          (subset_univ ({(p : unitInterval ⊕ unitInterval)}ᶜ : Set (unitInterval ⊕ unitInterval)))
          (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val p) 1).hom
          ((relativeHomology.map R
            (⟨Sum.inl, continuous_inl⟩ : C(unitInterval, unitInterval ⊕ unitInterval))
            (subset_univ (boundary 1 unitInterval))
            (subset_univ (boundary 1 (unitInterval ⊕ unitInterval))) (mapsTo_univ _ _)
            mapsTo_inl_boundary_unitInterval 1).hom w) =
        (relativeHomology.map R (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥(boundary 1 (unitInterval ⊕ unitInterval))ᶜ, unitInterval ⊕ unitInterval))
          (subset_univ ({p}ᶜ : Set ↥(boundary 1 (unitInterval ⊕ unitInterval))ᶜ))
          (subset_univ ({(p : unitInterval ⊕ unitInterval)}ᶜ : Set (unitInterval ⊕ unitInterval)))
          (mapsTo_univ _ _) (mapsTo_val_compl_singleton p) 1).hom (μ.toFun p).val := by
  obtain ⟨w, hw⟩ := relativeHomology.exists_bijective_smul_unitInterval R boundary_unitInterval
  have hspan : Submodule.span R {w} = ⊤ := (span_singleton_eq_top_iff_bijective_smul hw w).2 hw
  -- the restriction of the image of `w` under an open embedding `f` of the interval
  have key : ∀ (f : C(unitInterval, unitInterval ⊕ unitInterval))
      (hf : Topology.IsOpenEmbedding f)
      (hB : MapsTo f (boundary 1 unitInterval) (boundary 1 (unitInterval ⊕ unitInterval)))
      (p : ↥(boundary 1 (unitInterval ⊕ unitInterval))ᶜ) (x : unitInterval),
      f x = (p : unitInterval ⊕ unitInterval) →
      Submodule.span R {(relativeHomology.map R (ContinuousMap.id (unitInterval ⊕ unitInterval))
        (subset_univ (boundary 1 (unitInterval ⊕ unitInterval)))
        (subset_univ ({(p : unitInterval ⊕ unitInterval)}ᶜ : Set (unitInterval ⊕ unitInterval)))
        (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val p) 1).hom
        ((relativeHomology.map R f (subset_univ (boundary 1 unitInterval))
          (subset_univ (boundary 1 (unitInterval ⊕ unitInterval))) (mapsTo_univ _ _)
          hB 1).hom w)} = ⊤ := by
    intro f hf hB p x hx
    have hxb : x ∈ (boundary 1 unitInterval)ᶜ := fun h => p.2 (hx ▸ hB h)
    have hm : MapsTo f ({x}ᶜ : Set unitInterval)
        ({(p : unitInterval ⊕ unitInterval)}ᶜ : Set (unitInterval ⊕ unitInterval)) :=
      fun y hy hyp => hy (hf.injective ((mem_singleton_iff.1 hyp).trans hx.symm))
    have e := congrArg (fun φ => φ.hom w) (relativeHomology.map_comp_map_eq R f
      (ContinuousMap.id (unitInterval ⊕ unitInterval)) (ContinuousMap.id unitInterval) f rfl
      (subset_univ (boundary 1 unitInterval))
      (subset_univ (boundary 1 (unitInterval ⊕ unitInterval)))
      (subset_univ ({x}ᶜ : Set unitInterval))
      (subset_univ ({(p : unitInterval ⊕ unitInterval)}ᶜ : Set (unitInterval ⊕ unitInterval)))
      (mapsTo_univ _ _) hB (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val p) (mapsTo_univ _ _)
      (mapsTo_id_compl_singleton_val ⟨x, hxb⟩) (mapsTo_univ _ _) hm 1)
    have hbij : Function.Bijective (relativeHomology.map R f
        (subset_univ ({x}ᶜ : Set unitInterval))
        (subset_univ ({(p : unitInterval ⊕ unitInterval)}ᶜ : Set (unitInterval ⊕ unitInterval)))
        (mapsTo_univ _ _) hm 1).hom := by
      have hm' : MapsTo f ({x}ᶜ : Set unitInterval)
          ({f x}ᶜ : Set (unitInterval ⊕ unitInterval)) := hx ▸ hm
      have hb := homologyAlong.bijective_map_singleton_of_isOpenEmbedding R f hf x
        isClosed_singleton hm' 1
      revert hm' hb
      rw [hx]
      exact fun _ hb => hb
    exact e ▸ LinearMap.span_singleton_apply_eq_top _ hbij.2
      (LinearMap.span_singleton_apply_eq_top _ (bijective_map_id_unitInterval R ⟨x, hxb⟩ 1).2
        hspan)
  have hcases : ∀ q : unitInterval ⊕ unitInterval,
      (∃ x, Sum.inl x = q) ∨ ∃ y, Sum.inr y = q := fun q => by
    cases q with
    | inl x => exact Or.inl ⟨x, rfl⟩
    | inr y => exact Or.inr ⟨y, rfl⟩
  have hzero₁ := fun (p : ↥(boundary 1 (unitInterval ⊕ unitInterval))ᶜ)
      (hp : (p : unitInterval ⊕ unitInterval) ∈ range Sum.inl) =>
    relativeHomology.map_id_map_eq_zero_of_notMem_range R
      (⟨Sum.inr, continuous_inr⟩ : C(unitInterval, unitInterval ⊕ unitInterval))
      mapsTo_inr_boundary_unitInterval (z := (p : unitInterval ⊕ unitInterval))
      (by
        rintro ⟨y, hy⟩
        obtain ⟨x, hx⟩ := hp
        exact Sum.inl_ne_inr (hx.trans hy.symm))
      (mapsTo_id_compl_singleton_val p) 1 w
  have hzero₂ := fun (p : ↥(boundary 1 (unitInterval ⊕ unitInterval))ᶜ)
      (hp : (p : unitInterval ⊕ unitInterval) ∈ range Sum.inr) =>
    map_id_map_inl_unitInterval_eq_zero R p hp w
  obtain ⟨μ, hμ⟩ := exists_rOrientation_of_span_map_eq_top isClosed_boundary_sum_unitInterval
    ((relativeHomology.map R
      (⟨Sum.inl, continuous_inl⟩ : C(unitInterval, unitInterval ⊕ unitInterval))
      (subset_univ (boundary 1 unitInterval))
      (subset_univ (boundary 1 (unitInterval ⊕ unitInterval))) (mapsTo_univ _ _)
      mapsTo_inl_boundary_unitInterval 1).hom w +
    (relativeHomology.map R
      (⟨Sum.inr, continuous_inr⟩ : C(unitInterval, unitInterval ⊕ unitInterval))
      (subset_univ (boundary 1 unitInterval))
      (subset_univ (boundary 1 (unitInterval ⊕ unitInterval))) (mapsTo_univ _ _)
      mapsTo_inr_boundary_unitInterval 1).hom w) (fun p => by
      rw [map_add]
      rcases hcases p with ⟨x, hx⟩ | ⟨y, hy⟩
      · rw [hzero₁ p ⟨x, hx⟩, add_zero]
        exact key _ Topology.IsOpenEmbedding.inl mapsTo_inl_boundary_unitInterval p x hx
      · rw [hzero₂ p ⟨y, hy⟩, zero_add]
        exact key _ Topology.IsOpenEmbedding.inr mapsTo_inr_boundary_unitInterval p y hy)
  refine ⟨μ, w, hspan, fun p => (hμ p).symm, fun p hp => ?_⟩
  rw [hμ p, map_add, hzero₁ p hp, add_zero]

end Sum

end TopManifold
