/-
Arcs and Jordan curves in a space whose product with the line is open in 3-space.
-/
import Canon.Lemmas.PlanarSpace.Basic
import Canon.Models.InvarianceOfDomain.CellsPointlike
import Canon.Models.InvarianceOfDomain.Shapes
import Canon.Models.InvarianceOfDomain.SphereLH

/-!
# Local homology at arcs and Jordan curves of a factor

Let `Z × ℝ` be open in `ℝ³`.  The local homology of `Z × ℝ` at an arc of `Z × 0` is that at a point,
and it is not zero in degree `2` at a Jordan curve of `Z × 0`: both hold in `ℝ³`, and the open
embedding carries them over.

## Main results

* `Jordan.subsingleton_LH_of_isPointOrArc`: the local homology at a point or an arc vanishes in all
  degrees except `3`.
* `Jordan.surjective_restrict_of_isPointOrArc`: the restriction from a compact set to a point or arc
  in it is surjective.
* `Jordan.exists_LH_ne_zero_of_isJordanCurve`: the local homology at a Jordan curve does not vanish
  in degree `2`.
-/

open Set Topology LocalHomologyPairs LocalHomologyTransport InvarianceOfDomain

namespace Jordan

section Image

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A point or an arc is not empty. -/
theorem IsPointOrArc.nonempty {A : Set X} (h : IsPointOrArc A) : A.Nonempty := by
  obtain ⟨p, rfl⟩ | ⟨p, q, h⟩ := h
  · exact singleton_nonempty p
  · exact ⟨p, h.left_mem⟩

/-- Points and arcs are compact. -/
theorem IsPointOrArc.isCompact {A : Set X} (h : IsPointOrArc A) : IsCompact A := by
  obtain ⟨p, rfl⟩ | ⟨p, q, h⟩ := h
  · exact isCompact_singleton
  · exact h.isCompact

/-- Injective continuous maps send points and arcs to points and arcs. -/
theorem IsPointOrArc.image {A : Set X} (h : IsPointOrArc A) {f : X → Y} (hf : Continuous f)
    (hi : Function.Injective f) : IsPointOrArc (f '' A) := by
  obtain ⟨p, rfl⟩ | ⟨p, q, h⟩ := h
  · exact Or.inl ⟨f p, image_singleton⟩
  · exact Or.inr ⟨f p, f q, h.image hf.continuousOn hi.injOn⟩

end Image

section Space

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Points and arcs of a normed space have the local homology of a point. -/
theorem IsPointOrArc.isPointlike [FiniteDimensional ℝ E] {A : Set E} (h : IsPointOrArc A) :
    IsPointlike A := by
  obtain ⟨p, rfl⟩ | ⟨p, q, γ, hγ, hi, rfl, -, -⟩ := h
  · exact isPointlike_singleton p
  · have hm : MapsTo (fun v : Fin 1 → ℝ => v 0) (Icc 0 1) (Icc 0 1) := fun v hv => ⟨hv.1 0, hv.2 0⟩
    refine cellsPointlike E 1 _ ⟨fun v => γ (v 0), hγ.comp (continuous_apply 0).continuousOn hm,
      fun v hv w hw hvw => funext fun i => ?_, ?_⟩
    · rw [Subsingleton.elim i 0]
      exact hi (hm hv) (hm hw) hvw
    · exact Subset.antisymm (image_subset_iff.2 fun v hv => mem_image_of_mem γ (hm hv))
        (image_subset_iff.2 fun t ht => ⟨fun _ => t, ⟨fun _ => ht.1, fun _ => ht.2⟩, rfl⟩)

omit [NormedSpace ℝ E] in
/-- A Jordan curve of a normed space is a sphere of dimension one. -/
theorem IsJordanCurve.isSphere {J : Set E} (h : IsJordanCurve J) : IsSphere 1 J := by
  obtain ⟨γ, hγ, hi, rfl⟩ := h
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ Circle :=
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.subtype fun v => by
      rw [mem_sphere_zero_iff_norm, ← Complex.orthonormalBasisOneI.repr.symm.norm_map v]
      exact mem_sphere_zero_iff_norm.symm
  have hg : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).domRestrict
      (Function.extend Subtype.val (γ ∘ e) 0) = γ ∘ e :=
    funext fun v => Subtype.val_injective.extend_apply _ _ v
  refine ⟨Function.extend Subtype.val (γ ∘ e) 0, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, hg]
    exact hγ.comp e.continuous
  · rw [injOn_iff_injective, hg]
    exact hi.comp e.injective
  · rw [← range_domRestrict, hg, e.surjective.range_comp]

end Space

section Embedding

variable {M F : Type} [TopologicalSpace M] [TopologicalSpace F] [T2Space F] {φ : M → F}

/-- Open embeddings carry over the local homology at compact sets and its restrictions. -/
theorem exists_lhEquiv (hφ : IsOpenEmbedding φ) [Nonempty M] {A K : Set M} (hA : IsCompact A)
    (hK : IsCompact K) (h : A ⊆ K) (k : ℕ) :
    ∃ (e : LH ℤ M K k ≃ₗ[ℤ] LH ℤ F (φ '' K) k) (e' : LH ℤ M A k ≃ₗ[ℤ] LH ℤ F (φ '' A) k),
      ∀ c, e' (restrict ℤ h k c) = restrict ℤ (image_mono h) k (e c) := by
  have : T2Space M := hφ.isEmbedding.t2Space
  exact ⟨compactEquiv ℤ (e := hφ.toOpenPartialHomeomorph φ) hK (subset_univ K) k,
    compactEquiv ℤ (e := hφ.toOpenPartialHomeomorph φ) hA (subset_univ A) k,
    chartEquiv_restrict ℤ _ _ _ _ _ _ _ _ k⟩

end Embedding

variable {Z : Type} [TopologicalSpace Z] {φ : Z × ℝ → EuclideanSpace ℝ (Fin 3)}
  (hφ : IsOpenEmbedding φ)

include hφ

/-- The image of a point or an arc has the local homology of a point. -/
theorem isPointlike_image {A : Set Z} (hA : IsPointOrArc A) : IsPointlike (φ '' (A ×ˢ {0})) := by
  rw [prod_singleton, image_image]
  exact (hA.image (hφ.continuous.comp (Continuous.prodMk_left 0))
    (hφ.injective.comp (Prod.mk_left_injective 0))).isPointlike

/-- The local homology at a point or an arc vanishes in all degrees except `3`. -/
theorem subsingleton_LH_of_isPointOrArc {A : Set Z} (hA : IsPointOrArc A) {k : ℕ} (hk : k ≠ 3) :
    Subsingleton (LH ℤ (Z × ℝ) (A ×ˢ {0}) k) := by
  obtain ⟨x, hx⟩ := hA.nonempty
  have : Nonempty (Z × ℝ) := ⟨(x, 0)⟩
  have hc := hA.isCompact.prod (isCompact_singleton (x := (0 : ℝ)))
  obtain ⟨e, -⟩ := exists_lhEquiv hφ hc hc subset_rfl k
  have := ConvexUnionLocalHomology.subsingleton_LH_at ℤ finrank_euclideanSpace_fin hk (φ (x, 0))
  have := (isPointlike_image hφ hA _ (mem_image_of_mem φ (mk_mem_prod hx rfl)) k).1.subsingleton
  exact e.injective.subsingleton

/-- The restriction from a compact set to a point or arc in it is surjective. -/
theorem surjective_restrict_of_isPointOrArc {A K : Set Z} (hA : IsPointOrArc A) (hK : IsCompact K)
    (h : A ⊆ K) (k : ℕ) :
    Function.Surjective (restrict ℤ (prod_mono_left h : A ×ˢ {(0 : ℝ)} ⊆ K ×ˢ {0}) k) := by
  obtain ⟨x, hx⟩ := hA.nonempty
  have : Nonempty (Z × ℝ) := ⟨(x, 0)⟩
  have hK' := hK.prod (isCompact_singleton (x := (0 : ℝ)))
  obtain ⟨e, e', he⟩ := exists_lhEquiv hφ (hA.isCompact.prod isCompact_singleton) hK'
    (prod_mono_left h) k
  have hx' : φ (x, 0) ∈ φ '' (A ×ˢ {0}) := mem_image_of_mem φ (mk_mem_prod hx rfl)
  obtain ⟨r, hr⟩ := (hK'.image hφ.continuous).isBounded.subset_closedBall (φ (x, 0))
  intro c
  obtain ⟨b, hb⟩ := (ConvexUnionLocalHomology.bijective_restrict_of_convex ℤ
    (convex_closedBall (φ (x, 0)) r) (isCompact_closedBall _ r)
    (hr (image_mono (prod_mono_left h) hx')) k).2
      (restrict ℤ (singleton_subset_iff.2 hx') k (e' c))
  refine ⟨e.symm (restrict ℤ hr k b), e'.injective ((he _).trans ?_)⟩
  refine (isPointlike_image hφ hA _ hx' k).1 ?_
  rw [LinearEquiv.apply_symm_apply, restrict_comp, restrict_comp, hb]

/-- The local homology at a Jordan curve does not vanish in degree `2`. -/
theorem exists_LH_ne_zero_of_isJordanCurve {J : Set Z} (hJ : IsJordanCurve J) :
    ∃ c : LH ℤ (Z × ℝ) (J ×ˢ {0}) 2, c ≠ 0 := by
  obtain ⟨γ, hγ, hi, rfl⟩ := hJ
  have : Nonempty (Z × ℝ) := ⟨(γ 1, 0)⟩
  have hc := (isCompact_range hγ).prod (isCompact_singleton (x := (0 : ℝ)))
  obtain ⟨e, -⟩ := exists_lhEquiv hφ hc hc subset_rfl 2
  have hs : IsSphere 1 (φ '' (range γ ×ˢ {0})) := IsJordanCurve.isSphere
    ⟨fun z => φ (γ z, 0), hφ.continuous.comp (hγ.prodMk continuous_const),
      fun z w h => hi (congrArg Prod.fst (hφ.injective h)), by
        rw [prod_singleton, image_image, ← range_comp]
        rfl⟩
  obtain ⟨f⟩ := (sphereLH_of_shapes shapes _ 1 _ (by simp) hs _
    (mem_image_of_mem φ (mk_mem_prod (mem_range_self 1) rfl)) 2).1 (by simp)
  refine ⟨e.symm (f.symm 1 : LinearMap.ker _), fun h => ?_⟩
  have h₁ : f.symm 1 = 0 := Subtype.ext (e.symm.map_eq_zero_iff.1 h)
  simpa using congrArg f h₁

end Jordan
