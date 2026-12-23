import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient

/-!
# Upper half-spaces

The closed upper half-space has the open one, a copy of hyperbolic space, as manifold interior.
Adding a single boundary point to the open half-space gives a space which is no manifold and has
the same interior.
-/

noncomputable section

open Set Metric Topology Filter

namespace Canon

/-- The closed upper half-space of `ℝ³`. -/
def closedUpperHalfSpace : Set (EuclideanSpace ℝ (Fin 3)) := {v | 0 ≤ v 2}

/-- The open upper half-space of `ℝ³` with the origin added. -/
def upperHalfSpaceWithPoint : Set (EuclideanSpace ℝ (Fin 3)) := {v | 0 < v 2} ∪ {0}

/-- A homeomorphism restricts to the manifold interiors. -/
def manifoldInteriorHomeomorph {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (n : ℕ)
    (h : M ≃ₜ N) : manifoldInterior n M ≃ₜ manifoldInterior n N :=
  (h.image _).trans (Homeomorph.setCongr (image_manifoldInterior h))

/-- A point with a chart into a locally compact space has a compact neighbourhood. -/
theorem exists_isCompact_mem_nhds_of_chart {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [LocallyCompactSpace N] (e : OpenPartialHomeomorph M N) {x : M} (hx : x ∈ e.source) :
    ∃ K : Set M, IsCompact K ∧ K ∈ 𝓝 x := by
  obtain ⟨L, hL, hLt, hLc⟩ := local_compact_nhds (e.open_target.mem_nhds (e.map_source hx))
  refine ⟨e.symm '' L, hLc.image_of_continuousOn (e.continuousOn_symm.mono hLt), ?_⟩
  have h := e.symm.map_nhds_eq (e.map_source hx)
  rw [e.left_inv hx] at h
  exact h ▸ image_mem_map hL

theorem manifoldInterior_closedUpperHalfSpace :
    manifoldInterior 3 closedUpperHalfSpace =
      {v : closedUpperHalfSpace | 0 < v.1 (2 : Fin 3)} := by
  have hlin : IsLinearMap ℝ fun v : EuclideanSpace ℝ (Fin 3) => v 2 :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hint : interior closedUpperHalfSpace = {v : EuclideanSpace ℝ (Fin 3) | 0 < v 2} := by
    have h := ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).isOpenMap
      fun r => ⟨EuclideanSpace.single 2 r, by simp⟩).preimage_interior_eq_interior_preimage
      (EuclideanSpace.proj (2 : Fin 3)).continuous (Ici 0)
    rw [interior_Ici] at h
    exact h.symm
  ext v
  rw [← not_iff_not]
  refine (mem_manifoldBoundary_convex_iff (C := closedUpperHalfSpace)
    (convex_halfSpace_ge hlin 0) (isClosed_le continuous_const (by fun_prop))
    ⟨EuclideanSpace.single 2 1, by rw [hint]; simp⟩ v).trans ?_
  rw [frontier, hint]
  exact and_iff_right (subset_closure v.2)

theorem isHyperbolicThreeManifold_openUpperHalfSpace :
    IsHyperbolicThreeManifold {v : EuclideanSpace ℝ (Fin 3) | 0 < v 2} :=
  IsHyperbolicThreeManifold.congr ⟨⊥, isUniformizingGroup_bot⟩
    (UpperHalfSpace3.isOpenEmbedding_toEuclidean.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr UpperHalfSpace3.range_toEuclidean))

/-- The origin has no compact neighbourhood in the open half-space with the origin added. -/
theorem not_mem_nhds_zero_of_isCompact {K : Set upperHalfSpaceWithPoint} (hK : IsCompact K) :
    K ∉ 𝓝 (⟨0, Or.inr rfl⟩ : upperHalfSpaceWithPoint) := by
  intro hn
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hn
  set a : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (δ / 2) with ha
  have hcl : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
  have hlim : Tendsto (fun t : ℝ => a + EuclideanSpace.single 2 t) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    have h : Continuous fun t : ℝ => a + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      fun_prop
    have h' : (fun t : ℝ => a + EuclideanSpace.single 2 t) =
        fun t : ℝ => a + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      funext t; ext i; fin_cases i <;> simp
    rw [h']
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmem : a ∈ Subtype.val '' K := by
    refine hcl.mem_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with t ht
    refine ⟨⟨_, Or.inl (show (0 : ℝ) <
        (a + EuclideanSpace.single (2 : Fin 3) t : EuclideanSpace ℝ (Fin 3)) 2 by simp [ha, ht.1])⟩,
      hsub ?_, rfl⟩
    show dist (a + EuclideanSpace.single 2 t) 0 < δ
    rw [dist_zero_right]
    refine (norm_add_le _ _).trans_lt ?_
    simp [ha, abs_of_pos hδ, abs_of_pos ht.1]
    linarith [ht.2]
  obtain ⟨⟨v, hv⟩, -, rfl⟩ := hmem
  rcases hv with hv | hv
  · simp [ha] at hv
  · have := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) (mem_singleton_iff.1 hv)
    simp [ha] at this
    linarith

theorem manifoldInterior_upperHalfSpaceWithPoint :
    manifoldInterior 3 upperHalfSpaceWithPoint =
      {v : upperHalfSpaceWithPoint | 0 < v.1 (2 : Fin 3)} := by
  refine Subset.antisymm (fun v hv => ?_) fun v hv => mem_manifoldInterior_subtype ?_
  · rcases v.2 with h | h
    · exact h
    · obtain ⟨e, he⟩ := hv
      have hv0 : v = ⟨0, Or.inr rfl⟩ := Subtype.ext h
      obtain ⟨K, hK, hKn⟩ := exists_isCompact_mem_nhds_of_chart e he
      exact absurd (hv0 ▸ hKn) (not_mem_nhds_zero_of_isCompact hK)
  · exact mem_interior.2 ⟨_, fun _ h => Or.inl h, isOpen_lt continuous_const (by fun_prop), hv⟩

theorem isHyperbolicThreeManifold_interior_upperHalfSpaceWithPoint :
    IsHyperbolicThreeManifold (manifoldInterior 3 upperHalfSpaceWithPoint) :=
  isHyperbolicThreeManifold_openUpperHalfSpace.congr
    { toFun := fun v => ⟨⟨v.1, Or.inl v.2⟩,
        manifoldInterior_upperHalfSpaceWithPoint.symm ▸ (show (0 : ℝ) < v.1 2 from v.2)⟩
      invFun := fun v =>
        ⟨v.1.1, (Set.ext_iff.1 manifoldInterior_upperHalfSpaceWithPoint v.1).1 v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := by fun_prop }

/-- The open half-space with a boundary point added is no manifold with boundary. -/
theorem not_isTopologicalManifoldWithBoundary_upperHalfSpaceWithPoint :
    ¬ IsTopologicalManifoldWithBoundary 3 upperHalfSpaceWithPoint := fun h => by
  obtain ⟨e, he⟩ := h.exists_chart ⟨0, Or.inr rfl⟩
  have : LocallyCompactSpace (EuclideanHalfSpace 3) := (IsClosed.isClosedEmbedding_subtypeVal
    (s := {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 0})
    (isClosed_le continuous_const (by fun_prop))).locallyCompactSpace
  obtain ⟨K, hK, hKn⟩ := exists_isCompact_mem_nhds_of_chart e he
  exact not_mem_nhds_zero_of_isCompact hK hKn

end Canon
