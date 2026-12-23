import Canon.Other.Proofs.Lemmas.Manifold.ProductLineOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.SphereRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel

/-!
# The boundary components of a compact orientable 3-manifold

A component of the boundary of a compact orientable 3-manifold is a closed connected orientable
surface, as its product with the line is an open piece of the attached open collar; when it is no
sphere its fundamental group is not trivial.

## Main results

* `Canon.IsOrientableManifold.isClosedTopologicalManifold_boundaryComponent`
* `Canon.IsOrientableManifold.isOrientableManifold_boundaryComponent`
* `Canon.nontrivial_fundamentalGroup_of_isEmpty_homeomorph_sphere`
-/

noncomputable section

open Set Function Metric Topology

namespace Canon

/-- The group of a closed connected surface that is no sphere is not trivial. -/
theorem nontrivial_fundamentalGroup_of_isEmpty_homeomorph_sphere {X : Type} [TopologicalSpace X]
    [ConnectedSpace X] (hX : IsClosedTopologicalManifold 2 X)
    (hns : IsEmpty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (x : X) :
    Nontrivial (FundamentalGroup X x) := by
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  have := hX.compactSpace
  have := hX.t2Space
  have := hX.secondCountable
  have hXm := isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hX.interior_eq_univ
  have := hXm.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine hns.false (nonempty_homeomorph_sphere_of_homTwoCard_eq_one hXm
    (manifoldBoundary_eq_empty_iff.2 hX.interior_eq_univ) ?_).some
  rw [homTwoCard_eq x, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun χ χ' => MonoidHom.ext fun g => by rw [Subsingleton.elim g 1, map_one, map_one]⟩,
    ⟨1⟩⟩

variable {M : Type} [TopologicalSpace M] [CompactSpace M]

/-- A component of the boundary of a compact orientable 3-manifold is a closed surface. -/
theorem IsOrientableManifold.isClosedTopologicalManifold_boundaryComponent
    (hM : IsOrientableManifold 3 M) (x : manifoldBoundary 3 M) :
    IsClosedTopologicalManifold 2 (connectedComponent x) := by
  have := hM.1.t2Space
  have := hM.1.secondCountable
  have hB := hM.1.isClosedTopologicalManifold_boundary (m := 1)
  have := hB.compactSpace
  have := hB.isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have hK : IsOpen (connectedComponent x) := isOpen_connectedComponent
  refine ⟨isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact, inferInstance,
    inferInstance, eq_univ_of_forall fun y => ?_⟩
  have : Nonempty (connectedComponent x) := ⟨y⟩
  exact (OpenPartialHomeomorph.mem_manifoldInterior_iff
    (hK.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _) (by simp)).2
    (hB.interior_eq_univ ▸ mem_univ _)

open OpenCollarExtension in
/-- A component of the boundary of a compact orientable 3-manifold is orientable. -/
theorem IsOrientableManifold.isOrientableManifold_boundaryComponent
    (hM : IsOrientableManifold 3 M) (x : manifoldBoundary 3 M) :
    IsOrientableManifold 2 (connectedComponent x) := by
  have hK := hM.isClosedTopologicalManifold_boundaryComponent x
  have := hM.1.t2Space
  have := hM.1.secondCountable
  have := (hM.1.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have hKo : IsOpen (connectedComponent x) := isOpen_connectedComponent
  refine isOrientableManifold_two_of_prod_real hK.isTopologicalManifoldWithBoundary ?_
  obtain ⟨θ⟩ := nonempty_homeomorph_lt hM.1 (one_pos (α := ℝ))
  -- the collar part strictly between the two heights
  let j : manifoldBoundary 3 M × Ioo (0 : ℝ) 1 → {z : OpenCollarExtension 3 M | z.1.2 < 1} :=
    fun p => ⟨⟨((p.1 : M), (p.2 : ℝ)), .inr ⟨p.1.2, p.2.2.1.le⟩⟩, p.2.2.2⟩
  have hje : IsEmbedding j := .of_comp (by fun_prop)
    (continuous_subtype_val.comp continuous_subtype_val)
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)
  have hj : IsOpenEmbedding j := by
    refine ⟨hje, ?_⟩
    rw [show range j = {z | (0 : ℝ) < z.1.1.2} from ext fun z => ⟨?_, fun hz => ?_⟩]
    · exact isOpen_lt continuous_const
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
    · rintro ⟨p, rfl⟩
      exact p.2.2.1
    · exact ⟨(⟨z.1.1.1, (z.1.2.resolve_left (mem_ofPred.1 hz).ne').1⟩,
        ⟨z.1.1.2, hz, z.2⟩), rfl⟩
  let φ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let r : ℝ → Ioo (0 : ℝ) 1 := fun t =>
    ⟨(1 + φ t) / 2, by linarith [(φ t).2.1], by linarith [(φ t).2.2]⟩
  have hr : IsOpenEmbedding r := by
    have h : IsOpenEmbedding (Subtype.val ∘ r) :=
      (((Homeomorph.addLeft (1 : ℝ)).trans (Homeomorph.mulRight₀ (2⁻¹ : ℝ)
          (by norm_num))).isOpenEmbedding.comp
        (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp φ.isOpenEmbedding) :)
    exact .of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal h
  have : Nonempty (connectedComponent x) := ⟨⟨x, mem_connectedComponent⟩⟩
  exact hM.of_isOpenEmbedding (isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.comp
    (θ.isOpenEmbedding.comp (hj.comp (hKo.isOpenEmbedding_subtypeVal.prodMap hr))))

end Canon

end
