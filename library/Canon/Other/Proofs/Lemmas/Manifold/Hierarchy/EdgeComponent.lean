import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SurfaceTypes
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SmoothEdge
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.SphereRecognition
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Topology.EmbeddingComponents

/-!
# The components of the edge of a compact side

In an oriented manifold each is a closed orientable surface of some genus, a sphere for genus zero.

## Main results

* `Canon.Chartwise.IsCompactSide.exists_genus_component`
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- In an oriented manifold a component of the edge of a compact side has Euler characteristic
`2 - 2 g` for some `g`, and is a sphere if `g = 0`. -/
theorem IsCompactSide.exists_genus_component {h : N → ℝ} (hh : IsCompactSide h)
    (o : ManifoldOrientation (𝓡 3) N) {x : N} (hx : h x = 0) :
    ∃ g : ℕ, HasEulerChar ↥(connectedComponentIn {y | h y = 0} x) (2 - 2 * (g : ℤ)) ∧
      (g = 0 → Nonempty (connectedComponentIn {y | h y = 0} x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  obtain ⟨f, -, hf, ⟨m⟩⟩ := hh.exists_levelModel o
  let φ : m.surface.carrier ≃ₜ {y | h y = 0} :=
    m.zeroHomeomorph.trans (Homeomorph.setCongr (Set.ext hf))
  set S := connectedComponent (φ.symm ⟨x, hx⟩)
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) m.surface.carrier
  have hSo : IsOpen S := isOpen_connectedComponent
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : CompactSpace S := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have hor : IsOrientableManifold 2 S :=
    (isOrientableManifold_of_manifoldOrientation m.surface.orientation).of_isOpenEmbedding
      hSo.isOpenEmbedding_subtypeVal
  have hint : manifoldInterior 2 S = univ := eq_univ_of_forall fun y =>
    (OpenPartialHomeomorph.mem_manifoldInterior_iff
      (hSo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _) (by simp)).2
      (manifoldInterior_eq_univ_of_chartedSpace.ge (mem_univ _))
  have he : IsEmbedding (Subtype.val ∘ φ) := IsEmbedding.subtypeVal.comp φ.isEmbedding
  have hi := he.image_connectedComponentIn (s := univ) (mem_univ (φ.symm ⟨x, hx⟩))
  rw [connectedComponentIn_univ, image_univ, range_comp, φ.surjective.range_eq, image_univ,
    Subtype.range_coe, comp_apply, φ.apply_symm_apply] at hi
  let ψ : S ≃ₜ connectedComponentIn {y | h y = 0} x :=
    (he.homeomorphImage S).trans (Homeomorph.setCongr hi)
  obtain ⟨g, hg, hπ⟩ := hor.exists_surfaceGroup hint
  refine ⟨g, hg.of_homeomorph ψ, fun hg0 => ?_⟩
  subst hg0
  obtain ⟨y⟩ := (inferInstance : Nonempty S)
  obtain ⟨e⟩ := hπ y
  have := hor.1.locallyPathConnectedSpace
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine ⟨ψ.symm.trans (nonempty_homeomorph_sphere_of_homTwoCard_eq_one hor.1
    (manifoldBoundary_eq_empty_iff.2 hint) ?_).some⟩
  rw [homTwoCard_eq y, Nat.card_congr (e.monoidHomCongrLeftEquiv (N := Multiplicative (ZMod 2))),
    Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun φ ψ => PresentedGroup.ext fun i => i.1.elim0⟩, inferInstance⟩

end Canon.Chartwise

end
