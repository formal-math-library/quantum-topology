import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereMappingClass
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.Assembly

/-!
# The mapping class group of a closed surface of genus zero is trivial

A closed oriented surface of genus zero is diffeomorphic to the round sphere, so it is a plane
and one further point.

## Main results

* `Canon.MappingClassGroup.subsingleton_of_genus_zero`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon

/-- The mapping class group of a closed oriented surface of genus zero is trivial. -/
theorem MappingClassGroup.subsingleton_of_genus_zero {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (o : ManifoldOrientation (𝓡 2) M) (hM : IsSurfaceOfType 0 0 M) :
    Subsingleton (MappingClassGroup o (∅ : Set M)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have := hM.compactSpace
  have := hM.connectedSpace
  obtain ⟨D⟩ := FourPuncturedSphere.exists_diffeomorph_sphere o hM
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let σ := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have htgt : σ.target = univ := stereographic'_target _
  have hmem : ∀ q, q ∈ σ.symm.source := fun q => by rw [σ.symm_source, htgt]; trivial
  let Φ : PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞ :=
    { toPartialEquiv := σ.symm.toPartialEquiv
      open_source := σ.symm.open_source
      open_target := σ.symm.open_target
      contMDiffOn_toFun := contMDiffOn_chart_symm
      contMDiffOn_invFun := contMDiffOn_chart }
  refine MappingClassGroup.subsingleton_of_plane_add_point o (e := D.symm ∘ σ.symm)
    (fun q =>
      have hq : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ σ.symm q := ⟨Φ, hmem q, fun _ _ => rfl⟩
      hq.comp (g := D.symm) (hg := D.symm.isLocalDiffeomorph _)) ?_ (P := D.symm (-x)) ?_
  · exact D.symm.injective.comp fun a b h => σ.symm.injOn (hmem a) (hmem b) h
  · rw [range_comp, ← image_univ, ← htgt, σ.symm_image_target_eq_source,
      show σ.source = {-x}ᶜ from stereographic'_source _, image_compl_eq (f := ⇑D.symm)
        D.symm.bijective,
      image_singleton]

end Canon
