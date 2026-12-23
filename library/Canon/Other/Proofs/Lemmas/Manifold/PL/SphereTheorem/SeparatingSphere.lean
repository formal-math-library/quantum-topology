import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Compress
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.EmbeddedSphere
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Essential
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.LargeCut
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.LevelSurface
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.NestedCut
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Reduction
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Sphere

/-!
# A sphere with a separating lift

An orientable piecewise-linear 3-manifold with non-trivial second homotopy has a separating surface
over a covering polyhedron which is a piecewise-affine sphere.

## Main results

* `Canon.SphereTheorem.exists_separatingSphere`
-/

noncomputable section

open Set Topology Geometry
open scoped Manifold Topology.Homotopy

namespace Canon.SphereTheorem

universe u

/-- An orientable piecewise-linear 3-manifold with non-trivial second homotopy at some point has a
separating surface that is a piecewise-affine sphere. -/
theorem exists_separatingSphere {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsPLManifold (𝓡∂ 3) M]
    (hM : IsOrientableManifold 3 M) (hπ : ∃ x : M, Nontrivial (HomotopyGroup.Pi 2 M x)) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : SimplyConnectedSpace X) (p : X → M)
      (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (K : SimplicialComplex ℝ E) (ρ : E → M) (P : E → ℝ) (S : Set E) (h : X → ℝ)
      (j : (Fin 3 → ℝ) → E),
      IsCoveringMap p ∧ IsSeparatingSurface p K ρ P S h ∧
        IsPiecewiseAffineBijOn j (plSphere 2) S := by
  classical
  obtain ⟨x, hx⟩ := hπ
  obtain ⟨X, _, _, _, p, κ, _, K, K₂, ρ, coord, z, v, h, hv, hvK, hvs⟩ :=
    exists_essential_square hx
  obtain ⟨A, hA, hn⟩ := h.exists_nested_isLargeCut
    (h.exists_isLargeCut hM (range_subset_iff.2 hvK) hvs v (fun y ↦ mem_range_self y) hv)
  obtain ⟨K', P, S, h', -, hS⟩ := h.exists_isSeparatingSurface hA hn
  obtain ⟨E', _, _, _, K'', ρ', P', S', h'', hS', hπ₁⟩ := hS.exists_injective h.isCoveringMap
  let ι : C(S', M) :=
    ⟨_, continuousOn_iff_continuous_domRestrict.1 (hS'.isPLMapOn.1.mono hS'.subset_space)⟩
  obtain ⟨j, hj⟩ := hS'.exists_bijOn_plSphere h.isCoveringMap hM (ι := ι) (fun _ ↦ rfl)
    (hπ₁ ι fun _ ↦ rfl)
  exact ⟨X, _, inferInstance, p, E', _, _, inferInstance, K'', ρ', P', S', h'', j,
    h.isCoveringMap, hS', hj⟩

end Canon.SphereTheorem
