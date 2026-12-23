import Canon.Lemmas.NormalSurfaces.Knottedness.Start.Useful
import Canon.NormalSurfaces.Knottedness.Proofs.StartExteriorData

/-!
# The first stage of the exterior of a knot is useful

The links of the vertices of a triangulated three-manifold have trivial cocycles. With the
boundary torus of a knotted tube this makes the first stage of the exterior of a knot useful.

## Main results

* `Knottedness.hasLinkPotentials_of_isListing`
* `Knottedness.isUseful_start_of_not_isUnknotInSphere`
-/

open Canon

namespace NormalSurfaces.Knottedness

open Stage

/-- Cocycles on the links of the vertices of a listed triangulated manifold are changes at their
vertices. -/
theorem hasLinkPotentials_of_isListing {M : Type*} [TopologicalSpace M] {T : Triangulation M}
    {n : ℕ} {v : Fin n → Fin 4 → Fin T.numVertices} (h : IsStageData v)
    (hv : IsListing v T.tetraComplex) (hM : IsTopologicalManifoldWithBoundary 3 M) :
    HasLinkPotentials v := by
  classical
  intro a φ hφ
  have hK := T.finite_faces_geometricComplex
  have hmem : ∀ q, q ∈ linkTriangles hK (unitVertex a) ↔ ∃ i k, v i k = a ∧
      q = ((Finset.univ.erase k).image (v i)).map unitVertex := by
    intro q
    rw [T.linkTriangles_geometricComplex, hv.tets_eq]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨_, ⟨⟨i, rfl⟩, ha⟩, rfl⟩, rfl⟩
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨i, k, rfl, by rw [Finset.image_erase (h.injective i)]⟩
    · rintro ⟨i, k, rfl, rfl⟩
      exact ⟨_, ⟨_, ⟨⟨i, rfl⟩, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩, rfl⟩,
        by rw [Finset.image_erase (h.injective i)]⟩
  have : Nonempty (Fin T.numVertices) := ⟨a⟩
  let u := Function.invFun (unitVertex : Fin T.numVertices ↪ (Fin T.numVertices → ℝ))
  have hu : ∀ x, u (unitVertex x) = x :=
    Function.leftInverse_invFun (unitVertex : Fin T.numVertices ↪ _).injective
  obtain ⟨ψ, hψ⟩ := exists_potential_linkTriangles hK
    (isManifoldVertex_of_manifold hK (hM.of_homeomorph T.spaceHomeo.symm))
    (v := unitVertex a) ⟨{a}, T.complex.singleton_mem a, Finset.map_singleton _ _⟩
    (fun p q => φ (u p) (u q)) (fun q hq => by
      obtain ⟨i, k, hk, rfl⟩ := (hmem q).1 hq
      simp only [Finset.mem_map, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
        forall_exists_index, and_imp]
      rintro _ _ x hx rfl rfl _ _ y hy rfl rfl _ _ z hz rfl rfl
      simp only [hu]
      exact hφ i k hk x hx y hy z hz)
  refine ⟨fun x => ψ (unitVertex x), fun i k hk x hx y hy => ?_⟩
  have hq := (hmem _).2 ⟨i, k, hk, rfl⟩
  have hin : ∀ x, x ≠ k → unitVertex (v i x) ∈
      ((Finset.univ.erase k).image (v i)).map unitVertex := fun x hx =>
    Finset.mem_map_of_mem _
      (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩))
  have := hψ _ hq _ (hin x hx) _ (hin y hy)
  simp only [hu] at this
  rw [this, CharTwo.sub_eq_add, add_comm]

variable {τ : SolidTorus → SphereThree} {T : Triangulation (knotExterior τ)} {n : ℕ}
  {v : Fin n → Fin 4 → Fin T.numVertices}

/-- **For the exterior of a knot the first stage is useful**, however its tetrahedra are
ordered. -/
theorem isUseful_start_of_not_isUnknotInSphere (hτ : IsTube τ) (h : IsStageData v)
    (hv : IsListing v T.tetraComplex) (hk : ¬ IsUnknotInSphere (tubeCore τ)) :
    h.start.IsUseful := by
  have hM :=
    hτ.isTopologicalManifoldWithBoundary_knotExterior manifoldInterior_eq_univ_of_chartedSpace
  have := hτ.compactSpace_knotExterior
  exact h.isUseful_start (h.hasOpenEdges hv (T.isPseudoManifold_tetraComplex hM))
    (isExteriorData_of_isListing hτ h hv) (hasLinkPotentials_of_isListing h hv hM)
    (hasOddWalksEssential_of_not_isUnknotInSphere hτ h hv hk)
    (hasFourFaceClasses_of_isTube hτ h hv)

end NormalSurfaces.Knottedness
