import Canon.Bridge.Proofs.JSJ.Convert

/-!
# Geometric decompositions along tori

`Manifold3.IsGeometricDecomposition` asks a hyperbolic piece to have finite volume, as the sources
do. The library has a second notion, `Canon.IsGeometricDecomposition`, which asks for a complete
hyperbolic structure of any volume. For an orientable 3-manifold without boundary the first is the
second with finite volumes.

## Main results

* `SharedLemmasB.isIncompressibleTorus_iff`: the two kinds of incompressible tori agree.
* `SharedLemmasB.isGeometricDecomposition_iff`: the comparison of the decompositions.
-/

open Set Manifold3

namespace SharedLemmasB

variable {M : Type*} [TopologicalSpace M]

/-- In a 3-manifold without boundary the incompressible tori in the sense of
`Canon.IsIncompressibleTorus` are the embedded tori that are two-sided and incompressible. -/
theorem isIncompressibleTorus_iff (hM : TopManifold.IsTopologicalManifold 3 M)
    (hb : TopManifold.boundary 3 M = ∅) {S : Set M} :
    Canon.IsIncompressibleTorus S ↔
      Nonempty (S ≃ₜ Circle × Circle) ∧ IsTwoSided S ∧ IsIncompressible S := by
  refine ⟨fun h => ⟨h.nonempty_homeomorph, h.toManifold3 hM⟩, fun ⟨⟨e⟩, h2, h⟩ => ?_⟩
  have h1 := h.isTwoSided_and_isPi1Injective h2 <| isConnected_iff_connectedSpace.2
    (e.symm.surjective.connectedSpace e.symm.continuous)
  refine ⟨⟨e⟩, ?_, h1.1, h1.2⟩
  rw [← hM.compl_boundary_eq_other, hb, compl_empty]
  exact subset_univ S

/-- **Geometric decompositions.** In an orientable 3-manifold without boundary, a family of
subsets is a geometric decomposition exactly when it is one in the sense of
`Canon.IsGeometricDecomposition` and every piece that is not Seifert fibred has a complete
hyperbolic structure of finite volume. -/
theorem isGeometricDecomposition_iff [T2Space M] [LocallyConnectedSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (hb : TopManifold.boundary 3 M = ∅)
    (hor : Canon.IsOrientableManifold 3 M) (hor' : IsOrientableManifold M) {T : Set (Set M)} :
    IsGeometricDecomposition T ↔ Canon.IsGeometricDecomposition T ∧
      ∀ P ∈ Canon.decompositionPieces T,
        Canon.IsSeifertFibred P ∨ ∃ v : ℝ, Canon.HasHyperbolicVolume P v := by
  constructor
  · intro h
    have hP := h.forall_piece hb hor
    refine ⟨⟨h.1, h.2.1, fun S hS => (isIncompressibleTorus_iff hM hb).2 (h.2.2.1 S hS),
      fun P hPT => (hP P hPT).imp_right fun ⟨v, hv⟩ => ?_⟩, hP⟩
    have hopen := isOpen_of_mem_decompositionPieces h.1 (fun S hS => (h.2.2.1 S hS).1) hPT
    obtain ⟨-, Γ, hΓ, -⟩ := hv.congr ((Homeomorph.Set.univ P).symm.trans
      (Homeomorph.setCongr (manifoldInterior_coe_eq_univ hM hb hopen).symm))
    exact ⟨Γ, hΓ⟩
  · rintro ⟨h, hP⟩
    have hT := fun S hS => (isIncompressibleTorus_iff hM hb).1 (h.isIncompressibleTorus S hS)
    refine ⟨h.finite, h.pairwiseDisjoint, hT, fun x hx => ?_⟩
    have hxP : connectedComponentIn (⋃₀ T)ᶜ x ∈ Canon.decompositionPieces T := ⟨x, hx, rfl⟩
    rcases hP _ hxP with ⟨-, F, hF⟩ | hv
    · exact .inl (hF.nonempty_seifertFibration (hor'.of_isOpen
        (isOpen_of_mem_decompositionPieces h.finite (fun S hS => (hT S hS).1) hxP)))
    · obtain ⟨S, hS⟩ := (exists_completeStructure_iff hb).2 hv
      exact .inr ⟨S, .inl hS⟩

end SharedLemmasB
