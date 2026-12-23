/-
The disc test of listed manifolds.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.Tower
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.DiscListed
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.Labelling
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral

/-!
# The disc test of a listed manifold

A disc found by the test shows that the boundary is not injective on fundamental groups.  When
every homomorphism to the integers mod two kills the elements of order two of the fundamental group
of a connected listed manifold, an odd pattern makes the test find a disc.

## Main results

* `NormalSurfaces.Haken.not_isPi1Injective_of_listDiscTest`.
* `NormalSurfaces.Haken.isPassingSide_listDiscTest`.
* `NormalSurfaces.Haken.listDiscTest_of_oddPattern`.
-/

open Set Topology Canon Canon.TetraComplex Manifold3

namespace NormalSurfaces.Haken

variable {d : ℕ × List (List ℕ)}

/-- The tetrahedra of a listed manifold form a pseudomanifold. -/
theorem isPseudoManifold_listTriangulation (hX : IsOrientableManifold 3 (tetrahedraSpace d)) :
    (listTriangulation d).tetraComplex.IsPseudoManifold :=
  (listTriangulation d).isPseudoManifold_tetraComplex hX.1

/-- **A found disc shows that the boundary is not injective.** -/
theorem not_isPi1Injective_of_listDiscTest (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) (ht : listDiscTest d = true) :
    ¬ Canon.IsPi1Injective (Canon.manifoldBoundary 3 (tetrahedraSpace d)) := by
  obtain ⟨w, hw, v, hv, hP, hc⟩ :=
    exists_of_listDiscTest hd (isPseudoManifold_listTriangulation hX) ht
  exact not_isPi1Injective_of_oddVector hX _ hw v hv hP hc

/-- **A side with injective boundary passes the disc test.** -/
theorem isPassingSide_listDiscTest (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d))
    (h : Canon.IsPi1Injective (Canon.manifoldBoundary 3 (tetrahedraSpace d))) :
    isPassingSide listDiscTest d = true :=
  isPassingSide_of_isPi1Injective hd (fun _ hY ht => not_isPi1Injective_of_listDiscTest
    (isTetrahedronList_of_mem_towerList hd hY)
    (isOrientableManifold_of_mem_towerList hd hX hY) ht) h

/-- The triangulation of a connected list has a disc labelling when every homomorphism to the
integers mod two kills the involutions of the fundamental group. -/
theorem exists_isDiscLabelling_listTriangulation (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) [ConnectedSpace (tetrahedraSpace d)]
    (hinv : ∀ (x : tetrahedraSpace d) (g : FundamentalGroup (tetrahedraSpace d) x), g * g = 1 →
      ∀ χ : FundamentalGroup (tetrahedraSpace d) x →* Multiplicative (ZMod 2), χ g = 1) :
    ∃ (G : Type) (_ : Group G) (a : Fin (usedLabels d).length → Fin (usedLabels d).length → G),
      IsDiscLabelling (listTriangulation d).tetraComplex a := by
  classical
  let e : (usedComplex d).stdRealization ≃ₜ tetrahedraSpace d :=
    (Homeomorph.setCongr (rfl : (usedComplex d).stdRealization =
      geometricRealization (usedComplex d))).trans (listTriangulation d).homeo
  have := hX.1.locallyPathConnectedSpace
  have : PathConnectedSpace (tetrahedraSpace d) := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have : PathConnectedSpace (usedComplex d).stdRealization :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (usedComplex d).stdRealization)
  let φ : FundamentalGroup (usedComplex d).stdRealization x₀ ≃*
      FundamentalGroup (tetrahedraSpace d) (e x₀) :=
    MulEquiv.ofBijective
      (FundamentalGroup.map (e : C((usedComplex d).stdRealization, tetrahedraSpace d)) x₀)
      (FundamentalGroup.map_homeomorph_bijective e x₀)
  have hC : ∀ s ∈ (listTriangulation d).tetraComplex.tets, s ∈ (usedComplex d).faces :=
    fun s hs => by
      obtain ⟨l, hl, rfl⟩ := (mem_tets_listTriangulation hd).1 hs
      exact ⟨Finset.card_pos.1 (by rw [card_memberNumbers hd hl]; norm_num), l, hl, subset_rfl⟩
  have hcov : ∀ s ∈ (usedComplex d).faces,
      ∃ t ∈ (listTriangulation d).tetraComplex.tets, s ⊆ t := fun s ⟨_, l, hl, hsub⟩ =>
    ⟨_, (mem_tets_listTriangulation hd).2 ⟨l, hl, rfl⟩, hsub⟩
  obtain ⟨a, ha⟩ := exists_isDiscLabelling (usedComplex d) hC hcov x₀ fun g hg χ => by
    have h := hinv (e x₀) (φ g) (by rw [← map_mul, hg, map_one]) (χ.comp φ.symm.toMonoidHom)
    simpa using h
  exact ⟨_, inferInstance, a, ha⟩

/-- **An odd pattern off given edges passes the rim test** when every homomorphism to the integers
mod two kills the involutions of the fundamental group. -/
theorem listRimTest_of_oddPattern (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) [ConnectedSpace (tetrahedraSpace d)]
    (hinv : ∀ (x : tetrahedraSpace d) (g : FundamentalGroup (tetrahedraSpace d) x), g * g = 1 →
      ∀ χ : FundamentalGroup (tetrahedraSpace d) x →* Multiplicative (ZMod 2), χ g = 1)
    {w : Fin (usedLabels d).length → Fin (usedLabels d).length → ZMod 2}
    (hw : ∀ F, (listTriangulation d).tetraComplex.IsBoundaryTriangle F →
      ∀ a ∈ F, ∀ b ∈ F, ∀ e ∈ F, w a b + w b e = w a e)
    {z : List (ℕ × ℕ)} (hP : ∃ P : (listTriangulation d).tetraComplex.Pattern,
      P.IsOddSpanning ((listTriangulation d).tetraComplex.capEdges w) ∧
        ∀ e ∈ listAvoided d z, P.count e = 0) :
    listRimTest d z = true := by
  classical
  have hK := isPseudoManifold_listTriangulation hX
  obtain ⟨ε, hε⟩ := (listTriangulation d).exists_isOrientation_of_injective hX continuous_id
    Function.injective_id
  obtain ⟨_, _, _, ha⟩ := exists_isDiscLabelling_listTriangulation hd hX hinv
  exact listRimTest_of_exists hd hK hε ha hw hP

/-- **An odd pattern passes the disc test** when every homomorphism to the integers mod two kills
the involutions of the fundamental group. -/
theorem listDiscTest_of_oddPattern (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) [ConnectedSpace (tetrahedraSpace d)]
    (hinv : ∀ (x : tetrahedraSpace d) (g : FundamentalGroup (tetrahedraSpace d) x), g * g = 1 →
      ∀ χ : FundamentalGroup (tetrahedraSpace d) x →* Multiplicative (ZMod 2), χ g = 1)
    {w : Fin (usedLabels d).length → Fin (usedLabels d).length → ZMod 2}
    (hw : ∀ F, (listTriangulation d).tetraComplex.IsBoundaryTriangle F →
      ∀ a ∈ F, ∀ b ∈ F, ∀ e ∈ F, w a b + w b e = w a e)
    (hP : ∃ P : (listTriangulation d).tetraComplex.Pattern,
      P.IsOddSpanning ((listTriangulation d).tetraComplex.capEdges w)) :
    listDiscTest d = true :=
  listRimTest_of_oddPattern hd hX hinv hw <| hP.imp fun _ h => ⟨h, fun e he => by
    simp [compactPairs, avoidedEdges] at he⟩

end NormalSurfaces.Haken
