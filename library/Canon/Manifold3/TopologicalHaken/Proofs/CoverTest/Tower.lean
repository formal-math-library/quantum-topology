/-
Listed double covers of an orientable manifold, and odd vectors in them.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.CandidateTest
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.BoundaryRoot
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.CoverSpace
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.ListTriangulation
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.NotInjective
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold

/-!
# Odd vectors in listed covers

A listed double cover of an orientable manifold is one, so are all members of its tower.  In each
of them an admissible vector with a connected pattern that is odd on a boundary cocycle shows that
the boundary is not injective on fundamental groups.

## Main results

* `NormalSurfaces.Haken.isOrientableManifold_coverList`.
* `NormalSurfaces.Haken.isOrientableManifold_of_mem_towerList`.
* `NormalSurfaces.Haken.not_isPi1Injective_of_oddVector`.
-/

open Set Topology Canon Canon.TetraComplex Manifold3

namespace NormalSurfaces.Haken

variable {d : ℕ × List (List ℕ)} {s : List ℕ}

/-- **A listed cover of an orientable manifold is one.** -/
theorem isOrientableManifold_coverList (hd : IsTetrahedronList d) (hs : isCocycleList d s = true)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) :
    IsOrientableManifold 3 (tetrahedraSpace (coverList d s)) := by
  obtain ⟨p, hp, -, -⟩ := exists_isCoveringMap_coverList hd hs
  have hl := hp.isLocalHomeomorph
  refine hX.of_isLocalHomeomorph ⟨inferInstance, inferInstance, fun y => ?_⟩ hl
  obtain ⟨e, hy, rfl⟩ := hl y
  obtain ⟨f, hf⟩ := hX.1.exists_chart (e y)
  exact ⟨e.trans f, hy, hf⟩

/-- The members of the tower of an orientable manifold are orientable manifolds. -/
theorem isOrientableManifold_of_mem_towerList (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) {Y : ℕ × List (List ℕ)}
    (hY : Y ∈ towerList d) : IsOrientableManifold 3 (tetrahedraSpace Y) := by
  rcases mem_towerList.1 hY with rfl | ⟨s, hs, rfl | ⟨t, ht, rfl⟩⟩
  · exact hX
  · exact isOrientableManifold_coverList hd (List.mem_filter.1 hs).2 hX
  · exact isOrientableManifold_coverList (isTetrahedronList_coverList hd s)
      (List.mem_filter.1 ht).2 (isOrientableManifold_coverList hd (List.mem_filter.1 hs).2 hX)

/-- **An odd vector shows that the boundary is not injective.** -/
theorem not_isPi1Injective_of_oddVector (hX : IsOrientableManifold 3 (tetrahedraSpace d))
    (hK : (listTriangulation d).tetraComplex.IsPseudoManifold)
    {w : Fin (usedLabels d).length → Fin (usedLabels d).length → ZMod 2}
    (hw : ∀ F, (listTriangulation d).tetraComplex.IsBoundaryTriangle F →
      ∀ a ∈ F, ∀ b ∈ F, ∀ e ∈ F, w a b + w b e = w a e)
    (v : Finset (Fin (usedLabels d).length) → Finset (Fin (usedLabels d).length) → ℕ)
    (hv : (listTriangulation d).tetraComplex.IsAdmissible v)
    (hP : (ofVector hK hv).IsOddSpanning ((listTriangulation d).tetraComplex.capEdges w))
    (hc : (ofVector hK hv).IsConnected) :
    ¬ IsPi1Injective (manifoldBoundary 3 (tetrahedraSpace d)) := by
  have := compactSpace_tetrahedraSpace (d := d)
  have : Nonempty (tetrahedraSpace d) := by
    classical
    obtain ⟨x, hx⟩ := hc.1
    obtain ⟨t, ht, -⟩ := (TetraComplex.mem_edges _).1 ((ofVector hK hv).mem_edges x hx)
    obtain ⟨-, hfaces, -⟩ := Finset.mem_filter.1 ht
    obtain ⟨i, hi⟩ := ((listTriangulation d).complex.isRelLowerSet_faces hfaces).1
    exact ⟨(listTriangulation d).homeo ⟨_, mem_iUnion₂.2 ⟨_, hfaces, single_mem_stdSimplex ℝ i,
      fun u hu => Pi.single_eq_of_ne (fun h : u = i => hu (h ▸ hi)) 1⟩⟩⟩
  obtain ⟨θ, hθ, h0, hroot⟩ :=
    exists_root_of_boundaryCocycle (T := listTriangulation d) hX hX.1 hw
  exact not_isPi1Injective_of_isOddSpanning (Homeomorph.refl (tetrahedraSpace d)).isCoveringMap
    hX.1 hK hθ h0 hroot v hv hP hc

end NormalSurfaces.Haken
