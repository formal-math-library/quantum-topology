/-
A sphere added to an essential surface of the exterior of a knot changes the ratio.
-/
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.Manifold3.SmallSphere
import Canon.Lemmas.NormalEfficiency.SurfaceTypes
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.Slope.SurfaceModels
import Canon.Lemmas.Slope.UnknotSlope
import Canon.Lemmas.Surface.BoundaryHomeomorph
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.TopManifold.Obstructions
import Canon.Topology.ThreeManifold.EssentialSurface.SlopeRatio

/-!
# Spheres beside an essential surface

Essential surfaces in the sense of `Manifold3.IsEssentialSurface` need not be connected, and a small
sphere satisfies the two conditions of incompressibility.  So beside an essential surface of the
exterior of a knot there are such surfaces of the same boundary slope with more components, all of
them spheres, and their ratios `χ(S) / (|∂S| b)` are as large as one likes.  Without spheres, as
`IsEssentialSurfaceOfSlope` asks, the ratio is at most one (`eulerSlopeRatio_le_one`).

## Main results

* `Knot.Tube.IsSlopeSurface.exists_sphere`: one more sphere.
* `Knot.SphereTube.exists_isSlopeSurface_ratio_three`: for the unknot, the spanning disc and a
  sphere have ratio three.
-/

open Set Topology AlgebraicTopology TopManifold
open scoped Manifold

/-- The number of boundary circles of a surface in a 3-manifold is the number of components of its
part in the boundary. -/
theorem Surface.numBoundaryComponents_eq_card_inter {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsProperSubmanifold 3 2 S) : numBoundaryComponents ↥S =
      Nat.card (ConnectedComponents ↥(S ∩ boundary 3 X)) := by
  refine FinitePieces.card_connectedComponents_congr
    ((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr ?_))
  ext x
  refine ⟨?_, fun hx => ⟨⟨x, hx.1⟩, (hS.mem_boundary_subtype_iff _).2 hx.2, rfl⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨y.2, (hS.mem_boundary_subtype_iff y).1 hy⟩

/-- **A sphere component shifts the ratio.**  Beside a two-sided essential surface of slope `a / b`
in the exterior of a knot there is one with one more component, a sphere; its ratio is larger by
`2 / (|∂S| b)`. -/
theorem Knot.Tube.IsSlopeSurface.exists_sphere
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {S : Set ↥T.exterior} {a b : ℤ} (hS : T.IsSlopeSurface (Manifold.sphereOrientation 3) S a b)
    (h2 : Manifold3.IsTwoSided S) : ∃ S' : Set ↥T.exterior,
      T.IsSlopeSurface (Manifold.sphereOrientation 3) S' a b ∧
        eulerSlopeRatio ↥S' b = eulerSlopeRatio ↥S b +
          2 / ((Surface.numBoundaryComponents ↥S : ℚ) * (b : ℚ)) := by
  obtain ⟨hess, hz, ho, hp, hne, hcur⟩ := hS
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have hX := hess.2.2.2.2
  have hcS : IsCompact S := hp.2.1.isCompact
  have hbd : IsClosed (boundary 3 ↥T.exterior) :=
    isClosed_boundary_of_forall_exists_chart hX.exists_halfSpace_chart
  have : Nonempty ↥T.exterior := ⟨hess.2.1.some⟩
  obtain ⟨p, hpS, hpb⟩ := (dense_compl_boundary_of_forall_exists_chart
    hX.exists_halfSpace_chart).inter_open_nonempty Sᶜ hp.2.1.isOpen_compl
      (nonempty_compl.2 h2.ne_univ)
  obtain ⟨P, hP, ⟨e⟩, hcP, h2P, heP⟩ := Manifold3.exists_isEssentialSurface_sphere hX
    (hp.2.1.isOpen_compl.inter hbd.isOpen_compl) ⟨hpS, hpb⟩ hpb
  have hd : Disjoint S P := disjoint_left.2 fun x hx hxP => (hP hxP).1 hx
  have hu : (S ∪ P) ∩ boundary 3 ↥T.exterior = S ∩ boundary 3 ↥T.exterior := by
    rw [union_inter_distrib_right, union_eq_left]
    exact fun x hx => absurd hx.2 (hP hx.1).2
  have hess' := hess.union heP h2 h2P hcS hcP hd
  have ht : Subtype.val '' (S ∪ P) ∩ T.boundaryTorus 0 = Subtype.val '' S ∩ T.boundaryTorus 0 := by
    rw [← image_inter_preimage, ← image_inter_preimage, ← T.boundary_exterior_knot, hu]
  refine ⟨S ∪ P, ⟨hess', hz, ho, hess'.1, ?_, ?_⟩, ?_⟩
  · rwa [ht]
  · rwa [ht]
  · have hχ : eulerCharacteristic ↥(S ∪ P) = eulerCharacteristic ↥S + 2 := by
      obtain ⟨j, -, -⟩ := Manifold3.exists_homeomorph_union hcS hcP hd
      choose φ hφ using (hp.isTopologicalManifold hX).exists_halfSpace_chart
      let _ : ChartedSpace (EuclideanHalfSpace 2) S :=
        { atlas := range φ, chartAt := φ, mem_chart_source := hφ,
          chart_mem_atlas := mem_range_self }
      have := isCompact_iff_compactSpace.1 hcS
      obtain ⟨m, hm⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) S
      obtain ⟨n, hn⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      rw [← eulerCharacteristic_eq_of_homeomorph j, ((hm.mono (le_max_left m n)).sum
        ((hn.of_homeomorph e.symm).mono (le_max_right m n))).2,
        ComparisonTheorems.NormalEfficiency.eulerCharacteristic_of_sphere ⟨e⟩]
    rw [eulerSlopeRatio, eulerSlopeRatio, Surface.numBoundaryComponents_eq_card_inter hess'.1, hu,
      ← Surface.numBoundaryComponents_eq_card_inter hp, hχ, ← add_div]
    norm_num

/-- In the exterior of the unknot the spanning disc and a small sphere form an essential surface of
slope `0` and ratio `3`. -/
theorem Knot.SphereTube.exists_isSlopeSurface_ratio_three :
    ∃ S : Set ↥(tube 0).exterior,
      (tube 0).IsSlopeSurface (Manifold.sphereOrientation 3) S 0 1 ∧ eulerSlopeRatio ↥S 1 = 3 := by
  obtain ⟨S, hS, hr⟩ := isSlopeSurface_spanningDisc.exists_sphere isTwoSided_spanningDisc
  refine ⟨S, hS, ?_⟩
  rw [hr, eulerSlopeRatio, eulerCharacteristic_spanningDisc, numBoundaryComponents_spanningDisc]
  norm_num
