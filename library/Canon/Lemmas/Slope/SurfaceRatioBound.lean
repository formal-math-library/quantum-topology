/-
The ratio of an essential surface of the exterior of a knot is at most one.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusSphere
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.Manifold3.FlatSurfaceEuler
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.NormalEfficiency.SurfaceTypes
import Canon.Lemmas.Surface.BoundaryEulerBound
import Canon.Lemmas.TopManifold.FullDimensionClopen
import Canon.Lemmas.TopManifold.OrientationCriterion
import Canon.Topology.ThreeManifold.EssentialSurface.SlopeRatio

/-!
# The ratio of an essential surface of the exterior of a knot

A closed locally flat surface of the 3-sphere has even Euler characteristic, so it is no projective
plane.  Hence a surface without sphere components, properly embedded in a compact 3-manifold that
embeds in the 3-sphere, has at most as large an Euler characteristic as it has boundary circles.
For a surface of slope `a / b` in the exterior of a knot this says that the ratio
`χ(S) / (|∂S| b)` is at most one.  Spheres would make the ratio arbitrarily large.

## Main results

* `Manifold3.eulerCharacteristic_le_numBoundaryComponents_of_injective`: the Euler characteristic.
* `eulerSlopeRatio_le_one`: the ratio.
-/

open Set Topology AlgebraicTopology TopManifold
open scoped Manifold

noncomputable section

namespace Manifold3

variable {X : Type} [TopologicalSpace X]

/-- Restricted to the interior, a continuous injection of a 3-manifold into the 3-sphere is an open
embedding. -/
theorem isOpenEmbedding_manifoldInterior (hX : IsTopologicalManifold 3 X)
    {f : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hf : Continuous f)
    (hinj : Function.Injective f) :
    IsOpenEmbedding fun x : ↥(manifoldInterior 3 X) => f x :=
  .of_continuous_injective_isOpenMap (hf.comp continuous_subtype_val)
    (hinj.comp Subtype.val_injective)
    (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 3))
      (F := EuclideanSpace ℝ (Fin 3)) rfl continuous_id Function.injective_id
      hX.exists_chart_manifoldInterior
      (fun q => ⟨chartAt _ q, mem_chart_source _ q⟩) (hf.comp continuous_subtype_val)
      (hinj.comp Subtype.val_injective))

/-- A closed locally flat surface in the interior of a compact 3-manifold that embeds in the
3-sphere has even Euler characteristic. -/
theorem even_eulerCharacteristic_of_injective [CompactSpace X] (hX : IsTopologicalManifold 3 X)
    {f : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hf : Continuous f)
    (hinj : Function.Injective f) {W : Set X} (hW : IsClosed W)
    (h : ∀ x ∈ W, HasFlatChartAt 3 2 W x) : Even (eulerCharacteristic ↥W) := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  obtain ⟨μ⟩ := BorderedFloer.SolidTorus.nonempty_rOrientation_sphere
  have hι := isOpenEmbedding_manifoldInterior hX hf hinj
  have hflat (y) (hy : y ∈ f '' W) : HasFlatChartAt 3 2 (f '' W) y := by
    obtain ⟨x, hx, rfl⟩ := hy
    refine HasFlatChartAt.of_isOpenEmbedding hι (x := ⟨x, (h x hx).notMem_boundary⟩) ?_
    refine .of_image_of_isOpenEmbedding hX.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal ?_
    convert h x hx
    ext y
    refine ⟨?_, fun hy => ⟨⟨y, (h y hy).notMem_boundary⟩, mem_image_of_mem f hy, rfl⟩⟩
    rintro ⟨z, hz, rfl⟩
    exact (hinj.mem_set_image).1 hz
  have he := even_eulerCharacteristic_of_simplyConnected
    (fun q => ⟨chartAt _ q, mem_chart_source _ q⟩) μ (hW.isCompact.image hf).isClosed hflat
  rwa [← eulerCharacteristic_eq_of_homotopyEquiv
    ((hf.isClosedEmbedding hinj).isEmbedding.homeomorphImage W).toHomotopyEquiv] at he

/-- **The Euler characteristic and the boundary circles.**  A surface without sphere components in a
compact 3-manifold that embeds in the 3-sphere has at most as large an Euler characteristic as it
has boundary circles. -/
theorem eulerCharacteristic_le_numBoundaryComponents_of_injective [CompactSpace X]
    (hX : IsTopologicalManifold 3 X) {f : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hf : Continuous f) (hinj : Function.Injective f) {S : Set X} (hS : IsProperSubmanifold 3 2 S)
    (h : ∀ y : ↥S, IsEmpty
      (↥(connectedComponent y) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    eulerCharacteristic ↥S ≤ Surface.numBoundaryComponents ↥S := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.2.1.isCompact
  have hS2 := hS.isTopologicalManifold hX
  refine Surface.eulerCharacteristic_le_numBoundaryComponents hS2 fun y hy => ?_
  by_contra! hpos
  choose e he using hS2.exists_halfSpace_chart
  let _ : ChartedSpace (EuclideanHalfSpace 2) S :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have hZ : IsOpen (connectedComponent y) := isOpen_connectedComponent
  have : T2Space S := hS2.t2Space
  have : CompactSpace ↥(connectedComponent y) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace ↥(connectedComponent y) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hint : ∀ z ∈ connectedComponent y, z ∉ boundary 2 ↥S := fun z hz => disjoint_left.1 hy hz
  have heven : Even (eulerCharacteristic ↥(connectedComponent y)) := by
    rw [eulerCharacteristic_eq_of_homotopyEquiv
      (IsEmbedding.subtypeVal.homeomorphImage (connectedComponent y)).toHomotopyEquiv]
    refine even_eulerCharacteristic_of_injective hX hf hinj
      (hS.2.1.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent) ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨O, hO, hOZ⟩ := isOpen_induced_iff.1 hZ
    have hzO : (z : X) ∈ O := hOZ.ge hz
    refine ((hS.hasFlatChartAt_iff_notMem_boundary z.2).2 fun hb => hint z hz
      ((hS.mem_boundary_subtype_iff z).2 hb)).of_inter_eq hO hzO ?_
    rw [← hOZ, Subtype.image_preimage_coe, inter_assoc, inter_self]
  have hch (z : ↥(connectedComponent y)) : ∃ e : OpenPartialHomeomorph ℂ
      ↥(connectedComponent y), z ∈ e.target := by
    rcases hS2.2.2 z.1 with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, h0⟩
    · refine ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph.trans
        (Φ.subtypeRestr (s := ⟨connectedComponent y, hZ⟩) ⟨z⟩).symm, ?_⟩
      simpa using hΦ
    · exact absurd ⟨Φ, hΦ, h0⟩ (hint z.1 z.2)
  rcases (ComparisonTheorems.NormalEfficiency.eulerCharacteristic_nonneg_iff hch).1 hpos.le with
    hs | hp | ht | hk
  · exact (h y).false hs.some
  · rw [ComparisonTheorems.NormalEfficiency.eulerCharacteristic_of_isProjectivePlane hp] at heven
    exact absurd heven (by decide)
  · exact hpos.ne' (ComparisonTheorems.NormalEfficiency.eulerCharacteristic_of_torus ht)
  · exact hpos.ne' (ComparisonTheorems.NormalEfficiency.eulerCharacteristic_of_kleinBottle hk)

end Manifold3

/-- **The ratio of an essential surface of slope `a / b` is at most one.** -/
theorem eulerSlopeRatio_le_one
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {S : Set ↥T.exterior} {a b : ℤ} (hS : IsEssentialSurfaceOfSlope T S a b) :
    eulerSlopeRatio ↥S b ≤ 1 := by
  obtain ⟨hb, -, ⟨hS', -, -, -, hX⟩, h, -⟩ := hS
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have hχ := Manifold3.eulerCharacteristic_le_numBoundaryComponents_of_injective hX
    continuous_subtype_val Subtype.val_injective hS' h
  refine div_le_one_of_le₀ ?_ (by positivity)
  calc (eulerCharacteristic ↥S : ℚ) ≤ (Surface.numBoundaryComponents ↥S : ℚ) * 1 := by
        rw [mul_one]
        exact_mod_cast hχ
    _ ≤ Surface.numBoundaryComponents ↥S * (b : ℚ) := by
        gcongr
        exact_mod_cast hb
