/-
The capped surface on which the bundles of a moving point are built.
-/
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BasedCapping
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BoundaryMarking
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.ModEquiv
import Canon.Lemmas.StableMappingClass.Closing.Proofs.Model
import Canon.Lemmas.StableMappingClass.EarleEells.Proofs.Fills
import Canon.Lemmas.StableMappingClass.Gluing.PointedHom
import Canon.Lemmas.StableMappingClass.Moduli.PolygonModel.Genus
import Canon.Lemmas.StableMappingClass.Recon.Structures.MetricSimplices

/-!
# The model capped surface

For every genus at least two a surface with one boundary circle is capped in the closed model
surface by a disc, with a marking in which its mapping class group is the stabiliser of the
surface word, a point in the cap joined to the boundary within the closed cap, countably many
further points in the cap, the homomorphism of capping that keeps the point, and a metric.  These
are the data from which the bundles of a moving point and their maps to moduli are built.

## Main definitions

* `StableMappingClass.Recon.ModelSurface g`: the data.

## Main results

* `StableMappingClass.Recon.nonempty_modelSurface`: they exist.
-/

open Set Function Metric Topology
open FundamentalGroup (circleLoop fromPath)
open Surface (surfaceRelator)
open Surface.Johnson (wordStabilizer)
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

/-- **The data of a capped model surface** of genus `g`: the bordered surface in the closed
model, marked, with a point and further points in the cap, the capping homomorphism and a metric
of the closed surface. -/
structure ModelSurface (g : ℕ) : Type 1 where
  /-- The bordered surface. -/
  bordered : Type
  [topologicalSpace : TopologicalSpace bordered]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) bordered]
  [isManifold : IsManifold (𝓡∂ 2) ∞ bordered]
  /-- Its orientation. -/
  orientation : Manifold.Orientation (𝓡∂ 2) bordered
  isOfType : Surface.IsOfType bordered g 1 0
  /-- The capping in the closed model. -/
  capping : QuantumRep.Capping bordered (Canon.HandlebodyProfile.Surface g) 1
  preserves_capping : orientation.Preserves (QuantumRep.closedModelOrientation g) capping.map
  /-- The boundary circle. -/
  circle : C(Circle, bordered)
  injective_circle : Injective circle
  range_circle : range circle = (𝓡∂ 2).boundary bordered
  disc_circle : capping.disc 0 (Surface.circlePlane 1) = capping.map (circle 1)
  /-- The marking. -/
  marking : FundamentalGroup bordered (circle 1) ≃* FreeGroup (Fin g ⊕ Fin g)
  marking_circle :
    marking (fromPath (Path.Homotopic.Quotient.mk (circleLoop circle))) = surfaceRelator g
  /-- The mapping class group as the stabiliser of the surface word. -/
  modEquiv : Surface.Mod orientation (∅ : Set bordered) ≃* wordStabilizer g
  modEquiv_eq : ∀ φ, (modEquiv φ : MulAut _) =
    markedAction (range_circle.subset (mem_range_self 1)) marking φ
  /-- The point in the cap. -/
  point : Canon.HandlebodyProfile.Surface g
  point_notMem : point ∉ range capping.map
  /-- Its path to the boundary. -/
  path : Path point (capping.map (circle 1))
  path_mem : ∀ t, path t ∈ closure (range capping.map)ᶜ
  /-- Further points in the cap. -/
  marks : ℕ → Canon.HandlebodyProfile.Surface g
  injective_marks : Injective marks
  marks_notMem : ∀ i, marks i ∉ range capping.map
  /-- Capping keeping the point. -/
  capHom : Surface.Mod orientation (∅ : Set bordered) →*
    Surface.Mod (QuantumRep.closedModelOrientation g)
      ({point} : Set (Canon.HandlebodyProfile.Surface g))
  isPointedExtensionHom : IsPointedExtensionHom orientation
    (QuantumRep.closedModelOrientation g) point capHom capping.map
  /-- A metric of the closed surface. -/
  metric : MetricField (Canon.HandlebodyProfile.Surface g)
  isMetricFamilyOn_metric : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => metric

namespace ModelSurface

variable {g : ℕ} (D : ModelSurface g)

instance : TopologicalSpace D.bordered := D.topologicalSpace
instance : ChartedSpace (EuclideanHalfSpace 2) D.bordered := D.chartedSpace
instance : IsManifold (𝓡∂ 2) ∞ D.bordered := D.isManifold
instance : CompactSpace D.bordered := D.isOfType.compactSpace
instance : T2Space D.bordered := D.isOfType.t2Space

instance : PathConnectedSpace D.bordered :=
  have := D.isOfType.connectedSpace
  have : LocallyPathConnectedSpace D.bordered :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) D.bordered
  pathConnectedSpace_iff_connectedSpace.2 inferInstance

/-- The circle starts on the boundary. -/
theorem circle_one_mem_boundary : D.circle 1 ∈ (𝓡∂ 2).boundary D.bordered :=
  D.range_circle.subset (mem_range_self 1)

/-- The cap is not empty. -/
theorem nonempty_compl_range : (range D.capping.map)ᶜ.Nonempty :=
  ⟨D.point, D.point_notMem⟩

/-- The families of diffeomorphisms of the bordered surface fill. -/
theorem fillsDiffeoFamilies : Classifying.FillsDiffeoFamilies D.orientation :=
  EarleEells.fillsDiffeoFamilies_of_isOfType D.orientation le_rfl D.isOfType

end ModelSurface

/-- The closed model has genus `g`. -/
theorem genus_closedModel (g : ℕ) : Surface.genus (Canon.HandlebodyProfile.Surface g) = g :=
  Moduli.PolygonModel.genus_eq_of_isOfType (isOfType_closedModel g)

/-- **The data exist in every genus at least two.** -/
theorem nonempty_modelSurface {g : ℕ} (hg : 2 ≤ g) : Nonempty (ModelSurface g) := by
  obtain ⟨S, _, _, _, o, x₀, hx₀, hS⟩ := Closing.exists_oneBoundarySurface g
  have := hS.compactSpace
  have := hS.t2Space
  obtain ⟨κ, hκ, -⟩ := exists_basedCapping o hS hx₀
  obtain ⟨c, hci, hcr, hcκ⟩ := exists_boundaryCircle κ
  have hx : c 1 ∈ (𝓡∂ 2).boundary S := hcr.subset (mem_range_self 1)
  obtain ⟨μ, hμ⟩ := exists_marking_circleClass hS c hci fun z => hcr.subset (mem_range_self z)
  obtain ⟨E, hE⟩ := exists_modEquiv (o := o) hS hg hx μ c rfl hci hcr (ε := 1)
    (by simpa [FundamentalGroup.circleClass] using hμ)
  have hmem : ∀ z, ‖z‖ < 1 → κ.disc 0 z ∉ range κ.map := fun z hz ⟨y, hy⟩ =>
    hz.not_ge (κ.one_le_norm_of_eq hy)
  set v : EuclideanSpace ℝ (Fin 2) := Surface.circlePlane 1
  have hv : ‖v‖ = 1 := Surface.norm_circlePlane 1
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (hv ▸ one_ne_zero)
  let δ : Path (κ.disc 0 0) (κ.map (c 1)) :=
    { toFun := fun t => κ.disc 0 ((t : ℝ) • v)
      continuous_toFun := (κ.contMDiff_disc 0).continuous.comp
        (continuous_subtype_val.smul continuous_const)
      source' := by simp
      target' := by simpa using (hcκ 1).symm }
  have hδ : ∀ t, δ t ∈ closure (range κ.map)ᶜ := fun t => by
    refine closure_mono (s := κ.disc 0 '' ball 0 1) ?_ (image_closure_subset_closure_image
      (κ.contMDiff_disc 0).continuous ⟨(t : ℝ) • v, ?_, rfl⟩)
    · rintro _ ⟨z, hz, rfl⟩
      exact hmem z (mem_ball_zero_iff.1 hz)
    · rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_smul, hv, mul_one,
        Real.norm_eq_abs, abs_of_nonneg t.2.1]
      exact t.2.2
  have hnorm : ∀ i : ℕ, ‖((i : ℝ) + 2)⁻¹ • v‖ = ((i : ℝ) + 2)⁻¹ := fun i => by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have : Nonempty S := ⟨x₀⟩
  obtain ⟨cap, hcap, -⟩ := existsUnique_isPointedExtensionHom κ.isClosedEmbedding_map
    κ.contMDiff_map hκ (by rw [ModelWithCorners.Boundaryless.boundary_eq_empty]; simp)
    (hmem 0 (by simp))
  obtain ⟨g₀, hg₀⟩ := exists_isMetricFamilyOn (X := Canon.HandlebodyProfile.Surface g)
  exact ⟨{
    bordered := S
    orientation := o
    isOfType := hS
    capping := κ
    preserves_capping := hκ
    circle := c
    injective_circle := hci
    range_circle := hcr
    disc_circle := (hcκ 1).symm
    marking := μ
    marking_circle := hμ
    modEquiv := E
    modEquiv_eq := hE
    point := κ.disc 0 0
    point_notMem := hmem 0 (by simp)
    path := δ
    path_mem := hδ
    marks := fun i => κ.disc 0 (((i : ℝ) + 2)⁻¹ • v)
    injective_marks := fun i j h => by
      simpa [hv0] using κ.injective_disc 0 h
    marks_notMem := fun i => hmem _ (by
      rw [hnorm]
      exact inv_lt_one_of_one_lt₀ (by have : (0 : ℝ) ≤ i := i.cast_nonneg; linarith))
    capHom := cap
    isPointedExtensionHom := hcap
    metric := g₀
    isMetricFamilyOn_metric := hg₀ }⟩

end StableMappingClass.Recon
