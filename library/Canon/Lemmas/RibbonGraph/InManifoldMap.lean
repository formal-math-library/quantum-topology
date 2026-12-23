/-
The image of a ribbon graph in a manifold under an orientation-preserving diffeomorphism.
-/
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Ribbon graphs in a manifold and diffeomorphisms

An orientation-preserving diffeomorphism `ψ : M → M'`, possibly between manifolds with different
models, carries a ribbon graph `T` of `M` to a ribbon graph of `M'`, its image: a drawing of `T`
followed by `ψ` draws it.

## Main definitions

* `RibbonGraphB.Figure.image_comp`: the image of a figure of space under a composite map.
* `RibbonGraphB.InManifold.Drawing.mapDiffeomorph P ψ hψ`: the drawing `P` with its embedding
  followed by the orientation-preserving diffeomorphism `ψ`.
* `RibbonGraphB.InManifold.mapDiffeomorph T ψ hψ`: the image of the ribbon graph `T` under the
  orientation-preserving diffeomorphism `ψ`.
* `RibbonGraphB.InManifold.carries_mapDiffeomorph`: the diffeomorphism carries the graph onto its
  image.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold Topology

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
/-- **The image of a figure under a composite.**  The image in `M'` of a figure of space under
`φ ∘ ψ` is the image under `φ` of its image in `M` under `ψ`, when `ψ` and `φ` are differentiable
at the points of the ribbons: points are moved by `φ`, vectors by its differential, and squares
by composition with `φ`. -/
theorem Figure.image_comp (ψ : ℝ × ℝ × ℝ → M) (φ : M → M') (F : Figure C)
    (hψ : ∀ z ∈ F.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ z.1)
    (hφ : ∀ z ∈ F.1, MDifferentiableAt I I' φ (ψ z.1)) :
    Figure.image I' (φ ∘ ψ) F =
      ((fun z => ⟨φ z.1, mfderiv I I' φ z.1 z.2.1, mfderiv I I' φ z.1 z.2.2.1, z.2.2.2⟩) ''
          (Figure.image I ψ F).1,
        (fun w => (φ ∘ w.1, w.2)) '' (Figure.image I ψ F).2) := by
  refine Prod.ext ?_ ?_
  · show _ '' F.1 = _ '' (_ '' F.1)
    rw [image_image]
    refine image_congr fun z hz => ?_
    rw [mfderiv_comp z.1 (hφ z hz) (hψ z hz)]
    rfl
  · ext w
    simp only [Figure.image, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨w₀, hw₀, hcol, ρ, hρ, hb, hm⟩
      refine ⟨((ψ ∘ w₀.1) ∘ ρ, w.2), ⟨w₀, hw₀, hcol, ρ, fun q => rfl, hb, hm⟩, ?_⟩
      exact Prod.ext (funext fun q => (hρ q).symm) rfl
    · rintro ⟨w', ⟨w₀, hw₀, hcol, hs⟩, rfl⟩
      exact ⟨w₀, hw₀, hcol, hs.comp_left φ⟩

namespace InManifold

/-- A drawing followed by an orientation-preserving diffeomorphism `ψ : M → M'`: the same
diagram and domain, with the embedding followed by `ψ`. -/
noncomputable def Drawing.mapDiffeomorph (P : Drawing C o) (ψ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hψ : o.Preserves o' ψ) : Drawing C o' :=
  Drawing.mk P.diagram P.nhd (ψ ∘ P.chart) P.isOpen_nhd P.support_subset_nhd
    (ψ.contMDiff.comp_contMDiffOn P.contMDiffOn_chart) (ψ.injective.comp_injOn P.injOn_chart)
    fun p hp => (hψ _).comp (P.preservesAt_chart p hp) (ψ.mdifferentiable (by simp) _)
      ((P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds hp)).mdifferentiableAt (by simp))

/-- The figure that a drawing followed by a diffeomorphism draws is the image under the
diffeomorphism of the figure that the drawing draws. -/
theorem Drawing.image_mapDiffeomorph (P : Drawing C o) (ψ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hψ : o.Preserves o' ψ) :
    Figure.image I' (P.mapDiffeomorph ψ hψ).chart (P.mapDiffeomorph ψ hψ).diagram.figure =
      ((fun z => ⟨ψ z.1, mfderiv I I' ψ z.1 z.2.1, mfderiv I I' ψ z.1 z.2.2.1, z.2.2.2⟩) ''
          P.graph.strands,
        (fun w => (ψ ∘ w.1, w.2)) '' P.graph.coupons) :=
  Figure.image_comp P.chart ψ P.diagram.figure
    (fun z hz => (P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds
      (P.support_subset_nhd (by
        rw [Diagram.support_eq_figure]
        exact Or.inl ⟨z, hz, rfl⟩)))).mdifferentiableAt (by simp))
    (fun z _ => ψ.mdifferentiable (by simp) _)

/-- The image of the ribbon graph `T` of `M` under an orientation-preserving diffeomorphism
`ψ : M → M'`: its points are the images of the points of `T`, its ribbons the images of the
ribbons of `T`, with vectors moved by the differential of `ψ`, and its coupons the images of the
coupons of `T`.  A drawing of `T` followed by `ψ` draws it. -/
noncomputable def mapDiffeomorph (T : InManifold C o) (ψ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hψ : o.Preserves o' ψ) : InManifold C o' where
  carrier := ψ '' T.carrier
  strands := (fun z => ⟨ψ z.1, mfderiv I I' ψ z.1 z.2.1, mfderiv I I' ψ z.1 z.2.2.1,
    z.2.2.2⟩) '' T.strands
  coupons := (fun w => (ψ ∘ w.1, w.2)) '' T.coupons
  exists_drawing := by
    obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
    · exact Or.inl ⟨image_empty _, image_empty _, image_empty _⟩
    · exact Or.inr ⟨P.mapDiffeomorph ψ hψ, (image_image ψ P.chart P.diagram.support).symm,
        P.image_mapDiffeomorph ψ hψ⟩

/-- The points of the image of a ribbon graph under a diffeomorphism are the images of its
points. -/
theorem mapDiffeomorph_support (T : InManifold C o) (ψ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hψ : o.Preserves o' ψ) : (T.mapDiffeomorph ψ hψ).support = ψ '' T.support := by
  rw [support_eq_carrier, support_eq_carrier]
  rfl

/-- An orientation-preserving diffeomorphism carries a ribbon graph onto its image. -/
theorem carries_mapDiffeomorph (T : InManifold C o) (ψ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hψ : o.Preserves o' ψ) : T.Carries ψ (T.mapDiffeomorph ψ hψ) :=
  carries_iff.2 ⟨rfl, rfl⟩

/-- The image under a diffeomorphism of the graph of a drawing is the graph of the drawing
followed by the diffeomorphism. -/
theorem Drawing.mapDiffeomorph_graph (P : Drawing C o) (ψ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hψ : o.Preserves o' ψ) : (P.mapDiffeomorph ψ hψ).graph = P.graph.mapDiffeomorph ψ hψ :=
  ext_figure (P.image_mapDiffeomorph ψ hψ)

end InManifold

end RibbonGraphB
