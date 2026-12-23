/-
The product orientation of a product of two oriented manifolds.
-/
import Canon.Manifold.Orientation
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Product of oriented manifolds

If `M` and `N` are oriented manifolds (boundary and corners allowed), the product manifold
`M × N`, modelled on `I.prod J`, carries the product orientation: at `(x, y)` it is the product
`Orientation.prod` of the orientation of `M` at `x` and the orientation of `N` at `y`, first
factor first.

## Main definitions

* `Manifold.Orientation.prod o o'`: the product orientation of `M × N`.

## Main results

* `tangentCoordChange_prod`: on a product manifold the derivative of a change of coordinates is
  the product of the derivatives on the factors; this makes the product orientation locally
  constant in charts.
-/

open scoped Manifold Topology
open Module Set

noncomputable section

section TangentCoordChange

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- On a product manifold, the derivative of the change of coordinates from the preferred chart
at `p` to the preferred chart at `q`, at a point `z` lying in both chart domains, is the product
of the derivatives of the changes of coordinates on the two factors. -/
theorem tangentCoordChange_prod {p q z : M × N}
    (h₁ : z.1 ∈ (extChartAt I p.1).source ∩ (extChartAt I q.1).source)
    (h₂ : z.2 ∈ (extChartAt J p.2).source ∩ (extChartAt J q.2).source) :
    tangentCoordChange (I.prod J) p q z =
      (tangentCoordChange I p.1 q.1 z.1).prodMap (tangentCoordChange J p.2 q.2 z.2) := by
  have hz : extChartAt (I.prod J) p z = (extChartAt I p.1 z.1, extChartAt J p.2 z.2) := by
    rw [extChartAt_prod]; rfl
  have hfun : (extChartAt (I.prod J) q ∘ (extChartAt (I.prod J) p).symm) =
      Prod.map (extChartAt I q.1 ∘ (extChartAt I p.1).symm)
        (extChartAt J q.2 ∘ (extChartAt J p.2).symm) := by
    rw [extChartAt_prod, extChartAt_prod]; rfl
  have hd₁ := hasFDerivWithinAt_tangentCoordChange (I := I) h₁
  have hd₂ := hasFDerivWithinAt_tangentCoordChange (I := J) h₂
  have hd : HasFDerivWithinAt
      (Prod.map (extChartAt I q.1 ∘ (extChartAt I p.1).symm)
        (extChartAt J q.2 ∘ (extChartAt J p.2).symm))
      ((tangentCoordChange I p.1 q.1 z.1).prodMap (tangentCoordChange J p.2 q.2 z.2))
      (range I ×ˢ range J) (extChartAt I p.1 z.1, extChartAt J p.2 z.2) := by
    apply HasFDerivWithinAt.prodMap
    · exact hd₁.mono (by rintro _ ⟨⟨a, b⟩, hab, rfl⟩; exact hab.1)
    · exact hd₂.mono (by rintro _ ⟨⟨a, b⟩, hab, rfl⟩; exact hab.2)
  have hu : UniqueDiffWithinAt 𝕜 (range I ×ˢ range J)
      (extChartAt I p.1 z.1, extChartAt J p.2 z.2) :=
    UniqueDiffWithinAt.prod (I.uniqueDiffOn _ (extChartAt_target_subset_range (I := I) p.1
        ((extChartAt I p.1).map_source h₁.1)))
      (J.uniqueDiffOn _ (extChartAt_target_subset_range (I := J) p.2
        ((extChartAt J p.2).map_source h₂.1)))
  rw [tangentCoordChange_def, hfun, hz, ModelWithCorners.range_prod]
  exact hd.fderivWithin hu

end TangentCoordChange

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- The product orientation of `M × N`: the tangent space of `M × N` at `(x, y)` is the product
of the tangent spaces of `M` at `x` and of `N` at `y`, and it is given the product
`Orientation.prod` of the two orientations, first factor first: a positive basis of the tangent
space of `M` followed by a positive basis of the tangent space of `N` is positive.

See more: standard textbooks
Convention: first factor first; with the other order the product orientation of `M × N` changes by the sign `(-1) ^ (dim M * dim N)`. -/
protected def Orientation.prod (o : Orientation I M) (o' : Orientation J N) :
    Orientation (I.prod J) (M × N) where
  toFun p := _root_.Orientation.prod (o.toFun p.1) (o'.toFun p.2)
  locally_const p₀ := by
    have h₁ : ∀ᶠ p in 𝓝 p₀, p.1 ∈ (extChartAt I p₀.1).source :=
      continuous_fst.continuousAt.eventually (extChartAt_source_mem_nhds (I := I) p₀.1)
    have h₂ : ∀ᶠ p in 𝓝 p₀, p.2 ∈ (extChartAt J p₀.2).source :=
      continuous_snd.continuousAt.eventually (extChartAt_source_mem_nhds (I := J) p₀.2)
    filter_upwards [continuous_fst.continuousAt.eventually (o.locally_const p₀.1),
      continuous_snd.continuousAt.eventually (o'.locally_const p₀.2), h₁, h₂] with p hp hp' hs hs'
    obtain ⟨A, hA, h⟩ := hp
    obtain ⟨A', hA', h'⟩ := hp'
    refine ⟨A.prodCongr A', fun v => ?_, ?_⟩
    · rw [tangentCoordChange_prod ⟨mem_extChartAt_source (I := I) p.1, hs⟩
        ⟨mem_extChartAt_source (I := J) p.2, hs'⟩]
      exact Prod.ext (hA v.1) (hA' v.2)
    · rw [← h, ← h']
      exact _root_.Orientation.map_prodCongr_prod (R := ℝ) (E := E) (F := F)
        (show E ≃ₗ[ℝ] E from A) (show F ≃ₗ[ℝ] F from A')
        (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun p.1)
        (show _root_.Orientation ℝ F (Fin (finrank ℝ F)) from o'.toFun p.2)

end Manifold
