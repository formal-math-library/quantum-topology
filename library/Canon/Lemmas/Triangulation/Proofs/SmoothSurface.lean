/-
Triangulated surfaces are smooth.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Extension
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumSurface
import Canon.Lemmas.TopManifold.Closed
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.ComponentTriangulation

/-!
# Triangulated surfaces are smooth

A closed topological surface with a triangulation has a smooth structure in which the triangulation
is of class `C¹`.

Route: the surface is a part of the boundary of its product with an interval, which has a smooth
structure in which the triangles of the boundary are smooth.

## Main results

* `TopManifold.IsClosedManifold.exists_isOfClass`.
-/

open Set TopologicalSpace ShortProofs.TuraevViro ShortProofs.TuraevViroExtended
open scoped Manifold ContDiff

namespace TopManifold.IsClosedManifold

/-- **Triangulated surfaces are smooth.**  A triangulation of a closed topological surface is of
class `C¹` for a smooth structure. -/
theorem exists_isOfClass {Y : Type} [TopologicalSpace Y] (hY : IsClosedManifold 2 Y)
    (T : TriangulationB Y) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y) (_ : IsManifold (𝓡 2) ∞ Y),
      T.IsOfClass (𝓡 2) 1 := by
  have := hY.compactSpace
  have := hY.t2Space
  have := hY.secondCountableTopology
  have hX : IsTopologicalManifold 3 (Y × unitInterval) :=
    (isTopologicalManifold_unitInterval.prod hY.exists_chart).of_homeomorph (.prodComm _ _)
  have hb : Canon.manifoldBoundary 3 (Y × unitInterval) = {p | p.2 = 0 ∨ p.2 = 1} :=
    hX.boundary_eq_other.symm.trans hY.boundary_prod_unitInterval
  let j : Y ⊕ Y → Y × unitInterval := Sum.elim (·, 0) (·, 1)
  have hj : Topology.IsClosedEmbedding j := by
    refine Continuous.isClosedEmbedding (by fun_prop) ?_
    rintro (x | x) (y | y) h
    all_goals simp [j] at h ⊢
    all_goals exact h
  let e₁ : Y ⊕ Y ≃ₜ Canon.manifoldBoundary 3 (Y × unitInterval) :=
    hj.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by
      rw [hb]
      ext ⟨y, t⟩
      simp [j, eq_comm]))
  obtain ⟨V, f, g, hV, -⟩ := exists_isSumTriangulation T T e₁ (κ₁ := 0) (κ₂ := 0)
    monotone_const monotone_const
  obtain ⟨cs, hcs, hH⟩ := exists_smoothStructure_boundary hX V
  let := cs
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary (Y × unitInterval)) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 (Y × unitInterval)
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary (Y × unitInterval)) :=
    Manifold.BoundaryChart.isManifold_boundary 3 (Y × unitInterval)
  let e₂ := Homeomorph.setCongr
    (Canon.manifoldBoundary_eq_boundary (n := 3) (M := Y × unitInterval))
  have hV' := isOfClass_boundary
    (TriangulationB.ofHomeomorph V.complex (V.toHomeomorph.trans e₂)) hH
  let U : Opens ((𝓡∂ 3).boundary (Y × unitInterval)) := ⟨{z | z.1.2 < 1},
    isOpen_Iio.preimage (continuous_snd.comp continuous_subtype_val)⟩
  let i (y : Y) : U := ⟨e₂ (e₁ (Sum.inl y)), zero_lt_one (α := unitInterval)⟩
  have hi : Continuous i := (e₂.continuous.comp (e₁.continuous.comp continuous_inl)).subtype_mk _
  let e : Y ≃ₜ U := hi.homeoOfEquivCompactToT2 (f := Equiv.ofBijective i ⟨fun y y' h =>
    Sum.inl_injective (e₁.injective (e₂.injective (congrArg Subtype.val h))), fun u => by
      obtain ⟨y | y, h⟩ := (e₁.trans e₂).surjective u.1
      · exact ⟨y, Subtype.ext h⟩
      · exact absurd u.2 fun h' => lt_irrefl (1 : unitInterval) (by rwa [← h] at h')⟩)
  let := e.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 2))
  have := e.isManifold_pullback (𝓡 2) ∞
  refine ⟨inferInstance, inferInstance, isOfClass_of_isLocalDiffeomorph hV'
    ((Manifold.isLocalDiffeomorph_subtype_val (n := 1) U).comp
      (e.diffeomorphPullback (𝓡 2) 1).isLocalDiffeomorph) le_rfl
    (Subtype.val_injective.comp e.injective) hV.strictMono_left.injective
    (fun s hs => (hV.faces_iff _).2 (.inl ⟨s, hs, rfl⟩)) fun x hx => ?_⟩
  have hy := map_mem_stdRealization (K := T.complex) (L := V.complex) hV.strictMono_left.injective
    (fun s hs => (hV.faces_iff _).2 (.inl ⟨s, hs, rfl⟩)) hx
  exact ⟨hy, congrArg e₂ (hV.point_left x hx hy)⟩

end TopManifold.IsClosedManifold
