/-
The end of the interior of a 4-manifold, with a map to the circle that is constant along it.
-/
import Canon.Lemmas.Knot.HalfSolvable.CircleExtension
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.InteriorEnd

/-!
# The end of the interior and a map to the circle

Let `W` be a compact connected 4-manifold whose boundary `V` is connected and carries the first
homology of `W`.  A map of `V` to the circle extends over `W`, and on a collar it can be taken to
be constant along the lines of the collar.

## Main results

* `MixedLemmas.HalfSolvable.exists_end_circleMap`
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold

noncomputable section

namespace MixedLemmas.HalfSolvable

/-- **The end and the circle map.**  The interior of a compact manifold has an end modelled on the
boundary, and a map of the boundary to the circle extends by one that is constant along the end. -/
theorem exists_end_circleMap {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
    [CompactSpace W] [ConnectedSpace W] [ConnectedSpace V] (hW : IsTopologicalManifold 4 W)
    {i : C(V, W)} (hie : IsEmbedding i) (hir : range i = boundary 4 W)
    (hH : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i))) (p : C(V, Circle)) :
    ∃ (β : C(ℝ × V, ↥(manifoldInterior 4 W))) (F : C(W, Circle)), IsOpenEmbedding β ∧
      (∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ))) ∧
      (∀ a : ℝ, IsCompact (β '' (Iio a ×ˢ univ))ᶜ) ∧ ∀ t v, F (β (t, v)) = p v := by
  have := hW.t2Space
  have := hW.pathConnectedSpace
  have := hW.locallyPathConnectedSpace
  let j : V ≃ₜ boundary 4 W := hie.toHomeomorph.trans (Homeomorph.setCongr hir)
  have hV : IsTopologicalManifold 3 V := (hW.boundary (n := 3)).1.of_homeomorph j.symm
  have := hV.pathConnectedSpace
  have := hV.locallyPathConnectedSpace
  have hY : IsClosed (boundary 4 W) :=
    isClosed_boundary_of_forall_exists_chart fun x => hW.exists_halfSpace_chart x
  obtain ⟨β, r, -, hβ, hβc, hβk, hr, -⟩ :=
    TopologicalFour.SolvableAlgebraic.exists_interiorEnd hW i hie hir isCompact_empty
      (empty_disjoint _)
  obtain ⟨G, g, hg⟩ := exists_circleMap_comp hW.semilocallySimplyConnected i hH p
  obtain ⟨g', rfl⟩ := ContinuousMap.exists_extension
    (⟨hie, hir ▸ hY⟩ : IsClosedEmbedding i) g
  refine ⟨β, (G / Circle.exp.comp g').comp r, hβ, hβc, hβk, fun t v => ?_⟩
  show G (r (β (t, v))) / Circle.exp (g' (r (β (t, v)))) = p v
  rw [hr, div_eq_iff_eq_mul]
  exact (div_eq_iff_eq_mul.1 (hg v)).trans (mul_comm _ _)

end MixedLemmas.HalfSolvable
