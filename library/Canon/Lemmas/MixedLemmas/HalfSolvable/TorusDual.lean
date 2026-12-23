/-
A dual cocycle of a circle on the torus.
-/
import Canon.Lemmas.Manifold.TorusIntersectionForm
import Canon.Lemmas.RelativeCohomology.CupCover
import Canon.Lemmas.MixedLemmas.HalfSolvable.ClosedDual
import Canon.Lemmas.MixedLemmas.HalfSolvable.InteriorHomology

/-!
# A dual cocycle on the torus

The first circle of the torus is dual to a cocycle with value `0` on the first circle and `1` on the
second one.

## Main results

* `MixedLemmas.exists_torus_dual`
-/

open AlgebraicTopology CategoryTheory Manifold TopManifold

noncomputable section

namespace MixedLemmas

/-- The interior of the torus is compact. -/
theorem isCompact_univ_manifoldInterior_torus :
    IsCompact (Set.univ : Set ↥(manifoldInterior (1 + 1) (FlatTorus 2))) := by
  have hu : manifoldInterior (1 + 1) (FlatTorus 2) = Set.univ :=
    Set.eq_univ_of_forall (mem_manifoldInterior (𝓡 2) (by simp))
  exact isCompact_univ_iff.2 (isCompact_iff_compactSpace.1 (hu ▸ isCompact_univ))

/-- **A dual cocycle of the first circle.** -/
theorem exists_torus_dual :
    ∃ (a b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of ↥(manifoldInterior (1 + 1) (FlatTorus 2))))
      (μ : singularChain ↥(manifoldInterior (1 + 1) (FlatTorus 2)) (1 + 1))
      (α : singularCocyclesB ℤ ↥(manifoldInterior (1 + 1) (FlatTorus 2)) ℤ 1),
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (interiorInclusion (1 + 1) (FlatTorus 2)))).hom a = FlatTorus.circleOne ∧
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (interiorInclusion (1 + 1) (FlatTorus 2)))).hom b = FlatTorus.circleTwo ∧
      IsFundamentalCycle (FlatTorus.orientation 2)
        (singularChainPush (1 + 1) (interiorInclusion (1 + 1) (FlatTorus 2)) μ) ∧
      singularChainBoundary _ (1 + 1) μ = 0 ∧ IsHomologyIntersectionForm.IsCapClass μ α.1 a ∧
      singularCocycleEval ℤ 1 α a = 0 ∧ singularCocycleEval ℤ 1 α b = 1 := by
  have hX : IsTopologicalManifold (1 + 1) (FlatTorus 2) :=
    IsTopologicalManifold.of_chartedSpace_euclideanSpace
  obtain ⟨-, -, μ, hμ, hμ0, hα⟩ := exists_dual_of_isHomologyIntersectionForm one_pos
    FlatTorus.isHomologyIntersectionForm_homologyForm
  obtain ⟨a, ha⟩ := (bijective_homologyMap_manifoldInterior hX 1).2 FlatTorus.circleOne
  obtain ⟨b, hb⟩ := (bijective_homologyMap_manifoldInterior hX 1).2 FlatTorus.circleTwo
  obtain ⟨α, hαa, hv⟩ := hα a
  refine ⟨a, b, μ, α, ha, hb, hμ, hμ0, hαa, ?_, ?_⟩
  · rw [hv, ha, FlatTorus.homologyForm_self]
  · rw [hv, ha, hb, FlatTorus.homologyForm_circleOne_circleTwo]

end MixedLemmas
