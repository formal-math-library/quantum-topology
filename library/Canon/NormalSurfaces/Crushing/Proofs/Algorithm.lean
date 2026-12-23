/-
The algorithm of crushing, from the soundness of one step.
-/
import Canon.Lemmas.NormalSurfaces.Decide.CrushLoop
import Canon.Lemmas.NormalSurfaces.Orientation.SignOrientation
import Canon.Lemmas.NormalSurfaces.Orientation.Signs
import Canon.NormalSurfaces.Crushing.Proofs.Fallback
import Canon.NormalSurfaces.Crushing.Statements

/-!
# The algorithm of crushing

The crushing loop on lists with the fallback gluing for the case that a check fails.

## Main results

* `NormalSurfaces.exists_algorithm_crushing_of_isSoundStep`.
-/

open Metric

namespace NormalSurfaces

/-- **Sound steps give the algorithm of crushing.** -/
theorem exists_algorithm_crushing_of_isSoundStep (hstep : IsSoundStep) :
    ∃ f : List ℕ →. List (List ℕ), Partrec f ∧
      ∀ (t : ℕ) (g : TetrahedralGluing (Fin t)), ConnectedSpace g.space →
        TopManifold.IsClosedManifold 3 g.space →
        Nonempty (TopManifold.Orientation 3 g.space) →
        Subsingleton ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of g.space)) →
        ∃ L : List (Σ k, TetrahedralGluing (Fin k)),
          L.map (fun T => T.2.numberList) ∈ f g.numberList ∧
          (∀ T ∈ L, T.1 ≤ t ∧ ConnectedSpace T.2.space ∧
            TopManifold.IsClosedManifold 3 T.2.space ∧
            Nonempty (TopManifold.Orientation 3 T.2.space) ∧
            ∀ S : Set T.2.space, T.2.IsNormalSurface S →
              Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
                ∃ v, T.2.IsVertexLink v S) ∧
          (Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
            ∀ T ∈ L, Nonempty (T.2.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  refine ⟨fun c => Part.some ((crushLoop c).getD [fallbackGluing.numberList]),
    (Primrec.option_getD.comp primrec_crushLoop (Primrec.const _)).to_comp.partrec,
    fun t g hcon hM hO _ => ?_⟩
  have hs : HasSigns g := exists_isSigning_of_orientation hM hO
  rcases crushLoop_spec hstep (g := g) ⟨le_rfl, hcon, hM, hs⟩ with ⟨e, hS⟩ | ⟨L, e, hL, hiff⟩
  · obtain ⟨x⟩ := hcon.toNonempty
    obtain ⟨⟨i, -⟩, -⟩ := Quot.exists_rep x
    obtain ⟨ε, hε⟩ := hasSigns_fallbackGluing
    refine ⟨[⟨1, fallbackGluing⟩], by simp [e], fun T hT => ?_,
      ⟨fun h => absurd h hS,
        fun h => (isEmpty_fallbackGluing_homeomorph_sphere.false
          (h _ (List.mem_singleton.2 rfl)).some).elim⟩⟩
    rw [List.mem_singleton.1 hT]
    exact ⟨i.pos, connectedSpace_fallbackGluing, isClosedManifold_fallbackGluing,
      nonempty_orientation_of_isSigning isClosedManifold_fallbackGluing hε,
      forall_normalSphere_fallbackGluing⟩
  · refine ⟨L, by simp [e], fun T hT => ?_, hiff⟩
    obtain ⟨⟨h1, h2, h3, ε, hε⟩, hN⟩ := hL T hT
    exact ⟨h1, h2, h3, nonempty_orientation_of_isSigning h3 hε, hN⟩

end NormalSurfaces
