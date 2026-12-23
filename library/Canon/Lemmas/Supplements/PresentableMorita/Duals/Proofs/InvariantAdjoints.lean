import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison
import Canon.Lemmas.Supplements.PresentableMorita.Duals.SegalFamily

/-!
# Equivalent arrows and adjoints

Whether an arrow of a simplicial infinity-category has a right adjoint depends only on its
equivalence class.

## Main results

* `Supplements.HasRightAdjointArrow.of_isInvertibleEdge`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat InfinityCat

namespace Supplements

/-- An arrow that is equivalent to one with a right adjoint has a right adjoint. -/
theorem HasRightAdjointArrow.of_isInvertibleEdge {Φ : SimplicialObject SSet.{u}}
    {f g : Φ _⦋1⦌ _⦋0⦌} (e : SSet.Edge f g) (he : IsInvertibleEdge e)
    (h : HasRightAdjointArrow f) : HasRightAdjointArrow g := by
  obtain ⟨ω, η, ε, hω, hη, hε, hf⟩ := h
  let c : Φ _⦋1⦌ ⟶ (ihom Δ[0]).obj (Φ _⦋1⦌) := MonoidalClosed.curry (snd _ _)
  have hc (x : Φ _⦋1⦌ _⦋0⦌) : c.app _ x = (chainPoint x).1 :=
    AdditionalLemmas.InfinityTwo.homValue_ext fun d φ y =>
      congrArg (fun t => (Φ _⦋1⦌).map t x) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  exact ⟨ω, η, ε, hω, hη, hε, hf.trans (SSet.π₀.sound (SSet.Edge.mk (X := (core _ : SSet.{u}))
    ⟨(e.map c).edge, mem_core_of_isInvertibleEdge _ (he.map c)⟩
    (Subtype.ext ((e.map c).src_eq.trans (hc f))) (Subtype.ext ((e.map c).tgt_eq.trans (hc g)))))⟩

end Supplements
