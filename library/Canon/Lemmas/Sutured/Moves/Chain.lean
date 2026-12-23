/-
Chains of moves between admissible diagrams can be taken through admissible diagrams.
-/
import Canon.Lemmas.Sutured.Moves.MoveAlgebra
import Canon.Lemmas.Sutured.Moves.Slide
import Canon.Lemmas.Sutured.Moves.Stabilisation

/-!
# Chains of moves through admissible diagrams

Each handleslide, stabilisation and destabilisation of a chain is replaced by one between
admissible diagrams, and the isotopies on both sides of it are joined.

## Main results

* `Sutured.BalancedDiagram.reflTransGen_isAdmissibleMove`: the admissible chain.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **Admissible chains.**  A chain of isotopies, handleslides, stabilisations and
destabilisations between admissible diagrams can be replaced by a chain of moves between
admissible diagrams. -/
theorem reflTransGen_isAdmissibleMove {D D' : BalancedDiagram γ} (hD : D.IsAdmissible)
    (hD' : D'.IsAdmissible)
    (h : Relation.ReflTransGen (fun A B : BalancedDiagram γ =>
      IsIsotopy A B ∨ IsHandleslide A B ∨ IsStabilisation A B ∨ IsStabilisation B A) D D') :
    Relation.ReflTransGen IsAdmissibleMove D D' := by
  suffices key : ∀ E : BalancedDiagram γ, E.IsAdmissible → IsIsotopy D' E →
      Relation.ReflTransGen IsAdmissibleMove D E from
    key D' hD' (IsIsotopy.refl D')
  clear hD'
  induction h with
  | refl => exact fun E hE hiso => .single ⟨hD, hE, Or.inl hiso⟩
  | @tail X Y _ hstep ih =>
    intro E hE hiso
    rcases hstep with hi | hs | hs | hs
    · exact ih E hE (hi.trans hiso)
    · obtain ⟨E₁, E₂, h₁, h₂, hX, hY, hm⟩ := exists_admissible_handleslide hs
      exact ((ih E₁ h₁ hX).tail ⟨h₁, h₂, Or.inr (Or.inl hm)⟩).tail
        ⟨h₂, hE, Or.inl (hY.symm.trans hiso)⟩
    · obtain ⟨E₁, E₂, h₁, h₂, hX, hY, hm⟩ := exists_admissible_stabilisation hs
      exact ((ih E₁ h₁ hX).tail ⟨h₁, h₂, Or.inr (Or.inr (Or.inl hm))⟩).tail
        ⟨h₂, hE, Or.inl (hY.symm.trans hiso)⟩
    · obtain ⟨E₁, E₂, h₁, h₂, hY, hX, hm⟩ := exists_admissible_stabilisation hs
      exact ((ih E₂ h₂ hX).tail ⟨h₂, h₁, Or.inr (Or.inr (Or.inr hm))⟩).tail
        ⟨h₁, hE, Or.inl (hY.symm.trans hiso)⟩

end Sutured.BalancedDiagram
