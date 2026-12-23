/-
The chains of steps between link diagrams are the chains between their numberings.
-/
import Canon.Lemmas.Links5.Proofs.LinkDiagram.FreeStepRegions

/-!
# Chains of link diagrams

A chain of moves and free stabilisations that starts at a numbering of a link diagram passes through
numberings of link diagrams only.  So the chains of `Published5.LinkDiagram.LeadsTo` are those of
`FloerAnalysis.Link.LeadsTo`, up to the numbers of the basepoints.

## Main results

* `Links5.exists_isNumbering_of_isLinkStep`: steps stay among the link diagrams.
* `Links5.leadsTo_iff`: chains agree.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Links5

open FloerAnalysis FloerAnalysis.Link Published5

variable {l : ℕ}

/-- Numberings of link diagrams are paired by their regions. -/
theorem IsNumbering.isPaired {X : OnComponents l} {P : LinkDiagram l} (h : IsNumbering X P) :
    IsPaired X.2.1 X.2.2 := by
  obtain ⟨σ, τ, h1, h2, h3⟩ := h
  rw [h1, h2]
  exact isPaired_numbered P (h2.symm.trans h3)

/-- **Link diagrams only.**  A step from a numbering of a link diagram leads to a numbering of a
link diagram. -/
theorem exists_isNumbering_of_isLinkStep {X Y : OnComponents l} {P : LinkDiagram l}
    (hX : IsNumbering X P) (h : IsLinkStep X Y) : ∃ Q : LinkDiagram l, IsNumbering Y Q := by
  have hp := hX.isPaired
  rcases h with h | h
  · exact (hp.of_isMove h).exists_isNumbering
  · exact (hp.of_isFreeStep h).exists_isNumbering

/-- A numbered diagram is joined to itself by a move. -/
theorem isLinkStep_refl (X : OnComponents l) : IsLinkStep X X := by
  obtain ⟨k, P, comp⟩ := X
  refine .move (Or.inl ⟨Diffeomorph.refl 𝓘(ℝ, ℂ) P.D.Surface ∞, ⟨fun x _ => ?_, rfl, rfl, ?_⟩,
    fun i => ⟨rfl, rfl⟩⟩)
  · rw [Diffeomorph.coe_refl, mfderiv_id]
    show 0 < (ContinuousLinearMap.id ℝ ℂ).det
    simp [ContinuousLinearMap.det]
  · rw [Diffeomorph.coe_refl, image_id]

/-- **Chains.**  The chains of moves and free stabilisations between link diagrams are the chains
between their numberings. -/
theorem leadsTo_iff {P Q : LinkDiagram l} :
    P.LeadsTo Q ↔ ∃ X Y, IsNumbering X P ∧ IsNumbering Y Q ∧ Link.LeadsTo X Y := by
  refine ⟨fun h => ?_, fun ⟨X, Y, hX, hY, h⟩ => ?_⟩
  · obtain ⟨Y, hY, h'⟩ := exists_leadsTo h (isNumbering_refl P)
    exact ⟨_, Y, isNumbering_refl P, hY, h'⟩
  · have key : ∀ {Y}, Link.LeadsTo X Y → ∃ Q', IsNumbering Y Q' ∧ P.LeadsTo Q' := fun h => by
      induction h with
      | refl => exact ⟨P, hX, .refl⟩
      | tail _ hs ih =>
        obtain ⟨Q', hQ', h'⟩ := ih
        obtain ⟨Q'', hQ''⟩ := exists_isNumbering_of_isLinkStep hQ' hs
        exact ⟨Q'', hQ'', h'.tail (isStep_of_isLinkStep hQ' hQ'' hs)⟩
    obtain ⟨Q', hQ', h'⟩ := key h
    exact h'.tail (isStep_of_isLinkStep hQ' hY (isLinkStep_refl Y))

end Links5
