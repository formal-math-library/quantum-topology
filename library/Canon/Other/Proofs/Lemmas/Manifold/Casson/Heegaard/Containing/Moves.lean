import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.Edge
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.Node
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.ThickSurface
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Birth
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.SplittingImage
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Reglue.Node

/-!
# Properties of splittings kept by the moves

A property of Heegaard splittings which positive homeomorphisms and stabilisations keep holds for
all splittings of a connected manifold or for none: the splittings are sides of middle surfaces,
and these are joined by moves and stabilisations.

## Main results

* `Canon.IsHeegaardSplitting.iff_of_moves`
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon

variable {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]

/-- A property kept by positive homeomorphisms and by stabilisations holds for one Heegaard
splitting of a connected manifold as soon as it holds for another. -/
theorem IsHeegaardSplitting.iff_of_moves {Q : ℕ → Set M.carrier → Set M.carrier → Prop}
    (hhomeo : ∀ f : M.carrier ≃ₜ M.carrier,
      IsTopologicallyOrientationPreserving M.orientation M.orientation f → ∀ g U V,
      IsHeegaardSplitting g U V → (Q g U V ↔ Q g (f '' U) (f '' V)))
    (hstab : ∀ g U V U' V', IsHeegaardSplitting g U V → IsHeegaardSplitting (g + 1) U' V' →
      CassonHeegaard.IsStabilisation U V U' V' → (Q g U V ↔ Q (g + 1) U' V'))
    {g g' : ℕ} {U V U' V' : Set M.carrier} (h : IsHeegaardSplitting g U V)
    (h' : IsHeegaardSplitting g' U' V') : Q g U V ↔ Q g' U' V' := by
  set R : SplittingNode M → Prop := fun N =>
    Q N.genus (closure N.middle.lowSide) N.middle.lowSideᶜ
  have hedge : ∀ {N N' : SplittingNode M}, N.IsEdge N' → (R N ↔ R N') := by
    intro N N' he
    have hs := N.isHeegaardSplitting_lowSide
    obtain ⟨φ, hφ, ⟨hg, hU, hV⟩ | ⟨hg, A, B, hst, hA, hB⟩⟩ := he.exists_move
    · simp only [R]
      rw [← hU, ← hV, hg]
      exact hhomeo φ hφ _ _ _ hs
    · have hAB : IsHeegaardSplitting (N.genus + 1) A B := by
        have := N'.isHeegaardSplitting_lowSide.image φ.symm
        rwa [hg, ← hA, ← hB, image_image, image_image, funext φ.symm_apply_apply, image_id',
          image_id'] at this
      simp only [R]
      rw [← hA, ← hB, hg]
      exact (hstab _ _ _ _ _ hs hAB hst).trans (hhomeo φ hφ _ _ _ hAB)
  have hall : ∀ N N' : SplittingNode M, R N ↔ R N' := fun N N' => by
    induction SplittingNode.eqvGen_isEdge N N' with
    | rel _ _ he => exact hedge he
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨N, φ, hφ, rfl, hU, hV⟩ := h.exists_node
  obtain ⟨N', φ', hφ', rfl, hU', hV'⟩ := h'.exists_node
  rw [← hU, ← hV, ← hU', ← hV', ← hhomeo φ hφ _ _ _ N.isHeegaardSplitting_lowSide,
    ← hhomeo φ' hφ' _ _ _ N'.isHeegaardSplitting_lowSide]
  exact hall N N'

end Canon

end
