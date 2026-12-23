import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.Cycle

/-!
# The interchange of two removals is compatible with reduction

The two first letters of a normal form belong to one pair, or to two pairs whose other letters lie
behind both removals or lead the second one. In each case the interchange of the two removals is
compatible with reduction, given that the other generating moves are robust.

## Main results

* `PairNormal.compatible_natEv_ev`: compatibility of the interchange of two removals.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

namespace PairNormal

/-- The interchange of two removals is compatible with reduction once the other generating moves
are robust. -/
theorem compatible_natEv_ev (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (hR : RobustMoves φ (ElbowIsos.ofCusps φ' φ)) (K : List O) :
    Compatible φ ((ElbowMove.natEv (.of (.ev K))).eval (ElbowIsos.ofCusps φ' φ)) := by
  refine compatible_iff.2 fun N => ?_
  obtain ⟨n, P, w⟩ := N
  rcases w.exists_partners hab with ⟨P', g, r, ⟨m⟩⟩ | ⟨P', g, r, ⟨m⟩⟩
  · exact CompatibleAt.of_related H hφ hab (K := (⟨n, P', r⟩ : PairNormal a b _).addPair)
      (.mk (.refl n) g m) (compatibleAt_natEv_ev_closed H hφ hab hR _)
  · refine CompatibleAt.of_related H hφ hab (K := crossed n P' r) (.mk (.refl n) g m) ?_
    have h₀ := r.getElem?_position 0
    have h₁ := r.getElem?_position 1
    rcases h₁' : r.position 1 with _ | _ | j
    · simp [h₁'] at h₁
      exact absurd h₁ hab
    · rcases h₀' : r.position 0 with _ | _ | j
      · obtain ⟨r₀, ⟨k⟩⟩ := SwapWord.exists_move_lift_lift r h₀' h₁'
        exact CompatibleAt.of_related H hφ hab
          (Related.moveWord (.whiskerLeft _ (.lift a (.lift b k))))
          (compatibleAt_natEv_ev_cycle H hφ hab hR n P' r₀)
      · simp [h₀'] at h₀
        exact absurd h₀.symm hab
      · exact compatibleAt_natEv_ev_outsideFst H hφ hab hR n P' r h₀'
    · exact compatibleAt_natEv_ev_outsideSnd H hφ hab hR n P' r h₁'

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
