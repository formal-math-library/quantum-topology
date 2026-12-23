import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateColours
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.RelabelBirthDeath
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SaddleStep

/-!
# The colours of the surfaces of steps

Between colourings canonical at the oriented resolutions that agree at carried points, the
surfaces of relabellings, births and deaths at all states are coloured; so are those of a saddle
when its ends before and after also have one colour.

## Main results

* `ClarkMorrisonWalker.IsCarried.isColouredBy_stateSurface`;
* `ClarkMorrisonWalker.BandStrands.isColouredBy_saddle`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open LinkHomology Function Sum DisorientedSurface

variable {D D' : LinkDiagram} {k : PointColouring D} {k' : PointColouring D'}

/-- Surfaces along carried points are coloured by colourings that agree at these points. -/
theorem IsCarried.isColouredBy_stateSurface {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}
    {E : Type} [Fintype E] {p : E → Option (MarkedPoint D.toUnorientedDiagram)}
    {q : E → Option (MarkedPoint D'.toUnorientedDiagram)} {slot : Fin D.numCrossings × Fin 4 → E}
    (h : IsCarried σ p q slot)
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hkk : ∀ e P Q, p e = some P → q e = some Q → k' Q = k P)
    {join : EndPoint D D' → EndPoint D D' → Prop}
    (hjoin : ∀ z z', join z z' ↔
      ∃ e P Q, z = inl P ∧ z' = inr Q ∧ p e = some P ∧ q e = some Q)
    (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) :
    (stateSurface (isSeamPairing_crossingMate σ B B') join).IsColouredBy
      (stateColour k B) (stateColour k' B') := by
  let γ : E → Bool := fun e => (p e).elim ((q e).elim false k') k
  have hp : ∀ e P, p e = some P → k P = γ e := fun e P he => by simp [γ, he]
  refine (h.isPointSurface B B' hjoin).isColouredBy hk hk' γ ?_ hp fun e Q he => ?_
  · refine carriedStrands_le_iff.2 ⟨fun x => Setoid.ker_def.2 ?_, fun x _ => Setoid.ker_def.2 ?_⟩
    · exact ((hp _ _ (h.lower_slot x)).symm.trans
        ((hk.edge x).symm.trans (hp _ _ (h.lower_slot _))))
    · exact ((hp _ _ (h.lower_slot x)).symm.trans
        ((hk.smoothPartner x).symm.trans (hp _ _ (h.lower_slot _))))
  · rcases hP : p e with _ | P
    · simp [γ, he, hP]
    · simp [γ, hP, hkk e P Q hP he]

namespace BandStrands

variable {band : D.SaddleBand} {k₁ : PointColouring (D.saddle band)}

/-- The surface of a saddle is coloured by colourings that agree at the points carried along and
at the ends of the band. -/
theorem isColouredBy_saddle
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk₁ : IsCanonicalColour (D.saddle band)
      (Finset.univ.filter fun c => (D.saddle band).isPositive c = false) k₁)
    (e : ∀ p, k₁ (band.point p) = k p)
    (ee : ∀ p q, (p = band.ends.1 ∨ p = band.ends.2) →
      (q = band.newEnds.1 ∨ q = band.newEnds.2) → k₁ q = k p)
    (B : Finset (Fin D.numCrossings)) :
    (stateSurface (isSeamPairing_crossingMate (D := D) (D' := D.saddle band) (Equiv.refl _) B B)
      (MovieStep.saddleJoin band)).IsColouredBy (stateColour k B) (stateColour k₁ B) := by
  refine (isPointSurface_saddle band B).isColouredBy hk hk₁ (k ∘ pointBefore band) ?_
    (fun x P hP => congrArg k (Option.some.inj hP).symm) fun x Q hQ => ?_
  · refine joinPair_le (fun x y h => Setoid.ker_def.2 (colour_eq_of_cutSetoid hk.toIsColoured h))
      (Setoid.ker_def.2 ?_)
    exact (ee _ _ (.inl rfl) (.inl rfl)).symm.trans (ee _ _ (.inr rfl) (.inl rfl))
  · obtain rfl := Option.some.inj hQ
    rcases x with z | (_ | _)
    exacts [e z, ee _ _ (.inl rfl) (.inl rfl), ee _ _ (.inr rfl) (.inr rfl)]

end BandStrands

end Canon.ClarkMorrisonWalker

end
