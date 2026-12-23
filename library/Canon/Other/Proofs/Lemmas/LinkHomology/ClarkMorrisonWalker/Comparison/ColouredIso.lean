import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ColourCylinder

/-!
# Surfaces that forget marks

A family of circles and a diagram whose circles and marks map onto it are isomorphic by two
surfaces if these are undotted, spanned, of Euler characteristic zero, coloured by false on the
family and the given colours on the diagram, and join each circle and mark to its image alone.

## Main definitions

* `ClarkMorrisonWalker.IsColouredIso`: such a pair of surfaces.
-/

namespace Canon.ClarkMorrisonWalker

open Sum

/-- Undotted surfaces of Euler characteristic zero from a family of circles to a diagram and back,
coloured false and as given, joining each circle and mark to its image. -/
structure IsColouredIso {S : DisorientedSmoothing} {X : Type} [Fintype X] [DecidableEq X]
    (π : S.Circle ⊕ S.Mark → X) (c : S.Circle ⊕ S.Mark × Bool → Bool)
    (P : DisorientedSurface (DisorientedSmoothing.ofCircles X) S)
    (Q : DisorientedSurface S (DisorientedSmoothing.ofCircles X)) : Prop where
  isUndotted_hom : P.IsUndotted
  isUndotted_inv : Q.IsUndotted
  eulerChar_hom : P.eulerChar = 0
  eulerChar_inv : Q.eulerChar = 0
  spans_hom : P.Spans
  spans_inv : Q.Spans
  isColouredBy_hom : P.IsColouredBy (fun _ => false) c
  isColouredBy_inv : Q.IsColouredBy c (fun _ => false)
  isLabelledBy_hom_iff : ∀ a b, P.IsLabelledBy a b ↔ ∀ x, b x = a (inl (π x))
  isLabelledBy_inv_iff : ∀ a b, Q.IsLabelledBy b a ↔ ∀ x, b x = a (inl (π x))

end Canon.ClarkMorrisonWalker
