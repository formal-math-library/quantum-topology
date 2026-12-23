import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Manifold.Surgery.FennRourkeMove

/-!
# Removing a circle with named components

Surgery on the horizontal unit circle with the numbering of the components and the framing of the
circle named, so that linking matrices before and after can be compared entry by entry.
-/

namespace Canon.SpatialFramedLink

variable {A B : SpatialFramedLink}

/-- The component `e none` of `A` is the horizontal unit circle framed `ε`, and `B` is the rest of
`A` given `-ε` full twists, numbered by `e`. -/
def IsCircleTwistVia (A B : SpatialFramedLink)
    (e : Option (Fin B.numComponents) ≃ Fin A.numComponents) (ε : ℤ) : Prop :=
  Set.range (A.curve (e none)) = horizontalUnitCircle ∧ A.framingNumber (e none) = ε ∧
    ∀ k t, A.curve (e (some k)) t ∉ twistWall ∧
      B.curve k t = fullTwist (-ε) (A.curve (e (some k)) t) ∧
      B.framing k t =
        fderiv ℝ (fullTwist (-ε)) (A.curve (e (some k)) t) (A.framing (e (some k)) t)

/-- A twist about a circle framed `±1` is surgery on an unknot. -/
lemma IsCircleTwistVia.isUnknotSurgery {e : Option (Fin B.numComponents) ≃ Fin A.numComponents}
    {ε : ℤ} (h : A.IsCircleTwistVia B e ε) (hε : ε = 1 ∨ ε = -1) : A.IsUnknotSurgery B :=
  ⟨A, B, isIsotopicUnoriented_refl A, ⟨e, ε, hε, h.1, h.2.1, h.2.2⟩, isIsotopicUnoriented_refl B⟩

end Canon.SpatialFramedLink
