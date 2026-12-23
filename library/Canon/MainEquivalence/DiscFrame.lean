import Canon.ClassicalLanglands.AffineGrassmannian
import Canon.MainEquivalence.RationalFrame

/-!
# Frames of a bundle on a disc

Let `X` be a smooth projective curve with a uniformiser `t` at a rational point `x`. A frame of a
bundle on the disc at `x` is a section over `Spec A⟦t⟧`. A rational frame of the bundle is then this
frame, moved by a loop.

## Main definitions

* `SatakeTheory.MainEquivalence.DiscFrame`: frames on the disc.
* `SatakeTheory.MainEquivalence.IsLoop`: the loop that moves a frame on the disc to a rational frame.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
  ClassicalLanglands LanglandsStatement HopfAlgebra Opposite

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)}

/-- A frame of a bundle on the disc at a point. -/
structure DiscFrame (ht : IsUniformizerAt x t) (E : BunPoint X (hopfGroup k H)) where
  /-- The section. -/
  hom : discOver k E.algebra ⟶ E.torsor.tot
  hom_proj : hom ≫ E.torsor.proj = discMapOver ht E.algebra

/-- On the punctured disc the rational frame is the frame on the disc, moved by a loop. -/
def IsLoop [IsSmoothProjectiveCurve X.hom]
    {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    (s : RationalFrame X ⟨.of k k, T⟩) {ht : IsUniformizerAt x t}
    (r : DiscFrame ht ⟨.of k k, T⟩) (g : LoopGroup k H k) : Prop :=
  ∃ q : puncturedDiscOver k k ⟶ genericOver X ⊗ (algSpec (.of k)).obj (op (.of k k)),
    q ≫ genericMap X ▷ _ = puncturedDiscInclusion k k ≫ discMapOver ht k ∧
      q ≫ s.hom = lift (puncturedDiscInclusion k k ≫ r.hom) (loopSection k H (.of k k) g) ≫ T.act

end SatakeTheory.MainEquivalence

end
