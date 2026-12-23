import Canon.MainEquivalence.FramedPoint
import Canon.MainEquivalence.PartialBundles

/-!
# Bundles that agree on a part of a curve, off points

Let two bundles agree on a part of the product of a curve with an affine scheme. Where some points
are removed from the curve, the first bundle maps to the second one. So the second bundle is a
modification of the first one at these points, and it has loops at framed points.

## Main definitions

* `MainEquivalence.PartialBundle.IsOffMap`: the maps that come from an arrow between the
  restrictions to the part.
* `MainEquivalence.PartialBundle.HasLoops`: the loops of an arrow.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands HopfAlgebra
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement SatakeTheory.MainEquivalence

namespace MainEquivalence.PartialBundle

/-- The map `o` from a bundle `P`, restricted along `w₀`, to a bundle `Q` is inverse to the arrow
`β` between their restrictions to a part of the curve. -/
def IsOffMap {k : CommRingCat.{u}} {S : CommAlgCat.{u} k} {U X G : Over (Spec k)} [GrpObj G]
    {p : U ⟶ (algSpec k).obj (op S)} {v : U ⟶ X} {P Q : BunPoint X G} {f : S ⟶ P.algebra}
    {g : S ⟶ Q.algebra} (β : restriction (p := p) v P f ⟶ restriction v Q g) {W : Over (Spec k)}
    {w : W ⟶ X ⊗ (algSpec k).obj (op Q.algebra)} {w₀ : W ⟶ X ⊗ (algSpec k).obj (op P.algebra)}
    (o : MapOver w (P.torsor.pullback w₀) Q.torsor) : Prop :=
  ∀ {T : Over (Spec k)} (x : T ⟶ (P.torsor.pullback w₀).tot)
    (y : T ⟶ (Q.torsor.pullback (familyPullbackToCurve v g)).tot),
      y ≫ Q.torsor.pullbackFst _ = x ≫ o.hom →
        y ≫ β.torsor.hom ≫ P.torsor.pullbackFst _ = x ≫ P.torsor.pullbackFst _

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} {P Q : BunPoint X (hopfGroup k H)}
  {f : S ⟶ P.algebra} {g : S ⟶ Q.algebra}

/-- **The loops of an arrow** between bundles on a part of the curve: off framed points of the first
bundle the second one is a modification of it with these loops. -/
def HasLoops (β : restriction (p := p) v P f ⟶ restriction v Q g) {J : Type u} [Fintype J]
    (F : J → FramedPoint P) (l : J → LoopGroup k H Q.algebra) : Prop :=
  ∃ o : MapOver (graphsComplementι (paramTuple (fun j => (F j).point) β.map.hom))
      (P.torsor.pullback (offToBase _ β.map.hom)) Q.torsor,
    IsOffMap β o ∧ ∀ j, (F j).HasClass (⟨_, _, o⟩ : Modification _ _ P.torsor)
      (loopTorsorClass k H _ (l j))

end MainEquivalence.PartialBundle

end
