import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedStack
import Canon.MainEquivalence.LinePush

/-!
# Isomorphisms that come from a push

Let `F` be the push of a bundle `Q` for `P` along a section `s` of a line. For a homomorphism from
`P` to a group `G` the induced bundles are isomorphic where `s` is invertible.

## Main definition

* `MainEquivalence.PushMap.IsInducedFrom`: the isomorphisms of this kind.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {k : Type u} [CommRing k] {P G Y Y₀ U : Over (Spec (CommRingCat.of k))} [GrpObj P]
  [GrpObj G] [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] (j : P ⟶ G)
  [IsMonHom j] {c : Contraction P} {L : SchemeTorsor (lineUnits k) Y} {s : SectionOfLine L}
  {E : SchemeTorsor G Y} {F : SchemeTorsor P Y₀} {q : Y ⟶ Y₀} {v : U ⟶ Y}

/-- The map `θ` from a bundle `E` to the one induced from `F`, over a part `U` of the base, comes
from the push `F` of a bundle `Q` that induces `E`: it takes the image of a point `x` of `Q` to that
of `(x, l)` in `F`, moved by `λ (s (l))`, for each frame `l` of the line. -/
def PushMap.IsInducedFrom {Q : SchemeTorsor P Y} (p : PushMap c s Q q F)
    (m : MapOver (𝟙 Y) (inducedAlong j Q) E)
    (θ : MapOver (v ≫ q) (E.pullback v) (inducedAlong j F)) : Prop :=
  ∀ {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ (Q.prod L).tot) (u : T ⟶ lineUnits k)
    (z : T ⟶ (E.pullback v).tot), x ≫ Q.prodSnd L ≫ s.toFun = u ≫ lineUnitsInclusion k →
      z ≫ E.pullbackFst v = x ≫ Q.prodFst L ≫ toInducedAlong j Q ≫ m.hom →
        z ≫ θ.hom = (lift (x ≫ p.hom) (u ≫ c.cocharacter) ≫ F.act) ≫ toInducedAlong j F

end MainEquivalence

end
