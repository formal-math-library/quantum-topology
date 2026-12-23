import Canon.Lemmas.MainEquivalence.Push.LineSections
import Canon.MainEquivalence.ConstantType
import Canon.MainEquivalence.NormalisedFrame

/-!
# Framed points of a push with normalised frames

Let `V` be a base change of a torus bundle on the curve and `V₀` the push of `V` along a section `s`
of a line. At a zero of `s` of order `n`, frames of `V` and of the line with `s = t ^ n` give a
frame of `V₀`. We name the framed points of the bundles of type `V₀` whose frames lie over those
that come from normalised frames of `V`.

## Main definition

* `MainEquivalence.TypePush.IsNormalisedAt`
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra HopfAlgebra.BorelTorus KaehlerDifferential LanglandsStatement
  LanglandsTheory.BunPicard SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

namespace MainEquivalence.TypePush

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {ι Y : Type u} [AddCommGroup Y] {D : CellDatum k H ι Λ Y}
  {b : D.P.Base} {Q : Over (Spec (CommRingCat.of k))} [GrpObj Q] {π : Q ⟶ P.torusGroup}
  [IsMonHom π] {c : Contraction P.torusGroup} {V V₀ : BunPoint X P.torusGroup}

/-- A framed point of a bundle of type `V₀` is *normalised* for the order `n` if the image of its
frame in `V₀` comes from a normalised frame of `V` and a frame of the line in which the section is
`t ^ n`. -/
def IsNormalisedAt (w : TorusFrame F) (η : b.support → Ω[w.curve.A₁⁄k]) (v : constantType F ⟶ V)
    (t : TypePush c V V₀) {E : BundlesOfType X π V₀} (G : FramedPoint E.right) (n : ℕ) : Prop :=
  ∃ x : discOver k E.right.algebra ⟶ (V.torsor.prod t.line).tot,
    w.IsNormalised η (x ≫ V.torsor.prodFst t.line ≫ v.torsor.hom ≫ F.pullbackFst _) ∧
      lineMonoidEquiv (A := PowerSeries E.right.algebra)
        (x ≫ V.torsor.prodSnd t.line ≫ t.sec.toFun) = PowerSeries.X ^ n ∧
      x ≫ t.map.hom = G.seriesFrame ≫ E.toType

end MainEquivalence.TypePush

end
