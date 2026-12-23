import Canon.Lemmas.LanglandsStatement.Hecke.Modification
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledArrow
import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ActionGerbe
import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ToHecke

/-!
# The modification in a chain over the action of a colour

A Hecke colour acts in a chain on the curve: its last bundle is a modification of the first one at
the labels of the colour.  Both may come from a modification of another bundle, with other labels.

## Main definitions

* `SatakeTheory.MainEquivalence.labelsModification`: the first and the last bundle of a chain.
* `SatakeTheory.MainEquivalence.HasModification`: two bundles that come from a modification.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory.Hecke
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsProper X.hom]
  {I I' : Type u} [Fintype I] [Fintype I']

/-- Two bundles that are identified off some points *come from a modification* of a bundle: they are
inverse images of this bundle and of the modified one, compatibly off the points. -/
def HasModification (C : HeckePoint X G I) {P : BunPoint X G} {A : CommAlgCat.{u} k}
    {y : I' → (testScheme P.algebra ⟶ X)} (M : Modification A y P.torsor) (φ : A ⟶ C.algebra) :
    Prop :=
  ∃ (p : MapOver (X ◁ testHom (CommAlgCat.ofHom M.map ≫ φ)) C.source P.torsor)
    (t : MapOver (X ◁ testHom φ) C.target M.source)
    (w : (C.source.pullback (graphsComplementι C.points)).tot ⟶
      (P.torsor.pullback (offToBase y M.map)).tot),
    w ≫ P.torsor.pullbackFst (offToBase y M.map) =
      C.source.pullbackFst (graphsComplementι C.points) ≫ p.hom ∧
    w ≫ M.off.hom =
      C.modification.hom.hom ≫ C.target.pullbackFst (graphsComplementι C.points) ≫ t.hom

/-- The first and the last bundle of a chain over the action of a colour, with their identification
off the labels of the colour. -/
abbrev labelsModification {H : Type u} [CommRing H] [HopfAlgebra k H]
    (L : StackLine (bunStack X (hopfGroup k H))) {n s : ℕ} (e : Fin (n + 1) → Fin s) :
    (labelsActionFibre L e).toBasedCategory ⥤ᵇ
      (heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).toBasedCategory :=
  (forgetCurveRoots L _).comp (toHecke (start_le_offNode (actionLabels e))
    (isStep_colourAction e).finish_le_offNode subset_rfl)

end SatakeTheory.MainEquivalence

end
