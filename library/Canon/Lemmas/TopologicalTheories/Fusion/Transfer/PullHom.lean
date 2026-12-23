/-
Morphisms of half-braidings pulled back along a monoidal homomorphism.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Transfer.Pull

/-!
# Cells of morphisms over cells of morphisms

Families of braidings lie over families of braidings.  Natural and monoidal cells over `f` have
unique cells over them over each 1-cell under which `f` lies, and these are natural and monoidal
(`cellNatural_pullCell`, `cellMonoidal_pullCell`).

This is the library's module `CentreTransfer.PullHom` in the namespace
`FarTopology.Fusion.Transfer`,
kept here as that one cannot be imported together with the reduction of fusion 2-categories.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FarTopology.Fusion.Transfer

open HigherFusion

open CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
  [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  {P P' : M'} {X X' : M} {e : P ⟶ H.obj X} {e' : P' ⟶ H.obj X'}
  (he : Bicategory.IsEquivalence e)
  {hA : BraidFamily MB.toTensorAssociator X} {hA' : BraidFamily MB.toTensorAssociator X'}
  {hD : BraidFamily MB'.toTensorAssociator P} {hD' : BraidFamily MB'.toTensorAssociator P'}
  (sq : BraidSquares H e hA hD) (sq' : BraidSquares H e' hA' hD') {f : P ⟶ P'} {p : X ⟶ X'}
  (nf : f ≫ e' ≅ e ≫ H.map p) (γ : CellOver MB'.toTensorAssociator hD hD' f)

/-- The cell over a cell at an image. -/
def pullCell : CellOver MB.toTensorAssociator hA hA' p := fun x =>
  H.toPseudofunctor.reflect₂Iso (isEquivalence_endRight he x)
    (H.toPseudofunctor.compOver
      (H.tensorSquare nf (H.toPseudofunctor.idOver (𝟙 (H.obj x)))) (sq' (𝟙 (H.obj x))))
    (H.toPseudofunctor.compOver (sq (𝟙 (H.obj x)))
      (H.tensorSquare (H.toPseudofunctor.idOver (𝟙 (H.obj x))) nf))
    (γ (H.obj x))

/-- The cell lies over the cell at an image. -/
theorem overCell_pullCell (x : M) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare nf (H.toPseudofunctor.idOver (𝟙 (H.obj x)))) (sq' (𝟙 (H.obj x))))
      (H.toPseudofunctor.compOver (sq (𝟙 (H.obj x)))
        (H.tensorSquare (H.toPseudofunctor.idOver (𝟙 (H.obj x))) nf))
      (γ (H.obj x)).hom (pullCell he sq sq' nf γ x).hom :=
  H.toPseudofunctor.overCell_reflect₂ (isEquivalence_endRight he x) _ _ _

variable {sq sq'} {nA : FamilySquares MB.toTensorAssociator hA}
  {nA' : FamilySquares MB.toTensorAssociator hA'} {nD : FamilySquares MB'.toTensorAssociator hD}
  {nD' : FamilySquares MB'.toTensorAssociator hD'} (hn : SquaresNatural sq nA nD)
  (hn' : SquaresNatural sq' nA' nD') (hγ : CellNatural nD nD' γ)

include hn hn' hγ

/-- The cells over natural cells are natural. -/
theorem cellNatural_pullCell : CellNatural nA nA' (pullCell he sq sq' nf γ) :=
  fun {x x'} g => Pseudofunctor.OverCell.unique (isEquivalence_endRight he x)
    (overCell_cellNatLeft nf (idNat (H.map g)) hn (.id _)
      (overCell_pullCell he sq sq' nf γ x'))
    (overCell_cellNatRight nf (idNat (H.map g)) hn' (.id _)
      (overCell_pullCell he sq sq' nf γ x))
    (hγ (H.map g))

/-- The cells lie over the given ones at all equivalences. -/
theorem cellsOver_pullCell : CellsOver sq sq' nf (pullCell he sq sq' nf γ) γ := by
  intro z x i hi
  have hi' : Bicategory.IsEquivalence (H.tensorEnd e i) := isEquivalence_tensorEnd he hi
  let n₁ := H.toPseudofunctor.compOver
    (H.tensorSquare nf (H.toPseudofunctor.idOver i)) (sq' i)
  let n₂ := H.toPseudofunctor.compOver (sq i) (H.tensorSquare (H.toPseudofunctor.idOver i) nf)
  let R := H.toPseudofunctor.reflect₂Iso hi' n₁ n₂ (γ z)
  have hR : H.toPseudofunctor.OverCell n₁ n₂ (γ z).hom R.hom :=
    H.toPseudofunctor.overCell_reflect₂ hi' _ _ _
  let n : i ≫ 𝟙 (H.obj x) ≅ i ≫ H.map (𝟙 x) := whiskerLeftIso i (H.mapId x).symm
  have e₁ := Pseudofunctor.OverCell.unique hi'
    (overCell_cellNatLeft nf n hn hi (overCell_pullCell he sq sq' nf γ x))
    (overCell_cellNatRight nf n hn' hi hR)
    (hγ i)
  have e₂ := (cancel_epi _).1 (e₁.symm.trans (cellNatural_pullCell he nf γ hn hn' hγ (𝟙 x)))
  have e₃ : R.hom = (pullCell he sq sq' nf γ x).hom := eq_of_whiskerRight
    (ρ_ _ ≪≫ MB.tensorIdIso x X' : MB.tensorHom (𝟙 x) (𝟙 X') ≫ 𝟙 _ ≅ 𝟙 _) e₂
  exact e₃ ▸ hR

/-- The cells over monoidal cells are monoidal. -/
theorem cellMonoidal_pullCell {RA : ∀ x y, MonoidalityCell MB.toTensorAssociator hA x y}
    {RA' : ∀ x y, MonoidalityCell MB.toTensorAssociator hA' x y}
    {RD : ∀ z w, MonoidalityCell MB'.toTensorAssociator hD z w}
    {RD' : ∀ z w, MonoidalityCell MB'.toTensorAssociator hD' z w}
    (hR : SquaresMonoidal sq RA RD) (hR' : SquaresMonoidal sq' RA' RD')
    (hm : CellMonoidal RD RD' γ) : CellMonoidal RA RA' (pullCell he sq sq' nf γ) := fun x y =>
  Pseudofunctor.OverCell.unique
    (isEquivalence_monoidalityEnd he (.id (H.obj x)) (.id (H.obj y)))
    (overCell_cellMonoidalLeft (cellsOver_pullCell he nf γ hn hn' hγ) (.id _)
      (.id _) (hR' _ _ (.id _) (.id _)))
    (overCell_cellMonoidalRight (cellsOver_pullCell he nf γ hn hn' hγ) (.id _)
      (.id _) (hR _ _ (.id _) (.id _)))
    (hm _ _)

omit hn hn' hγ in
/-- Compatible cells lie under compatible cells. -/
theorem cellCompatible_of_over {g : P ⟶ P'} {q : X ⟶ X'} {ng : g ≫ e' ≅ e ≫ H.map q}
    {nf : f ≫ e' ≅ e ≫ H.map p} {γA : CellOver MB.toTensorAssociator hA hA' p}
    {δA : CellOver MB.toTensorAssociator hA hA' q}
    {γD : CellOver MB'.toTensorAssociator hD hD' f}
    {δD : CellOver MB'.toTensorAssociator hD hD' g} (he : Bicategory.IsEquivalence e)
    (hγ : CellsOver sq sq' nf γA γD) (hδ : CellsOver sq sq' ng δA δD) {t : f ⟶ g} {s : p ⟶ q}
    (hts : H.toPseudofunctor.OverCell nf ng t s) (hc : CellCompatible γD δD t) :
    CellCompatible γA δA s := fun x =>
  Pseudofunctor.OverCell.unique (isEquivalence_endRight he x)
    (((overCell_rightMap₂ hts _).whiskerRight _).comp (hδ _ (.id _)))
    ((hγ _ (.id _)).comp ((overCell_leftMap₂ hts _).whiskerLeft _))
    (hc _)

end FarTopology.Fusion.Transfer

end
