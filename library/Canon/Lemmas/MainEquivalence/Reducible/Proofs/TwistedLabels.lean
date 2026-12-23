import Canon.Comodule.Forgetful
import Canon.Lemmas.Comodule.Tannaka.Corestriction
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelIntegrals

/-!
# Moving labels with a character

Let `M` be an affine group with a character.  Moving labels, given by representations `E W` of `M`,
may be multiplied with representations of the multiplicative group, through the character.

## Main definitions

* `SatakeTheory.MainEquivalence.twistedLabels`: the products.
* `SatakeTheory.MainEquivalence.insertTwisted`: labels at `x` begin to move.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory SatakeTheory.CoarseFunctor FDComod HopfAlgebra
  Functor.LaxMonoidal Functor.OplaxMonoidal _root_.MainEquivalence

open SatakeTheory.Tori (universalMap)

namespace SatakeTheory.MainEquivalence

private theorem comp_whiskerLeft {𝒬 : Type*} [Category* 𝒬] [MonoidalCategory 𝒬] {A B S : 𝒬}
    (f : A ⟶ B) (e : 𝟙_ 𝒬 ⟶ S) : f ≫ (ρ_ B).inv ≫ B ◁ e = ((ρ_ A).inv ≫ A ◁ e) ≫ f ▷ S := by
  rw [Category.assoc, whisker_exchange, rightUnitor_inv_naturality_assoc]

/-- The product with the unit object. -/
def unitProduct {𝒲 𝒮 𝒬 : Type*} [Category* 𝒲] [Category* 𝒮] [MonoidalCategory 𝒮] [Category* 𝒬]
    [MonoidalCategory 𝒬] (F : 𝒲 ⥤ 𝒬) (P : 𝒮 ⥤ 𝒬) [P.LaxMonoidal] :
    F ⟶ Prod.sectL 𝒲 (𝟙_ 𝒮) ⋙ F.prod P ⋙ MonoidalCategory.tensor 𝒬 where
  app W := (ρ_ _).inv ≫ F.obj W ◁ ε P
  naturality W W' f := by
    have h : (F.prod P ⋙ MonoidalCategory.tensor 𝒬).map (Prod.mkHom f (𝟙 (𝟙_ 𝒮))) =
        F.map f ▷ P.obj (𝟙_ 𝒮) := (congrArg (F.map f ⊗ₘ ·) (P.map_id _)).trans (tensorHom_id _ _)
    exact (comp_whiskerLeft _ _).trans (congrArg (((ρ_ (F.obj W)).inv ≫ F.obj W ◁ ε P) ≫ ·) h).symm

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : Type u} [CommRing L] [HopfAlgebra k L] {𝒲 : Type*} [Category* 𝒲]
  (E : 𝒲 ⥤ FDComod.{u, u} k L) (χ : AddMonoidAlgebra k ℤ →ₐc[k] L)

/-- **Moving labels with a character**: products with representations of the multiplicative
group. -/
abbrev twistedLabels : 𝒲 × FDComod.{u, u} k (AddMonoidAlgebra k ℤ) ⥤ FDComod.{u, u} k L :=
  E.prod (corestrict χ.toCoalgHom) ⋙ MonoidalCategory.tensor _

variable (x : point k ⟶ schemeDeRham X) {B : Prestack k} (V : FDComod.{u, u} k L ⥤ sheafColours B)

/-- **Labels at `x` begin to move**, without the character. -/
def insertTwisted : E ⋙ V ⋙ colourPullback (evaluationAt x B) ⟶
    (Prod.sectL 𝒲 (𝟙_ _) ⋙ Prod.sectL _ (𝟙_ _)) ⋙ labelIntegrals (X := X) V (twistedLabels E χ) :=
  Functor.whiskerRight (unitProduct E (corestrict χ.toCoalgHom)) (V ⋙ colourPullback _) ≫
    Functor.whiskerLeft (Prod.sectL 𝒲 (𝟙_ _)) (insertLabels x V (twistedLabels E χ))

end SatakeTheory.MainEquivalence

end
