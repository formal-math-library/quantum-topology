/-
The constraints of relative tensor products: those of the proofs and the published ones.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.OneCells.StandardConstraints
import Canon.Published5.BimoduleConstraints

/-!
# The constraints on the labelled 1-morphisms of Tens

In a space presented as the Morita theory of tensor categories, bimodule categories label the
1-morphisms and isomorphism classes of their functors are the 2-morphisms (`classMor`). The proofs
use the constraints `BraidedDualizability.RigidTensField.standardConstraints` on the bicategory of
these labels. They are the published constraints `Published5.centeredAssociator`,
`Published5.centeredLeftUnitor` and `Published5.centeredRightUnitor` for the chosen composites.
-/

universe v u w w' u'

open CategoryTheory Bicategory HigherCat PrTensor BraidedDualizability
open BraidedDualizability.Reading BraidedDualizability.RigidTensField
open StatementNotions (HomotopyOneCategory)
open StatementNotions.HomotopyOneCategory (homMk)

namespace Links5.TensConstraints

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
  (P : TensPresentation k A) {B₀ : Type u'} [Bicategory.{w, w'} B₀]
  (C₀ : Comparison P.complete B₀) {i j l m : (tensLabels P).Bicat C₀}

/-- The 2-morphism of an isomorphism class of functors between labels. -/
noncomputable def classMor {f g : i ⟶ j} :
    ((⟨cellOf P C₀ f⟩ : HomotopyOneCategory (Cell i.val j.val)) ⟶ ⟨cellOf P C₀ g⟩) → (f ⟶ g) :=
  Quotient.lift (functorMor P C₀) fun F G h => (functorMor_eq_iff F G).2 h

/-- The 2-morphisms between labels are the isomorphism classes of functors. -/
theorem classMor_bijective (f g : i ⟶ j) :
    Function.Bijective (classMor P C₀ (f := f) (g := g)) := by
  constructor
  · rintro ⟨F⟩ ⟨G⟩ h
    exact Quotient.sound ((functorMor_eq_iff F G).1 h)
  · intro φ
    obtain ⟨F, hF⟩ := exists_functorMor_eq φ
    exact ⟨homMk F, hF⟩

/-- An equivalence of labels as an isomorphism in the homotopy category. -/
noncomputable def equivalenceClass {M N : Cell i.val j.val} (e : Bicategory.Equivalence M N) :
    (⟨M⟩ : HomotopyOneCategory (Cell i.val j.val)) ≅ ⟨N⟩ where
  hom := homMk e.hom
  inv := homMk e.inv
  hom_inv_id := Quotient.sound ⟨e.unit.symm⟩
  inv_hom_id := Quotient.sound ⟨e.counit⟩

/-- **The associator of the proofs is the published one.** -/
theorem standardConstraints_associator (f : i ⟶ j) (g : j ⟶ l) (h : l ⟶ m) :
    ((standardConstraints P C₀).associator f g h).hom = classMor P C₀ (f := (f ≫ g) ≫ h)
      (g := f ≫ g ≫ h) (Published5.centeredAssociator (chosen P C₀ f g) (chosen P C₀ (f ≫ g) h)
        (chosen P C₀ g h) (chosen P C₀ f (g ≫ h))).hom :=
  congrArg (fun e => classMor P C₀ (f := (f ≫ g) ≫ h) (g := f ≫ g ≫ h) (Iso.hom e))
    ((Classical.choose_spec (Published5Lemmas.existsUnique_centeredAssociator (chosen P C₀ f g)
      (chosen P C₀ (f ≫ g) h) (chosen P C₀ g h) (chosen P C₀ f (g ≫ h)))).2
        (equivalenceClass P C₀ (associatorEquivalence P C₀ f g h))
          ⟨_, isAssociator_associatorEquivalence P C₀ f g h, rfl⟩)

/-- **The left unitor of the proofs is the published one.** -/
theorem standardConstraints_leftUnitor (f : i ⟶ j) :
    ((standardConstraints P C₀).leftUnitor f).hom = classMor P C₀ (f := 𝟙 i ≫ f) (g := f)
      (Published5.centeredLeftUnitor (chosen P C₀ (𝟙 i) f)).hom :=
  congrArg (fun e => classMor P C₀ (f := 𝟙 i ≫ f) (g := f) (Iso.hom e))
    ((Classical.choose_spec (Published5Lemmas.existsUnique_centeredComparison (chosen P C₀ (𝟙 i) f)
      (CenteredBimod.Composite.ofLeftAction (cellOf P C₀ f)))).2
        (equivalenceClass P C₀ (leftUnitEquivalence P C₀ f))
          ⟨_, (isInducedFunctor_leftUnitEquivalence P C₀ f).1, rfl⟩)

/-- **The right unitor of the proofs is the published one.** -/
theorem standardConstraints_rightUnitor (f : i ⟶ j) :
    ((standardConstraints P C₀).rightUnitor f).hom = classMor P C₀ (f := f ≫ 𝟙 j) (g := f)
      (Published5.centeredRightUnitor (chosen P C₀ f (𝟙 j))).hom :=
  congrArg (fun e => classMor P C₀ (f := f ≫ 𝟙 j) (g := f) (Iso.hom e))
    ((Classical.choose_spec (Published5Lemmas.existsUnique_centeredComparison (chosen P C₀ f (𝟙 j))
      (CenteredBimod.Composite.ofRightAction (cellOf P C₀ f)))).2
        (equivalenceClass P C₀ (rightUnitEquivalence P C₀ f))
          ⟨_, (isInducedFunctor_rightUnitEquivalence P C₀ f).1, rfl⟩)

end Links5.TensConstraints
