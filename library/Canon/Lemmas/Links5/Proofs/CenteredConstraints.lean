/-
The constraints on labels with which the duality proofs compute are those of the composition of
centered bimodule categories.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.StandardConstraints
import Canon.Published5.BimoduleConstraints

/-!
# Constraints on labelled centered bimodule categories

The duality proofs for braided tensor categories compute in a bicategory of labels: its objects are
central algebras, its 1-morphisms are centered bimodule categories, composed by chosen relative
tensor products, and its 2-morphisms are classes of centered bimodule functors.  It has a second
system of constraints, `BraidedDualizability.RigidField.standardConstraints`.

Read as classes of functors, by the fully faithful functor `Links5.labelFunctor`, these are the
constraints of the composition of centered bimodule categories, for the chosen composites.

## Main definitions

* `Links5.labelFunctor P C₀ i j`: the 2-morphisms between labels as classes of functors.

## Main results

* `Links5.mapIso_associator`: the associators agree.
* `Links5.mapIso_leftUnitor`, `Links5.mapIso_rightUnitor`: the unitors agree.
-/

noncomputable section

universe v u w w' u'

namespace Links5

open CategoryTheory Bicategory HigherCat PrTensor BraidedDualizability BraidedDualizability.Reading
open BraidedDualizability.TwoCells (exists_threeMor_eq threeMor_comp threeMor_eq_iff threeMor_id)
open StatementNotions (HomotopyOneCategory)
open StatementNotions.HomotopyOneCategory (homMk homMk_eq_iff)

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A) {X Y : S.Obj}
  {B : Type u'} [Bicategory.{w, w'} B] (C₀ : Comparison (isComplete_oneHom P X Y) B)

/-- The 2-morphisms between labels, read as classes of centered bimodule functors. -/
def labelFunctor (i j : (twoLabels P X Y).Bicat C₀) :
    (i ⟶ j) ⥤ HomotopyOneCategory (CenteredBimod i.val.1 j.val.1) where
  obj f := ⟨(twoOf P C₀ f).1⟩
  map η := homMk (exists_threeMor_eq η).choose.1
  map_id f := homMk_eq_iff.2 ((threeMor_eq_iff _ _).1
    ((exists_threeMor_eq (𝟙 f)).choose_spec.trans (threeMor_id f).symm))
  map_comp η ζ := homMk_eq_iff.2 ((threeMor_eq_iff _ _).1
    ((exists_threeMor_eq (η ≫ ζ)).choose_spec.trans ((congrArg₂ (· ≫ ·)
      (exists_threeMor_eq η).choose_spec (exists_threeMor_eq ζ).choose_spec).symm.trans
        (threeMor_comp _ _))))

variable {P C₀} {i j l m : (twoLabels P X Y).Bicat C₀}

/-- The 2-morphism of a functor is read as the class of the functor. -/
theorem labelFunctor_map_threeMor {f g : i ⟶ j} (F : S.Three (twoOf P C₀ f) (twoOf P C₀ g)) :
    (labelFunctor P C₀ i j).map (threeMor P C₀ F) = homMk F.1 :=
  homMk_eq_iff.2 ((threeMor_eq_iff _ _).1 (exists_threeMor_eq (threeMor P C₀ F)).choose_spec)

instance : (labelFunctor P C₀ i j).Faithful where
  map_injective {_ _} η ζ h := by
    obtain ⟨F, rfl⟩ := exists_threeMor_eq η
    obtain ⟨G, rfl⟩ := exists_threeMor_eq ζ
    rw [labelFunctor_map_threeMor, labelFunctor_map_threeMor] at h
    exact (threeMor_eq_iff _ _).2 (homMk_eq_iff.1 h)

variable (hfull : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : M.1 ⟶ N.1), S.three f)

include hfull in
/-- Every class of functors between labels comes from a 2-morphism. -/
theorem full_labelFunctor : (labelFunctor P C₀ i j).Full where
  map_surjective := Quotient.ind fun a =>
    ⟨threeMor P C₀ ⟨a, hfull a⟩, labelFunctor_map_threeMor ⟨a, hfull a⟩⟩

/-- **The associators agree**: that of the proofs is read as the associator of the composition of
centered bimodule categories. -/
theorem mapIso_associator (f : i ⟶ j) (g : j ⟶ l) (h : l ⟶ m) :
    (labelFunctor P C₀ i m).mapIso
        ((RigidField.standardConstraints P C₀ hfull).associator f g h) =
      Published5.centeredAssociator (chosen P C₀ f g) (chosen P C₀ (f ≫ g) h) (chosen P C₀ g h)
        (chosen P C₀ f (g ≫ h)) := by
  have e := Published5Lemmas.existsUnique_centeredAssociator (chosen P C₀ f g)
    (chosen P C₀ (f ≫ g) h) (chosen P C₀ g h) (chosen P C₀ f (g ≫ h))
  exact e.unique ⟨(associatorEquivalence P C₀ f g h).hom,
    isAssociator_associatorEquivalence P C₀ f g h, labelFunctor_map_threeMor _⟩ e.choose_spec.1

/-- **The left unitors agree.** -/
theorem mapIso_leftUnitor (f : i ⟶ j) :
    (labelFunctor P C₀ i j).mapIso ((RigidField.standardConstraints P C₀ hfull).leftUnitor f) =
      Published5.centeredLeftUnitor (chosen P C₀ (𝟙 i) f) := by
  have e := Published5Lemmas.existsUnique_centeredComparison (chosen P C₀ (𝟙 i) f)
    (CenteredBimod.Composite.ofLeftAction (twoOf P C₀ f).1)
  exact e.unique ⟨(leftUnitEquivalence P C₀ f).hom,
    (isInducedFunctor_leftUnitEquivalence P C₀ f).1, labelFunctor_map_threeMor _⟩ e.choose_spec.1

/-- **The right unitors agree.** -/
theorem mapIso_rightUnitor (f : i ⟶ j) :
    (labelFunctor P C₀ i j).mapIso ((RigidField.standardConstraints P C₀ hfull).rightUnitor f) =
      Published5.centeredRightUnitor (chosen P C₀ f (𝟙 j)) := by
  have e := Published5Lemmas.existsUnique_centeredComparison (chosen P C₀ f (𝟙 j))
    (CenteredBimod.Composite.ofRightAction (twoOf P C₀ f).1)
  exact e.unique ⟨(rightUnitEquivalence P C₀ f).hom,
    (isInducedFunctor_rightUnitEquivalence P C₀ f).1, labelFunctor_map_threeMor _⟩ e.choose_spec.1

end Links5
