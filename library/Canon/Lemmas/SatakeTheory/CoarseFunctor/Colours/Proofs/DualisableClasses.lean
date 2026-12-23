import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.KeptCouniversal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableDetection
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# Classes of dualisable sheaves

The classes of the sheaves with a dual are closed under products and pullback.  Tensoring with such
a class has a right adjoint, tensoring with the class of the dual, and pullback keeps its
couniversal arrows.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.dualisableClasses Y`: the submonoid of these classes.
* `SatakeTheory.CoarseFunctor.nonempty_adjunction_tensorClass`: the right adjoint.
* `SatakeTheory.CoarseFunctor.exists_keepsCouniversal_tensorClass`: pullback.
* `SatakeTheory.CoarseFunctor.preservesCoproducts_tensorClass`: coproducts, for any class.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory Simplicial SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat InfinityCat.Operators InfinityFoundations LanglandsSpectral
  SatakeTheory.Tori AlgebraicGeometry
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}

/-- The classes of the sheaves with a dual. -/
def dualisableClasses (Y : Prestack k) : Submonoid (SheafClasses Y) where
  carrier := {c | ∃ o o' : sheafColours Y, Nonempty (ExactPairing o o') ∧ toSkeleton o = c}
  one_mem' := ⟨𝟙_ _, 𝟙_ _, ⟨exactPairingUnit⟩, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨o, o', ⟨_⟩, rfl⟩ ⟨p, p', ⟨_⟩, rfl⟩
    exact ⟨o ⊗ p, p' ⊗ o', ⟨ExactPairing.tensor⟩, Skeleton.toSkeleton_tensorObj _ _⟩

/-- Pullbacks of classes of dualisable sheaves. -/
theorem pullbackClass_mem_dualisableClasses (f : Y ⟶ Z) {c : SheafClasses Z}
    (hc : c ∈ dualisableClasses Z) : pullbackClass f c ∈ dualisableClasses Y := by
  obtain ⟨o, o', ⟨_⟩, rfl⟩ := hc
  exact ⟨_, _, ⟨Functor.Monoidal.mapExactPairing (LanglandsSpectral.colourPullback f) o o'⟩,
    toSkeleton_colourPullback f o⟩

/-- Classes of families of dualisable sheaves. -/
theorem spreadClass_mem_dualisableClasses (X : Over (Spec (CommRingCat.of k))) {J : Type u}
    [Fintype J] {v : J → SheafClasses Y} (hv : ∀ i, v i ∈ dualisableClasses Y) :
    spreadClass X v ∈ dualisableClasses (LanglandsStatement.spreadPrestack X Y J) :=
  Submonoid.prod_mem _ fun i _ => pullbackClass_mem_dualisableClasses _ (hv i)

/-- **Tensoring with the class of a dualisable sheaf** is left adjoint to tensoring with that of the
dual. -/
theorem nonempty_adjunction_tensorClass (o o' : sheafColours Y) [ExactPairing o o'] :
    Nonempty (tensorClass (toSkeleton o) ⊣ tensorClass (toSkeleton o')) := by
  have := quasicategory_dgAlgebra k
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  obtain ⟨i⟩ := nonempty_toSheafColours_comp_tensorRight_iso o
  obtain ⟨i'⟩ := nonempty_toSheafColours_comp_tensorRight_iso o'
  exact ⟨(tensorRightAdjunction o o').restrictFullyFaithful
    (.ofFullyFaithful (toSheafColours Y)) (.ofFullyFaithful (toSheafColours Y)) i i'⟩

/-- Tensoring with a dualisable class has a right adjoint of the same kind. -/
theorem exists_adjunction_tensorClass {c : SheafClasses Y} (hc : c ∈ dualisableClasses Y) :
    ∃ c' : SheafClasses Y, Nonempty (tensorClass c ⊣ tensorClass c') := by
  obtain ⟨o, o', ⟨_⟩, rfl⟩ := hc
  exact ⟨_, nonempty_adjunction_tensorClass o o'⟩

/-- **Pullback keeps the couniversal arrows** of tensor products with a dualisable sheaf. -/
theorem exists_keepsCouniversal_tensorClass (f : Y ⟶ Z) {c : SheafClasses Z}
    (hc : c ∈ dualisableClasses Z) :
    ∃ κ : tensorClass c ⋙ sheafPullback f ≅ sheafPullback f ⋙ tensorClass (pullbackClass f c),
      ∀ V, KeepsCounits κ V := by
  obtain ⟨o, o', ⟨_⟩, rfl⟩ := hc
  have := quasicategory_dgAlgebra k
  have : ∀ Y : Prestack k, (toSheafColours Y).IsEquivalence := fun Y =>
    isEquivalence_underlyingToColours (sheafTensor Y)
  obtain ⟨i⟩ := nonempty_toSheafColours_comp_tensorRight_iso o
  obtain ⟨i'⟩ := nonempty_toSheafColours_comp_tensorRight_iso
    ((LanglandsSpectral.colourPullback f).obj o)
  rw [toSkeleton_colourPullback] at i'
  exact exists_keepsCouniversal_of_equivalences (L := toSheafColours Z) (L' := toSheafColours Y)
    (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback f))
    (fun V => keepsCouniversal_commTensorRight (LanglandsSpectral.colourPullback f) o o' V) i i'

/-- **Tensoring with a class preserves coproducts.** -/
theorem preservesCoproducts_tensorClass (c : SheafClasses Y) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (tensorClass c) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hf := (preservesColimitsInEachVariable_qcoh_of_field hq Y
    (exists_tensorProduct (qcohMonoidal hq Y)).choose_spec).1 (exists_sheafClass_eq c).choose
  have := (isStableCategory_qcoh Y).quasicategory
  exact DiscreteDiagram.preservesCoproducts _ (isCocomplete_qcoh _)
    (fun S _ => (preservesSmallColimits_iff _).1 hf _ fun _ => ‹Small.{u} S›) J

end SatakeTheory.CoarseFunctor

end
