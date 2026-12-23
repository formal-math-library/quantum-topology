import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableDetection
import Mathlib.CategoryTheory.Retract

/-!
# Direct summands of classes of sheaves

A class of sheaves is a summand of another when a sheaf of the first class is a direct summand of
one of the second.  Summands multiply and pull back, and tensoring with the summand is a direct
summand of tensoring with the whole.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.IsSummand`: summands of classes.
* `SatakeTheory.CoarseFunctor.IsSummand.nonempty_retract_tensorClass`: tensor products.
* `SatakeTheory.CoarseFunctor.isSummand_spreadClass`: families over the labels of a power of a curve.
-/

universe u

open CategoryTheory Opposite MonoidalCategory SSet DerivedGeometry DerivedGeometry.Prestack
  InfinityCat InfinityCat.Operators LanglandsSpectral LanglandsStatement SatakeTheory.Tori
  AlgebraicGeometry
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k} {c d c' d' : SheafClasses Y}

/-- A class of sheaves is a **summand** of another when a sheaf of the first class is a direct
summand of one of the second. -/
def IsSummand (c d : SheafClasses Y) : Prop :=
  ∃ x y : sheafColours Y, toSkeleton x = c ∧ toSkeleton y = d ∧ Nonempty (Retract x y)

/-- Every class is a summand of itself. -/
theorem IsSummand.refl (c : SheafClasses Y) : IsSummand c c := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  exact ⟨x, x, rfl, rfl, ⟨.refl x⟩⟩

/-- **Summands multiply.** -/
theorem IsSummand.mul (h : IsSummand c d) (h' : IsSummand c' d') :
    IsSummand (c * c') (d * d') := by
  obtain ⟨x, y, rfl, rfl, ⟨r⟩⟩ := h
  obtain ⟨x', y', rfl, rfl, ⟨r'⟩⟩ := h'
  exact ⟨x ⊗ x', y ⊗ y', Skeleton.toSkeleton_tensorObj _ _, Skeleton.toSkeleton_tensorObj _ _,
    ⟨⟨r.i ⊗ₘ r'.i, r.r ⊗ₘ r'.r, by simp [tensorHom_comp_tensorHom]⟩⟩⟩

/-- Products of summands. -/
theorem isSummand_prod {ι : Type*} (s : Finset ι) {c d : ι → SheafClasses Y}
    (h : ∀ i, IsSummand (c i) (d i)) : IsSummand (∏ i ∈ s, c i) (∏ i ∈ s, d i) :=
  Finset.prod_hom_rel (.refl 1) fun i _ _ hi => (h i).mul hi

/-- **Summands pull back.** -/
theorem IsSummand.pullbackClass (h : IsSummand c d) (f : Z ⟶ Y) :
    IsSummand (pullbackClass f c) (pullbackClass f d) := by
  obtain ⟨x, y, rfl, rfl, ⟨r⟩⟩ := h
  exact ⟨_, _, toSkeleton_colourPullback f x, toSkeleton_colourPullback f y,
    ⟨r.map (LanglandsSpectral.colourPullback f)⟩⟩

/-- **Tensoring with a summand** is a direct summand of tensoring with the whole. -/
theorem IsSummand.nonempty_retract_tensorClass (h : IsSummand c d) :
    Nonempty (Retract (tensorClass c) (tensorClass d)) := by
  obtain ⟨x, y, rfl, rfl, ⟨r⟩⟩ := h
  have := quasicategory_dgAlgebra k
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  obtain ⟨i⟩ := nonempty_toSheafColours_comp_tensorRight_iso x
  obtain ⟨j⟩ := nonempty_toSheafColours_comp_tensorRight_iso y
  let F := (Functor.FullyFaithful.ofFullyFaithful (toSheafColours Y)).whiskeringRight
    (qcohHo.obj (op Y))
  let R : Retract (toSheafColours Y ⋙ tensorRight x) (toSheafColours Y ⋙ tensorRight y) :=
    (r.map (curriedTensor (sheafColours Y)).flip).map
      ((Functor.whiskeringLeft _ _ _).obj (toSheafColours Y))
  refine ⟨⟨F.preimage (i.inv ≫ R.i ≫ j.hom), F.preimage (j.inv ≫ R.r ≫ i.hom), F.map_injective ?_⟩⟩
  rw [Functor.map_comp, F.map_preimage, F.map_preimage]
  simp

variable (X : Over (Spec (CommRingCat.of k)))

/-- **Summands of families.** -/
theorem isSummand_spreadClass {ι : Type u} [Fintype ι] {v w : ι → SheafClasses Y}
    (h : ∀ i, IsSummand (v i) (w i)) : IsSummand (spreadClass X v) (spreadClass X w) :=
  isSummand_prod _ fun i => (h i).pullbackClass _

end SatakeTheory.CoarseFunctor

end
