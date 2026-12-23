import Canon.Lemmas.MainEquivalence.Families.Proofs.ActedTuples
import Canon.Lemmas.SatakeTheory.Existence.PairedUniversal

/-!
# Operations from pairs that are universal for inverse images

An operation from a pair of values of sheaves to the values of an inverse image is given by a map
from the tensor product of the sheaves.  If the operation is universal among those to values of
inverse images, so is the map.

See more: Lurie, *Higher algebra*, Section 2.1.1.

## Main results

* `SatakeTheory.MainEquivalence.isUniversalArrowTo_of_combine`: for maps of categories of operators.
* `SatakeTheory.MainEquivalence.isUniversalArrowTo_of_operations`: for inverse images of sheaves.
-/

universe u w

open CategoryTheory DerivedGeometry LanglandsSpectral InfinityCat InfinityCat.Operators
  MonoidalCategory
open CategoryTheory.Functor.IsUniversalArrowTo (map_equivalence_iff precomp_iff)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Operators

variable {E E' : Type*} [Category* E] [Category* E'] {P : E ⥤ FinPtd.{w}} {Q : E' ⥤ FinPtd.{w}}
  (hP : IsOperatorCategory P) (hQ : IsOperatorCategory Q) (R : OperatorMap Q P) {x y : Colours hP}
  {z : Colours hQ} {a : E} {p : a ⟶ x.1} {q : a ⟶ y.1} {h : Disjoint (selection p) (selection q)}
  {n : FinPtd.{w}} {φ : n ⟶ FinPtd.of.{w} 1} {m : a ⟶ R.functor.obj z.1}

/-- **A map out of a tensor product whose operation is universal** for the images of a map of
categories of operators is universal for them. -/
theorem isUniversalArrowTo_of_combine (hp : IsUniversalArrow P p) (hq : IsUniversalArrow P q)
    (hm : P.IsHomLift φ m) (hu : IsUniversalOver P Q R.functor φ (𝟙 _) m)
    {f : x ⊗ y ⟶ (colourFunctor hQ hP R).obj z} (hf : combine hP p q h ≫ f.1 = m) :
    (colourFunctor hQ hP R).IsUniversalArrowTo f := by
  obtain ⟨(X : Colours hP), v, (Θ : X ⟶ (colourFunctor hQ hP R).obj z), hv, hΘ, hΘ'⟩ :=
    exists_isUniversalArrowTo hP hQ R hm hu
  have hc := isUniversalArrow_combine hP h hp hq
  have hs : selection (combine hP p q h) = selection v :=
    (selection_comp_colourHom _ f).symm.trans
      ((congrArg _ (hf.trans hΘ.symm)).trans (selection_comp_colourHom v Θ))
  let i : x ⊗ y ≅ X := descIso hc hv hs
  have hi : f = i.hom ≫ Θ := colourHom_ext hc ((hf.trans hΘ.symm).trans (fac_descIso_assoc ..).symm)
  rw [hi]
  exact (precomp_iff i.hom Θ).2 hΘ'

end Operators

variable {k : Type u} [Field k] [CharZero k] {Y Y' : Prestack k} {t : Y ⟶ Y'}
  {M K : sheafColours Y} {N : sheafColours Y'}
  {a : ((SSet.truncation 2).obj (valueTensor Y).total).HomotopyCategory}
  {p : a ⟶ ((valueColours Y).obj M).1} {q : a ⟶ ((valueColours Y).obj K).1}
  {h : Disjoint (selection p) (selection q)} {n : FinPtd.{u + 1}} {φ : n ⟶ FinPtd.of.{u + 1} 1}
  {m : a ⟶ (mapHo (pullValues t)).obj ((valueColours Y').obj N).1}

/-- **Operations from pairs that are universal for inverse images** give universal arrows. -/
theorem isUniversalArrowTo_of_operations (hp : IsUniversalArrow (valuePositions Y) p)
    (hq : IsUniversalArrow (valuePositions Y) q) (hm : (valuePositions Y).IsHomLift φ m)
    (hu : IsUniversalOver (valuePositions Y) (valuePositions Y') (mapHo (pullValues t)) φ (𝟙 _) m)
    {η : M ⊗ K ⟶ (colourPullback t).obj N}
    (hη : combine (isOperatorCategory_homotopyIndex (valueTensor Y)) p q h ≫
      (Functor.LaxMonoidal.μ (valueColours Y) M K ≫ (valueColours Y).map η).1 =
        m ≫ eqToHom (Functor.congr_obj (sheafValues_pull t) N).symm) :
    (colourPullback t).IsUniversalArrowTo η := by
  obtain ⟨θ, -, hθ⟩ := exists_strictColourSquare (isSymmetricMonoidalFunctor_pullback t)
    (isSymmetricMonoidalFunctor_toValues Y') (isSymmetricMonoidalFunctor_toValues Y)
    (isSymmetricMonoidalFunctor_pullValues t) (toValues_pullValues t)
  refine (map_equivalence_iff θ.symm η).1 ((precomp_iff (Functor.LaxMonoidal.μ _ M K) _).1
    (isUniversalArrowTo_of_combine _ (isOperatorCategory_homotopyIndex (valueTensor Y'))
      (ofSymMon (isSymmetricMonoidalFunctor_pullValues t)) (z := (valueColours Y').obj N)
      (h := h) hp hq hm hu ?_))
  obtain ⟨e, he⟩ := hθ N
  have he' : θ.inv.app N = eqToHom e.symm := by
    rw [← cancel_epi (θ.hom.app N), Iso.hom_inv_id_app, he, eqToHom_trans, eqToHom_refl]
  have h₁ : (θ.inv.app N).1 = eqToHom (Functor.congr_obj (sheafValues_pull t) N) :=
    (congrArg Subtype.val he').trans (eqToHom_map (Functor.Fiber.fiberInclusion
      (p := valuePositions Y) (S := FinPtd.of 1)) e.symm)
  have h₂ : ∀ {b c d e : ((SSet.truncation 2).obj (valueTensor Y).total).HomotopyCategory}
      (f : a ⟶ b) (g : b ⟶ c) (g' : c ⟶ d) (g'' : d ⟶ e), f ≫ g ≫ g' ≫ g'' =
        (f ≫ g ≫ g') ≫ g'' := fun _ _ _ _ => by simp only [Category.assoc]
  refine (h₂ _ _ _ _).trans ((congrArg₂ (· ≫ ·) hη h₁).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (m ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
    (Category.comp_id m)

end SatakeTheory.MainEquivalence

end
