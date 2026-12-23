import Canon.Lemmas.MainEquivalence.Families.Proofs.ColourKernels
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.SelectedValues

/-!
# Classes of tuples of values

A tuple of values in one position is isomorphic to one value.  On a prestack with the same points
its class is that of this value.

## Main definitions

* `SatakeTheory.MainEquivalence.IsClassOf`: the class of a tuple in one position.

## Main results

* `SatakeTheory.MainEquivalence.exists_isClassOf`, `SatakeTheory.MainEquivalence.IsClassOf.unique`: the
  class exists and is unique.
* `SatakeTheory.MainEquivalence.toSkeleton_eq_mul`: tensor products of two parts of a tuple.
* `SatakeTheory.MainEquivalence.IsClassOf.toSkeleton_eq`: their classes.
-/

universe u

open CategoryTheory DerivedGeometry InfinityCat InfinityCat.Operators LanglandsSpectral
  MonoidalCategory SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses pullbackClass)
open InfinityCat.SegalFibration (mapHo)
open SatakeTheory.Tori (pullbackClass_deRhamMap_comp pullbackClass_eq_of_natTrans)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Isomorphisms of pointed sets forget nothing. -/
theorem comp_apply_eq_none_iff {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c) [IsIso g]
    (k : Fin a.card) : (f ≫ g) k = none ↔ f k = none := by
  refine ⟨fun h => ?_, fun h => (congrArg (Option.bind · g) h)⟩
  rcases hk : f k with _ | i
  · rfl
  · have hi : g i = none := (congrArg (Option.bind · g) hk).symm.trans h
    exact nomatch (congrArg (Option.bind · (inv g)) hi).symm.trans (congrFun (IsIso.hom_inv_id g) i)

variable {k : Type u} [Field k] [CharZero k] {P Q U V : ClassicalPrestack k}
  {Φ : P.toBasedCategory ⥤ᵇ U.toBasedCategory} {Ψ : Q.toBasedCategory ⥤ᵇ V.toBasedCategory}

/-- The only isomorphism of the pointed set with one point. -/
theorem isHomLift_id_of_iso {E : Type*} [Category* E] {F : E ⥤ FinPtd.{u}} {a b : E} (i : a ≅ b)
    (ha : F.obj a = FinPtd.of 1) (hb : F.obj b = FinPtd.of 1) :
    F.IsHomLift (𝟙 (FinPtd.of.{u} 1)) i.hom := by
  refine IsHomLift.of_fac' _ _ _ ha hb ?_
  have key : ∀ {m n : FinPtd.{u}} (hm : m = FinPtd.of 1) (hn : n = FinPtd.of 1) (g : m ≅ n),
      g.hom = eqToHom hm ≫ 𝟙 (FinPtd.of.{u} 1) ≫ eqToHom hn.symm := by
    rintro _ _ rfl rfl g
    rw [eqToHom_refl, Category.id_comp, Category.id_comp]
    exact FinPtd.eq_id_of_comp_eq_id g.hom_inv_id
  exact key ha hb (F.mapIso i)

variable (Φ) in
/-- **The class of a tuple of values in one position**, on a prestack to which the points go. -/
def IsClassOf (x : ((SSet.truncation 2).obj (valueTensor P.deRham).total).HomotopyCategory)
    (f : SheafClasses U.deRham) : Prop :=
  ∃ N : sheafColours P.deRham, Nonempty (x ≅ ((valueColours P.deRham).obj N).1) ∧
    toSkeleton N = pullbackClass (deRhamMap Φ) f

variable {x y : ((SSet.truncation 2).obj (valueTensor P.deRham).total).HomotopyCategory}
  {z : ((SSet.truncation 2).obj (valueTensor Q.deRham).total).HomotopyCategory}
  {f f' : SheafClasses U.deRham} {g : SheafClasses V.deRham}

/-- **Tuples in one position have a class.** -/
theorem exists_isClassOf (hΦ : IsPointEquivalence Φ)
    (hx : (valuePositions P.deRham).obj x = FinPtd.of 1) : ∃ f, IsClassOf Φ x f := by
  let i := (valueColours P.deRham).objObjPreimageIso ⟨x, hx⟩
  obtain ⟨f, hf⟩ := (bijective_pullbackClass hΦ.isPointwiseEquivalence).2
    (toSkeleton ((valueColours P.deRham).objPreimage ⟨x, hx⟩))
  exact ⟨f, _, ⟨Functor.Fiber.fiberInclusion.mapIso i.symm⟩, hf.symm⟩

namespace IsClassOf

/-- Isomorphic tuples have the same class. -/
theorem of_iso (h : IsClassOf Φ x f) (i : y ≅ x) : IsClassOf Φ y f :=
  let ⟨N, ⟨j⟩, hN⟩ := h
  ⟨N, ⟨i ≪≫ j⟩, hN⟩

/-- **Classes are unique.** -/
theorem unique (hΦ : IsPointEquivalence Φ) (h : IsClassOf Φ x f) (h' : IsClassOf Φ x f') :
    f = f' := by
  obtain ⟨N, ⟨i⟩, hN⟩ := h
  obtain ⟨N', ⟨i'⟩, hN'⟩ := h'
  obtain ⟨j⟩ := nonempty_iso_of_valueColours (i.symm ≪≫ i') (isHomLift_id_of_iso _
    ((valueColours P.deRham).obj N).2 ((valueColours P.deRham).obj N').2)
  exact (bijective_pullbackClass hΦ.isPointwiseEquivalence).1
    (hN.symm.trans ((toSkeleton_eq_toSkeleton_iff.2 ⟨j⟩).trans hN'))

/-- **Inverse images** of tuples have the inverse images of their classes. -/
theorem pull {b : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    {t : U.toBasedCategory ⥤ᵇ V.toBasedCategory} (h : IsClassOf Ψ z g)
    (α : Φ.comp t ⟶ b.comp Ψ) :
    IsClassOf Φ ((mapHo (pullValues (deRhamMap b))).obj z) (pullbackClass (deRhamMap t) g) := by
  obtain ⟨N, ⟨j⟩, hN⟩ := h
  refine ⟨(colourPullback (deRhamMap b)).obj N, ⟨(mapHo (pullValues (deRhamMap b))).mapIso j ≪≫
    eqToIso (Functor.congr_obj (sheafValues_pull (deRhamMap b)) N).symm⟩, ?_⟩
  rw [Tori.toSkeleton_colourPullback, hN, ← pullbackClass_deRhamMap_comp,
    ← pullbackClass_deRhamMap_comp]
  exact (DFunLike.congr_fun (pullbackClass_eq_of_natTrans α) g).symm

end IsClassOf

/-- **The tensor product of a tuple** is that of two parts of it. -/
theorem toSkeleton_eq_mul {M N N' : sheafColours P.deRham}
    {m : x ⟶ ((valueColours P.deRham).obj M).1} {n : x ⟶ ((valueColours P.deRham).obj N).1}
    {n' : x ⟶ ((valueColours P.deRham).obj N').1} (hm : IsUniversalArrow (valuePositions _) m)
    (hn : IsUniversalArrow (valuePositions _) n) (hn' : IsUniversalArrow (valuePositions _) n')
    (hd : Operators.Disjoint (selection n) (selection n'))
    (h : selection m = union (selection n) (selection n')) :
    toSkeleton M = toSkeleton N * toSkeleton N' := by
  let T := valueColours P.deRham
  have hP := isOperatorCategory_homotopyIndex (valueTensor P.deRham)
  let j : T.obj M ≅ T.obj N ⊗ T.obj N' := descIso hm (isUniversalArrow_combine hP hd hn hn')
    (h.trans (selection_combine hP n n' hd).symm)
  exact (toSkeleton_eq_toSkeleton_iff.2 ⟨T.preimageIso (j ≪≫ Functor.Monoidal.μIso T N N')⟩).trans
    (Skeleton.toSkeleton_tensorObj N N')

/-- **The tensor product of a tuple** has the product of the classes of two complementary parts. -/
theorem IsClassOf.toSkeleton_eq {c d e e' : FinPtd.{u + 1}} {φ : c ⟶ d} {ψ : c ⟶ e} {ψ' : c ⟶ e'}
    {y' : ((SSet.truncation 2).obj (valueTensor P.deRham).total).HomotopyCategory}
    (hf : IsClassOf Φ y f) (hf' : IsClassOf Φ y' f') {r : x ⟶ y} {r' : x ⟶ y'}
    (hr : (valuePositions P.deRham).IsStronglyCocartesian ψ r)
    (hr' : (valuePositions P.deRham).IsStronglyCocartesian ψ' r') {M : sheafColours P.deRham}
    {m : x ⟶ ((valueColours P.deRham).obj M).1} (hm : IsUniversalArrow (valuePositions _) m)
    (hm' : (valuePositions P.deRham).IsHomLift φ m) (hφ : ∀ k, φ k ≠ none)
    (h : ∀ k, ψ k = none ↔ ψ' k ≠ none) :
    toSkeleton M = pullbackClass (deRhamMap Φ) (f * f') := by
  obtain ⟨N, ⟨j⟩, hN⟩ := hf
  obtain ⟨N', ⟨j'⟩, hN'⟩ := hf'
  have key {z : ((SSet.truncation 2).obj (valueTensor P.deRham).total).HomotopyCategory}
      {K : sheafColours P.deRham} {g : x ⟶ z} (i : z ≅ ((valueColours P.deRham).obj K).1)
      {b : FinPtd.{u + 1}} {α : c ⟶ b} (hg : (valuePositions P.deRham).IsHomLift α g) (k) :
      selection (g ≫ i.hom) k = none ↔
        α (Fin.cast (congrArg FinPtd.card (IsHomLift.domain_eq _ α g)) k) = none := by
    obtain rfl := IsHomLift.domain_eq (valuePositions P.deRham) α g
    obtain rfl := IsHomLift.codomain_eq (valuePositions P.deRham) α g
    have e : α = (valuePositions P.deRham).map g := by
      simpa using IsHomLift.fac (valuePositions P.deRham) α g
    subst e
    have e' : selection (g ≫ i.hom) = (valuePositions P.deRham).map g ≫
        (valuePositions P.deRham).map i.hom ≫ eqToHom ((valueColours P.deRham).obj K).2 := by
      simp [selection]
    rw [e']
    exact comp_apply_eq_none_iff _ _ k
  have hn := (isUniversalArrow_of_isStronglyCocartesian hr).comp (isUniversalArrow_of_isIso j.hom)
  have hn' := (isUniversalArrow_of_isStronglyCocartesian hr').comp
    (isUniversalArrow_of_isIso j'.hom)
  rw [map_mul, ← hN, ← hN']
  have h₁ := key j hr.toIsHomLift
  have h₂ := key j' hr'.toIsHomLift
  have h₀ (k) : selection m k ≠ none := by
    have h := (not_congr (key (Iso.refl _) hm' k)).2 (hφ _)
    rwa [Iso.refl_hom, Category.comp_id] at h
  refine toSkeleton_eq_mul hm hn hn' (fun k => ?_) (funext fun k => ?_)
  · rw [h₁, h₂, h]
    exact (em _).symm
  · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (h₀ k)
    have h' : union (selection (r ≫ j.hom)) (selection (r' ≫ j'.hom)) k ≠ none := fun e => by
      obtain ⟨e₁, e₂⟩ := Option.or_eq_none_iff.1 e
      exact (h _).1 ((h₁ k).1 e₁) ((h₂ k).1 e₂)
    obtain ⟨i', hi'⟩ := Option.ne_none_iff_exists'.1 h'
    rw [hi, hi', Subsingleton.elim (α := Fin 1) i i']

end SatakeTheory.MainEquivalence

end
