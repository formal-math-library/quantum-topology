import Canon.Lemmas.SatakeTheory.Existence.AlgebraExchange
import Canon.Lemmas.SatakeTheory.Existence.ExteriorValues
import Canon.Lemmas.SatakeTheory.Existence.Strata.OfJoins

/-!
# Commutative algebras over one label extend to all tuples

An algebra over one label with split product and an exchange of two steps extends to a functor on
all tuples of colours, so that maps along which one input goes to each separate label are universal.

## Main results

* `SatakeTheory.StepAlgebra.isSplitExterior_separateFunctor`: the functor on separate tuples.
* `SatakeTheory.StepAlgebra.exists_isStratified`: the functor on all tuples.
-/

universe v v' v'' u u' u'' w

open CategoryTheory Limits Functor InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory.StepAlgebra

variable {𝒳 : Type u''} [Category.{v''} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} {A : StepAlgebra P}
  (hP : HasTuples P)
  (hA : ∀ {p : ℕ} (i : Fin p), P.IsStronglyCocartesian (singleStep i) (A.member i))
  (hm : IsSplitOver P convolvePair A.mul)

include hP hA hm

/-- The functor of an algebra with split product on separate tuples. -/
theorem isSplitExterior_separateFunctor {S : SeparateTuple.{w} → 𝒳}
    (s : ∀ X : SeparateTuple.{w}, A.tuple (labelCount X.obj) ⟶ S X)
    [hs : ∀ X, P.IsStronglyCocartesian (joinLabels X.obj) (s X)] :
    IsSplitExterior P (A.separateFunctor s) where
  toIsExteriorFunctor := A.isExteriorFunctor_separateFunctor s hP.hasMembers hP.hasImages hA
  isStronglyCocartesian_of_existsUnique f hf :=
    A.isStronglyCocartesian_separateFunctor_map s hP.hasMembers hP.hasImages hA f
      fun c hc j => hf ⟨⟨c, hc⟩, j⟩
  isSplitOver_map f := isSplitOver_separateFunctor_map hP hA hm s f

variable {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {h : HasColourStrata T}

/-- **A commutative algebra over one label extends to all tuples.** -/
theorem exists_isStratified (E : A.Exchange) (M : h.stratification.Realisation P)
    {𝒥 𝒩 : ∀ X, ObjectProperty (𝒯 X)} (hr : h.stratification.IsRigid 𝒥 𝒩)
    (h𝒥 : ∀ X, M.stepImages A.tuple X ≤ 𝒥 X)
    (h𝒩 : ∀ {X : FactorisationOperad.{w}} {N : 𝒯 X}, (∀ {U : FactorisationOperad.{w}} (r : X ⟶ U),
      IsUnaryMap r → (∃ c, IsSeparateAt U c) → M.stepImages A.tuple U ((T r).obj N)) → 𝒩 X N) :
    ∃ (F : FactorisationOperad.{w} ⥤ 𝒳) (t : ∀ p, A.tuple p ≅ F.obj (steps p)),
      (∀ p, P.IsHomLift (𝟙 (steps p)) (t p).hom) ∧ (∀ {p q : ℕ} (g : steps p ⟶ steps q),
        (t p).hom ≫ F.map g = A.map g ≫ (t q).hom) ∧ M.IsStratified 𝒩 F := by
  choose S s hs using fun X : SeparateTuple.{w} =>
    hP.hasImages (joinLabels X.obj) (A.tuple (labelCount X.obj)) (A.obj_tuple _)
  obtain ⟨t, ht, hn⟩ := exists_tuple_iso s
  obtain ⟨E⟩ := E.nonempty_pairExchange s
  obtain ⟨F, θ, hθ, hF⟩ := M.exists_isStratified hr
    (fun X _ hB => h𝒥 X _ (Stratification.Realisation.stepImages_of_iso t ht hB)) hP.hasImages
    (fun hN => h𝒩 fun r hr hU => Stratification.Realisation.stepImages_of_iso t ht (hN r hr hU))
    E hP.hasMembers (isSplitExterior_separateFunctor hP hA hm s)
  refine ⟨F, fun p => t p ≪≫ θ.app (separateSteps p), fun p =>
    isHomLift_comp_id (ht p) (hθ (separateSteps p)), fun {p q} g => ?_, hF⟩
  have hg := θ.hom.naturality (ObjectProperty.homMk (X := separateSteps p) (Y := separateSteps q) g)
  exact (Category.assoc _ _ _).trans ((congrArg _ hg.symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (hn g)).trans (Category.assoc _ _ _))))

end SatakeTheory.StepAlgebra
