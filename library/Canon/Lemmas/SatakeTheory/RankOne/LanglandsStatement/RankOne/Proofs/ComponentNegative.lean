import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.LanglandsStatement.RankOne.Transform
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects
import Canon.Lemmas.SatakeTheory.RankOne.IntegralTransform.Proofs.CofreeOrthogonal

/-!
# No maps downwards between objects over the shifts of a skyscraper

On one component of the Fourier transform in rank one the right side is comonadic over the sheaves
on `U` and its comonad is split by the shift by minus one.  A skyscraper maps to none of its
negative shifts, so an object over a shift of a skyscraper has only zero maps to objects over lower
shifts of it.

## Main results

* `LanglandsStatement.RankOne.eq_zero_of_skyscraper_shifts`: the input on negative maps of
  `LanglandsStatement.RankOne.exists_comonad_points`.
-/

universe v u

open CategoryTheory CategoryTheory.Limits SSet Simplicial DerivedGeometry DerivedGeometry.Prestack
  InfinityCat SatakeTheory.RankOne.InfinityCat InfinityFoundations
open SSet.Truncated.HomotopyCategory (mk)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

attribute [local instance] DivisionRing.toRatAlgebra InfinityCat.TwoCells.homCategoryQCat

variable {k : Type u} [Field k] [CharZero k] {U : Prestack k}

/-- **No maps downwards over a skyscraper.**  For a comonadic functor to a category equivalent to
the sheaves on `U`, with comonad split by the shift by minus one, objects over a shift of a
skyscraper have only zero maps to objects over lower shifts of it, when the skyscraper maps to
none of its negative shifts. -/
theorem eq_zero_of_skyscraper_shifts {C E : SSet.QCat.{u + 1}} {f' : E ⟶ C} {g' : C ⟶ E}
    (adj₂ : Bicategory.Adjunction f' g') (hcons : IsConservative f'.hom)
    (htot : ∀ V : CosimplicialObjectIn E.obj, IsFSplit f'.hom V →
      HasPreservedTotalization f'.hom V)
    (hE : IsStableCategory E.obj)
    [Preadditive ((truncation 2).obj C.obj).HomotopyCategory]
    [HasShift ((truncation 2).obj C.obj).HomotopyCategory ℤ]
    [∀ n : ℤ, (shiftFunctor ((truncation 2).obj C.obj).HomotopyCategory n).Additive]
    [Preadditive ((truncation 2).obj E.obj).HomotopyCategory]
    (hsusp : ∀ n w, InfinityCat.IsSuspension E.obj n w →
      Nonempty (((InfinityCat.HoCat.functor f').obj (mk n))⟦(1 : ℤ)⟧ ≅
        (InfinityCat.HoCat.functor f').obj (mk w)))
    {M' : ((truncation 2).obj C.obj).HomotopyCategory ⥤
      ((truncation 2).obj C.obj).HomotopyCategory}
    (hM' : ∀ y, Nonempty (M'.obj y ≅ y⟦(-1 : ℤ)⟧))
    {ι' : M' ⟶ TwoCells.toHo.obj (g' ≫ f')}
    (w' : ∀ y, ι'.app y ≫ (TwoCells.toHo.map adj₂.counit).app y = 0)
    (hs' : ∀ y, Nonempty (ShortComplex.mk _ _ (w' y)).Splitting)
    (T : hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤ ((truncation 2).obj C.obj).HomotopyCategory)
    [T.IsEquivalence]
    (hT : ∀ (n : ℤ) (x z : (QCoh U : SSet.{u + 1}) _⦋0⦌), IsShift (QCoh U : SSet.{u + 1}) n x z →
      Nonempty ((T.obj (hoObj x))⟦n⟧ ≅ T.obj (hoObj z)))
    (hnegative : ∀ σ s, IsSkyscraper σ s → ∀ n : ℤ, n < 0 →
      ∀ y : (QCoh U : SSet.{u + 1}) _⦋0⦌, IsShift (QCoh U : SSet.{u + 1}) n s y →
        Subsingleton (hoObj s ⟶ hoObj y))
    {σ : Prestack.point k ⟶ U} {s : (QCoh U : SSet.{u + 1}) _⦋0⦌} (hs : IsSkyscraper σ s)
    (a b : ((truncation 2).obj E.obj).HomotopyCategory) (i i' : ℤ) (hii : i' < i)
    (ha : Nonempty ((InfinityCat.HoCat.functor f').obj a ≅ (T.obj (hoObj s))⟦i⟧))
    (hb : Nonempty ((InfinityCat.HoCat.functor f').obj b ≅ (T.obj (hoObj s))⟦i'⟧))
    (φ : a ⟶ b) : φ = 0 := by
  have hU := isStableCategory_qcoh U
  have := hU.quasicategory
  let := suspensionHasShift hU
  refine (TwoCells.subsingleton_hom_of_comonadic adj₂ hcons htot hE hsusp hM' w' hs'
    (T.obj (hoObj s)) (fun j hj θ => ?_) a b hii ha hb).elim _ _
  obtain ⟨y, hy⟩ := Truncated.HomotopyCategory.mk_surjective
    ((shiftFunctor (hoFunctor.obj (QCoh U : SSet.{u + 1})) j).obj (hoObj s))
  have hsh : IsShift (QCoh U : SSet.{u + 1}) j s y :=
    (isShift_iff (suspensionShiftIso hU) hU j s y).2 ⟨eqToIso hy.symm⟩
  obtain ⟨e⟩ := hT j s y hsh
  have := hnegative σ s hs j hj y hsh
  have h' : Subsingleton (T.obj (hoObj s) ⟶ T.obj (hoObj y)) := by
    refine ⟨fun p q => ?_⟩
    obtain ⟨p', rfl⟩ := T.map_surjective p
    obtain ⟨q', rfl⟩ := T.map_surjective q
    exact congrArg T.map (Subsingleton.elim p' q')
  exact (cancel_mono e.hom).1 (h'.elim _ _)

end SatakeTheory.RankOne.LanglandsStatement.RankOne

end
