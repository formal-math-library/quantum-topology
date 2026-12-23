import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.SmoothRelativeShift
import Canon.Lemmas.LanglandsSatake.Fibre.Constant
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.Proper.HolonomicOperations
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.DualityInvariance

/-!
# The inverse image of a module along a projection has constant direct image

For a cartesian square `q : V ⟶ Y`, `p : V ⟶ S` over the point with `S` of pure dimension and a
holonomic module `N` on `Y`, the inverse image `q^* N` is holonomic and its direct image along `p`
is constant, by base change.

## Main results

* `LanglandsSatake.constant_push_modulePullback`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {V Y S : SmoothVariety k}

include I in
/-- **The inverse image of a module along a projection has constant direct image.** -/
theorem constant_push_modulePullback (q : V ⟶ Y) (p : V ⟶ S)
    (h : IsPullback (toSchemeHom q) (toSchemeHom p) (toSchemeHom (toPoint Y))
      (toSchemeHom (toPoint S))) (d : ℕ) [SmoothOfRelativeDimension d S.obj.hom]
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
    (hN : haveI := Y.property.1; IsHolonomicDModule N) :
    haveI := V.property.1
    ∃ hK : IsHolonomicDModule ((modulePullback q.hom).obj N), constantObjects I.operations S
      ((I.operations.push p).obj ⟨(singleFunctor _ 0).obj ((modulePullback q.hom).obj N),
        holonomicComplexes_single _ hK⟩) := by
  have := V.property.1
  have := Y.property.1
  have := V.property.2.2
  have := Y.property.2.2
  have hd : SmoothOfRelativeDimension d (toSchemeHom (toPoint S)) :=
    ‹SmoothOfRelativeDimension d S.obj.hom›
  have : SmoothOfRelativeDimension d q.hom.left :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback h.flip hd
  have : Smooth q.hom.left := SmoothOfRelativeDimension.smooth d _
  have hK : IsHolonomicDModule ((modulePullback q.hom).obj N) :=
    isHolonomicDModule_transferPullback q.hom hN
  refine ⟨hK, ?_⟩
  let O := I.operations
  let N₀ : Hol.{w} Y := ⟨_, holonomicComplexes_single _ hN⟩
  let K₀ : Hol.{w} V := ⟨(singleFunctor _ 0).obj ((modulePullback q.hom).obj N),
    holonomicComplexes_single _ hK⟩
  obtain ⟨j⟩ := nonempty_derivedInverseImage_single_iso q.hom N
  let e : K₀⟦(d : ℤ)⟧ ≅ (O.pull q).obj N₀ := (holonomicComplexes V.obj).fullyFaithfulι.preimageIso
    (((holonomicComplexes V.obj).ι.commShiftIso (d : ℤ)).app K₀ ≪≫
      (shiftFunctor _ (d : ℤ)).mapIso j.symm ≪≫ ((shriekPullbackSmoothIso q.hom d).app _).symm)
  let e' : K₀ ≅ ((O.pull q).obj N₀)⟦-(d : ℤ)⟧ :=
    ((shiftFunctorCompIsoId _ (d : ℤ) (-(d : ℤ)) (add_neg_cancel _)).app K₀).symm ≪≫
      (shiftFunctor _ (-(d : ℤ))).mapIso e
  obtain ⟨W, ⟨c⟩⟩ := constant_push_of_product O q p h N₀
  exact ⟨W⟦-(d : ℤ)⟧, ⟨((O.pull (toPoint S)).commShiftIso (-(d : ℤ))).app W ≪≫
    (shiftFunctor _ (-(d : ℤ))).mapIso c ≪≫
      (((O.push p).commShiftIso (-(d : ℤ))).app _).symm ≪≫ (O.push p).mapIso e'.symm⟩⟩

end SatakePackage.LanglandsSatake

end
