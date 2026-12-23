import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftDeltaJets
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TargetInjective

/-!
# The inputs of a cut along a smooth map

For `f` smooth of relative dimension `d` the shift of `f^!` by `-2d` is left adjoint to `f_*` on
holonomic complexes, and the functions of a variety smooth over the point are inverse images from
the point. These are the hypotheses of the universal class of a cut.

## Main results

* `LanglandsSatake.nonempty_shift_pull_adjunction_push`
* `LanglandsSatake.nonempty_shift_pull_toPoint_adjunction_push`
* `LanglandsSatake.exists_structureModule_iso_pull_pull`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {T S : SmoothVariety k}

include I in
/-- Along a smooth map of relative dimension `d`, `f^![-2d]` is left adjoint to `f_*` on holonomic
complexes. -/
theorem nonempty_shift_pull_adjunction_push (f : T ⟶ S) (d : ℕ)
    [SmoothOfRelativeDimension d f.hom.left] :
    Nonempty (I.operations.pull f ⋙ shiftFunctor (Hol.{w} T) (-(2 * d : ℤ)) ⊣
      I.operations.push f) := by
  have := T.property.1
  have := S.property.1
  obtain ⟨e⟩ := nonempty_holStar_iso_derivedInverseImage I f d
  let j := (holonomicComplexes T.obj).ι
  let i : P.holPull f ⋙ shiftFunctor (Hol.{w} T) (-(2 * d : ℤ)) ⋙ j ≅ P.holStar f ⋙ j :=
    Functor.isoWhiskerLeft (P.holPull f) (j.commShiftIso (-(2 * d : ℤ))) ≪≫
    Functor.isoWhiskerRight (ObjectProperty.liftCompιIso (holonomicComplexes T.obj)
      ((holonomicComplexes S.obj).ι ⋙ shriekPullback f.hom) (fun N => P.pull f _ N.property) ≪≫
      Functor.isoWhiskerLeft _ (shriekPullbackSmoothIso f.hom d))
      (shiftFunctor _ (-(2 * d : ℤ))) ≪≫
    Functor.isoWhiskerLeft (holonomicComplexes S.obj).ι
      (Functor.isoWhiskerLeft (derivedInverseImage f.hom)
        (shiftFunctorAdd' _ (d : ℤ) (-(2 * d : ℤ)) (-(d : ℤ)) (by ring)).symm) ≪≫ e.symm
  exact ⟨(I.nonempty_adjunctions f).2.some.ofNatIsoLeft
    ((((holonomicComplexes T.obj).fullyFaithfulι.whiskeringRight _).preimageIso
      (X := P.holPull f ⋙ shiftFunctor (Hol.{w} T) (-(2 * d : ℤ))) (Y := P.holStar f) i).symm)⟩

omit [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The map to the point of a variety is smooth of the dimension of the variety. -/
theorem smoothOfRelativeDimension_toPoint (S : SmoothVariety k) (n : ℕ)
    [SmoothOfRelativeDimension n S.obj.hom] :
    SmoothOfRelativeDimension n (toPoint S).hom.left := by
  have : (toPoint S).hom.left = S.obj.hom :=
    (Category.comp_id _).symm.trans (Over.w (toPoint S).hom)
  exact this ▸ ‹SmoothOfRelativeDimension n S.obj.hom›

include I in
/-- For a variety smooth of dimension `n`, the inverse image from the point shifted by `-2n` is
left adjoint to the direct image to the point. -/
theorem nonempty_shift_pull_toPoint_adjunction_push (S : SmoothVariety k) (n : ℕ)
    [SmoothOfRelativeDimension n S.obj.hom] :
    Nonempty (I.operations.pull (toPoint S) ⋙ shiftFunctor (Hol.{w} S) (-(2 * n : ℤ)) ⊣
      I.operations.push (toPoint S)) :=
  have := smoothOfRelativeDimension_toPoint S n
  nonempty_shift_pull_adjunction_push I _ n

include I in
/-- The functions of a variety smooth of dimension `n` are the inverse image through `π` of a
complex on the point, shifted by `a`. -/
theorem exists_structureModule_iso_pull_pull (π : T ⟶ S) (n : ℕ)
    [SmoothOfRelativeDimension n T.obj.hom] (a : ℤ) :
    ∃ W : Hol.{w} (point (k := k)), Nonempty
      ((⟨(singleFunctor _ 0).obj (structureModule T.obj),
          holonomicComplexes_single _ isHolonomicDModule_structureModule⟩ : Hol.{w} T) ≅
        ((I.operations.pull π).obj ((I.operations.pull (toPoint S)).obj W))⟦a⟧) := by
  have := T.property.1
  have := T.property.2.2
  have := smoothOfRelativeDimension_toPoint T n
  have : Smooth (toPoint T).hom.left := SmoothOfRelativeDimension.smooth n _
  obtain ⟨e⟩ := nonempty_shriekPullback_structureModule_iso (toPoint T).hom n
  let O : Hol.{w} T := ⟨_, holonomicComplexes_single _ isHolonomicDModule_structureModule⟩
  let j := (holonomicComplexes T.obj).ι
  have i : (I.operations.pull (toPoint T)).obj holUnit ≅ O⟦(n : ℤ)⟧ :=
    j.preimageIso (e ≪≫ ((j.commShiftIso (n : ℤ)).app O).symm)
  refine ⟨holUnit⟦-(a + n)⟧, ⟨?_⟩⟩
  exact (shiftFunctorCompIsoId (Hol.{w} T) (n : ℤ) (-n) (add_neg_cancel _)).symm.app O ≪≫
    (shiftFunctor (Hol.{w} T) (-(n : ℤ))).mapIso i.symm ≪≫
    (shiftFunctorAdd' (Hol.{w} T) (-(a + n)) a (-(n : ℤ)) (by ring)).app _ ≪≫
    (shiftFunctor (Hol.{w} T) a).mapIso
      ((((I.operations.pull (toPoint T)).commShiftIso (-(a + n))).app holUnit).symm ≪≫
        (eqToIso (congrArg I.operations.pull (hom_ext_point (toPoint T) (π ≫ toPoint S))) ≪≫
          (I.operations.pullComp π (toPoint S)).some.symm).app _)

end SatakePackage.LanglandsSatake

end
