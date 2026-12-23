import Canon.Lemmas.MainEquivalence.Atlas.CorepresentingArrows
import Canon.Lemmas.MainEquivalence.Atlas.Proofs.NaturalCohomology
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ImageComplexes
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ShiftedExponentials

/-!
# Objects that see a coefficient

If maps from an object to half-twisted crystals are, naturally, the homology of their coefficient at
a smooth point, then they are maps, at this point, from the dual of the exponential.

## Main results

* `SatakeTheory.MainEquivalence.exists_exactPairing_shiftedExponential`: the dual of the exponential.
* `SatakeTheory.MainEquivalence.exists_arrow_of_coefficient`: objects that see a coefficient.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial LanglandsSpectral LanglandsStatement
open DerivedGeometry (ClassicalPrestack Prestack differentialOperators)
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open MainEquivalence SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {e : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)

include he

/-- **The exponential in a degree has a dual**, and maps from the complex of the dual are the
homology of the twist by the function in this degree. -/
theorem exists_exactPairing_shiftedExponential {A : CommAlgCat.{u} k} [Algebra.Smooth k A] (ψ : A)
    (n : ℤ) : ∃ (E : sheafColours (affineBase A).deRham)
      (_ : ExactPairing (shiftedExponential e ψ n) E)
      (u : (DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k k)) n).obj
        ((directImage (Algebra.ofId k A)).obj ((exponentialTwist ψ).obj ((spectrumComplex A).obj
          E)))), ∀ K, Function.Bijective fun f : (spectrumComplex A).obj E ⟶ K =>
            (DerivedCategory.homologyFunctor _ n).map
              ((directImage (Algebra.ofId k A)).map ((exponentialTwist ψ).map f)) u := by
  let C := spectrumComplex A
  let S := shiftedExponential e ψ n
  obtain ⟨t⟩ : Nonempty (tensorLeft S ⋙ C ≅ C ⋙ exponentialTwist ψ ⋙ shiftFunctor _ n) :=
    nonempty_tensorLeft_shiftedExponential_iso ψ n he
  have : (tensorLeft S ⋙ C).IsEquivalence := Functor.isEquivalence_of_iso t.symm
  have : (tensorLeft S).IsEquivalence := Functor.isEquivalence_of_comp_right _ C
  let E := (tensorLeft S).objPreimage (𝟙_ _)
  let i : S ⊗ E ≅ 𝟙_ _ := (tensorLeft S).objObjPreimageIso (𝟙_ _)
  have := isEquivalence_toSheafColours (affineBase A).deRham
  obtain ⟨o⟩ := nonempty_chartComplex_structureSheaf_iso (basePoint A)
  let τ := toSheafColours (affineBase A).deRham
  obtain ⟨o'⟩ : Nonempty (τ.obj (unitObject _) ≅ 𝟙_ _) :=
    InfinityCat.Operators.nonempty_objColour_iso_unit (C := sheafTensor (affineBase A).deRham)
      ((Prestack.isUnitVertex_structureSheaf _).isUnitObject (sheafTensor _).isSymmetricMonoidal)
  let o₂ := (chartComplex (basePoint A)).mapIso (τ.asEquivalence.unitIso.symm.app (unitObject _))
  exact ⟨E, (ExactPairing.exists_of_tensorIso i.symm (β_ E S ≪≫ i)).choose,
    exists_bijective_directImage (A := A) ψ
      (((exponentialTwist (k := k) ψ).commShiftIso n).app (C.obj E) ≪≫ (t.app E).symm ≪≫
        C.mapIso (i ≪≫ o'.symm) ≪≫ o₂ ≪≫ o)⟩

/-- **Objects that see a coefficient**: if maps from `y` to half-twisted crystals are the homology
of their coefficient at a smooth point, they are maps, at this point, from the dual of the
exponential. -/
theorem exists_arrow_of_coefficient {W : ClassicalPrestack k} {L : StackLine W}
    {c : (squareRootGerbe L).obj} [Algebra.Smooth k ((squareRootGerbe L).p.obj c)]
    {y : StableHomotopy (isStableCategory_halfTwisted L)} (ψ : (squareRootGerbe L).p.obj c) {n : ℤ}
    (θ : ∀ N, (y ⟶ N) ≃ (DerivedCategory.homologyFunctor
      (ModuleCat.{u} (differentialOperators k k)) n).obj
        ((coefficient c (Algebra.ofId k _) ψ).obj ((ofHalfTwisted L).obj N)))
    (hθ : ∀ {N N'} (f : N ⟶ N') (x : y ⟶ N), θ N' (x ≫ f) = (DerivedCategory.homologyFunctor
      (ModuleCat.{u} (differentialOperators k k)) n).map
        ((coefficient c (Algebra.ofId k _) ψ).map ((ofHalfTwisted L).map f)) (θ N x)) :
    ∃ (E : sheafColours (affineBase ((squareRootGerbe L).p.obj c)).deRham)
      (_ : ExactPairing (shiftedExponential e ψ n) E)
      (w : E ⟶ (colourPullback (deRhamMap (pointsTo (Z := squareRootGerbe L) c))).obj
        ((toSheafColours _).obj ((ofHalfTwisted L).obj y))),
      ∀ N : StableHomotopy (isStableCategory_halfTwisted L), Function.Bijective
        fun φ : (toSheafColours _).obj ((ofHalfTwisted L).obj y) ⟶
            (toSheafColours _).obj ((ofHalfTwisted L).obj N) =>
          w ≫ (colourPullback (deRhamMap (pointsTo (Z := squareRootGerbe L) c))).map φ := by
  let A := (squareRootGerbe L).p.obj c
  obtain ⟨E, p, u, hu⟩ := exists_exactPairing_shiftedExponential he (A := A) ψ n
  obtain ⟨w, hw⟩ := exists_bijective_comp_map (F := ofHalfTwisted L ⋙ chartComplex c)
    (V := exponentialTwist ψ ⋙ directImage (Algebra.ofId k A) ⋙
      DerivedCategory.homologyFunctor _ n) θ hθ (u := u) hu
  obtain ⟨i⟩ := nonempty_colourPullback_colourComplex_iso (pointsTo c) (x := basePoint A)
    (pointLiftHom c (basePoint A)) (φ := 𝟙 A)
    (hφ := ((squareRootGerbe L).exists_lift c (𝟙 A)).choose_spec.choose_spec)
  obtain ⟨i'⟩ := (isInverseImageAlong_derivedPullback (AlgHom.id k A)).nonempty_id_iso
  let σ : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham) ⥤
      sheafColours (squareRootGerbe L).deRham := toSheafColours _
  have : σ.IsEquivalence := isEquivalence_toSheafColours _
  let j : σ ⋙ colourPullback (deRhamMap (pointsTo c)) ⋙ spectrumComplex A ≅ chartComplex c :=
    Functor.isoWhiskerLeft σ (i ≪≫ Functor.isoWhiskerLeft (colourComplex c) i') ≪≫
      Functor.isoWhiskerRight σ.asEquivalence.unitIso.symm (chartComplex c)
  have : (ofHalfTwisted L ⋙ σ).Full := Functor.Full.comp _ _
  have : (ofHalfTwisted L ⋙ σ).Faithful := Functor.Faithful.comp _ _
  exact ⟨E, p, exists_bijective_comp_map_of_fullyFaithful (K := ofHalfTwisted L ⋙ σ)
    (P := colourPullback (deRhamMap (pointsTo c))) (T := spectrumComplex A)
      (Functor.isoWhiskerLeft (ofHalfTwisted L) j) hw⟩

end SatakeTheory.MainEquivalence

end
