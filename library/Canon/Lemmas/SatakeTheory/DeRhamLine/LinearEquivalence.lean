import Canon.Lemmas.SatakeTheory.DeRhamLine.ActionConstants
import Canon.Lemmas.SatakeTheory.DeRhamLine.ConstantSheaves
import Canon.Lemmas.SatakeTheory.DeRhamLine.LineResolution
import Canon.Lemmas.SatakeTheory.DeRhamLine.ResolutionLocalisation
import Canon.Lemmas.SatakeTheory.DeRhamLine.ResolvedSheaves
import Canon.SatakeTheory.GroundLinear

/-!
# The equivalence of Weyl modules with D-modules on the line is linear

Complexes of vector spaces act on complexes of Weyl modules and on D-modules on the line.  The
modules with connection that resolve the complexes of Weyl modules respect both actions.

## Main results

* `SatakeTheory.DeRhamLine.isGroundLinear_of_connections`.
-/

noncomputable section

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry DerivedGeometry.DeRhamLine
  DerivedGeometry.Prestack CobordismGeneral.Localisation

namespace SatakeTheory.DeRhamLine

variable {k : Type u} [Field k] [CharZero k]

/-- The functor from complexes with an action of the Weyl algebra to connections on the line. -/
abbrev actionConnections (k : Type u) [Field k] :
    ActionTuple k (WeylAlgebra k (Fin 1)) ⥤ ConnectionTuples (lineDerivation k) :=
  ActionTuple.resolution isCoordinate_lineCoordinate (WeylAlgebra.D_mul_X_self_eq 0)

/-- **The equivalence of Weyl modules with D-modules on the line is linear** over the ground
field. -/
theorem isGroundLinear_of_connections
    {q₀ : Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))) ⟶
      deRham (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))}
    (hq₀ : InfinityCat.IsEquivalence (pullback q₀ ≫
      evaluation (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))
        (Spec.dgIdentityPoint (algebraVertex (groundSemifree k)))))
    {V : nerve (SemifreeOperators (groundAlgebra k)) ⟶
      DModTensor (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))}
    (hV : AreNaturallyEquivalentOver (modProj _)
      (V ≫ pullback q₀ ≫ evaluation (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))
        (Spec.dgIdentityPoint (algebraVertex (groundSemifree k))))
      (constantForms (groundSemifree k)))
    {Λ : nerve (ConnectionTuples (lineDerivation k)) ⟶ DModTensor (linePrestack k)}
    (hΛq : Λ ≫ qcohProj (deRham (linePrestack k)) = ConnectionTuples.toNFin (lineDerivation k))
    (hΛ : InfinityCat.IsLocalization Λ (ConnectionTuples.quasiIsos (lineDerivation k)))
    {π : linePrestack k ⟶ Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))}
    (hVπ : AreNaturallyEquivalentOver (qcohProj (deRham (linePrestack k)))
      (nerveMap (constantConnections (lineDerivation k)) ≫ Λ) (V ≫ dmodPullback π))
    {L : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶ DMod (linePrestack k)}
    (hL : InfinityCat.IsLocalization L {e | QuasiIso (show ComposableArrows
      (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) 1 from e).hom})
    (hLs : AreNaturallyEquivalentOver (qcohProj (deRham (linePrestack k)))
      (nerveMap (toWeylComplex k) ≫ L ≫ (DMod (linePrestack k)).ι)
      (nerveMap (ConnectionModule.single (lineDerivation k)) ≫ Λ))
    {E : derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ⟶ DMod (linePrestack k)}
    (hEL : AreNaturallyEquivalentOver (qcohProj (deRham (linePrestack k)))
      (derivedOfFibrant (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ≫ E ≫ (DMod (linePrestack k)).ι)
      (nerveMap (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1)))).ι ≫ L ≫
        (DMod (linePrestack k)).ι)) :
    IsGroundLinear E := by
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (qcohProj (deRham (linePrestack k))) :=
    (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) _).isCoCartesianFibration
  have := hq.1
  obtain ⟨V', -, hV'⟩ := exists_complexesOnPoint (k := k)
  refine ⟨V', nerveMap (actionConnections k) ≫ Λ, hV', ActionTuple.isSymMonFunctor_resolution
    isCoordinate_lineCoordinate (WeylAlgebra.D_mul_X_self_eq 0) hq hΛq hΛ, ?_,
      fun K K' f hf => ?_, ?_⟩
  · have h₁ := areNaturallyEquivalentOver_toPoint hq₀ hV hV' π
    have h₂ := CatTransfer.areNaturallyEquivalentOver_trans hq hVπ
      (CatTransfer.areNaturallyEquivalentOver_symm hq h₁)
    have e : nerveMap (constantConnections (lineDerivation k)) ≫ Λ =
        nerveMap (ActionTuple.ofComplexes k (WeylAlgebra k (Fin 1))) ≫
          nerveMap (actionConnections k) ≫ Λ :=
      congrArg (fun F => nerveMap F ≫ Λ) (ActionTuple.ofComplexes_comp_resolution
        (A := WeylAlgebra k (Fin 1)) isCoordinate_lineCoordinate
          (WeylAlgebra.D_mul_X_self_eq 0)).symm
    exact e ▸ h₂
  · have := hΛ.1
    refine (isInvertibleEdge_iff_edge _).2 ((isLocalizationAt_mem_of_isLocalization hΛ).1
      ((nerveMap (actionConnections k)).app _
        (ComposableArrows.mk₁ ((ActionTuple.single k _).map f))) ?_)
    change ModuleTuple.IsQuasiIso ((actionConnections k).map ((ActionTuple.single k _).map f)).1.1
    rw [← single_map_singleResolution]
    exact isQuasiIso_single_map_resolution (lineResolutionHom k) quasiIso_toComplex f hf
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left
      (nerveMap (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1)))).ι)
        (areNaturallyEquivalentOver_resolution (lineResolutionHom k) quasiIso_toComplex hL hLs)
    have e : nerveMap (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1)))).ι ≫
        nerveMap (lineResolution k ⋙ ConnectionModule.single (lineDerivation k)) ≫ Λ =
          nerveMap ((IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1)))).ι ⋙
            ActionTuple.single k _) ≫ nerveMap (actionConnections k) ≫ Λ :=
      congrArg (fun F => nerveMap (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1)))).ι ≫
        nerveMap F ≫ Λ) (singleResolution_comp_single isCoordinate_lineCoordinate _)
    exact CatTransfer.areNaturallyEquivalentOver_trans hq (e ▸ h)
      (CatTransfer.areNaturallyEquivalentOver_symm hq hEL)

end SatakeTheory.DeRhamLine
