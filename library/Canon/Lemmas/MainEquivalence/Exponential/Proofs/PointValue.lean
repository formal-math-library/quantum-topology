import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasTwist
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.PullbackModule

/-!
# The exponential twist at a chart

At a point `w` with a smooth algebra with coordinates, the pull-back of the exponential crystal
along a function `χ` on a prestack is the module of functions with the connection `d + dψ`, where
`ψ` is the value of `χ` at `w`.

## Main results

* `LanglandsStatement.IsExponentialCrystal.nonempty_moduleCrystal_iso`: on an affine scheme.
* `LanglandsStatement.IsExponentialCrystal.nonempty_chartComplex_iso`: at a point of a prestack.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory
open InfinityCat DerivedGeometry DerivedGeometry.SmoothCrystals AlgebraicGeometry
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh underlyingPullback)

namespace LanglandsStatement

section Point

variable {k : Type u} [Field k] {X : ClassicalPrestack k}
  (χ : X.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory) (w : X.obj)

/-- The value of a function at a point, read on the spectrum of its algebra. -/
theorem lineValue_pointFunctor :
    lineValue (BasedFunctor.comp (pointFunctor X (𝟙 (pointSpec w))) χ) (specPoint (𝟙 _)) =
      lineValue χ w := by
  let S := algSpec (CommRingCat.of k)
  let hS := algSpec.fullyFaithful (R := CommRingCat.of k)
  have key : ∀ (s : (X.mapsFrom w).Elements)
      (z : ((Scheme.schemePoints (CommRingCat.of k)).obj (pointSpec w)).Elements)
      (_ : (sliceToScheme X (𝟙 (pointSpec w))).obj s = z) (h : X.p.obj s.1 = z.1),
      (eqToHom h).hom (lineValue χ s.1) =
        (hS.preimage (X := op z.1) (Y := op (X.p.obj w)) z.2).unop.hom (lineValue χ w) := by
    rintro s _ rfl h
    refine (map_lineValue χ s.2.down).symm.trans ?_
    refine congrArg (fun f : X.p.obj w ⟶ X.p.obj s.1 => f.hom (lineValue χ w)) ?_
    refine congrArg Quiver.Hom.unop (hS.map_injective ?_)
    exact (Category.comp_id _).symm.trans (hS.map_preimage _).symm
  refine Eq.trans ?_ ((key _ _ (Functor.congr_obj (sliceSection_comp X (𝟙 (pointSpec w)))
    (specPoint (𝟙 (pointSpec w)))) ((pointFunctor X (𝟙 (pointSpec w))).w_obj _)).trans ?_)
  · have hc : ∀ {A B C : CommAlgCat.{u} k} (h₁ : A = B) (h₂ : B = C) (h₃ : A = C) (a : A),
        (eqToHom h₃).hom a = (eqToHom h₂).hom ((eqToHom h₁).hom a) := by
      rintro _ _ _ rfl rfl _ _
      rfl
    exact hc _ _ _ _
  · exact congrArg (fun f => f.unop.hom (lineValue χ w)) hS.preimage_id

end Point

open SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)

include he in
/-- The pull-back of the exponential crystal to a smooth affine scheme is a module. -/
theorem IsExponentialCrystal.nonempty_moduleCrystal_iso {R : Type u} [CommRing R] [Algebra k R]
    [Algebra.Smooth k R] {n : ℕ} (c : CoordinateSystem k R (Fin n))
    (G : (ReductionPoint.schemePointsPrestack ((algSpec (CommRingCat.of k)).obj
      (op (CommAlgCat.of k R)))).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory) :
    Nonempty ((moduleCrystal k R).obj ((DerivedCategory.singleFunctor _ 0).obj
        (twistedFunctions (lineValue G (specPoint (𝟙 _))))) ≅
      SSet.hoObj ((underlyingPullback (deRhamMap G)).app _ e)) := by
  obtain ⟨σ, _, _, _, _⟩ := c.exists_formallyEtale
  have := locallyOfFiniteType_algSpec (CommAlgCat.of k R)
  have := isSeparated_algSpec (CommAlgCat.of k R)
  let p := 𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)))
  obtain ⟨θ⟩ := he.exists_twistedFunctions_iso (σ := σ) p G
  obtain ⟨b, -, hb, ⟨ψ⟩⟩ := isCrystalFunctor_moduleCrystal k R c
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin (DGAlgebra k)
  have Ej : InfinityCat.IsEquivalence (restrictSchemeDeRham p) :=
    isEquivalence_underlyingMap_restrictTo (isCoCartesianFibration_moduleFamilyProj k) _
      (whiskerRight_schemeDeRhamPoints_algebra p)
      (ClassicalPoint.isEquivalence_restrict_schemeDeRham p (isEquivalence_toAnimated k))
  have := Ej.2.1
  have := isEquivalence_hoFunctor_map Ej
  let L := PointModels.singleComplex (twistedFunctions (k := k) (lineValue G (specPoint p)))
  obtain ⟨φ⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hb (ComposableArrows.mk₀ L)
  let χ : LeftClass.hoObj ((underlyingPullback (deRhamMap G)).app _ e) ≅
      LeftClass.hoObj (b.app _ (ComposableArrows.mk₀ L)) :=
    (hoFunctor.map (restrictSchemeDeRham p)).toFunctor.preimageIso (θ ≪≫ φ.symm)
  exact ⟨((moduleCrystal k R).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _)) ≪≫
    ψ.app L ≪≫ χ.symm⟩

include he in
/-- **The module of a twist at a chart**: the functions with the connection `d + dψ`. -/
theorem IsExponentialCrystal.nonempty_chartComplex_iso {X : ClassicalPrestack k}
    (χ : X.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory) (w : X.obj)
    [Algebra.Smooth k (X.p.obj w)] {n : ℕ} (c : CoordinateSystem k (X.p.obj w) (Fin n)) :
    Nonempty ((chartComplex w).obj (SSet.hoObj ((underlyingPullback (deRhamMap χ)).app _ e)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (twistedFunctions (k := k) (lineValue χ w))) := by
  let E := moduleCrystal k (X.p.obj w)
  obtain ⟨θ⟩ := he.nonempty_moduleCrystal_iso c
    (BasedFunctor.comp (pointFunctor X (𝟙 (pointSpec w))) χ)
  rw [lineValue_pointFunctor, ← pullback_twist] at θ
  exact ⟨E.inv.mapIso θ.symm ≪≫ (E.asEquivalence.unitIso.app _).symm⟩

end LanglandsStatement

end
