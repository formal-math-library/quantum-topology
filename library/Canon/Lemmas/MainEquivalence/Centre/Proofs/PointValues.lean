import Canon.Lemmas.MainEquivalence.Centre.Proofs.PointCrystals
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.CoefficientMaps
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.LinearChart
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.UnitDegree
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartScheme

/-!
# Values of crystals at points over the ground field

The value of a crystal on a prestack at a point over the ground field is a complex of modules over
the operators of the field. Its cohomology consists of the maps from the structure sheaf.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_valuesAt_linearEquiv`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry.ClassicalPrestack Limits Opposite
open DerivedGeometry hiding unitObject
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open DerivedCategory (freeObject)
open scoped ModuleCat

namespace SatakeTheory.MainEquivalence

attribute [local instance] SmoothCrystals.functionsModule

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {X : ClassicalPrestack k}

/-- **The value of a crystal at a point over the field**: maps from the structure sheaf to its
translates are maps from the free module. -/
theorem nonempty_valuesAt_linearEquiv {x : X.obj} [Algebra.Smooth k (X.p.obj x)]
    (hx : Function.Bijective (algebraMap k (X.p.obj x)))
    (F : StableHomotopy (isStableCategory_qcoh X.deRham)) (p : ℤ) :
    Nonempty (((unitObject _ : crystalsAt x) ⟶ ((valuesAt x).obj F)⟦p⟧) ≃ₗ[k]
      (freeObject (differentialOperators k (X.p.obj x)) ⟶ ((chartComplex x).obj F)⟦p⟧)) := by
  let A := X.p.obj x
  let C := StableHomotopy (isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec x)))
  let E : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤ C := moduleCrystal k A
  have : E.IsEquivalence := isEquivalence_moduleCrystal k A
  let e : k ≃ₐ[k] A := .ofBijective (Algebra.ofId k A) hx
  let c : CoordinateSystem k A (Fin 0) :=
    .ofMvPolynomial ((MvPolynomial.isEmptyAlgEquiv k _).trans e)
  -- the structure sheaf is the crystal of the free module
  have i₁ : Nonempty (E.obj (freeObject (differentialOperators k A)) ≅ unitObject _) := by
    obtain ⟨i⟩ := nonempty_chartComplex_unitObject_iso x c
    let f := LinearMap.toSpanSingleton (differentialOperators k A) A 1
    have hf : Function.Bijective f := by
      refine ⟨fun P Q h => Subtype.ext (LinearMap.ext fun a => ?_), fun a => ⟨mulOperator a, ?_⟩⟩
      · obtain ⟨r, rfl⟩ := hx.2 a
        have h : P.1 1 = Q.1 1 := h
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h]
      · exact mul_one a
    exact ⟨E.mapIso ((DerivedCategory.singleFunctor _ 0).mapIso
      (LinearEquiv.ofBijective f hf).toModuleIso ≪≫ i.symm) ≪≫
        E.asEquivalence.counitIso.app _ ≪≫ eqToIso (hoPull_obj_unitObject _)⟩
  obtain ⟨i₁⟩ := i₁
  -- restriction to the chart
  have hP {Y Z : Prestack k} (f : Y ⟶ Z) : (hoPull f).Additive ∧ (hoPull f).Linear k :=
    ⟨inferInstance, inferInstance⟩
  let T : C ⥤ crystalsAt x := hoPull (deRhamMap (chartToScheme X x))
  have : T.IsEquivalence := isEquivalence_sheafPullback_chartToScheme X x
  have : T.Additive := (hP _).1
  have : T.Linear k := (hP _).2
  have α : Nonempty (chartRestriction x ⋙ T ≅ valuesAt x) := by
    have := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh X.deRham)
      (hD := isStableCategory_qcoh (elementsPrestack X (coyoneda.obj (op x))).deRham)
      (areNaturallyEquivalent_chartToScheme X x)
    rwa [StableHomotopy.map_comp
      (hD := isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec x)))] at this
  obtain ⟨α⟩ := α
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh (elementsPrestack X (coyoneda.obj (op x))).deRham)
    (DerivedGeometry.Prestack.preservesSmallColimits_underlyingPullback_field
      (deRhamMap (elementsProj X (coyoneda.obj (op x)))))
  obtain ⟨i₂⟩ := nonempty_chartComplex_shift_iso x F p
  let G : C := (chartRestriction x).obj (F⟦p⟧)
  let e₁ : ((unitObject _ : crystalsAt x) ⟶ ((valuesAt x).obj F)⟦p⟧) ≃ₗ[k]
      (T.obj (unitObject _) ⟶ T.obj G) :=
    Linear.homCongr k (eqToIso (hoPull_obj_unitObject _).symm)
      (((valuesAt x).commShiftIso p).symm.app F ≪≫ α.symm.app _)
  let O : C := unitObject _
  let e₂ := LinearEquiv.ofBijective (T.mapLinearMap k (X := O) (Y := G))
    ((Functor.FullyFaithful.ofFullyFaithful T).map_bijective _ _)
  have : E.Additive :=
    have := hasBinaryBiproducts_of_finite_biproducts
      (DerivedCategory (ModuleCat.{u} (differentialOperators k A)))
    have := preservesBinaryBiproducts_of_preservesBinaryProducts E
    Functor.additive_of_preservesBinaryBiproducts _
  let f : (freeObject (differentialOperators k A) ⟶ E.inv.obj G) →ₗ[k]
      (E.obj (freeObject _) ⟶ E.obj (E.inv.obj G)) :=
    { E.mapAddHom with
      map_smul' a g := by
        refine (moduleCrystal_map_smul k A c g a).trans ?_
        refine (congrArg (E.map g ≫ ·) (sectionScalar_eq_smul_id (E.obj _) a)).trans ?_
        rw [Linear.comp_smul, Category.comp_id]
        rfl }
  let e₃ := LinearEquiv.ofBijective f ((Functor.FullyFaithful.ofFullyFaithful E).map_bijective _ _)
  let e₄ := Linear.homCongr k i₁.symm (E.asEquivalence.counitIso.symm.app G)
  exact ⟨e₁.trans (e₂.symm.trans (e₄.trans (e₃.symm.trans (Linear.homCongr k (.refl _) i₂))))⟩

end SatakeTheory.MainEquivalence

end
