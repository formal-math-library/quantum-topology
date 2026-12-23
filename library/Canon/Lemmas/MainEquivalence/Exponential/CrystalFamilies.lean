import Canon.Lemmas.InfinityCat.CoCartesianSectionsComparison
import Canon.Lemmas.MainEquivalence.Exponential.FrameOfCrystal

/-!
# The modules of the crystal of a module

The crystal of a module over the differential operators is a section over the points. As a map from
the points to modules it is the resolution of the fibres.

## Main results

* `LanglandsStatement.homVertexEquiv_symm_crystalSections`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat DerivedGeometry DerivedGeometry.SmoothCrystals

namespace InfinityCat

variable {X B K K' : SSet.{u}} {q : X ⟶ B} {g : K ⊗ NFin.{u} ⟶ B} {g₁ : K' ⊗ NFin.{u} ⟶ B}

/-- The family of a restricted section. -/
theorem homVertexEquiv_symm_restrictTo (a : K' ⟶ K) (h : a ▷ NFin.{u} ≫ g = g₁)
    (x : (underlying (coCartesianSectionsProj q g) : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv K' X).symm ((underlyingMap (coCartesianSectionsRestrictTo q a h)
      (coCartesianSectionsRestrictTo_proj a h)).app _ x).1.1.1 =
        a ≫ (homVertexEquiv K X).symm x.1.1.1 :=
  rfl

end InfinityCat

namespace LanglandsStatement

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- Pairs of a point and one complex. -/
theorem lift_const_pointPairs (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    lift (𝟙 (nerve (ClassicalPoint k R))) (SSet.const (ComposableArrows.mk₀ L)) ≫
      PointModels.pointPairs = nerveMap (CategoryTheory.Prod.sectL (ClassicalPoint k R) L) :=
  rfl

/-- Such pairs, resolved. -/
theorem sectL_resolution (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    CategoryTheory.Prod.sectL (ClassicalPoint k R) L ⋙ (𝟭 (ClassicalPoint k R)).prod
      (CochainComplex.SemifreeResolution.functor (differentialOperators k R)) =
    CategoryTheory.Prod.sectL (ClassicalPoint k R)
      ((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj L) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Prod.ext rfl
    ((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).map_id L))

variable [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- The modules of the crystal of a module at the points. -/
theorem lift_const_resolvedComparison (Q : PointModels k R)
    (N : ModuleCat.{u} (differentialOperators k R)) :
    lift (𝟙 (nerve (ClassicalPoint k R)))
        (SSet.const (ComposableArrows.mk₀ (PointModels.singleComplex N))) ≫
      PointModels.pointPairs ≫ Q.resolvedComparison =
        nerveMap (crystalPairs Q N) ≫ SemifreePair.toFamily k :=
  calc
    _ = (lift (𝟙 (nerve (ClassicalPoint k R)))
          (SSet.const (ComposableArrows.mk₀ (PointModels.singleComplex N))) ≫
        PointModels.pointPairs) ≫ nerveMap ((𝟭 (ClassicalPoint k R)).prod
          (CochainComplex.SemifreeResolution.functor (differentialOperators k R))) ≫
            Q.comparison := (Category.assoc _ _ _).symm
    _ = nerveMap (CategoryTheory.Prod.sectL (ClassicalPoint k R) (PointModels.singleComplex N) ⋙
          (𝟭 (ClassicalPoint k R)).prod (CochainComplex.SemifreeResolution.functor
            (differentialOperators k R))) ≫ Q.comparison :=
      (congrArg (· ≫ _) (lift_const_pointPairs _)).trans (Category.assoc _ _ _).symm
    _ = nerveMap (CategoryTheory.Prod.sectL (ClassicalPoint k R) (PointModels.resolvedSingle N)) ≫
          Q.comparison := by rw [sectL_resolution]
    _ = _ := by
      let F := CoherentNerve.ofNerve (moduleTuples k).Obj
      have h : nerveMap (CategoryTheory.Prod.sectL (ClassicalPoint k R)
          (PointModels.resolvedSingle N)) ≫ nerveMap (Q.crystal ⋙ DGModulePair.model k) =
        nerveMap (crystalPairs Q N) ≫ nerveMap (SemifreePair.toTuples k ⋙ tupleConstantForms k) :=
          rfl
      exact (Category.assoc _ _ F).symm.trans ((congrArg (· ≫ F) h).trans (Category.assoc _ _ F))

variable [Algebra ℚ k]

/-- The family of modules of the crystal of a module. -/
theorem homVertexEquiv_symm_crystalSections {Q : PointModels k R} (hQ : Q.IsResolved)
    (N : ModuleCat.{u} (differentialOperators k R)) :
    (homVertexEquiv _ _).symm ((PointModels.crystalSections hQ).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (PointModels.singleComplex N))).1.1.1 =
      nerveMap (crystalPairs Q N) ≫ SemifreePair.toFamily k := by
  refine Eq.trans ?_ (lift_const_resolvedComparison Q N)
  rw [← (PointModels.exists_crystalTuples hQ).choose_spec.1]
  exact homVertexEquiv_symm_app_eq_lift_comp_uncurry
    ((PointModels.exists_crystalTuples hQ).choose ≫ (coCartesianSections (moduleFamilyProj k)
      (Q.pointAlgebras ▷ NFin.{u + 1})).ι ≫ fst _ _)
        (ComposableArrows.mk₀ (PointModels.singleComplex N))

end LanglandsStatement

end
