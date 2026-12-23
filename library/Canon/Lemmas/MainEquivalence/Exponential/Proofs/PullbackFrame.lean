import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.FramedCrystal
import Canon.Lemmas.MainEquivalence.Exponential.CrystalFamilies
import Canon.Lemmas.MainEquivalence.Exponential.Horizontal
import Canon.Lemmas.MainEquivalence.Exponential.SectionTransformations

/-!
# Sheaves that are the crystal of a module

A sheaf on the de Rham prestack of a scheme that restricts to the crystal of a module on the points
of an affine scheme has there an invertible homotopy to the resolution of the fibres of the module.

## Main results

* `LanglandsStatement.exists_transformation_crystal`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat DerivedGeometry DerivedGeometry.SmoothCrystals CommDGAlgCat AlgebraicGeometry

namespace LanglandsStatement

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  {X : Over (Spec (CommRingCat.of k))}
  (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ X)
  {x : (Prestack.QCoh (schemeDeRham X) : SSet.{u + 1}) _⦋0⦌}
  {N : ModuleCat.{u} (differentialOperators k R)}

/-- A sheaf that is the crystal of a module has an invertible homotopy to its modules. -/
theorem exists_transformation_crystal
    (θ : LeftClass.hoObj ((restrictSchemeDeRham p).app _ x) ≅
      LeftClass.hoObj ((restrictFiniteType k R).app _
        ((PointModels.crystalSections (PointModels.isResolved_standard k R)).app _
          (ComposableArrows.mk₀ (PointModels.singleComplex N))))) :
    ∃ H : nerve (finiteTypePoints k R).FullSubcategory ⊗ Δ[1] ⟶ moduleFamily k,
      ι₀ ≫ H = (nerveMap (ClassicalPoint.toReductionPoint p) ≫
        ReductionPoint.toSchemeDeRhamPoints X) ≫ Prestack.sectionMap (schemeDeRham X) x ∧
      ι₁ ≫ H = nerveMap ((finiteTypePoints k R).ι ⋙ crystalPairs (PointModels.standard k R) N) ≫
        SemifreePair.toFamily k ∧
      H ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) ∧
      H ≫ moduleFamilyToAlgebra k = fst _ _ ≫
        nerveMap ((finiteTypePoints k R).ι ⋙ (PointModels.standard k R).alg ⋙
          algebraConstantForms k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj ∧
      IsInvertibleTransformation H := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hq := isCoCartesianFibration_moduleFamilyProj (k := k)
  let Q := PointModels.standard k R
  let g := (nerveMap (finiteTypePoints k R).ι ≫ Q.pointAlgebras) ▷ NFin.{u + 1}
  have := (hq.isCoCartesianFibration_familiesProj (g := g)).1
  have : Quasicategory (underlying (coCartesianSectionsProj (moduleFamilyProj k) g) :
      SSet.{u + 1}) := quasicategory_fibre _ _
  obtain ⟨j, hj⟩ := exists_isInvertibleEdge_of_iso θ
  obtain ⟨H, h₀, h₁, hH, hI⟩ := exists_transformation_of_isInvertibleEdge j hj
  refine ⟨H, h₀.trans (homVertexEquiv_symm_restrictTo _ _ _), ?_, ?_, ?_, hI⟩
  · refine h₁.trans ((homVertexEquiv_symm_restrictTo _ _ _).trans ?_)
    exact congrArg (_ ≫ ·) (homVertexEquiv_symm_crystalSections _ N)
  · have h := congrArg (· ≫ snd _ _) hH
    simp only [moduleFamilyProj, Category.assoc, lift_snd, whiskerRight_snd] at h
    exact h.trans (SSet.comp_const _ _)
  · have h := congrArg (· ≫ fst _ _) hH
    simp only [moduleFamilyProj, Category.assoc, lift_fst, whiskerRight_fst, lift_fst_assoc,
      Category.id_comp] at h
    exact h

end LanglandsStatement

end
