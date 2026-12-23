import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AffineSpaceCrystalsInvariance

/-!
# The universal point of a smooth affine scheme

The identity of a smooth algebra is a dg point of the de Rham prestack of its spectrum, the
universal point, over the model of the algebra. A map of algebras gives an edge from it to the image
of the universal point of the target.

## Main definitions and results

* `DerivedGeometry.universalDGPoint`: the universal point.
* `DerivedGeometry.exists_edge_universalDGPoint`: maps of algebras.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet AlgebraicGeometry
open LanglandsStatement (schemeDeRham)

namespace DerivedGeometry

open SmoothCrystals

variable {k : Type u} [Field k] [CharZero k]

section Point

variable (k) (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R]

/-- The identity of an algebra, among its points of finite type. -/
def universalFiniteType : (nerve (finiteTypePoints k R).FullSubcategory : SSet.{u + 1}) _⦋0⦌ :=
  ComposableArrows.mk₀ ⟨ClassicalPoint.universal k R,
    show Algebra.FiniteType k R from inferInstance⟩

/-- Its algebra is the model. -/
theorem pointAlgebras_universalFiniteType :
    (nerveMap (finiteTypePoints k R).ι ≫ (PointModels.standard k R).pointAlgebras).app _
      (universalFiniteType k R) = algebraVertex (PointModels.standard k R).universalAlg :=
  (congrArg ((PointModels.standard k R).pointAlgebras.app _)
    (show (nerveMap (finiteTypePoints k R).ι).app _ (universalFiniteType k R) =
      PointModels.universalVertex from ComposableArrows.ext₀ rfl)).trans
    (PointModels.standard k R).pointAlgebras_universalVertex

/-- **The universal point** of a smooth algebra, as a dg point of the de Rham prestack. -/
def universalDGPoint : (Prestack.dgPoints (schemeDeRham ((algSpec (CommRingCat.of k)).obj
    (op (CommAlgCat.of k R)))) : SSet.{u + 1}) _⦋0⦌ :=
  (nerveMap (ClassicalPoint.toReductionPoint (𝟙 _)) ≫ ReductionPoint.toSchemeDeRhamPoints _).app _
    (universalFiniteType k R)

/-- Its algebra is the model. -/
theorem universalDGPoint_algebra : (Prestack.dgPoints.algebra (schemeDeRham
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R))))).app _ (universalDGPoint k R) =
    algebraVertex (PointModels.standard k R).universalAlg := by
  rw [← pointAlgebras_universalFiniteType, universalDGPoint, ← NatTrans.comp_app_apply,
    ClassicalPoint.toSchemeDeRhamPoints_algebra]

end Point

variable {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (ψ : R →ₐ[k] S)

/-- The model of a map of algebras. -/
def modelMap :
    (PointModels.standard k R).universalAlg.1 ⟶ (PointModels.standard k S).universalAlg.1 :=
  ((PointModels.standard k R).alg.map (ClassicalPoint.fromUniversal
    ((ClassicalPoint.comap ψ).obj (ClassicalPoint.universal k S)))).hom

/-- On homology in degree zero it is the map of algebras. -/
theorem zeroHomologyAug_modelMap
    (a : CommDGAlgCat.zeroHomology (PointModels.standard k R).universalAlg.1) :
    PointModels.zeroHomologyAug (Q := PointModels.standard k S)
      (CommDGAlgCat.zeroHomologyMap (modelMap ψ) a) =
        ψ (PointModels.zeroHomologyAug (Q := PointModels.standard k R) a) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact congrArg (fun f => f.toAlgHom x.1) ((PointModels.standard k R).aug_natural
    (ClassicalPoint.fromUniversal ((ClassicalPoint.comap ψ).obj (ClassicalPoint.universal k S))))

/-- A class becomes invertible if and only if its function does. -/
theorem isUnit_zeroHomologyMap_modelMap_iff
    {a : CommDGAlgCat.zeroHomology (PointModels.standard k R).universalAlg.1} :
    IsUnit (CommDGAlgCat.zeroHomologyMap (modelMap ψ) a) ↔
      IsUnit (ψ (PointModels.zeroHomologyAug (Q := PointModels.standard k R) a)) := by
  rw [← zeroHomologyAug_modelMap]
  exact (MulEquiv.isUnit_map
    (PointModels.zeroHomologyEquiv (PointModels.isResolved_standard k S))).symm

variable [Algebra.Smooth k R] [Algebra.Smooth k S]

/-- **A map of algebras gives an edge** from the universal point to the image of that of the
target. -/
theorem exists_edge_universalDGPoint :
    ∃ (z : (Prestack.dgPoints (schemeDeRham ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of k R)))) : SSet.{u + 1}) _⦋0⦌) (e : Edge (universalDGPoint k R) z),
      (Prestack.dgPointsMap (ReductionPoint.schemeDeRhamPrestackMap
        ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom ψ).op))).app _
          (universalDGPoint k S) = z ∧
      (Prestack.dgPoints.algebra _).app _ z =
        algebraVertex (PointModels.standard k S).universalAlg ∧
      (Prestack.dgPoints.algebra _).app _ e.edge = (algebraEdge (modelMap ψ)).edge := by
  let F := nerveMap (ClassicalPoint.toReductionPoint (𝟙 ((algSpec (CommRingCat.of k)).obj
    (op (CommAlgCat.of k R))))) ≫ ReductionPoint.toSchemeDeRhamPoints _
  let a : (finiteTypePoints k R).FullSubcategory := ⟨ClassicalPoint.universal k R,
    show Algebra.FiniteType k R from inferInstance⟩
  let b : (finiteTypePoints k S).FullSubcategory := ⟨ClassicalPoint.universal k S,
    show Algebra.FiniteType k S from inferInstance⟩
  let g : a ⟶ (ClassicalPoint.comapFiniteType ψ).obj b :=
    ObjectProperty.homMk (ClassicalPoint.fromUniversal _)
  refine ⟨F.app _ (ComposableArrows.mk₀ ((ClassicalPoint.comapFiniteType ψ).obj b)),
    (nerve.edgeMk g).map F, ?_, ?_, ?_⟩
  · have h := ClassicalPoint.toSchemeDeRhamPoints_comap ψ ((algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom ψ).op) (p := 𝟙 _) (p' := 𝟙 _)
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (universalFiniteType k S)
    refine h'.trans (congrArg (F.app (op ⦋0⦌)) ?_)
    exact ComposableArrows.ext₀ rfl
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (ClassicalPoint.toSchemeDeRhamPoints_algebra (𝟙 ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of k R))))) (op ⦋0⦌))
          (ComposableArrows.mk₀ ((ClassicalPoint.comapFiniteType ψ).obj b))
    refine h.trans ?_
    exact congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (ClassicalPoint.toSchemeDeRhamPoints_algebra (𝟙 ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of k R))))) (op ⦋1⦌)) (nerve.edgeMk g).edge
    refine h.trans ?_
    exact congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _)
      (CategoryTheory.nerveMap_app_mk₁ ((finiteTypePoints k R).ι ⋙ (PointModels.standard k R).alg ⋙
        algebraConstantForms k) g)

end DerivedGeometry

end
