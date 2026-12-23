import Canon.DerivedGeometry.DG.ModuleFamily.Proofs.OperatorsLocalization
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.OriginComparison
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.Detection
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.InvertsQuasiIso
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.VectorSpaces.Inverse
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AlgebraDiagram.OperationEdges

/-!
# The sections of complexes of representations are symmetric monoidal

The semifree models of a tensor product of complexes of comodules are, up to an isomorphism, the
tensor product of the models, so models followed by constant forms give a symmetric monoidal
functor to the vector spaces, which inverts quasi-isomorphisms.  As the value at the origin
detects both properties, the sections of complexes of representations have them.

## Main results

* `DerivedGeometry.ComoduleTuple.isSymMonFunctor_models`;
* `DerivedGeometry.ComoduleTuple.isSymMonFunctor_toSections`;
* `DerivedGeometry.ComoduleTuple.invertsEdges_toSections`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry.Koszul
  DerivedGeometry.ComoduleComplex

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.ComoduleTuple

open _root_.DerivedGeometry _root_.DerivedGeometry.ComoduleTuple

section Models

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- The models of the tensor products over fibres are the tensor products of the models. -/
theorem models_map_liftHom {X : ComoduleTuple k H} {i : FinPtd.{u + 1}}
    (γ : (toFinPtd k H).obj X ⟶ i) :
    ∃ (Z : SemifreeOperators (groundAlgebra k)) (F : modelObj X ⟶ Z)
      (G : Z ⟶ modelObj (liftObj X γ))
      (b : ∀ j, (Z.obj j).basis ≃ Gens (modelObj X).obj (Koszul.fibre F.1.indexHom j)),
      IsIso G ∧ (models k H).map (liftHom X γ) = F ≫ G ∧
        ∀ j i, (F.1.maps j).value (genTuple (b j i)) = (Z.obj j).gen i := by
  let Z : SemifreeOperators (groundAlgebra k) :=
    ⟨FinPtd.of i.card, fun j => tensorModel X.obj (Koszul.fibre γ j)⟩
  let F : modelObj X ⟶ Z :=
    ⟨{ algHom := 𝟙 _
       indexHom := γ
       maps := fun j =>
         semifreeTensorMap (𝟙 (groundAlgebra k).obj) (modelObj X).obj (Koszul.fibre γ j) },
      groundAlgebra_hom_ext _ _⟩
  let G : Z ⟶ modelObj (liftObj X γ) := ⟨(liftObj X γ).toModels, groundAlgebra_hom_ext _ _⟩
  have hG : IsIso G := ⟨⟨(liftObj X γ).ofModels, groundAlgebra_hom_ext _ _⟩,
    Subtype.ext (modelIso (liftObj X γ)).hom_inv_id,
    Subtype.ext (modelIso (liftObj X γ)).inv_hom_id⟩
  have hF : (liftHom X γ).1 = X.toModels ≫ F.1 := by
    refine ModuleTuple.Hom.ext (Category.id_comp _).symm (Category.id_comp _).symm fun j x => ?_
    refine Eq.trans ?_ (Eq.symm ?_) (b := (F.1.maps j).toFun fun a =>
      ⟨(x a).degree, (X.obj a).toModel (x a).val, (X.obj a).toModel_mem (x a).mem⟩)
    · rfl
    · change ((crossing X.toModels.indexHom _ _).negOnePow : ℤ) • _ = _
      rw [show crossing X.toModels.indexHom _ _ = 0 from Koszul.crossing_id_eq_zero _ _,
        Int.negOnePow_zero, Units.val_one, one_smul]
      refine (F.1.maps j).congr' fun a _ => DGModule.Homog.ext ?_ rfl
      change ∑ b ∈ Koszul.fibre X.toModels.indexHom a, (x b).degree = _
      exact (Finset.sum_congr (ModuleTuple.fibre_id a) fun _ _ => rfl).trans
        (Finset.sum_singleton _ a)
  refine ⟨Z, F, G, fun j => Equiv.refl _, hG, Subtype.ext ?_, fun j i => ?_⟩
  · exact (congrArg (fun f => (modelIso X).inv ≫ f ≫ (modelIso (liftObj X γ)).hom) hF).trans
      ((congrArg ((modelIso X).inv ≫ ·) (Category.assoc _ _ _)).trans
        ((modelIso X).inv_hom_id_assoc _))
  · refine DGModule.Homog.ext ?_ ?_
    · exact sum_degree_genTuple (M := (modelObj X).obj) i
    · exact semifreeTensorMap_genTuple (𝟙 (groundAlgebra k).obj) (modelObj X).obj (Koszul.fibre γ j)
        i

variable (k H) in
/-- The models followed by the constant forms keep the positions. -/
theorem models_constantForms_proj :
    (nerveMap (models k H) ≫ constantForms (groundSemifree k)) ≫ vectProj k = proj k H := by
  rw [Category.assoc, constantForms_comp_toNFin]
  have e : models k H ⋙ SemifreeOperators.toFinPtd (groundAlgebra k) = toFinPtd k H :=
    CategoryTheory.Functor.hext (fun _ => rfl)
      fun _ _ _ => heq_of_eq ((Category.id_comp _).trans (Category.comp_id _))
  ext d x
  exact congrArg (x ⋙ ·) e

variable [CharZero k] (k H)

/-- **Models followed by constant forms are symmetric monoidal.** -/
theorem isSymMonFunctor_models :
    IsSymMonFunctor (proj k H) (vectProj k)
      (nerveMap (models k H) ≫ constantForms (groundSemifree k)) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  refine ⟨models_constantForms_proj k H, fun e he => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective (C := ComoduleTuple k H) e
  have hf := RelativeLocalization.isStronglyCocartesian_of_isCoCartesianEdge
    (P := toFinPtd k H) f he
  let γ := (toFinPtd k H).map f
  have hl := isStronglyCocartesian_liftHom (X := X) γ
  let χ := Functor.IsStronglyCocartesian.map (toFinPtd k H) γ (liftHom X γ)
    (g := 𝟙 _) (Category.comp_id γ).symm f
  have hχ : liftHom X γ ≫ χ = f :=
    Functor.IsStronglyCocartesian.fac (toFinPtd k H) γ (liftHom X γ) (Category.comp_id γ).symm f
  have hχl : (toFinPtd k H).IsHomLift (𝟙 _) χ :=
    Functor.IsStronglyCocartesian.map_isHomLift (toFinPtd k H) γ (liftHom X γ)
      (Category.comp_id γ).symm f
  have : (toFinPtd k H).IsStronglyCocartesian (γ ≫ 𝟙 ((toFinPtd k H).obj Y))
      (liftHom X γ ≫ χ) := by
    rw [hχ, Category.comp_id]
    exact hf
  have hχs : (toFinPtd k H).IsStronglyCocartesian (𝟙 ((toFinPtd k H).obj Y)) χ :=
    Functor.IsStronglyCocartesian.of_comp (toFinPtd k H) (f := γ)
      (g := 𝟙 ((toFinPtd k H).obj Y)) (φ := liftHom X γ)
  have hiso : IsIso χ := Functor.IsStronglyCocartesian.isIso_of_base_isIso (toFinPtd k H)
    (𝟙 ((toFinPtd k H).obj Y)) χ
  obtain ⟨Z, F, G, b, hG, hFG, hb⟩ := models_map_liftHom γ
  have he' : (nerveMap (models k H)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ (F ≫ (G ≫ (models k H).map χ)) := by
    refine ComposableArrows.ext₁ rfl rfl ((?_ : (models k H).map f = _).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
    exact (congrArg (models k H).map hχ.symm).trans (((models k H).map_comp _ _).trans
      ((congrArg (· ≫ (models k H).map χ) hFG).trans (Category.assoc _ _ _)))
  let G' : Z ⟶ (models k H).obj Y := G ≫ (models k H).map χ
  have : IsIso G' := @IsIso.comp_isIso _ _ _ _ _ G ((models k H).map χ) hG
    (@Functor.map_isIso _ _ _ _ _ _ (models k H) χ hiso)
  change IsCoCartesianEdge _ ((constantForms (groundSemifree k)).app _
    ((nerveMap (models k H)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
  rw [he']
  exact isCoCartesianEdge_comp_isIso F G' (isCoCartesianEdge_strictEdge (groundSemifree k) F b hb)

/-- Models followed by constant forms invert quasi-isomorphisms of tuples. -/
theorem invertsEdges_models :
    LocalizationExistence.InvertsEdges (nerveEdges (comoduleTupleQuasiIsos k H))
      (nerveMap (models k H) ≫ constantForms (groundSemifree k)) := by
  intro e he
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective (C := ComoduleTuple k H) e
  have : Quasicategory (Vect k : SSet.{u + 1}) :=
    (isLocalization_constantForms (groundSemifree k)).1
  have hv := isLocalizationAt_mem_of_isLocalization
    (isLocalization_constantForms (groundSemifree k))
  refine hv.1 ((nerveMap (models k H)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) ?_
  exact isQuasiIso_models_map f he

end Models

variable (k : Type u) [Field k] [CharZero k] (H : Type u) [CommRing H] [HopfAlgebra k H]

open TrivialTorsors

/-- **Complexes of representations give a symmetric monoidal functor to the sections.** -/
theorem isSymMonFunctor_toSections :
    IsSymMonFunctor (proj k H) (sectionsProj k H) (toSections k H) := by
  obtain ⟨B, -, hB, -, hne⟩ := exists_originComparison k H
  refine isSymMonFunctor_of_comp_sectionsValue (toSections_proj k H)
    ⟨by rw [Category.assoc, sectionsValue_proj, toSections_proj], fun e he => ?_⟩
  exact (CatTransfer.isCoCartesianEdge_app_iff
    (isSymmetricMonoidal_modProj (resolvedGround k)).isCoCartesianFibration hne e).2
      (hB.2 _ ((isSymMonFunctor_models k H).2 e he))

/-- **The sections invert the quasi-isomorphisms of tuples of complexes.** -/
theorem invertsEdges_toSections :
    LocalizationExistence.InvertsEdges (nerveEdges (comoduleTupleQuasiIsos k H))
      (toSections k H) := by
  refine invertsEdges_of_underlying (isSymmetricMonoidal_sectionsProj k H)
    (isSymMonFunctor_toSections k H) fun e he => ?_
  obtain ⟨B, -, -, -, hne⟩ := exists_originComparison k H
  have hR := (isSymmetricMonoidal_modProj (resolvedGround k)).isCoCartesianFibration
  have := hR.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DerivedGeometry.Mod (algebraVertex (resolvedGround k)) : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (modProj (algebraVertex (resolvedGround k)))
  have := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration.1
  have : Quasicategory (TrivialTorsors.sections k H : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (sectionsProj k H)
  let a := (underlying (proj k H)).ι.app _ e
  have h₁ := LocalizationExistence.isInvertibleEdge_app B (invertsEdges_models k H a he)
  have h₂ : IsCoCartesianEdge (modProj (algebraVertex (resolvedGround k)))
      ((sectionsValue k H).app _ ((toSections k H).app _ a)) :=
    (CatTransfer.isCoCartesianEdge_app_iff hR hne a).2
      (isCoCartesianEdge_of_isInvertibleEdge inferInstance (Edge.mk' _) h₁)
  let e' := (Edge.mk' e).map (InfinityCat.fibreMap (toSections k H) (toSections_proj k H)
    (NFin.pt 1))
  have h₃ : InfinityCat.IsInvertibleEdge e' := (isInvertibleEdge_iff_sectionsValueUnderlying e').2
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' (e'.map (sectionsValueUnderlying k H)).edge) rfl
      (Straightening.isInvertibleEdge_fibre hR _ h₂))
  exact (isInvertibleEdge_iff_edge _).1 (h₃.map (underlying (sectionsProj k H)).ι)

end SatakeTheory.RankOne.DerivedGeometry.ComoduleTuple

end
