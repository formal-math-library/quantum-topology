import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CrystalTransformation

/-!
# Transformations of inverse images of crystals

The map of inverse images of crystals that a transformation of two morphisms of prestacks in
groupoids gives is invertible.  It agrees with restriction to a further prestack, and with inverse
images from one.

## Main results

* `SatakeTheory.MainEquivalence.isIso_crystalTransformation`
* `SatakeTheory.MainEquivalence.map_crystalTransformation_app`
* `SatakeTheory.MainEquivalence.crystalTransformation_app_hoPull`
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsTheory
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open InfinityCat hiding transformationFunctor
open SatakeTheory.CoarseFunctor (hoPull)

namespace SatakeTheory.MainEquivalence

/-- Edges that agree have the same class, read between equal objects. -/
theorem edgeHoClass_eq_of_edge_eq {C : SSet.{u}} {a b x y : C _⦋0⦌} (k : Edge a b) (e : Edge x y)
    (h : k.edge = e.edge) : edgeHoClass k =
      eqToHom (congrArg hoObj (k.src_eq.symm.trans ((congrArg (C.δ 1) h).trans e.src_eq))) ≫
        edgeHoClass e ≫ eqToHom
          (congrArg hoObj (e.tgt_eq.symm.trans ((congrArg (C.δ 0) h.symm).trans k.tgt_eq))) := by
  obtain rfl : x = a := e.src_eq.symm.trans ((congrArg (C.δ 1) h.symm).trans k.src_eq)
  obtain rfl : y = b := e.tgt_eq.symm.trans ((congrArg (C.δ 0) h.symm).trans k.tgt_eq)
  obtain rfl : e = k := Edge.ext h.symm
  simp

section Functors

variable {k : Type u} [CommRing k] {X Y Z : ClassicalPrestack k}

/-- A transformation followed by a morphism. -/
theorem transformationFunctor_whiskerRight {F G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (N : F ⟶ G) (H : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    transformationFunctor (BasedCategory.whiskerRight N H).toNatTrans =
      transformationFunctor N.toNatTrans ⋙ H.toFunctor := by
  refine CategoryTheory.Functor.hext (fun ⟨i, x⟩ => by fin_cases i <;> rfl)
    fun ⟨i, x⟩ ⟨j, y⟩ ⟨v, n⟩ => ?_
  fin_cases i <;> fin_cases j
  · exact heq_of_eq ((congrArg (· ≫ _) (H.toFunctor.map_id _).symm).trans
      (H.toFunctor.map_comp _ _).symm)
  · exact heq_of_eq (H.toFunctor.map_comp _ _).symm
  · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom v) (by decide)
  · exact heq_of_eq ((congrArg (· ≫ _) (H.toFunctor.map_id _).symm).trans
      (H.toFunctor.map_comp _ _).symm)

/-- A transformation restricted along a morphism. -/
theorem transformationFunctor_whiskerLeft (K : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    {F G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory} (N : F ⟶ G) :
    transformationFunctor (BasedCategory.whiskerLeft K N).toNatTrans =
      (𝟭 (Fin 2)).prod K.toFunctor ⋙ transformationFunctor N.toNatTrans := by
  refine CategoryTheory.Functor.hext (fun ⟨i, x⟩ => by fin_cases i <;> rfl)
    fun ⟨i, x⟩ ⟨j, y⟩ ⟨v, n⟩ => ?_
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom v) (by decide)
  · rfl

end Functors

variable {k : Type u} [Field k] [CharZero k] {X Y Z : ClassicalPrestack k}

/-- Inverse images compose. -/
theorem hoPull_deRham (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    hoPull (deRhamMap G) ⋙ hoPull (deRhamMap F) = hoPull (deRhamMap (F.comp G)) :=
  (SatakeTheory.StableHomotopy.map_comp _ _).symm.trans
    (congrArg (SatakeTheory.StableHomotopy.map _ _) (Prestack.underlyingPullback_comp _ _).symm)

section Edges

variable {F G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} (N : F ⟶ G)

/-- The homotopy of inverse images. -/
abbrev crystalHomotopy : (Prestack.QCoh Y.deRham : SSet.{u + 1}) ⊗ Δ[1] ⟶
    (Prestack.QCoh X.deRham : SSet.{u + 1}) :=
  Prestack.pullbackHomotopy
    (transformationHomotopy N.toNatTrans (transformationFunctor_comp_p N))
    (transformationHomotopy_proj _ _)

/-- The edge from one inverse image of a crystal to the other. -/
def crystalEdge (b : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌) :
    Edge ((Prestack.underlyingPullback (deRhamMap F)).app _ b)
      ((Prestack.underlyingPullback (deRhamMap G)).app _ b) :=
  let C : SSet.QCat.{u + 1} := ⟨_, (isStableCategory_qcoh Y.deRham).quasicategory⟩
  let D : SSet.QCat.{u + 1} := ⟨_, (isStableCategory_qcoh X.deRham).quasicategory⟩
  TwoCells.componentEdge (C := C) (D := D)
    (f := ObjectProperty.homMk (Prestack.underlyingPullback (deRhamMap F)))
    (g := ObjectProperty.homMk (Prestack.underlyingPullback (deRhamMap G))) (crystalHomotopy N)
    (ι₀_pullbackHomotopy_transformationHomotopy _ _)
    (ι₁_pullbackHomotopy_transformationHomotopy _ _) b

/-- The edge is the value of the homotopy. -/
theorem crystalEdge_edge (b : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌) :
    (crystalEdge N b).edge =
      SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ crystalHomotopy N) :=
  rfl

/-- **A transformation of morphisms of prestacks is invertible on crystals.** -/
theorem isIso_crystalTransformation : IsIso (crystalTransformation N) := by
  have := (isStableCategory_qcoh X.deRham).quasicategory
  have := quasicategory_dgAlgebra k
  have h : IsInvertibleTransformation (crystalHomotopy N) :=
    Prestack.isInvertibleTransformation_pullbackHomotopy (isCoCartesianFamily_moduleFamilyProj k)
      (transformationHomotopy N.toNatTrans (transformationFunctor_comp_p N))
      (transformationHomotopy_proj _ _)
  have : ∀ x, IsIso ((crystalTransformation N).app x) := fun x => by
    obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
    exact (isInvertibleEdge_iff_isIso_class (crystalEdge N b)).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (crystalEdge_edge N b).symm (h b))
  exact NatIso.isIso_of_isIso_app _

end Edges

/-- The edge of the restriction of a transformation. -/
theorem underlyingPullback_crystalEdge (K : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    {F G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory} (N : F ⟶ G)
    (b : (Prestack.QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.underlyingPullback (deRhamMap K)).app _ (crystalEdge N b).edge =
      (crystalEdge (BasedCategory.whiskerLeft K N) b).edge := by
  have h : crystalHomotopy (BasedCategory.whiskerLeft K N) =
      crystalHomotopy N ≫ Prestack.underlyingPullback (deRhamMap K) := by
    refine Prestack.pullbackHomotopy_precomp (deRhamMap K) _ _ _ ?_
    ext d z
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact congrArg (Functor.prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv z.2)).toFunctor
      z.1.1.1 ⋙ ·) (transformationFunctor_whiskerLeft K N)
  rw [crystalEdge_edge, crystalEdge_edge, h, ← Category.assoc]
  exact (SSet.yonedaEquiv_comp _ _).symm

/-- The edge of an inverse image. -/
theorem crystalEdge_underlyingPullback {F G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} (N : F ⟶ G)
    (H : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (b : (Prestack.QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌) :
    (crystalEdge N ((Prestack.underlyingPullback (deRhamMap H)).app _ b)).edge =
      (crystalEdge (BasedCategory.whiskerRight N H) b).edge := by
  rw [crystalEdge_edge, crystalEdge_edge]
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ =>
    NFin.{u + 1}.map r.op b.1.1.2) (Subsingleton.elim _ _))))
  apply Functor.HomObj.ext
  funext m f
  ext z
  refine congrArg₂ (fun g y => b.1.1.1.app m g y) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) rfl))
  exact congrArg (Functor.prod' _ _ ⋙ ·) (transformationFunctor_whiskerRight N H).symm

/-- **Restriction along a morphism of prestacks restricts the transformation.** -/
theorem map_crystalTransformation_app (K : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    {F G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory} (N : F ⟶ G)
    (M : StableHomotopy (isStableCategory_qcoh Z.deRham)) :
    (hoPull (deRhamMap K)).map ((crystalTransformation N).app M) =
      eqToHom (Functor.congr_obj (hoPull_deRham K F) M) ≫
        (crystalTransformation (BasedCategory.whiskerLeft K N)).app M ≫
          eqToHom (Functor.congr_obj (hoPull_deRham K G) M).symm := by
  obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective M
  exact hoFunctor_map_edgeHoClass (Prestack.underlyingPullback (deRhamMap K)) (crystalEdge N b)
    (crystalEdge (BasedCategory.whiskerLeft K N) b) (underlyingPullback_crystalEdge K N b)

/-- **At an inverse image the transformation is that of the composites.** -/
theorem crystalTransformation_app_hoPull {F G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (N : F ⟶ G) (H : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (M : StableHomotopy (isStableCategory_qcoh Z.deRham)) :
    (crystalTransformation N).app ((hoPull (deRhamMap H)).obj M) =
      eqToHom (Functor.congr_obj (hoPull_deRham F H) M) ≫
        (crystalTransformation (BasedCategory.whiskerRight N H)).app M ≫
          eqToHom (Functor.congr_obj (hoPull_deRham G H) M).symm := by
  obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective M
  exact edgeHoClass_eq_of_edge_eq (crystalEdge N _)
    (crystalEdge (BasedCategory.whiskerRight N H) b) (crystalEdge_underlyingPullback N H b)

end SatakeTheory.MainEquivalence

end
