import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.AffineProjection
import Canon.Lemmas.SatakeTheory.HeckeAssembly.Proofs.TwistedProducts
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# The involution of sheaves given by a central involution

A central involution of a prestack in groupoids acts on the monoidal homotopy category of crystals
by a natural involution of the identity.  It is monoidal, commutes with pullback and is minus one
on a crystal exactly when its loops negate it.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.centralSign`: the involution;
* `SatakeTheory.CoarseFunctor.centralSign_tensor`: it is monoidal;
* `SatakeTheory.CoarseFunctor.map_centralSign`: it commutes with pullback;
* `SatakeTheory.CoarseFunctor.centralSign_eq_neg_iff`: the crystals on which it is minus one.
-/

universe w u v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry LanglandsSpectral LanglandsStatement
  LanglandsTheory.Hecke
open InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry.Prestack (qcohMonoidal)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Abstract

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- Let an additive functor carry an involution of an object to one that is minus one on an arrow.
If the arrow is zero on the retracts of the object on which the involution is minus one, then it is
zero. -/
theorem eq_zero_of_involution [IsIdempotentComplete C] (Φ : C ⥤ D) [Φ.Additive] {F : C}
    {t : F ⟶ F} (ht : t ≫ t = 𝟙 F) [IsIso (𝟙 F + 𝟙 F)] {Z : D} {f : Φ.obj F ⟶ Z}
    (hf : Φ.map t ≫ f = -f)
    (h : ∀ {G : C} (i : G ⟶ F) (r : F ⟶ G), i ≫ r = 𝟙 G → i ≫ t = -i → Φ.map i ≫ f = 0) :
    f = 0 := by
  let c : F ⟶ F := inv (𝟙 F + 𝟙 F)
  let d : F ⟶ F := 𝟙 F - t
  have hd : d ≫ d = (𝟙 F + 𝟙 F) ≫ d := by
    simp only [d, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.add_comp,
      Category.id_comp, Category.comp_id, ht]
    abel
  have hcd : d ≫ c = c ≫ d := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
    simp
  have he : (c ≫ d) ≫ c ≫ d = c ≫ d := by
    rw [Category.assoc, ← Category.assoc d c d, hcd, Category.assoc, hd, IsIso.inv_hom_id_assoc]
  obtain ⟨G, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split F (c ≫ d) he
  have hdt : d ≫ t = -d := by
    simp only [d, Preadditive.sub_comp, Category.id_comp, ht, neg_sub]
  have hi : i ≫ t = -i := by
    have : i = i ≫ c ≫ d := by rw [← hri, reassoc_of% hir]
    rw [this, Category.assoc, Category.assoc, hdt]
    simp
  have hz : Φ.map (c ≫ d) ≫ f = 0 := by
    rw [← hri, Φ.map_comp, Category.assoc, h i r hir hi, Limits.comp_zero]
  have hdf : Φ.map d ≫ f = Φ.map (𝟙 F + 𝟙 F) ≫ f := by
    simp only [d, Φ.map_sub, Φ.map_add, Φ.map_id, Preadditive.sub_comp, Preadditive.add_comp,
      Category.id_comp, hf, sub_neg_eq_add]
  rw [Φ.map_comp, Category.assoc, hdf, ← Category.assoc, ← Φ.map_comp, IsIso.inv_hom_id, Φ.map_id,
    Category.id_comp] at hz
  exact hz

end Abstract

section Operators

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} (hP : IsOperatorCategory P)
  (t : 𝟭 E ⟶ 𝟭 E) (ht : ∀ a, P.map (t.app a) = 𝟙 _)

/-- A transformation of the identity of a category of operators is monoidal. -/
theorem transHom_tensorColour (x y : Colour P) :
    transHom t ht (tensorColour hP x y) =
      tensorMap hP (transHom t ht x) (transHom t ht y) := by
  refine tensorColour_hom_ext hP ?_
  rw [combine_tensorMap]
  refine (t.naturality (combine hP (pairFst hP x y) (pairSnd hP x y)
    (disjoint_pairProj hP x y))).trans ?_
  refine (comp_combine hP _ _ _ (disjoint_pairProj hP x y)).trans (combine_congr hP ?_ ?_ _)
  · exact (t.naturality (pairFst hP x y)).symm
  · exact (t.naturality (pairSnd hP x y)).symm

end Operators

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) (Y : ClassicalPrestack k) (β : Y.baseCenter)
  (hβ : β * β = 1)

/-- **The involution of the monoidal homotopy category of crystals** given by a central
involution. -/
def centralSign (A : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y.deRham))) :
    A ⟶ A :=
  transHom (P := sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra Y.deRham))
    (sectionsCentre (moduleFamilyProj k) (Prestack.dgPoints.algebra Y.deRham)
      (centrePoints (involutionHom.{u} β hβ)) (lift_basePoint_centrePoints _)
      (centrePoints_algebra _) involution) (sectionsIndex_map_centre _ _ _ _ _ _) A

variable {A B : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y.deRham))}

/-- The involution is natural. -/
theorem centralSign_naturality (f : A ⟶ B) :
    f ≫ centralSign hm Y β hβ B = centralSign hm Y β hβ A ≫ f :=
  Subtype.ext ((sectionsCentre (moduleFamilyProj k) (Prestack.dgPoints.algebra Y.deRham)
      (centrePoints (involutionHom.{u} β hβ)) (lift_basePoint_centrePoints _)
      (centrePoints_algebra _) involution).naturality f.1)

/-- The involution squares to the identity. -/
theorem centralSign_comp_self (A) : centralSign hm Y β hβ A ≫ centralSign hm Y β hβ A = 𝟙 A := by
  have e := map_mul (sectionsCentre (moduleFamilyProj k) (Prestack.dgPoints.algebra Y.deRham)
    (centrePoints (involutionHom.{u} β hβ)) (lift_basePoint_centrePoints _)
    (centrePoints_algebra _)) involution involution
  rw [involution_mul_self, map_one] at e
  exact Subtype.ext ((CatCenter.mul_app _ _ A.1).symm.trans
    (congrArg (fun z : CatCenter _ => z.app A.1) e.symm))

/-- **The involution is monoidal.** -/
theorem centralSign_tensor (A B) : centralSign hm Y β hβ (A ⊗ B) =
    centralSign hm Y β hβ A ⊗ₘ centralSign hm Y β hβ B :=
  transHom_tensorColour (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y.deRham)) _ _ A B

variable {Y} {B : ClassicalPrestack k} (F : Y.toBasedCategory ⥤ᵇ B.toBasedCategory)

/-- **Pullback commutes with the involutions** of compatible central elements. -/
theorem map_centralSign (γ : B.baseCenter) (hγ : γ * γ = 1)
    (h : ∀ P, F.map (β.1.app P) = γ.1.app (F.obj P))
    (A : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm B.deRham))) :
    (Prestack.pullbackColourMap hm (ClassicalPrestack.deRhamMap F)).map (centralSign hm B γ hγ A) =
      centralSign hm Y β hβ
        ((Prestack.pullbackColourMap hm (ClassicalPrestack.deRhamMap F)).obj A) := by
  have hfG := centrePoints_natural (involutionHom.{u} β hβ) (involutionHom.{u} γ hγ) F
    fun m a => by
      obtain ⟨m⟩ := m
      rcases Int.units_eq_one_or m with rfl | rfl
      · rw [show (⟨1⟩ : ULift.{u + 1} ℤˣ) = 1 from rfl, map_one, map_one]
        exact F.map_id _
      · rw [involutionHom_neg_one, involutionHom_neg_one]
        exact h a
  have key : ∀ f : (Prestack.QCohTensor B.deRham : SSet.{u + 1}) ⟶ Prestack.QCohTensor Y.deRham,
      sectionsPullback (moduleFamilyProj k) (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap F))
        (Prestack.dgPointsMap_algebra _) = f →
      (hoFunctor.map f).toFunctor.map ((sectionsCentre (moduleFamilyProj k)
        (Prestack.dgPoints.algebra B.deRham) (centrePoints (involutionHom.{u} γ hγ))
        (lift_basePoint_centrePoints _) (centrePoints_algebra _) involution).app A.1) =
      (sectionsCentre (moduleFamilyProj k) (Prestack.dgPoints.algebra Y.deRham)
        (centrePoints (involutionHom.{u} β hβ)) (lift_basePoint_centrePoints _)
        (centrePoints_algebra _) involution).app ((hoFunctor.map f).toFunctor.obj A.1) := by
    rintro _ rfl
    exact sectionsFunctor_map_centre _ _ _ _ _ _ _ _ _ _ hfG _ _
  exact Subtype.ext (key _ (sectionsPullback_dgPointsMap _))

/-- **The involution is trivial on what is pulled back** along a map that kills it. -/
theorem centralSign_eq_id (h : ∀ P, F.map (β.1.app P) = 𝟙 _)
    (A : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm B.deRham))) :
    centralSign hm Y β hβ
      ((Prestack.pullbackColourMap hm (ClassicalPrestack.deRhamMap F)).obj A) = 𝟙 _ := by
  refine (map_centralSign hm β hβ F 1 (mul_one 1) (fun P => h P) A).symm.trans ?_
  have e : centralSign hm B 1 (mul_one 1) A = 𝟙 A := by
    have e₁ : (involutionHom.{u} (1 : B.baseCenter) (mul_one 1)) = 1 := by
      refine MonoidHom.ext fun m => ?_
      obtain ⟨m⟩ := m
      rcases Int.units_eq_one_or m with rfl | rfl
      · exact map_one _
      · exact involutionHom_neg_one _ _
    have key : ∀ (G : (Prestack.dgPoints B.deRham : SSet.{u + 1}) ⊗
        nerve (SingleObj (ULift.{u + 1} ℤˣ)) ⟶ Prestack.dgPoints B.deRham) (hG) (hGa),
        G = fst _ _ → (sectionsCentre (moduleFamilyProj k) (Prestack.dgPoints.algebra B.deRham)
          G hG hGa involution).app A.1 = 𝟙 _ := by
      rintro _ hG hGa rfl
      exact sectionsCentre_fst _ _ _ _
    exact Subtype.ext (key _ _ _ ((congrArg centrePoints e₁).trans centrePoints_one))
  rw [e, CategoryTheory.Functor.map_id]

attribute [local instance] quasicategory_sheaves preadditiveSheaves preadditiveSheafColours
  monoidalPreadditive_sheafColours

/-- **The crystals on which the involution is minus one** are those that its loops negate. -/
theorem centralSign_eq_neg_iff (F : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌) :
    centralSign hm Y β hβ ((sheafToColours hm Y.deRham).obj (SSet.hoObj F)) = -𝟙 _ ↔
      ∀ e ∈ automorphismLoops β.1.app, Prestack.IsNegatedBy Y.deRham F e :=
  (transHom_eq_neg_iff Y.deRham _ _ _ hm involution_mul_self F).trans
    (forall_isNegatedBy_iff Y β hβ F).symm

end SatakeTheory.CoarseFunctor

end
