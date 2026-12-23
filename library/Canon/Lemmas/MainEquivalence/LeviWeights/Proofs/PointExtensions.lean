import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.PairsLocality
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingStackOfEquivalence
import Canon.Lemmas.InfinityCat.BaseProductFibres

/-!
# Extensions of morphisms of prestacks in groupoids

Let the points of prestacks in groupoids map to prestacks over animated algebras. A map of the
latter extends a morphism of the former if it agrees with it on points, up to homotopy over the
algebras. If the target is a derived stack and the source is universal such a map exists and is
unique up to homotopy. The same holds if the source is a product of two universal stacks, with the
pairs of points over the same algebras.

## Main definitions

* `SatakeTheory.MainEquivalence.IsExtension`: maps that extend a morphism.
* `SatakeTheory.MainEquivalence.pairPoints`: the pairs of points in a product.

## Main results

* `SatakeTheory.MainEquivalence.IsExtension.comp`, `SatakeTheory.MainEquivalence.IsExtension.lift`
* `SatakeTheory.MainEquivalence.exists_isExtension`
* `SatakeTheory.MainEquivalence.IsExtension.areNaturallyEquivalentOver`
* `SatakeTheory.MainEquivalence.isLocalAlong_pairPoints`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat InfinityCat.LeftLocalization DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {X Y T S : ClassicalPrestack k} {W V U P : Prestack k}

/-- The map `f` *extends* the morphism `F` of prestacks in groupoids, whose points map to its source
and its target. -/
def IsExtension (η : X.animatedPoints ⟶ W.obj) (ζ : Y.animatedPoints ⟶ V.obj)
    (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (f : W ⟶ V) : Prop :=
  AreNaturallyEquivalentOver V.proj (η.left ≫ Hom.points f) ((animatedPointsMap F).left ≫ ζ.left)

variable {η : X.animatedPoints ⟶ W.obj} {ζ : Y.animatedPoints ⟶ V.obj}
  {θ : T.animatedPoints ⟶ U.obj} {F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}

/-- Extensions compose. -/
theorem IsExtension.comp {G : Y.toBasedCategory ⥤ᵇ T.toBasedCategory} {f : W ⟶ V} {g : V ⟶ U}
    (hf : IsExtension η ζ F f) (hg : IsExtension ζ θ G g) :
    IsExtension η θ (F.comp G) (f ≫ g) := by
  have := animatedAlgebras.quasicategory k
  have := U.property.innerFibration
  have hq := U.property.isCoCartesianFibration
  refine CatTransfer.areNaturallyEquivalentOver_trans hq
    (G := (animatedPointsMap F).left ≫ ζ.left ≫ Hom.points g) ?_
    (CatTransfer.areNaturallyEquivalentOver_comp_left (animatedPointsMap F).left hg)
  exact CatTransfer.areNaturallyEquivalentOver_comp_right (r := U.proj) (Hom.points g)
    (Hom.points_proj g) hf

/-- A map that agrees with a morphism on points extends it. -/
theorem isExtension_of_eq {f : W ⟶ V} (h : η ≫ f.hom = animatedPointsMap F ≫ ζ) :
    IsExtension η ζ F f := by
  have := V.property.innerFibration
  have e : η.left ≫ Hom.points f = (animatedPointsMap F).left ≫ ζ.left :=
    congrArg CommaMorphism.left h
  rw [IsExtension, e]
  exact CatTransfer.areNaturallyEquivalentOver_rfl _

/-- A morphism to a prestack that is local along the points of the source has an extension. -/
theorem exists_isExtension (h : IsLocalAlong η V.obj) (ζ : Y.animatedPoints ⟶ V.obj)
    (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) : ∃ f : W ⟶ V, IsExtension η ζ F f := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨f, hf⟩ := h.exists_comp_areNaturallyEquivalentOver V.property (animatedPointsMap F ≫ ζ)
  exact ⟨ObjectProperty.homMk f, hf⟩

/-- **Extensions are unique** up to homotopy. -/
theorem IsExtension.areNaturallyEquivalentOver (h : IsLocalAlong η V.obj) {f g : W ⟶ V}
    (hf : IsExtension η ζ F f) (hg : IsExtension η ζ F g) :
    AreNaturallyEquivalentOver V.proj (Hom.points f) (Hom.points g) := by
  have := animatedAlgebras.quasicategory k
  have hq := V.property.isCoCartesianFibration
  exact IsLocalAlong.areNaturallyEquivalentOver V.property h
    (CatTransfer.areNaturallyEquivalentOver_trans hq hf
      (CatTransfer.areNaturallyEquivalentOver_symm hq hg))

section Pairs

variable {R₁ : S.toBasedCategory ⥤ᵇ X.toBasedCategory} {R₂ : S.toBasedCategory ⥤ᵇ Y.toBasedCategory}

/-- Pairs of points, in the product of two prestacks. -/
def pairPoints (η : X.animatedPoints ⟶ W.obj) (ζ : Y.animatedPoints ⟶ V.obj)
    (R₁ : S.toBasedCategory ⥤ᵇ X.toBasedCategory) (R₂ : S.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    S.animatedPoints ⟶ (prod W V).obj :=
  baseProd.lift (animatedPointsMap R₁ ≫ η) (animatedPointsMap R₂ ≫ ζ)

theorem pairPoints_fst : (pairPoints η ζ R₁ R₂).left ≫ pullback.fst W.obj.hom V.obj.hom =
    (animatedPointsMap R₁).left ≫ η.left :=
  pullback.lift_fst _ _ _

theorem pairPoints_snd : (pairPoints η ζ R₁ R₂).left ≫ pullback.snd W.obj.hom V.obj.hom =
    (animatedPointsMap R₂).left ≫ ζ.left :=
  pullback.lift_snd _ _ _

theorem isExtension_fst : IsExtension (pairPoints η ζ R₁ R₂) η R₁ (prod.fst W V) :=
  isExtension_of_eq (baseProd.lift_fst _ _)

theorem isExtension_snd : IsExtension (pairPoints η ζ R₁ R₂) ζ R₂ (prod.snd W V) :=
  isExtension_of_eq (baseProd.lift_snd _ _)

/-- The pair of two extensions is an extension. -/
theorem IsExtension.lift {G : T.toBasedCategory ⥤ᵇ S.toBasedCategory} {f : U ⟶ W} {g : U ⟶ V}
    (hf : IsExtension θ η (G.comp R₁) f) (hg : IsExtension θ ζ (G.comp R₂) g) :
    IsExtension θ (pairPoints η ζ R₁ R₂) G (prod.lift f g) := by
  have := animatedAlgebras.quasicategory k
  exact areNaturallyEquivalentOver_pairs W.property V.property
    ((congrArg₂ (AreNaturallyEquivalentOver W.proj)
      ((Category.assoc _ _ _).trans (congrArg (θ.left ≫ ·) (pullback.lift_fst _ _ _)))
      ((Category.assoc _ _ _).trans (congrArg ((animatedPointsMap G).left ≫ ·)
        (pairPoints_fst (R₂ := R₂))))).mpr hf)
    ((congrArg₂ (AreNaturallyEquivalentOver V.proj)
      ((Category.assoc _ _ _).trans (congrArg (θ.left ≫ ·) (pullback.lift_snd _ _ _)))
      ((Category.assoc _ _ _).trans (congrArg ((animatedPointsMap G).left ≫ ·)
        (pairPoints_snd (R₁ := R₁))))).mpr hg)

end Pairs

end SatakeTheory.MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y S : ClassicalPrestack k} {W V P : Prestack k}
  {η : X.animatedPoints ⟶ W.obj} {ζ : Y.animatedPoints ⟶ V.obj}
  {R₁ : S.toBasedCategory ⥤ᵇ X.toBasedCategory} {R₂ : S.toBasedCategory ⥤ᵇ Y.toBasedCategory}

/-- **Derived stacks are local along the pairs of points** in a product of universal stacks. -/
theorem isLocalAlong_pairPoints (hη : IsUniversalMapTo IsDerivedStack η)
    (hζ : IsUniversalMapTo IsDerivedStack ζ)
    (sq : IsPullback (pointsMap R₂) (pointsMap R₁) Y.pointsProjection X.pointsProjection)
    (hP : IsDerivedStack P.obj) : IsLocalAlong (pairPoints η ζ R₁ R₂) P.obj :=
  X.isLocalAlong_pairs_of_isUniversalMapTo (isEquivalence_toAnimated k) (fun _ => inferInstance)
    sq hη hζ P.property
    (fun _ hZ => isDerivedStack_mappingFibration_of_isEquivalence (isEquivalence_toAnimated k)
      hZ hP)
    _ pairPoints_fst pairPoints_snd

end SatakeTheory.MainEquivalence

end
