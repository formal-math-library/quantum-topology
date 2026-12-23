import Canon.Lemmas.DerivedGeometry.FibreProductRange
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.GluedMap

/-!
# Evaluation of local systems at a rational point

A rational point of a scheme gives a section of its de Rham prestack, along which a family of
local systems is evaluated.  A trivial local system is evaluated to the identity, and a family that
is trivial on a chart through the point, such as the glued map, to its parameter.

## Main definitions

* `InfinityCat.mappingFibration.evalSection σ`
* `LanglandsStatement.pointSection p`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Simplicial
open DerivedGeometry InfinityCat Opposite

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.mappingFibration

open _root_.InfinityCat.mappingFibration

variable {S : SSet.{u}} {N N' W T : Over S}

/-- Evaluation of a mapping object along a section of its source. -/
def evalSection (σ : Over.mk (𝟙 S) ⟶ N) (W : Over S) : mappingFibration N W ⟶ W :=
  Over.homMk (U := mappingFibration N W)
    (V := Over.mk (pullback.snd (mappingFibration N W).hom N.hom ≫ N.hom))
    (pullback.lift (𝟙 _) ((mappingFibration N W).hom ≫ σ.left) (by
      rw [Category.id_comp, Category.assoc, Over.w σ]
      exact (Category.comp_id _).symm))
    (by
      refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
      rw [Category.assoc, Over.w σ]
      exact Category.comp_id _) ≫ eval N W

/-- A family evaluated along a section is its adjunct restricted along the section. -/
theorem comp_evalSection_left (σ : Over.mk (𝟙 S) ⟶ N) (f : T ⟶ mappingFibration N W) :
    (f ≫ evalSection σ W).left =
      pullback.lift (𝟙 _) (T.hom ≫ σ.left) (by
          rw [Category.id_comp, Category.assoc, Over.w σ]
          exact (Category.comp_id _).symm) ≫ (uncurry f).left := by
  simp only [evalSection, uncurry, Over.comp_left, Over.homMk_left]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (eval N W).left) ?_).trans
    (Category.assoc _ _ _))
  refine pullback.hom_ext ?_ ?_
  · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id,
      Category.id_comp]
  · simp only [Category.assoc, pullback.lift_snd]
    rw [← Category.assoc, Over.w f]

/-- Evaluation along a section that factors through `j` is evaluation after restriction. -/
theorem comp_evalSection_precomp (j : N' ⟶ N) (σ : Over.mk (𝟙 S) ⟶ N')
    (f : T ⟶ mappingFibration N W) :
    (f ≫ evalSection (σ ≫ j) W).left = ((f ≫ precomp j W) ≫ evalSection σ W).left := by
  rw [comp_evalSection_left, comp_evalSection_left, uncurry_precomp_left]
  refine (congrArg (· ≫ (uncurry f).left) ?_).trans (Category.assoc _ _ _)
  refine pullback.hom_ext ?_ ?_
  · rw [pullback.lift_fst, Category.assoc]
    erw [pullback.lift_fst]
    rw [pullback.lift_fst]
  · rw [pullback.lift_snd, Category.assoc]
    erw [pullback.lift_snd]
    rw [pullback.lift_snd_assoc, Over.comp_left, Category.assoc]

end SatakeTheory.RankOne.InfinityCat.mappingFibration

namespace SatakeTheory.RankOne.LanglandsStatement

open _root_.LanglandsStatement

variable {k : Type u} [CommRing k] {X U₁ : Over (Spec (CommRingCat.of k))}

/-- The point over every algebra of a rational point. -/
def pointElements (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    CommAlgCat.{u} k ⥤ ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements where
  obj R := ⟨R, Over.mkIdTerminal.from _ ≫ p⟩
  map {R S} f := CategoryOfElements.homMk ⟨R, _⟩ ⟨S, _⟩ f
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) (Over.mkIdTerminal.hom_ext _ _)))
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- The points of a rational point over reduced algebras lie over them. -/
theorem range_pointElements_le (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    SSet.Subcomplex.range (CartesianMonoidalCategory.lift
      (animatedAlgebras.reducedPiZero k ≫ nerveMap (pointElements p)) (𝟙 _)) ≤
        fibreProduct (ClassicalPrestack.ofFunctor
          ((Scheme.schemePoints (CommRingCat.of k)).obj X)).pointsProjection
          (animatedAlgebras.reducedPiZero k) :=
  range_lift_le_fibreProduct _ _ ((Category.assoc _ _ _).trans
    ((congrArg (animatedAlgebras.reducedPiZero k ≫ ·) rfl).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- The section of the de Rham prestack at a rational point. -/
def pointSection (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (schemeDeRham X).obj :=
  Over.homMk
    (SSet.Subcomplex.lift
      (CartesianMonoidalCategory.lift
        (animatedAlgebras.reducedPiZero k ≫ nerveMap (pointElements p)) (𝟙 _))
      (range_pointElements_le p))
    (by
      ext n a
      rfl)

/-- Functors into elements are equal when they agree on objects and over the base. -/
theorem elements_functor_ext {C : Type*} [Category C] {D : Type*} [Category D] {F : D ⥤ Type u}
    {G G' : C ⥤ F.Elements} (h : ∀ x, G.obj x = G'.obj x)
    (h' : G ⋙ CategoryOfElements.π F = G' ⋙ CategoryOfElements.π F) : G = G' :=
  CategoryTheory.Functor.ext h fun x y f ↦ (CategoryOfElements.π F).map_injective <| by
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact CategoryTheory.Functor.congr_hom h' f

/-- Maps to a de Rham prestack agree when their points do. -/
theorem hom_deRham_ext {Y : ClassicalPrestack k} {T : Over (animatedAlgebras k : SSet.{u + 1})}
    {σ τ : T ⟶ Y.deRham.obj}
    (h : σ.left ≫ (DerivedGeometry.fibreProduct Y.pointsProjection
        (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ =
      τ.left ≫ (DerivedGeometry.fibreProduct Y.pointsProjection
        (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _) : σ = τ := by
  refine Over.OverMorphism.ext ((cancel_mono (DerivedGeometry.fibreProduct Y.pointsProjection
    (animatedAlgebras.reducedPiZero k)).ι).1 (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_))
  · exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans (((Over.w σ).trans (Over.w τ).symm).trans
      (Category.assoc _ _ _).symm)

/-- The points of the image of a point of a de Rham prestack. -/
theorem deRhamMap_left_fst {Y Y' : ClassicalPrestack k}
    (F : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory) :
    (ClassicalPrestack.deRhamMap F).hom.left ≫ (DerivedGeometry.fibreProduct Y'.pointsProjection
        (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ =
      (DerivedGeometry.fibreProduct Y.pointsProjection
        (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ ≫ ClassicalPrestack.pointsMap F :=
  rfl

/-- The first component of a map to a part of a product. -/
theorem subcomplexLift_ι_fst {A B C : SSet.{u}} (S : (A ⊗ B).Subcomplex) (a : C ⟶ A) (b : C ⟶ B)
    (l : SSet.Subcomplex.range (CartesianMonoidalCategory.lift a b) ≤ S) :
    SSet.Subcomplex.lift (CartesianMonoidalCategory.lift a b) l ≫ S.ι ≫ fst A B = a :=
  rfl

/-- Sections of the de Rham prestack of a functor given by elements over every algebra are carried
by natural transformations. -/
theorem comp_deRhamMap_ofFunctorMap {F F' : CommAlgCat.{u} k ⥤ Type u} (α : F ⟶ F')
    {E : CommAlgCat.{u} k ⥤ F.Elements} {E' : CommAlgCat.{u} k ⥤ F'.Elements}
    (hE : E ⋙ CategoryOfElements.map α = E')
    {σ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      (ClassicalPrestack.ofFunctor F).deRham.obj}
    {σ' : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      (ClassicalPrestack.ofFunctor F').deRham.obj} {l h l' h'}
    (hσ : σ = Over.homMk (SSet.Subcomplex.lift (CartesianMonoidalCategory.lift
      (animatedAlgebras.reducedPiZero k ≫ nerveMap E) (𝟙 _)) l) h)
    (hσ' : σ' = Over.homMk (SSet.Subcomplex.lift (CartesianMonoidalCategory.lift
      (animatedAlgebras.reducedPiZero k ≫ nerveMap E') (𝟙 _)) l') h') :
    σ ≫ (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap α)).hom = σ' := by
  subst hE hσ hσ'
  refine hom_deRham_ext ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (deRhamMap_left_fst (ClassicalPrestack.ofFunctorMap α))).trans ?_))
  refine (congrArg (· ≫ ClassicalPrestack.pointsMap (ClassicalPrestack.ofFunctorMap α))
    (subcomplexLift_ι_fst _ _ _ l)).trans (Eq.trans ?_ (subcomplexLift_ι_fst _ _ _ l').symm)
  exact Category.assoc _ _ _

/-- The elements of a rational point lie over their algebras. -/
theorem pointElements_comp_π (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    pointElements p ⋙ CategoryOfElements.π _ = 𝟭 _ :=
  rfl

/-- Natural transformations keep the algebras of elements. -/
theorem elementsMap_comp_π {C : Type*} [Category C] {F F' : C ⥤ Type u} (α : F ⟶ F') :
    CategoryOfElements.map α ⋙ CategoryOfElements.π F' = CategoryOfElements.π F :=
  rfl

/-- The section of a point of a chart is the section of its image. -/
theorem pointSection_comp (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U₁) (c : U₁ ⟶ X) :
    pointSection p ≫ chartDeRhamMap c = pointSection (p ≫ c) := by
  have key : pointElements p ⋙
      CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map c) =
        pointElements (p ≫ c) := by
    refine elements_functor_ext (fun R ↦ ?_) ((Functor.assoc _ _ _).trans
      ((congrArg (pointElements p ⋙ ·) (elementsMap_comp_π _)).trans
        ((pointElements_comp_π p).trans (pointElements_comp_π (p ≫ c)).symm)))
    refine congrArg (Sigma.mk R) ?_
    exact Category.assoc (Over.mkIdTerminal.from ((algSpec (CommRingCat.of k)).obj (op R))) p c
  exact comp_deRhamMap_ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map c) key rfl rfl

end SatakeTheory.RankOne.LanglandsStatement
