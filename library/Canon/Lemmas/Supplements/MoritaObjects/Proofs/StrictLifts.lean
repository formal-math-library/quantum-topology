/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Diagrams.FirstObject
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialModels
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsMap
import Canon.Lemmas.Supplements.MoritaObjects.FamilyLifts
import Canon.Lemmas.Supplements.MoritaObjects.StrictFamily
import Canon.Lemmas.Links.Proofs.HigherCat.HomotopyPullback
import Canon.Lemmas.FurtherNotions.AffineLine.PointFamilies
import Canon.Lemmas.FurtherNotions.AffineLine.StrictPoints

/-!
# Lifts of families of strict diagrams to pointed spaces

A functor `Φ` from a category `A` to strict diagrams of Kan complexes on the opposite of `Δⁿ` gives
a family of diagrams in the infinity-category of spaces over the nerve of `A`.  Over a simplex of
`A` and an object `I` of `Δⁿ`, a point of the value at the first object and at `I` moves along the
arrows from there, so it gives a lift to pointed spaces.  The first object and the identity of `I`
are initial, so the lifts are the points of that value.

## Main definition and result

* `Supplements.strictLifts Φ h`: the lifts that the points of the values give.
* `Supplements.areWeaklyEquivalent_liftFamilies_strictFamily`: these are all lifts.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat InfinityCat InfinityFoundations
open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

namespace InfinityCat.mapOver

variable {S T X B Z Z' : SSet.{u}} {p : S ⟶ B} {π : T ⟶ B} {q : X ⟶ B}

/-- Restricting the lifts that a map classifies. -/
theorem comp_curry_eq {i : S ⟶ T} (hi : i ≫ π = p) (g : Z' ⟶ Z) {f : S ⊗ Z ⟶ X} {f' : T ⊗ Z' ⟶ X}
    (hf : f ≫ q = fst S Z ≫ p) (hf' : f' ≫ q = fst T Z' ≫ π) (h : S ◁ g ≫ f = i ▷ Z' ≫ f') :
    g ≫ curry p q f hf = curry π q f' hf' ≫ precomp i hi q := by
  refine hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_curry_ev, h,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_precomp_ev,
    whisker_exchange_assoc, whiskerLeft_curry_ev]

/-- The values at a vertex of the lifts that a map classifies. -/
theorem curry_pointIso (f : S ⊗ Z ⟶ X) (hf : f ≫ q = fst S Z ≫ p) {v : S _⦋0⦌} {t : B _⦋0⦌}
    (hv : SSet.const v ≫ p = (SSet.const t : Δ[0] ⟶ B)) :
    (curry p q f hf ≫ precomp _ hv q ≫ (pointIso q t).hom) ≫ pullback.fst _ _ =
      lift (SSet.const v) (𝟙 Z) ≫ f := by
  have h (Y : SSet.{u}) (c : Z ⟶ Y) :
      c ≫ lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
        lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ Δ[0] ◁ c :=
    CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  simp only [pointIso, Category.assoc, pullback.lift_fst]
  rw [← Category.assoc, ← Category.assoc, h, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, whiskerLeft_precomp_ev, whisker_exchange_assoc, whiskerLeft_curry_ev,
    ← Category.assoc, lift_whiskerRight, SSet.comp_const]

end InfinityCat.mapOver

namespace Supplements

section Coslice

variable {J : Type u} [SmallCategory J] (F : J ⥤ SSet.{u})

/-- The points of a value, moved to the objects under it. -/
def coslicePoints (j : J) : nerve (Under j) ⊗ F.obj j ⟶ relativeNerve F where
  app d := ↾fun p =>
    ({ chain := (p.1 : ComposableArrows (Under j) d.unop.len) ⋙ Under.forget j
       family := fun k θ => (F.map ((p.1 : ComposableArrows (Under j) d.unop.len).obj
        (θ.toOrderHom (Fin.last k.len))).hom).app (op k) ((F.obj j).map θ.op p.2)
       compat := fun k l ψ θ => by
        let c : ComposableArrows (Under j) d.unop.len := p.1
        let f := c.map (homOfLE (θ.toOrderHom.monotone
          (Fin.le_last (ψ.toOrderHom (Fin.last l.len)))))
        have h := ConcreteCategory.congr_hom (congr_app ((F.map_comp _ _).symm.trans
          (congrArg F.map (Under.w f))) (op l)) ((F.obj j).map (ψ ≫ θ).op p.2)
        refine h.trans ?_
        rw [op_comp, Functor.map_comp_apply]
        exact NatTrans.naturality_apply (F.map _) ψ.op _ } : RelativeNerveSimplex F d.unop)
  naturality d e φ := by
    refine ConcreteCategory.hom_ext _ _ fun p => RelativeNerveSimplex.ext ?_ ?_
    · rfl
    · refine heq_of_eq (funext fun k => funext fun θ => congrArg ((F.map _).app (op k)) ?_)
      exact ((F.obj j).map_comp_apply φ θ.op p.2).symm

/-- Moving the points of a value along an arrow first. -/
theorem coslicePoints_comp {i j : J} (f : i ⟶ j) :
    nerveMap (Under.map f) ▷ F.obj i ≫ coslicePoints F i =
      nerve (Under j) ◁ F.map f ≫ coslicePoints F j := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p => RelativeNerveSimplex.ext ?_ ?_
  · rfl
  · refine heq_of_eq (funext fun k => funext fun θ => ?_)
    let g := ((p.1 : ComposableArrows (Under j) d.unop.len).obj (θ.toOrderHom (Fin.last k.len))).hom
    change (F.map (f ≫ g)).app (op k) ((F.obj i).map θ.op p.2) =
      (F.map g).app (op k) ((F.obj j).map θ.op ((F.map f).app d p.2))
    rw [F.map_comp, NatTrans.comp_app_apply, NatTrans.naturality_apply (F.map f) θ.op]

/-- The points of a value stay at the identity. -/
theorem coslicePoints_start (j : J) :
    lift (SSet.const (ComposableArrows.mk₀ (Under.mk (𝟙 j)))) (𝟙 _) ≫ coslicePoints F j =
      Monadicity.valueIncl F j := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => RelativeNerveSimplex.ext ?_ ?_
  · rfl
  · exact heq_of_eq (funext fun k => funext fun θ => rfl)

end Coslice

variable (A : Type (u + 1)) [Category.{u} A] (n : ℕ)

/-- The pairs of an object of `A` and one of `Δⁿ`, as a small category of the next universe. -/
abbrev FamilyIndex : Type (u + 1) :=
  AsSmall.{u + 1} (A × (DeltaN.{u + 1} n)ᵒᵖ)

/-- The nerve of the pairs. -/
def toFamilyIndex : nerve A ⊗ NDelta.{u + 1} n ⟶ nerve (FamilyIndex A n) where
  app d := ↾fun p => Functor.prod' (show ComposableArrows A d.unop.len from p.1)
    (show ComposableArrows (DeltaN.{u + 1} n)ᵒᵖ d.unop.len from p.2) ⋙ AsSmall.up
  naturality _ _ _ := rfl

/-- The first object of a simplex and the object of `Δⁿ`. -/
abbrev familyStart : (nerve A).Elements × (Fin n → SimplexCategory)ᵒᵖ ⥤ FamilyIndex A n :=
  (CobordismGeneral.FirstVertex.firstObject A).prod (DeltaN.lift n).op ⋙ AsSmall.up

variable {A n} (a : (nerve A).Elements × (Fin n → SimplexCategory)ᵒᵖ)

/-- A simplex of the shape over a simplex of `A` and an object of `Δⁿ`, as a chain of pairs. -/
abbrev shapeChain {d : SimplexCategoryᵒᵖ} (p : ((familyShapes (nerve A) n).obj a).unop.left.obj d) :
    ComposableArrows (FamilyIndex A n) d.unop.len :=
  (((familyShapes (nerve A) n).obj a).unop.hom ≫ toFamilyIndex A n).app d p

/-- The shape over a simplex of `A` and an object of `Δⁿ` lies under its first object. -/
def underStart :
    ((familyShapes (nerve A) n).obj a).unop.left ⟶ nerve (Under ((familyStart A n).obj a)) where
  app d := ↾fun p => (shapeChain a p).toUnder ((familyStart A n).obj a)
    (fun i => AsSmall.up.map (((a.1.2 : ComposableArrows A a.1.1.unop.len).map
      (homOfLE (Fin.zero_le _)), (p.2.obj i).unop.hom.op))) fun {i j} g => by
        refine (AsSmall.up.map_comp _ _).symm.trans (congrArg AsSmall.up.map (Prod.ext ?_ ?_))
        · exact ((a.1.2 : ComposableArrows A a.1.1.unop.len).map_comp _ _).symm
        · exact congrArg Quiver.Hom.op (Over.w (p.2.map g).unop)
  naturality _ _ _ := rfl

omit [Category.{u} A] in
/-- Functors to the objects under an object agree when their arrows do. -/
theorem toUnder_congr {S T : Type*} [Category* S] [Category* T] (F : S ⥤ T) {X : T}
    {f f' : ∀ Y, X ⟶ F.obj Y} (h : ∀ {Y Z : S} (g : Y ⟶ Z), f Y ≫ F.map g = f Z)
    (h' : ∀ {Y Z : S} (g : Y ⟶ Z), f' Y ≫ F.map g = f' Z) (e : ∀ Y, f Y = f' Y) :
    F.toUnder X f h = F.toUnder X f' h' := by
  obtain rfl : f = f' := funext e
  rfl

variable {a} in
/-- Restricting a shape moves its first object. -/
theorem underStart_naturality {b : (nerve A).Elements × (Fin n → SimplexCategory)ᵒᵖ} (f : a ⟶ b) :
    ((familyShapes (nerve A) n).map f).unop.left ≫ underStart a =
      underStart b ≫ nerveMap (Under.map ((familyStart A n).map f)) := by
  obtain ⟨⟨Δ, σ⟩, I⟩ := a
  obtain ⟨⟨Δ', σ'⟩, I'⟩ := b
  obtain ⟨⟨(θ : Δ ⟶ Δ'), h⟩, (g : I ⟶ I')⟩ := f
  obtain rfl : (nerve A).map θ σ = σ' := h
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_
  let a : (nerve A).Elements × (Fin n → SimplexCategory)ᵒᵖ := (⟨Δ, σ⟩, I)
  let b : (nerve A).Elements × (Fin n → SimplexCategory)ᵒᵖ := (⟨Δ', (nerve A).map θ σ⟩, I')
  let f : a ⟶ b := (⟨θ, rfl⟩, g)
  let G : ComposableArrows (Under ((familyStart A n).obj a)) d.unop.len :=
    (underStart a).app d (((familyShapes (nerve A) n).map f).unop.left.app d p)
  let G' : ComposableArrows (Under ((familyStart A n).obj a)) d.unop.len :=
    (nerveMap (Under.map ((familyStart A n).map f))).app d ((underStart b).app d p)
  refine toUnder_congr (shapeChain b p) (fun g => Under.w (G.map g)) (fun g => Under.w (G'.map g))
    fun i => ULift.ext _ _ (Prod.ext ?_ ?_)
  · exact ((σ : ComposableArrows A Δ.unop.len).map_comp _ _).trans
      (congrArg (· ≫ _) (Category.comp_id _)).symm
  · rfl

/-- The first vertex of the shape over a simplex of `A` and an object of `Δⁿ`. -/
def shapeStart : ((familyShapes (nerve A) n).obj a).unop.left _⦋0⦌ :=
  (SSet.stdSimplex.obj₀Equiv.symm 0,
    nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u + 1} a.2.unop)))))

/-- The first vertex of a shape is initial. -/
theorem leftAnodyne_shapeStart : SSet.leftAnodyne (SSet.const (shapeStart a) : Δ[0] ⟶ _) := by
  have h : IsIso (lift (𝟙 _) (𝟙 _) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[0]) :=
    ⟨fst _ _, lift_fst _ _, CartesianMonoidalCategory.hom_ext _ _
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  exact SSet.leftAnodyne.comp_mem (lift (𝟙 _) (𝟙 _)) _ (SSet.leftAnodyne.of_isIso _)
    (Published.Links.HomotopyPullback.leftAnodyne_tensorHom (leftAnodyne_vertexZero _)
      ((SSet.yonedaEquiv_symm_zero _).symm ▸ sectionArrows.leftAnodyne_vertex_of_isInitial
        (j₀ := op (Over.mk (𝟙 (DeltaN.of.{u + 1} a.2.unop))))
        (initialOpOfTerminal Over.mkIdTerminal)))

/-- The first vertex of a shape is the identity of its first object. -/
theorem underStart_shapeStart : (underStart a).app _ (shapeStart a) =
    ComposableArrows.mk₀ (Under.mk (𝟙 ((familyStart A n).obj a))) := by
  refine ComposableArrows.ext₀ (congrArg Under.mk (ULift.ext _ _ (Prod.ext ?_ ?_)))
  · exact (a.1.2 : ComposableArrows A a.1.1.unop.len).map_id 0
  · rfl

variable (Φ : A ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u})
  (h : ∀ a I, SSet.KanComplex ((Φ.obj a).obj I))

/-- The values of a family of strict diagrams, as a functor on the pairs. -/
abbrev familyValues : FamilyIndex A n ⥤ Kan.{u} :=
  AsSmall.down ⋙ strictValues Φ h

/-- The points of the first value, moved to the shape of a simplex of `A` and an object of `Δⁿ`. -/
def strictPoints : ((familyShapes (nerve A) n).obj a).unop.left ⊗
    (familyStart A n ⋙ FurtherNotions.liftedValues (familyValues Φ h)).obj a ⟶
      altSliceUnder SSet.kanComplexNerve.point.{u} :=
  underStart a ▷ _ ≫
    coslicePoints (FurtherNotions.liftedValues (familyValues Φ h)) ((familyStart A n).obj a) ≫
      FurtherNotions.pointsMap (familyValues Φ h)

/-- The moved points lie over the members of the family. -/
theorem strictPoints_projection : strictPoints a Φ h ≫ pointedSpacesProjection =
    fst _ _ ≫ ((familyShapes (nerve A) n).obj a).unop.hom ≫ strictFamily Φ h := by
  unfold strictPoints
  rw [Category.assoc, Category.assoc, FurtherNotions.pointsMap_projection]
  rfl

variable {a} in
/-- The moved points of a restricted shape. -/
theorem strictPoints_naturality {b : (nerve A).Elements × (Fin n → SimplexCategory)ᵒᵖ}
    (f : a ⟶ b) :
    ((familyShapes (nerve A) n).obj b).unop.left ◁
        (familyStart A n ⋙ FurtherNotions.liftedValues (familyValues Φ h)).map f ≫ strictPoints b Φ h =
      ((familyShapes (nerve A) n).map f).unop.left ▷ _ ≫ strictPoints a Φ h := by
  unfold strictPoints
  rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, underStart_naturality,
    comp_whiskerRight_assoc]
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (coslicePoints_comp (FurtherNotions.liftedValues (familyValues Φ h))
      ((familyStart A n).map f)).symm).trans (Category.assoc _ _ _)))

/-- At the first vertex the moved points are the value. -/
theorem strictPoints_start : lift (SSet.const (shapeStart a)) (𝟙 _) ≫ strictPoints a Φ h =
    Monadicity.valueIncl _ _ ≫ FurtherNotions.pointsMap (familyValues Φ h) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (coslicePoints_start (FurtherNotions.liftedValues (familyValues Φ h)) _))))
  rw [lift_whiskerRight, SSet.const_comp, underStart_shapeStart]
  rfl

/-- **The points of the values lift the members of the family** to pointed spaces. -/
def strictLifts : familyStart A n ⋙ FurtherNotions.liftedValues (familyValues Φ h) ⟶
    familyShapes (nerve A) n ⋙ (Over.map (strictFamily Φ h)).op ⋙
      liftsOver pointedSpacesProjection.{u} where
  app a := mapOver.curry _ _ (strictPoints a Φ h) (strictPoints_projection a Φ h)
  naturality _ _ f := mapOver.comp_curry_eq (Over.w ((Over.map (strictFamily Φ h)).map
    ((familyShapes (nerve A) n).map f).unop)) _ _ _ (strictPoints_naturality Φ h f)

/-- The lifts of a member of the family are the points of its first value. -/
theorem isWeakEquivalence_strictLifts : IsWeakEquivalence ((strictLifts Φ h).app a) := by
  let T := familyValues Φ h
  let i₀ := (familyStart A n).obj a
  let t := CoherentNerve.vertexOf (T.obj i₀)
  have ht : SSet.const (shapeStart a) ≫ ((familyShapes (nerve A) n).obj a).unop.hom ≫
      strictFamily Φ h = (SSet.const t : Δ[0] ⟶ _) := by
    let g : nerve (Under i₀) ⟶ nerve (FamilyIndex A n) := nerveMap (Under.forget i₀)
    exact (SSet.const_comp _ _).trans (congrArg SSet.const
      ((congrArg ((g ≫ FurtherNotions.spacesMap T).app _) (underStart_shapeStart a)).trans
        (CoherentNerve.nerveToCoherent_objVertex T i₀)))
  have hr := FurtherNotions.leftFibrations_pointedSpacesProjection.isWeakEquivalence_precomp _
    (leftAnodyne_shapeStart a) ht
  refine IsWeakEquivalence.of_comp_right (hr.comp (isWeakEquivalence_of_isIso
    (mapOver.pointIso pointedSpacesProjection t).hom)) ?_
  refine (congrArg IsWeakEquivalence ?_).mp (FurtherNotions.isWeakEquivalence_pointsMap T i₀ rfl ?_)
  · exact pullback.hom_ext ((pullback.lift_fst _ _ _).trans ((strictPoints_start a Φ h).symm.trans
      (mapOver.curry_pointIso _ (strictPoints_projection a Φ h) ht).symm))
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · rw [Category.assoc, FurtherNotions.pointsMap_projection, ← Category.assoc,
      Monadicity.valueIncl_proj, SSet.const_comp, CoherentNerve.nerveToCoherent_objVertex,
      SSet.comp_const]

/-- **The lifts of a family of strict diagrams to pointed spaces are the values**, naturally in the
parameters and the diagram. -/
theorem areWeaklyEquivalent_liftFamilies_strictFamily : CobordismProgram.AreWeaklyEquivalent
    (Functor.uncurry.obj (CobordismGeneral.FirstVertex.firstObject A ⋙ Φ ⋙
      (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, u}))
    (Functor.uncurry.obj (liftFamilies (strictFamily Φ h) pointedSpacesProjection.{u})) := by
  rw [liftFamilies, Functor.uncurry_obj_curry_obj]
  exact .rel _ _ ⟨strictLifts Φ h, fun a => isWeakEquivalence_strictLifts a Φ h⟩

end Supplements

end
