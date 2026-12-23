import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.LiftDiagram

/-!
# Algebras with rigid carriers

Let `w` be a coCartesian fibration over `V`.  A diagram in `V` on the pairs of simplices over a
given pair, a bimodule of algebras with two multiplications say, contains a simplicial object for
every letter of the first direction.  The lifts of its values form an infinity-category with a
tensor product.  The diagram has rigid carriers if these are all rigid.

## Main definitions and results

* `Supplements.HasRigidCarriers`
* `Supplements.isRigid_liftDiagram_congr`: equivalent diagrams are rigid together.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat
open SSet hiding core coreMap

noncomputable section

namespace Supplements

attribute [local instance] uliftCategory

variable {I J : Type u} [Category.{0} I] [Category.{0} J] {V W : SSet.{u}} {w : W ⟶ V}

section Time

variable (I) in
/-- The chains of the product with an arrow, as chains with a time. -/
def chainInTime : nerve (I × ULift.{u} (Fin 2)) ⟶ nerve I ⊗ Δ[1] :=
  lift (nerveMap (CategoryTheory.Prod.fst _ _))
    { app := fun _ => ↾fun x => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun i => (x.obj i).2.down, fun _ _ h =>
          leOfHom (ULift.downFunctor.map (x.map (homOfLE h)).2)⟩)
      naturality := fun _ _ _ => rfl }

variable (I) in
/-- The objects at a time. -/
abbrev objectsAt (i : Fin 2) : I ⥤ I × ULift.{u} (Fin 2) :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj ⟨i⟩)

variable (I) in
/-- Time passes. -/
def passTime : objectsAt I 0 ⟶ objectsAt I 1 where
  app d := (𝟙 d, ULift.upFunctor.map (homOfLE (Fin.zero_le 1)))
  naturality _ _ f := Prod.ext ((Category.comp_id f).trans (Category.id_comp f).symm)
    (Subsingleton.elim _ _)

/-- The chains at the start. -/
theorem objectsAt_zero_comp : nerveMap (objectsAt I 0) ≫ chainInTime I = ι₀ := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine Prod.ext rfl ?_
  exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))

/-- The chains at the end. -/
theorem objectsAt_one_comp : nerveMap (objectsAt I 1) ≫ chainInTime I = ι₁ := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine Prod.ext rfl ?_
  exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))

end Time

/-- The lifts along a line do not change when the diagram is restricted. -/
theorem isRigid_liftDiagram_restrict (hw : IsCoCartesianFibration w) (A : nerve I ⟶ V) (G : J ⥤ I)
    (R : SimplexCategoryᵒᵖ ⥤ J) :
    IsRigid (R ⋙ liftDiagram w (nerveMap G ≫ A)) ↔ IsRigid ((R ⋙ G) ⋙ liftDiagram w A) :=
  (isRigid_iff (Functor.whiskerLeft R (restrictLiftDiagram hw A G))
    (fun _ => quasicategory_liftDiagram hw _ _) (fun _ => quasicategory_liftDiagram hw _ _)
    fun _ => isEquivalence_restrictLiftDiagram hw _ _ _).symm

/-- **Equivalent diagrams are rigid together.** -/
theorem isRigid_liftDiagram_congr [Quasicategory V] (hw : IsCoCartesianFibration w)
    {A A' : nerve I ⟶ V} (h : AreNaturallyEquivalent A A') (R : SimplexCategoryᵒᵖ ⥤ I) :
    IsRigid (R ⋙ liftDiagram w A) ↔ IsRigid (R ⋙ liftDiagram w A') := by
  obtain ⟨H, rfl, rfl, hH⟩ := h
  rw [← objectsAt_zero_comp, ← objectsAt_one_comp, Category.assoc, Category.assoc,
    isRigid_liftDiagram_restrict hw, isRigid_liftDiagram_restrict hw]
  refine isRigid_iff (Functor.whiskerRight (Functor.whiskerLeft R (passTime I)) _)
    (fun _ => quasicategory_liftDiagram hw _ _) (fun _ => quasicategory_liftDiagram hw _ _)
    fun k => isEquivalence_liftDiagram_map hw _ _ ?_
  refine (congrArg V.IsInvertibleEdge (congrArg (H.app (op ⦋1⦌)) (Prod.ext ?_ ?_))).mp
    ((isInvertibleEdge_iff_edge _).1 (hH (nerveEquiv.symm (R.obj k))))
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl

variable {K : Fin 2 → SimplexCategory}

/-- A pair of objects of the simplex category. -/
def linePair (a b : SimplexCategory) : Fin 2 → SimplexCategory := fun i =>
  match i with
  | 0 => a
  | 1 => b

/-- A map from a pair. -/
def linePairHom {a b : SimplexCategory} (f : a ⟶ K 0) (g : b ⟶ K 1) : linePair a b ⟶ K := fun i =>
  match i with
  | 0 => f
  | 1 => g

/-- The line of the pairs of simplices over `K` at a letter of the first direction and the first
vertex of the second one. -/
def letterLine {a : SimplexCategory} (ξ : a ⟶ K 0) :
    SimplexCategoryᵒᵖ ⥤ (Over (DeltaN.of.{u} K))ᵒᵖ :=
  Functor.op
    { obj := fun b => Over.mk (Y := DeltaN.of.{u} (linePair a b))
        (linePairHom ξ (b.const (K 1) 0) : _ ⟶ DeltaN.of.{u} K)
      map := fun {b b'} f => Over.homMk (linePairHom (K := linePair a b') (𝟙 a) f :
          DeltaN.of.{u} _ ⟶ DeltaN.of.{u} _) (by
        funext i
        match i with
        | 0 => exact Category.id_comp ξ
        | 1 => rfl)
      map_id := fun b => Over.OverMorphism.ext (by
        funext i
        match i with
        | 0 => rfl
        | 1 => rfl)
      map_comp := fun f g => Over.OverMorphism.ext (by
        funext i
        match i with
        | 0 => exact (Category.id_comp _).symm
        | 1 => rfl) }

/-- A diagram on the pairs of simplices over `K` has rigid carriers if for every letter of the first
direction the lifts of its values form a rigid monoidal infinity-category. -/
def HasRigidCarriers (w : W ⟶ V) (D : NDelta.over.{u} K ⟶ V) : Prop :=
  ∀ ξ : ⦋1⦌ ⟶ K 0, IsRigid (letterLine ξ ⋙ liftDiagram w D)

/-- Equivalent diagrams have rigid carriers together. -/
theorem hasRigidCarriers_congr [Quasicategory V] (hw : IsCoCartesianFibration w)
    {D D' : NDelta.over.{u} K ⟶ V} (h : AreNaturallyEquivalent D D') :
    HasRigidCarriers w D ↔ HasRigidCarriers w D' :=
  forall_congr' fun _ => isRigid_liftDiagram_congr hw h _

end Supplements

end
