import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.InfinityCat.ElementsVerticalHomotopy
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.ClassifiedPoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Forgetful.ReductionEdges

/-!
# The images of lifted points in the de Rham prestack

Let `q` be a natural map of the stack of a scheme to its de Rham prestack.  The image of a lifted
point of finite type is joined over its algebra, naturally, to the point of the scheme in the
reduced algebra: both are transports of the affine point along homotopic maps of animated
algebras, and classical points of the stack are the points of the scheme.

## Main results

* `DerivedGeometry.exists_edge_reducedTarget`: at one point.
* `DerivedGeometry.exists_homotopy_reductionPoints`: naturally in the point.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open SatakeTheory.RankOne.DerivedGeometry.DeRhamLine (finiteTypeAlgebras toReducedPoint)

section Vertex

/-- Equal composites take a simplex to equal simplices. -/
theorem app_app_eq_of_app_eq {A B C D : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ D} {g' : D ⟶ C}
    (h : f ≫ g = f' ≫ g') {n : SimplexCategoryᵒᵖ} (x : A.obj n) {y : D.obj n}
    (hy : f'.app n x = y) : g.app n (f.app n x) = g'.app n y := by
  subst hy
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) x

variable {B Z : SSet.{u}} {p : Z ⟶ B}

/-- In a left fibration two edges out of a point, over a composite and over its first side, give
an edge over the second side, so the ends of two lifts of that side are joined over an identity. -/
theorem exists_vertical_of_compStruct (hp : leftFibrations p) {z₀ z₁ z₁' z₂ z₂' : Z _⦋0⦌}
    (hz : z₁' = z₁) (e₁ : Edge z₀ z₁) (f₂ : Edge z₁' z₂) (e₃ : Edge z₀ z₂')
    {b₀ b₁ b₂ c₁ c₂ : B _⦋0⦌} {hb₁ : c₁ = b₁} {hb₂ : c₂ = b₂}
    {E₁ : Edge b₀ b₁} {E₂ : Edge c₁ c₂} {E₃ : Edge b₀ b₂}
    (s : Edge.CompStruct E₁ (E₂.ofEq hb₁ hb₂) E₃)
    (h₁ : p.app _ e₁.edge = E₁.edge) (h₂ : p.app _ f₂.edge = E₂.edge)
    (h₃ : p.app _ e₃.edge = E₃.edge) :
    ∃ e : Edge z₂ z₂', p.app _ e.edge = B.σ 0 (p.app _ z₂) := by
  subst hz hb₁ hb₂
  let e₂ := f₂
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hp.exists_triangle e₁.edge e₃.edge s.simplex
    (e₁.src_eq.trans e₃.src_eq.symm) (s.d₂.trans h₁.symm) (s.d₁.trans h₃.symm)
  let e₂' : Edge z₁' z₂' := Edge.mk (Z.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (Z.δ 0) hτ₂).trans e₁.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (Z.δ 0) hτ₁).trans e₃.tgt_eq))
  refine hp.exists_edge_vertical e₂ e₂' (h₂.trans ?_)
  exact (s.d₀.symm.trans (congrArg (B.δ 0) hτ).symm).trans (δ_naturality_apply p 0 τ).symm

/-- The edge of a lift of a homotopy lies over it, and the lift ends over its end. -/
theorem proj_component_pointwiseLifts {A K : SSet.{u}} {H : A ⊗ Δ[1] ⟶ B} {a : K ⟶ A} {m : K ⟶ Z}
    {h₀ h₁ : A ⟶ B} (hH₀ : ι₀ ≫ H = h₀) (hH₁ : ι₁ ≫ H = h₁)
    (L : (pointwiseLifts p H a m : SSet.{u}) _⦋0⦌) {x : A _⦋0⦌}
    (hx : a.app _ (pointwiseLifts.source.app _ L) = x) :
    p.app _ (MapEdge.component pointwiseLifts.homotopy pointwiseLifts.ι₀_homotopy
        (rfl : ι₁ ≫ pointwiseLifts.homotopy = _) L).edge =
      (MapEdge.component H hH₀ hH₁ x).edge ∧
    p.app _ (pointwiseLifts.target.app _ L) = h₁.app _ x := by
  subst hx hH₁
  constructor
  · change p.app _ (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, pointwiseLifts.homotopy_comp,
      lift_whiskerRight_assoc, SSet.const_comp, NatTrans.comp_app_apply]
  · have key := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pointwiseLifts.target_comp (p := p) (H := H) (a := a) (m := m)) (op ⦋0⦌)) L
    simp only [NatTrans.comp_app_apply] at key
    exact key

end Vertex

/-- Two successive maps of functors act on elements by their composite. -/
theorem elementsBaseMap_map_map {C : Type (u + 1)} [Category.{u} C] {E : Type (u + 1)}
    [Category.{u} E] {ι : C ⥤ E}
    {R R' : E ⥤ E} (α : 𝟭 E ⟶ R) (β : R ⟶ R') {S : E ⥤ Type u} (z : (ι ⋙ S).Elements) :
    (elementsBaseMap (ι ⋙ R') S).obj
      ((CategoryOfElements.map (Functor.whiskerRight (Functor.whiskerLeft ι β) S)).obj
        ((CategoryOfElements.map (Functor.whiskerRight (Functor.whiskerLeft ι α) S)).obj z)) =
      S.elementsMk (R'.obj (ι.obj z.1)) (S.map ((α ≫ β).app (ι.obj z.1)) z.2) := by
  refine congrArg (S.elementsMk (R'.obj (ι.obj z.1))) ?_
  change S.map (β.app (ι.obj z.1)) (S.map (α.app (ι.obj z.1)) z.2) =
    S.map (α.app (ι.obj z.1) ≫ β.app (ι.obj z.1)) z.2
  simp

variable {k : Type u} [Field k] [CharZero k]

/-- A point of finite type, in the reduction of its algebra. -/
abbrev toReductionPoint (X : Over (Spec (CommRingCat.of k))) :
    ((finiteTypeAlgebras k).ι ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj X).Elements ⥤
      ReductionPoint X :=
  CategoryOfElements.map (Functor.whiskerRight
    (Functor.whiskerLeft (finiteTypeAlgebras k).ι (CommAlgCat.toReduction.{u} k))
    ((Scheme.schemePoints (CommRingCat.of k)).obj X))

section Functor

variable (D : DiscreteHomotopy k) {Y : Prestack k} {Q : CommAlgCat.{u} k ⥤ Type u}
  {η : (nerve Q.Elements : SSet.{u + 1}) ⟶ Y.points}

/-- The reduced points of a resolution are the reduced components, as discrete algebras. -/
theorem reducedPoints_resolvedPoints (A : CommAlgCat.{u} k) :
    (animatedAlgebras.reducedPoints k).app (op ⦋0⦌)
      ((resolvedPoints k ≫ toAnimated k).app (op ⦋0⦌) (nerveEquiv.symm A)) =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (nerveEquiv.symm ((resolvedReduction k).obj A)) :=
  app_app_eq_of_app_eq (n := op ⦋0⦌) (resolvedPoints_reducedPoints k) (nerveEquiv.symm A)
    (ComposableArrows.ext₀ rfl)

omit [CharZero k] in
/-- The edge to the image lies over the reduction transformation. -/
theorem proj_component_image {θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hθ : animatedAlgebras.IsReductionTransformation k θ)
    {H : Y.points ⊗ Δ[1] ⟶ Y.points} {g : Y.points ⟶ Y.points}
    (hH : H ≫ Y.proj = Y.proj ▷ Δ[1] ≫ θ) (hH₀ : ι₀ ≫ H = 𝟙 _)
    (hH₁ : ι₁ ≫ H = g) {y : Y.points _⦋0⦌} {b : (animatedAlgebras k) _⦋0⦌}
    (hy : Y.proj.app _ y = b) :
    Y.proj.app _ (MapEdge.component H hH₀ hH₁ y).edge =
      (MapEdge.component θ hθ.1 hθ.2.1 b).edge := by
  change Y.proj.app _ (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hH, lift_whiskerRight_assoc, SSet.const_comp, hy]

omit [CharZero k] in
/-- A map of elements goes to an edge over the discrete map of algebras. -/
theorem proj_edgeMk_map
    (hη : η ≫ Y.proj = nerveMap (CategoryOfElements.π Q) ≫ animatedAlgebras.ofAlgebraFunctor k)
    {z z' : Q.Elements} (f : z ⟶ z') :
    Y.proj.app _ ((nerve.edgeMk f).map η).edge =
      ((nerve.edgeMk ((CategoryOfElements.π Q).map f)).map
        (animatedAlgebras.ofAlgebraFunctor k)).edge :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app hη (op ⦋1⦌)) (nerve.edgeMk f).edge).trans
    (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _)
      (nerveMap_app_mk₁ (CategoryOfElements.π Q) f))

/-- An element in the reduced components of the resolution of its algebra. -/
@[reducible] def reducedElement (z : Q.Elements) : Q.Elements :=
  Q.elementsMk ((resolvedReduction k).obj z.1) (Q.map ((toResolvedReduction k).app z.1) z.2)

/-- **The image of a lift of an element is joined to the element in the reduced algebra.** -/
theorem exists_edge_reducedTarget
    (hη : η ≫ Y.proj = nerveMap (CategoryOfElements.π Q) ≫ animatedAlgebras.ofAlgebraFunctor k)
    {q : Y ⟶ Prestack.deRham Y} (hq : Prestack.IsToDeRham q)
    (L : (pointwiseLifts Y.proj D.hom (nerveMap (CategoryOfElements.π Q)) η :
      SSet.{u + 1}) _⦋0⦌) {z : Q.Elements}
    (hL : pointwiseLifts.source.app (op ⦋0⦌) L = ComposableArrows.mk₀ z) :
    ∃ e : Edge ((Prestack.Hom.points q ≫ toReducedPoint Y).app (op ⦋0⦌)
          (pointwiseLifts.target.app (op ⦋0⦌) L))
        (η.app (op ⦋0⦌) (ComposableArrows.mk₀ (reducedElement z))),
      Y.proj.app _ e.edge = (animatedAlgebras k).σ 0 (Y.proj.app _
        ((Prestack.Hom.points q ≫ toReducedPoint Y).app (op ⦋0⦌)
          (pointwiseLifts.target.app (op ⦋0⦌) L))) := by
  obtain ⟨θ, hθ, H, hH, hH₀, hH₁⟩ := hq
  obtain ⟨A, x, rfl⟩ : ∃ A x, z = Q.elementsMk A x := ⟨z.1, z.2, rfl⟩
  have hA := reducedPoints_resolvedPoints (k := k) A
  obtain ⟨s⟩ := nonempty_compStruct_toReduction D hθ A hA
  obtain ⟨he₁, hp₁⟩ := proj_component_pointwiseLifts (h₀ := animatedAlgebras.ofAlgebraFunctor k)
    (h₁ := resolvedPoints k ≫ toAnimated k) D.ι₀_hom D.ι₁_hom L
    ((congrArg ((nerveMap (CategoryOfElements.π Q)).app _) hL).trans
      (ComposableArrows.ext₀ rfl : _ = nerveEquiv.symm A))
  let f : Q.elementsMk A x ⟶ reducedElement (Q.elementsMk A x) :=
    CategoryOfElements.homMk _ _ ((toResolvedReduction k).app A) rfl
  let e₁ : Edge (η.app (op ⦋0⦌) (pointwiseLifts.source.app (op ⦋0⦌) L))
      (pointwiseLifts.target.app (op ⦋0⦌) L) :=
    MapEdge.component pointwiseLifts.homotopy pointwiseLifts.ι₀_homotopy
      (rfl : ι₁ ≫ pointwiseLifts.homotopy = _) L
  let e₂ := MapEdge.component H hH₀ hH₁ (pointwiseLifts.target.app (op ⦋0⦌) L)
  let e₃ : Edge (η.app (op ⦋0⦌) (pointwiseLifts.source.app (op ⦋0⦌) L))
      (η.app (op ⦋0⦌) (ComposableArrows.mk₀ (reducedElement (Q.elementsMk A x)))) :=
    ((nerve.edgeMk f).map η).ofEq (congrArg (η.app _) hL.symm) rfl
  exact exists_vertical_of_compStruct Y.property rfl e₁ e₂ e₃ s he₁
    (proj_component_image hθ hH hH₀ hH₁ hp₁) (proj_edgeMk_map hη f)

/-- The same, among the classical points. -/
theorem exists_edge_classicalPoints
    (hη : η ≫ Y.proj = nerveMap (CategoryOfElements.π Q) ≫ animatedAlgebras.ofAlgebraFunctor k)
    {q : Y ⟶ Prestack.deRham Y} (hq : Prestack.IsToDeRham q)
    (L : (pointwiseLifts Y.proj D.hom (nerveMap (CategoryOfElements.π Q)) η :
      SSet.{u + 1}) _⦋0⦌) {z : Q.Elements}
    (hL : pointwiseLifts.source.app (op ⦋0⦌) L = ComposableArrows.mk₀ z)
    {v w : (classicalPoints Y.obj).left _⦋0⦌}
    (hv : v.1.1 = (Prestack.Hom.points q ≫ toReducedPoint Y).app (op ⦋0⦌)
      (pointwiseLifts.target.app (op ⦋0⦌) L))
    (hw : w.1.1 = η.app (op ⦋0⦌) (ComposableArrows.mk₀ (reducedElement z)))
    (hvw : v.1.2 = w.1.2) :
    ∃ e : Edge v w, (classicalPointsAlgebra Y.obj).app _ e.edge =
      (nerve (CommAlgCat.{u} k)).σ 0 ((classicalPointsAlgebra Y.obj).app _ v) := by
  obtain ⟨e, he⟩ := exists_edge_reducedTarget D hη hq L hL
  refine ⟨Edge.mk ⟨(e.edge, (nerve (CommAlgCat.{u} k)).σ 0 v.1.2), ?_⟩ ?_ ?_, rfl⟩
  · exact he.trans ((congrArg ((animatedAlgebras k).σ 0)
      ((congrArg (Y.proj.app _) hv.symm).trans v.2)).trans
        (σ_naturality_apply (animatedAlgebras.ofAlgebraFunctor k) 0 v.1.2).symm)
  · exact Subtype.ext (Prod.ext (e.src_eq.trans hv.symm) (δ_comp_σ_succ_apply (i := 0) v.1.2))
  · exact Subtype.ext (Prod.ext (e.tgt_eq.trans hw.symm)
      ((δ_comp_σ_self_apply (i := 0) v.1.2).trans hvw))

end Functor

variable {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} (D : DiscreteHomotopy k)
  (F : P.FullSubcategory ⥤ Prestack k)
  (η : P.ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _) {X : P.FullSubcategory}
  {q : F.obj X ⟶ Prestack.deRham (F.obj X)} (hq : Prestack.IsToDeRham q)

/-- The point in the reduction, as a point over the reduced components of the resolution. -/
theorem toSchemePoint_toReductionPoint (z : ((finiteTypeAlgebras k).ι ⋙
    (Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements) :
    (ReductionPoint.toSchemePoint X.obj).obj ((toReductionPoint X.obj).obj z) =
      reducedElement ((elementsBaseMap (finiteTypeAlgebras k).ι
        ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj)).obj z) :=
  elementsBaseMap_map_map (ι := (finiteTypeAlgebras k).ι) (CommAlgCat.toReduction.{u} k)
    (resolvedReductionIso k).inv (S := (Scheme.schemePoints (CommRingCat.of k)).obj X.obj) z

omit hq in
/-- The two points have the same algebras. -/
theorem reductionPoints_algebra
    {j : nerve ((finiteTypeAlgebras k).ι ⋙
        (Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⟶
      (liftsAt D F η X : SSet.{u + 1})}
    (hj : j ≫ pointwiseLifts.source = nerveMap (elementsBaseMap (finiteTypeAlgebras k).ι
      ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj))) :
    (nerveMap (toReductionPoint X.obj) ≫ ReductionPoint.toDgPoints (η.app X)) ≫
        Prestack.dgPoints.algebra (Prestack.deRham (F.obj X)) =
      (j ≫ liftedPoints.toDgPointsAt D F η X) ≫ Prestack.dgPoints.algebra (F.obj X) := by
  rw [Category.assoc, ReductionPoint.toDgPoints_algebra, Category.assoc,
    liftedPoints.toDgPointsAt_algebra, liftedPoints.algebra, reassoc_of% hj]
  rfl

omit hq in
/-- The classical point of a point in the reduction. -/
theorem reductionPoints_inclusion :
    ((nerveMap (toReductionPoint X.obj) ≫ ReductionPoint.toDgPoints (η.app X)) ≫
        ClosedSupport.dgClassicalPoint (F.obj X)) ≫
          (classicalPointsInclusion (F.obj X).obj).left =
      nerveMap (toReductionPoint X.obj ⋙ ReductionPoint.toSchemePoint X.obj) ≫ (η.app X).left := by
  have h₁ : ∀ {A B C D E : SSet.{u + 1}} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E),
      (a ≫ b ≫ c) ≫ d = (a ≫ b) ≫ c ≫ d := fun a b c d => by simp only [Category.assoc]
  have h₂ : ∀ {A B C : Type (u + 1)} [Category.{u} A] [Category.{u} B] [Category.{u} C]
      (F : A ⥤ B) (G : B ⥤ C), nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) := fun _ _ => rfl
  have h₃ : schemeOnClassicalPoints (η.app X) ≫ (classicalPointsInclusion (F.obj X).obj).left =
      (η.app X).left := rfl
  rw [Category.assoc (nerveMap (toReductionPoint X.obj)), ReductionPoint.toDgPoints_classical]
  exact (h₁ _ _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans (congrArg (· ≫ _) (h₂ _ _)))

omit hq in
/-- The classical point of the image of a lifted point. -/
theorem image_inclusion {E : SSet.{u + 1}} (j : E ⟶ (liftsAt D F η X : SSet.{u + 1})) :
    (((j ≫ liftedPoints.toDgPointsAt D F η X) ≫ Prestack.dgPointsMap q) ≫
        ClosedSupport.dgClassicalPoint (F.obj X)) ≫
          (classicalPointsInclusion (F.obj X).obj).left =
      j ≫ pointwiseLifts.target ≫ Prestack.Hom.points q ≫ toReducedPoint (F.obj X) :=
  rfl

include hq in
/-- **The images of lifts of points of finite type in the de Rham prestack are, up to a homotopy
over their algebras, the points of the scheme in the reduced algebras.** -/
theorem exists_homotopy_reductionPoints
    (hη : InfinityCat.IsEquivalence (schemeOnClassicalPoints (η.app X)))
    {j : nerve ((finiteTypeAlgebras k).ι ⋙
        (Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⟶
      (liftsAt D F η X : SSet.{u + 1})}
    (hj : j ≫ pointwiseLifts.source = nerveMap (elementsBaseMap (finiteTypeAlgebras k).ι
      ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj))) :
    ∃ W : nerve ((finiteTypeAlgebras k).ι ⋙
        (Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗ Δ[1] ⟶
        (Prestack.dgPoints (Prestack.deRham (F.obj X)) : SSet.{u + 1}),
      ι₀ ≫ W = (j ≫ liftedPoints.toDgPointsAt D F η X) ≫ Prestack.dgPointsMap q ∧
      ι₁ ≫ W = nerveMap (toReductionPoint X.obj) ≫ ReductionPoint.toDgPoints (η.app X) ∧
      W ≫ Prestack.dgPoints.algebra (Prestack.deRham (F.obj X)) =
        fst _ _ ≫ (j ≫ liftedPoints.toDgPointsAt D F η X) ≫
          Prestack.dgPoints.algebra (F.obj X) := by
  have sq := ClosedSupport.isPullback_dgClassicalPoint (F.obj X)
  let a := (j ≫ liftedPoints.toDgPointsAt D F η X) ≫ Prestack.dgPointsMap q
  let a' := nerveMap (toReductionPoint X.obj) ≫ ReductionPoint.toDgPoints (η.app X)
  have halg : a ≫ Prestack.dgPoints.algebra _ =
      (j ≫ liftedPoints.toDgPointsAt D F η X) ≫ Prestack.dgPoints.algebra (F.obj X) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Prestack.dgPointsMap_algebra q))
  have halg' : a' ≫ Prestack.dgPoints.algebra _ = a ≫ Prestack.dgPoints.algebra _ :=
    (reductionPoints_algebra D F η hj).trans halg.symm
  have hb : ∀ b : nerve ((finiteTypeAlgebras k).ι ⋙
      (Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⟶
        (Prestack.dgPoints (Prestack.deRham (F.obj X)) : SSet.{u + 1}),
      (b ≫ ClosedSupport.dgClassicalPoint (F.obj X)) ≫ classicalPointsAlgebra (F.obj X).obj =
        (b ≫ Prestack.dgPoints.algebra _) ≫ ClosedSupport.dgReducedPiZero k := fun b => by
    rw [Category.assoc, Category.assoc, sq.w]
  have hp := ClosedSupport.leftFibrations_classicalPointsAlgebra (F.obj X)
  have hπ : leftFibrations
      (nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj))) :=
    (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj)).leftFibrations_pointsProjection
  have := hp.innerFibration
  have := hπ.innerFibration
  have hb' : (a ≫ ClosedSupport.dgClassicalPoint (F.obj X)) ≫
      classicalPointsAlgebra (F.obj X).obj =
      (a' ≫ ClosedSupport.dgClassicalPoint (F.obj X)) ≫ classicalPointsAlgebra (F.obj X).obj :=
    (hb a).trans ((congrArg (· ≫ ClosedSupport.dgReducedPiZero k) halg'.symm).trans (hb a').symm)
  obtain ⟨W, hW₀, hW₁, hW⟩ := exists_verticalHomotopy_of_edges hp
    (hη.isEquivalenceOver hπ.isCoCartesianFibration hp.isCoCartesianFibration rfl) hb'
    fun n => by
      obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective n
      have h1 : (pointwiseLifts.source).app (op ⦋0⦌) (j.app (op ⦋0⦌) (nerveEquiv.symm z)) =
          ComposableArrows.mk₀ ((elementsBaseMap (finiteTypeAlgebras k).ι
            ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj)).obj z) :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app hj (op ⦋0⦌)) (nerveEquiv.symm z)).trans
          (ComposableArrows.ext₀ rfl)
      have h2 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (image_inclusion D F η (q := q) j) (op ⦋0⦌)) (nerveEquiv.symm z)
      have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app hb' (op ⦋0⦌)) (nerveEquiv.symm z)
      have h5 : (nerveMap (toReductionPoint X.obj ⋙ ReductionPoint.toSchemePoint X.obj)).app
          (op ⦋0⦌) (nerveEquiv.symm z) = ComposableArrows.mk₀ (reducedElement ((elementsBaseMap
            (finiteTypeAlgebras k).ι
              ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj)).obj z)) :=
        ComposableArrows.ext₀ (toSchemePoint_toReductionPoint z)
      have h4 := app_app_eq_of_app_eq (n := op ⦋0⦌) (reductionPoints_inclusion F η (X := X))
        (nerveEquiv.symm z) h5
      exact exists_edge_classicalPoints D (Q := (Scheme.schemePoints (CommRingCat.of k)).obj X.obj)
        (η := (η.app X).left) (Over.w (η.app X)) hq (j.app (op ⦋0⦌) (nerveEquiv.symm z)) h1 h2 h4 h3
  have hw : W ≫ classicalPointsAlgebra (F.obj X).obj =
      (fst _ _ ≫ a ≫ Prestack.dgPoints.algebra _) ≫ ClosedSupport.dgReducedPiZero k :=
    hW.trans ((congrArg (fst _ _ ≫ ·) (hb a)).trans (Category.assoc _ _ _).symm)
  refine ⟨sq.lift W (fst _ _ ≫ a ≫ Prestack.dgPoints.algebra _) hw, ?_, ?_, ?_⟩
  · refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, hW₀]
    · rw [Category.assoc, sq.lift_snd, ι₀_fst_assoc]
  · refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, hW₁]
    · rw [Category.assoc, sq.lift_snd, ι₁_fst_assoc]
      exact halg'.symm
  · rw [sq.lift_snd]
    exact congrArg (fst _ _ ≫ ·) halg

end SatakeTheory.RankOne.DerivedGeometry

end
