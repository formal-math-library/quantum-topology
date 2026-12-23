import Canon.Lemmas.DerivedGeometry.FibreProductRange
import Canon.Lemmas.DerivedGeometry.MappingPrestack.PushedPairs
import Canon.Lemmas.InfinityCat.ElementsPairPullback
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Evaluation

/-!
# Maps out of the de Rham prestack of a pointed scheme over an ordinary algebra

Over an ordinary algebra `R` the maps out of the pairs of a point of the de Rham prestack of a
scheme and an arrow out of `R` are maps out of the points over algebras of finite type, each
pushed to its tensor product with `R`, together with the value of the de Rham section at a
rational point, an object isomorphic to the push of that point over the ground field.

## Main definitions

* `LanglandsStatement.PointedPoints.Index`: the points of finite type and the rational point.
* `LanglandsStatement.PointedPoints.pairs`: their pairs.

## Main results

* `LanglandsStatement.PointedPoints.pairs_none`: the rational point gives the pair of the value
  of its section.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat SatakeTheory.RankOne.InfinityCat
  InfinityCat.mappingFibration SatakeTheory.RankOne.InfinityCat.mappingFibration
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

variable {J D : Type u} [Category.{v} J] [Category.{v} D] {F F' : J ⥤ D}

/-- A transformation that is an identity at an object gives a constant homotopy there. -/
theorem whiskerRight_const_nerveHomotopy (α : F ⟶ F') (y : J) (a : D) (h : F.obj y = a)
    (h' : F'.obj y = a) (hα : α.app y = eqToHom (h.trans h'.symm)) {Z : SSet.{max u v}} :
    (SSet.const (X := Z) (nerveEquiv.symm y)) ▷ Δ[1] ≫ nerveHomotopy α =
      fst _ _ ≫ SSet.const (nerveEquiv.symm a) := by
  ext n ⟨z, t⟩
  have hobj : ∀ i : Fin 2, ((ComposableArrows.mk₁ α).obj i).obj y = a := by
    intro i; fin_cases i
    exacts [h, h']
  have key : ∀ (a b : Fin 2) (f : a ⟶ b), ((ComposableArrows.mk₁ α).map f).app y =
      eqToHom ((hobj a).trans (hobj b).symm) := by
    intro a b f
    fin_cases a <;> fin_cases b
    · exact (NatTrans.id_app F y).trans rfl
    · exact hα
    · exact absurd (leOfHom f) (by decide)
    · exact (NatTrans.id_app F' y).trans rfl
  refine CategoryTheory.Functor.ext (fun i ↦ hobj _) fun i j g ↦ ?_
  refine Eq.trans ((congrArg₂ (· ≫ ·) (key _ _ _) (CategoryTheory.Functor.map_id _ _)).trans
    (Category.comp_id _)) ?_
  exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm

end SatakeTheory.RankOne.InfinityCat

namespace SatakeTheory.RankOne.LanglandsStatement.PointedPoints

open _root_.LanglandsStatement

variable {k : Type u} [Field k] {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
  (hΨ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ)
  {X : Over (Spec (CommRingCat.of k))} (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)

variable (Ψ X) in
/-- The points of the scheme over reduced algebras, indexed by all algebras. -/
abbrev Points : Type (u + 1) :=
  (Ψ ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj X).Elements

/-- The algebra of a point. -/
abbrev alg : Points Ψ X ⥤ CommAlgCat.{u} k :=
  CategoryOfElements.π _

variable (Ψ X) in
/-- The points over algebras of finite type. -/
abbrev FinitePoints : Type (u + 1) :=
  ((ObjectProperty.ι fun B : CommAlgCat.{u} k => Algebra.FiniteType k B) ⋙
    Ψ ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj X).Elements

/-- The inclusion of the points over algebras of finite type. -/
abbrev incl : FinitePoints Ψ X ⥤ Points Ψ X :=
  elementsBaseMap _ _

include hΨ in
/-- The reduced algebras of points are those of their animated algebras. -/
theorem range_toDeRham_le :
    SSet.Subcomplex.range (lift (nerveMap (elementsBaseMap Ψ
        ((Scheme.schemePoints (CommRingCat.of k)).obj X)))
      (nerveMap (alg (Ψ := Ψ) (X := X)) ≫ animatedAlgebras.ofAlgebraFunctor k)) ≤
      fibreProduct (ClassicalPrestack.ofFunctor
          ((Scheme.schemePoints (CommRingCat.of k)).obj X)).pointsProjection
        (animatedAlgebras.reducedPiZero k) := by
  refine range_lift_le_fibreProduct _ _ ?_
  rw [Category.assoc, hΨ]
  rfl

/-- The points over reduced algebras as points of the de Rham prestack. -/
def toDeRham : nerve (Points Ψ X) ⟶ (schemeDeRham X).obj.left :=
  SSet.Subcomplex.lift _ (range_toDeRham_le hΨ)

/-- They lie over their algebras. -/
theorem toDeRham_hom : toDeRham hΨ ≫ (schemeDeRham X).obj.hom =
    nerveMap (alg (Ψ := Ψ) (X := X)) ≫ animatedAlgebras.ofAlgebraFunctor k :=
  rfl

/-- The rational point over every algebra. -/
def ratPoint (B : CommAlgCat.{u} k) :
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj B :=
  ((pointElements p).obj B).2

/-- It is natural. -/
theorem map_ratPoint {B C : CommAlgCat.{u} k} (f : B ⟶ C) :
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).map f (ratPoint p B) = ratPoint p C :=
  ((pointElements p).map f).2

variable (Ψ) (R : CommAlgCat.{u} k)

/-- Pushing a point to its tensor product with `R`. -/
def push : Points Ψ X ⥤ ArrowsUnder (alg (Ψ := Ψ) (X := X)) R where
  obj x := ⟨⟨CommAlgCat.of k (R ⊗[k] x.1),
      ((Scheme.schemePoints (CommRingCat.of k)).obj X).map
        (Ψ.map (CommAlgCat.ofHom Algebra.TensorProduct.includeRight :
          x.1 ⟶ CommAlgCat.of k (R ⊗[k] x.1))) x.2⟩,
    ⟨CommAlgCat.ofHom Algebra.TensorProduct.includeLeft⟩⟩
  map {x y} f := CategoryOfElements.homMk _ _
    (CategoryOfElements.homMk _ _
      (CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k R) f.1.hom)) (by
        have h : (CommAlgCat.ofHom Algebra.TensorProduct.includeRight :
              x.1 ⟶ CommAlgCat.of k (R ⊗[k] x.1)) ≫
            CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k R) f.1.hom) =
            f.1 ≫ CommAlgCat.ofHom Algebra.TensorProduct.includeRight :=
          CommAlgCat.hom_ext (Algebra.TensorProduct.map_comp_includeRight _ _)
        refine ((Functor.map_comp_apply (Ψ ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj X)
          _ _ x.2).symm.trans ?_)
        rw [h, Functor.map_comp_apply]
        exact congrArg _ f.2))
    (ULift.ext _ _ (CommAlgCat.hom_ext (Algebra.TensorProduct.map_comp_includeLeft _ _)))
  map_id _ := CategoryOfElements.ext _ _ _ (CategoryOfElements.ext _ _ _
    (CommAlgCat.hom_ext Algebra.TensorProduct.map_id))
  map_comp _ _ := CategoryOfElements.ext _ _ _ (CategoryOfElements.ext _ _ _
    (CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl)))

/-- The unit of pushing. -/
def pushUnit : 𝟭 (Points Ψ X) ⟶ push Ψ R ⋙ arrowsUnderπ (alg (Ψ := Ψ) (X := X)) R where
  app _ := CategoryOfElements.homMk _ _ (CommAlgCat.ofHom Algebra.TensorProduct.includeRight) rfl
  naturality _ _ _ := CategoryOfElements.ext _ _ _
    (CommAlgCat.hom_ext (Algebra.TensorProduct.map_comp_includeRight _ _).symm)

/-- The rational point over the ground field. -/
def groundPoint : FinitePoints Ψ X :=
  ⟨⟨CommAlgCat.of k k, inferInstanceAs (Algebra.FiniteType k k)⟩, ratPoint p _⟩

/-- The points of finite type and the rational point. -/
abbrev Index : Type (u + 1) :=
  InducedCategory (FinitePoints Ψ X) fun o : Option (FinitePoints Ψ X) ↦ o.getD (groundPoint Ψ p)

/-- The index of the rational point. -/
def ratIndex : Index Ψ p :=
  (Option.none : Option (FinitePoints Ψ X))

/-- The points with their arrows out of `R`, the rational point over `R` itself. -/
def indexObj (o : Index Ψ p) : ArrowsUnder (alg (Ψ := Ψ) (X := X)) R :=
  Option.elim o ⟨⟨R, ratPoint p _⟩, ⟨𝟙 R⟩⟩ fun z ↦ (push Ψ R).obj (incl.obj z)

/-- The rational point over `R` is the push of the one over the ground field. -/
def indexIso (o : Option (FinitePoints Ψ X)) :
    (push Ψ R).obj (incl.obj (o.getD (groundPoint Ψ p))) ≅ indexObj Ψ p R o :=
  match o with
  | .none => CategoryOfElements.isoMk _ _
      (CategoryOfElements.isoMk _ _
        (CommAlgCat.isoMk (Algebra.TensorProduct.rid k k R)) (by
          exact (congrArg _ (map_ratPoint p _)).trans (map_ratPoint p _)))
      (ULift.ext _ _ (CommAlgCat.hom_ext (AlgHom.ext fun r ↦ by
        show Algebra.TensorProduct.rid k k R (r ⊗ₜ 1) = r
        simp)))
  | .some _ => Iso.refl _

/-- The points with their arrows out of `R`, functorially. -/
def pushed : Index Ψ p ⥤ ArrowsUnder (alg (Ψ := Ψ) (X := X)) R :=
  (inducedFunctor _ ⋙ incl ⋙ push Ψ R).copyObj (indexObj Ψ p R) (indexIso Ψ p R)

/-- Their algebras. -/
abbrev values : Index Ψ p ⥤ CommAlgCat.{u} k :=
  pushed Ψ p R ⋙ arrowsUnderπ alg R ⋙ alg

/-- The points of finite type among the indices. -/
def someFunctor : FinitePoints Ψ X ⥤ Index Ψ p where
  obj z := some z
  map f := InducedCategory.homMk f

/-- On the points of finite type the values are the pushed points. -/
theorem someFunctor_pushed : someFunctor Ψ p ⋙ pushed Ψ p R = incl ⋙ push Ψ R :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun z w f ↦ by
    simp [someFunctor, pushed]
    rfl

/-- The points of finite type are all indices up to isomorphism. -/
theorem isEquivalence_someFunctor : (someFunctor Ψ p).IsEquivalence :=
  { faithful := ⟨fun h ↦ congrArg InducedCategory.Hom.hom h⟩
    full := ⟨fun g ↦ ⟨g.hom, rfl⟩⟩
    essSurj := ⟨fun o ↦ ⟨o.getD (groundPoint Ψ p),
      ⟨InducedCategory.isoMk (Iso.refl (o.getD (groundPoint Ψ p)))⟩⟩⟩ }

variable {Ψ}

/-- The vertex of an ordinary algebra. -/
abbrev vertex : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌ :=
  (animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)

/-- The pairs of the indices. -/
def pairs : nerve (Index Ψ p) ⟶ pullback (schemeDeRham X).obj.hom (sliceEnd (vertex R)) :=
  nerveMap (pushed Ψ p R) ≫
    pointPairs alg (animatedAlgebras.ofAlgebraFunctor k) (toDeRham hΨ) (toDeRham_hom hΨ) R

/-- They lie over the values. -/
theorem pairs_hom : pairs hΨ p R ≫ pullback.snd (schemeDeRham X).obj.hom _ ≫ sliceEnd (vertex R) =
    nerveMap (values Ψ p R) ≫ animatedAlgebras.ofAlgebraFunctor k := by
  rw [pairs, Category.assoc, pointPairs_hom]
  rfl

/-- **The rational point over `R` gives the pair of the value of its section.** -/
theorem pairs_none :
    SSet.const (X := Δ[0]) (nerveEquiv.symm (ratIndex Ψ p)) ≫ pairs hΨ p R =
      sectionPair (vertex R) (pointSection p) := by
  let y : ArrowsUnder (alg (Ψ := Ψ) (X := X)) R := ⟨⟨R, ratPoint p _⟩, ⟨𝟙 R⟩⟩
  have hy : SSet.const (X := Δ[0]) (nerveEquiv.symm (ratIndex Ψ p)) ≫ nerveMap (pushed Ψ p R) =
      SSet.const (nerveEquiv.symm y) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  rw [pairs, reassoc_of% hy, pointPairs, sectionPair]
  let T : Over (animatedAlgebras k : SSet.{u + 1}) :=
    Over.mk (SSet.const (vertex R) : (Δ[0] : SSet.{u + 1}) ⟶ _)
  let st := sectionTriple T (pointSection p)
  have est : st ≫ tripleEnd T.hom (schemeDeRham X).obj.hom =
      T.hom ≫ (pointSection p).left :=
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (constTriple_end _ _))).trans
      (pullback.lift_snd _ _ _)
  have ear : st ≫ tripleArrow T.hom (schemeDeRham X).obj.hom =
      T.hom ≫ constArrow (animatedAlgebras k) :=
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (constTriple_arrow _ _))).trans
      ((pullback.lift_fst_assoc _ _ _ _).trans (Category.id_comp _))
  refine pullback.hom_ext ?_ ?_
  · refine Eq.trans ?_ (((Category.assoc _ _ _).trans
      (congrArg (st ≫ ·) (pullbackSymmetry_inv_comp_fst _ _))).trans est).symm
    have e₂ : SSet.const (X := Δ[0]) (nerveEquiv.symm y) ≫
        nerveMap (arrowsUnderπ (alg (Ψ := Ψ) (X := X)) R) =
          SSet.const (nerveEquiv.symm y.1) :=
      (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (slicePairs alg (animatedAlgebras.ofAlgebraFunctor k) R ≫ ·)
        (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ toDeRham hΨ) (slicePairs_fst _ _ _)))))).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ toDeRham hΨ) e₂)))).trans ?_
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    refine congrArg SSet.const (Subtype.ext (Prod.ext ?_ ?_))
    · refine ComposableArrows.ext₀ ?_
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hΨ (op ⦋0⦌)) (nerveEquiv.symm R)
      exact congrArg (pointElements p).obj (Functor.congr_obj h 0).symm
    · exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl)
  · refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    refine Eq.trans ?_ (((congrArg (· ≫ pullback.snd _ _) ((Category.assoc _ _ _).trans
      (congrArg (st ≫ ·) (pullbackSymmetry_inv_comp_snd _ _)))).trans
        (Category.assoc _ _ _)).trans ear).symm
    have e₁ : pairsMap (toDeRham hΨ) (toDeRham_hom hΨ) (sliceEnd (vertex R)) ≫
        pullback.snd (schemeDeRham X).obj.hom (sliceEnd (vertex R)) = pullback.snd _ _ :=
      pullback.lift_snd _ _ _
    have e₂ : slicePairs (alg (Ψ := Ψ) (X := X)) (animatedAlgebras.ofAlgebraFunctor k) R ≫
        pullback.snd _ _ = sliceOfNatTrans _ _ (arrowsUnderHom alg R) := pullback.lift_snd _ _ _
    have e₃ : sliceOfNatTrans (arrowsUnderπ (alg (Ψ := Ψ) (X := X)) R ⋙ alg)
          (animatedAlgebras.ofAlgebraFunctor k) (arrowsUnderHom alg R) ≫
        pullback.snd (SSet.const (vertex R)) (arrowSource (animatedAlgebras k)) =
        toArrows (nerveHomotopy (arrowsUnderHom alg R) ≫ animatedAlgebras.ofAlgebraFunctor k) :=
      pullback.lift_snd _ _ _
    refine (congrArg (· ≫ pullback.snd (SSet.const (vertex R)) _) (((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) e₁).trans e₂)))))).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e₃)).trans ?_
    refine toHomotopy_injective ?_
    rw [toHomotopy_comp, toHomotopy_toArrows, toHomotopy_comp_constArrow, ← Category.assoc,
      whiskerRight_const_nerveHomotopy (arrowsUnderHom alg R) y R rfl rfl rfl, Category.assoc]
    exact congrArg (fst _ _ ≫ ·) (SSet.const_comp _ _)

end SatakeTheory.RankOne.LanglandsStatement.PointedPoints

end
