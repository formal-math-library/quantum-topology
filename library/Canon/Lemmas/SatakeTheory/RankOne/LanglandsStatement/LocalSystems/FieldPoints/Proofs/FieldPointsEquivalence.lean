import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.GeneralLinear.Proofs.Loops
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.Proofs.TorsorFibres
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.CentralTwistFixtures
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.FibreSections
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.FieldsAssembly
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Proofs.FinitePointsLocality

/-!
# The field points of the stack of local systems

The classical points of the de Rham prestack of a smooth curve generate it, so over an ordinary
algebra a point of the stack of local systems is a section of torsors along the tensor products
with the algebras of the classical points, which is a bundle with connection.  Hence the points
over fields are the bundles with connection.

## Main results

* `LanglandsStatement.exists_classifyingFamily_connectionTorsors`: over an ordinary algebra the
  points of the stack are the bundles with connection.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  InfinityCat SatakeTheory.RankOne.InfinityCat InfinityCat.mappingFibration
open InfinityCat.LeftLocalization SSet.ArrowRetraction

namespace SatakeTheory.RankOne.InfinityCat

/-- Maps of elements of inverse transformations are inverse. -/
theorem elementsMap_comp_eq_id {C : Type*} [Category C] {F G : C ⥤ Type u} (α : F ⟶ G)
    (β : G ⟶ F) (h : α ≫ β = 𝟙 F) :
    CategoryOfElements.map α ⋙ CategoryOfElements.map β = 𝟭 F.Elements := by
  have e : ∀ a : F.Elements,
      (CategoryOfElements.map β).obj ((CategoryOfElements.map α).obj a) = a :=
    fun a => congrArg (Sigma.mk a.1)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h a.1) a.2)
  refine CategoryTheory.Functor.ext e fun a b f => Subtype.ext ?_
  change f.1 = (eqToHom (e a) ≫ f ≫ eqToHom (e b).symm).1
  rw [CategoryOfElements.comp_val, CategoryOfElements.comp_val]
  have hval : ∀ {x y : F.Elements} (q : x = y), (eqToHom q).1 = eqToHom (congrArg Sigma.fst q) :=
    fun q => by subst q; rfl
  rw [hval, hval]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- An isomorphism of functors gives an isomorphism on the nerves of their elements. -/
theorem isIso_nerveMap_elementsMap {C : Type*} [Category C] {F G : C ⥤ Type u} (α : F ⟶ G)
    [IsIso α] : IsIso (nerveMap (CategoryOfElements.map α)) :=
  ⟨nerveMap (CategoryOfElements.map (inv α)),
    congrArg nerveMap (elementsMap_comp_eq_id α (inv α) (IsIso.hom_inv_id α)),
    congrArg nerveMap (elementsMap_comp_eq_id (inv α) α (IsIso.inv_hom_id α))⟩

end SatakeTheory.RankOne.InfinityCat

namespace SatakeTheory.RankOne.LanglandsStatement

open _root_.LanglandsStatement
open SatakeTheory.RankOne.LanglandsStatement.CentralTwistFixtures

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- The reduced quotients of discrete animated algebras are the reductions. -/
def discreteReductionIso : discreteReduction k ≅ CommAlgCat.nilradicalReduction k :=
  Functor.isoWhiskerRight
    (Functor.isoWhiskerRight (componentsLiftIso k) (AlgebraPresheaf.toAlgebra k) ≪≫
      AlgebraPresheaf.toAlgebraPointsIso k) (CommAlgCat.nilradicalReduction k) ≪≫
    Functor.leftUnitor _

variable (X : Over (Spec (CommRingCat.of k)))

/-- Classical points as points of finite type in the reductions of discrete animated algebras. -/
def toFinitePoints : ReductionPoint X ⥤ PointedPoints.FinitePoints (discreteReduction k) X :=
  CategoryOfElements.map (Functor.whiskerRight (Functor.whiskerLeft
    (DeRhamLine.finiteTypeAlgebras k).ι (discreteReductionIso k).inv)
      ((Scheme.schemePoints (CommRingCat.of k)).obj X))

omit [CharZero k] in
/-- It is an isomorphism on nerves. -/
theorem isIso_nerveMap_toFinitePoints : IsIso (nerveMap (toFinitePoints X)) :=
  isIso_nerveMap_elementsMap _

/-- The classical points among the points of the de Rham prestack. -/
def classicalPointsMap :
    Over.mk (nerveMap (ReductionPoint.forget X) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (schemeDeRham X).obj :=
  Over.homMk (nerveMap (toFinitePoints X) ≫ nerveMap PointedPoints.incl ≫
      PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k)) (by
    rw [Category.assoc, Category.assoc, PointedPoints.toDeRham_hom]
    rfl)

/-- **The classical points generate.** -/
theorem isLocalAlong_classicalPointsMap [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    {V : Over (animatedAlgebras k : SSet.{u + 1})} (hV : SSet.leftFibrations V.hom) :
    SSet.IsLocalAlong (classicalPointsMap X) V := by
  have := isIso_nerveMap_toFinitePoints X
  let l : Over.mk (nerveMap (ReductionPoint.forget X) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      Over.mk (nerveMap (PointedPoints.incl (Ψ := discreteReduction k) (X := X)) ≫
        nerveMap PointedPoints.alg ≫ animatedAlgebras.ofAlgebraFunctor k) :=
    Over.homMk (nerveMap (toFinitePoints X)) rfl
  have h₂ : SSet.IsLocalAlong l V :=
    SSet.isLocalAlong_of_leftAnodyne _ (MorphismProperty.of_isIso _ (nerveMap (toFinitePoints X)))
      hV
  have e : classicalPointsMap X =
      l ≫ Over.homMk (nerveMap PointedPoints.incl ≫
        PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k))
          (by rw [Category.assoc, PointedPoints.toDeRham_hom]; rfl) :=
    Over.OverMorphism.ext rfl
  rw [e]
  exact h₂.comp (PointedPoints.isLocalAlong_incl (ofAlgebraFunctor_reducedPiZero k)
    (isEquivalence_toAnimated k) hV)

variable {X} [IsAlgClosed k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- **The bundles with connection of a property are classified in the stack of local systems**, and
over every algebra over which all bundles have the property they are its whole fibre. -/
theorem exists_classifyingFamily_connectionTorsors
    (P : ObjectProperty (LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))))
    {BG : Prestack k} (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left)
    (hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _))
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _)) :
    ∃ f : Over.mk (nerveMap (propertyAlgebras P) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
        (localSystems X BG).obj,
      IsClassifyingFamily (propertyAlgebras P) (ReductionPoint.forget X) ψ ρ hρ
          (classicalPointsMap X) (propertyTorsors P) f ∧
        ∀ R : CommAlgCat.{u} k, (∀ A, A.toBunPoint.algebra = R → P A) →
          HigherCat.IsWeakEquivalence (familyAt (propertyAlgebras P) R
            Functor.Fiber.fiberInclusion Functor.Fiber.fiberInclusion_comp_eq_const f) := by
  have := animatedAlgebras.quasicategory k
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have hflat : ∀ z, Module.Flat k ((ReductionPoint.forget X).obj z) := fun _ => inferInstance
  have hu : ∀ s, SSet.IsLocalAlong (classicalPointsMap X)
      (mappingFibration (Over.mk (sliceEnd s)) BG.obj) := fun s =>
    isLocalAlong_classicalPointsMap X (leftFibrations_hom BG.property)
  have hE := isEquivalence_toAnimated k
  obtain ⟨f, hf⟩ := exists_isClassifyingFamily (propertyAlgebras P) (ReductionPoint.forget X)
    (propertyTorsors_forget P) ψ ρ hρ (classicalPointsMap X) hE hflat
    (schemeDeRham X).property hρc hu
  exact ⟨f, hf, fun R hP =>
    hf.isWeakEquivalence_familyAt (hΦ := propertyTorsors_forget P) (R := R)
      (x := Functor.Fiber.fiberInclusion) (hx := Functor.Fiber.fiberInclusion_comp_eq_const)
      hE hflat (schemeDeRham X).property hρc hu hψ
      (isEquivalence_curried_connectionTorsors P R hP)⟩

end SatakeTheory.RankOne.LanglandsStatement

end
