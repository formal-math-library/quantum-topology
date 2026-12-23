import Canon.Lemmas.LanglandsTheory.Translations.Proofs.CoordinateChange
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TranslationClass
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Proofs.GrassmannianClasses
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Proofs.TopValues

/-!
# Top classes of perverse sheaves at translation points

A sheaf on the local Hecke space of one point that is perverse on the Grassmannian and not zero has,
for some dominant cocharacter `l`, classes of degree `-⟨2ρ, l⟩` that are not zero at all translation
points by `l` over a field at points of the curve that come from no rational point.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `SatakeTheory.exists_grassmannianPoint_of_chain_eq`: translation points on the Grassmannian.
* `SatakeTheory.exists_topClass`: the classes.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry InfinityCat CommDGAlgCat
  DerivedGeometry ClassicalLanglands LanglandsStatement FactorisationOperation LanglandsTheory
  LanglandsTheory.UnitAssociative LanglandsSpectral
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : HopfAlgebra.BorelTorus k H Λ}
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

/-- **A chain with roots of a translation point is that of a point of the Grassmannian** of the
shape of the cocharacter, at the given point of the curve. -/
theorem exists_grassmannianPoint_of_chain_eq {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
    {l : Λ →+ ℤ} (hH : HopfAlgebra.IsReductive k H) (hR : IsField R)
    {v : (functionsFunctor.obj ((Translations.offNode (Translations.isHecke_outputPart.{u} 0)).disc
      fun _ => x) : Type u)ˣ} (hv : Translations.IsCoordinate v)
    {C : RootedChainPoint.{u, u + 1} k H X}
    (hC : C.chain = (Translations.translationPoint (p := 0) T v l).1) :
    ∃ B : (grassmannianGerbe k H X 0).obj, B.obj.point = C ∧ HasPositionShape B.obj T l ∧
      ∀ x₀, RootedGrassmannianPoint.IsAt x₀ B →
        x = testHom (CommAlgCat.ofHom (Algebra.ofId k R)) ≫ x₀ := by
  obtain ⟨ϖ, hϖ, hv⟩ := hv
  obtain ⟨⟨⟨D, _, _, _, _, _, _, _, _, _⟩, op, fr, hfr⟩, hA, hs, -⟩ :=
    exists_translationGrassmannianPoint (P := T) (l := l) hH hR hϖ hv
  obtain ⟨C, root, inv, sq, hsq, mul, hmul, hsm, hmm, hms⟩ := C
  change D = _ at hA
  change C = _ at hC
  subst hA hC
  exact ⟨⟨⟨⟨_, root, inv, sq, hsq, mul, hmul, hsm, hmm, hms⟩, op, fr, hfr⟩,
    Grassmannian.hasBaseChanges_point hH _⟩, rfl, hs, fun _ h => h (0 : Fin 1)⟩

variable {P : OperationTest (ReducedTest.operation (RootedChainPoint.toBase k H X)) ⥤
    RootedChainPoint.{u, u + 1} k H X}
  (m : Comma.fst (ReducedTest.operation (RootedChainPoint.toBase k H X)) (𝟭 _) ⋙
    Comma.fst _ _ ⟶ P)
  {G : (nerve (OperationTest (ReducedTest.operation (RootedChainPoint.toBase k H X))) :
    SSet.{u + 1}) ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X)}
  (hG : G ≫ spaceOperations k H X = smallNerveMap (Comma.snd _ _))
  (hα : G ≫ spaceAlgebras k H X =
    nerveMap (Comma.fst (ReducedTest.operation (RootedChainPoint.toBase k H X)) (𝟭 _)) ≫
      ReducedTest.algebras (RootedChainPoint.toBase k H X))
  (hP : G ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X = nerveMap P)
  (hm : ∀ z, ∃ h : ((RootedChainPoint.toBase k H X).obj (P.obj z)).1 = z.right,
    ((RootedChainPoint.toBase k H X).map (m.app z)).1 = z.hom ≫ eqToHom h.symm)

include m hα hP hm in
/-- **A perverse sheaf that is not zero has top classes at the translation points of some dominant
cocharacter** over a field, at points of the curve that come from no rational point. -/
theorem exists_topClass (hH : HopfAlgebra.IsReductive k H)
    {A : SheafHo (spaceOperations k H X) (spaceAlgebras k H X)}
    (hA : (A.as.as : (localHeckeSheaves k H X) _⦋0⦌).1 =
      ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))
    (hperverse : IsShiftedPerverse (A.as.as : (localHeckeSheaves k H X) _⦋0⦌) hA)
    (hF : ∀ x, fibreRestriction (A.as.as : (localHeckeSheaves k H X) _⦋0⦌) hA x ∈
      perverseCoconnective (grassmannianGerbeAt x))
    {y₀ : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌} {n₀ : ℤ}
    (hy₀ : ¬ ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction A.as.as hA) y₀).obj i
      ).toDGModule.HomologyVanishes n₀) :
    ∃ l, T.IsDominant l ∧ ∀ (L : Type u) [Field L] [Algebra k L]
      (x : testScheme (CommAlgCat.of k L) ⟶ X)
      (_ : ∀ x₀ : testScheme (CommAlgCat.of k k) ⟶ X,
        x ≠ testHom (CommAlgCat.ofHom (Algebra.ofId k L)) ≫ x₀)
      (v : (functionsFunctor.obj ((Translations.offNode
        (Translations.isHecke_outputPart.{u} 0)).disc fun _ => x) : Type u)ˣ)
      (_ : Translations.IsCoordinate v) (C : RootedChainPoint.{u, u + 1} k H X)
      (hC : (RootedChainPoint.toBase k H X).obj C =
        (operationAt (𝟙 (steps.{u + 1} 1)) (0 : Fin 1), CommAlgCat.of k L))
      (_ : C.chain = (Translations.translationPoint (p := 0) T v l).1),
      ∃ ξ : ClassTuple k, IsClassAt hG A (ReducedTest.mark hC) ξ ∧
        ∀ q, (ξ.cls q).1 = -(l T.twoRho) ∧ (ξ.cls q).2 ≠ 0 := by
  obtain ⟨l, hl, htop⟩ := exists_topPosition (P := T) hH hperverse hF hy₀
  refine ⟨l, hl, fun L _ _ x hx v hv C hC hCv => ?_⟩
  have hL : IsField (CommAlgCat.of k L) := Field.toIsField L
  obtain ⟨B, rfl, hB, hBx⟩ := exists_grassmannianPoint_of_chain_eq hH hL hv hCv
  have hBL : IsField ((grassmannianGerbe k H X 0).p.obj B) := by
    rw [show (grassmannianGerbe k H X 0).p.obj B = CommAlgCat.of k L from congrArg Prod.snd hC]
    exact hL
  refine exists_isClassAt_of_grassmannianPoint m hG hα hP hm (leftFibrations_chains (X := X) hH).1
    hA hL hC fun R hR y hy χ => htop R hR y hy _ (𝟙 _) (isField_classicalPointAt hR hy)
      (fun x₀ h => ?_) (hasPositionShape_of_hom χ.hom hB)
  have := (isField_classicalPointAt hR hy).nontrivial
  exact hx x₀ (hBx x₀ (isAt_of_hom hBL χ h))

end SatakeTheory
