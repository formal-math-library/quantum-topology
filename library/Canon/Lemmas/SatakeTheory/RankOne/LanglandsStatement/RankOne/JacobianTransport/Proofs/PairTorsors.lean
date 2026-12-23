import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.FormalTransport
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.Proofs.FieldPointsEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.JacobianTransport.Proofs.PairsGeneration
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.JacobianTransport.ReducedLifts
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.JacobianTransport.TransportedTorsors

/-!
# The family of torsors of a torsor with addition and formal section

A torsor on `A × V` with an addition and a formal section gives a torsor over every algebra with a
point of `V` and a point of `A` over the reduced quotient: its inverse image along a lift of the
second point, lifts being compared by the transport. Such pairs generate `V̂ × A_dR`, so this is
a map to the classifying stack.

## Main definitions

* `LanglandsStatement.RankOne.pairLift`: a pair with a lift of its second point.
* `LanglandsStatement.RankOne.pairTorsors`: the torsors.

## Main results

* `LanglandsStatement.RankOne.exists_transportedFamily`: the map to the classifying stack.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat DeRhamCrystal
  SatakeTheory.RankOne.DeRhamCrystal
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open SatakeTheory.RankOne.LanglandsStatement.CentralTwistFixtures
open scoped MonObj

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

open _root_.LanglandsStatement

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {V A : Over (Spec (CommRingCat.of k))}

/-- The point of `V` of a pair. -/
def pairFst (c : PairPoints V A) :
    (Spec (.of (PairPoints.alg.obj c))).asOver (Spec (.of k)) ⟶ V :=
  c.1.2

/-- It is natural. -/
theorem map_pairFst {c c' : PairPoints V A} (f : c ⟶ c') :
    algHomEquivSpec (PairPoints.alg.map f).hom ≫ pairFst c = pairFst c' :=
  f.1.2

/-- The point of `A` over the reduced quotient of a pair. -/
def pairSnd (c : PairPoints V A) :
    (algSpec (CommRingCat.of k)).obj (op ((discreteReduction k).obj (PairPoints.alg.obj c))) ⟶ A :=
  c.2

/-- It is natural. -/
theorem map_pairSnd {c c' : PairPoints V A} (f : c ⟶ c') :
    (algSpec (CommRingCat.of k)).map ((discreteReduction k).map (PairPoints.alg.map f)).op ≫
      pairSnd c = pairSnd c' :=
  f.2

/-- The point of `A` over the nilradical quotient of a pair. -/
def reducedPoint (c : PairPoints V A) :
    (algSpec (CommRingCat.of k)).obj
      (op ((CommAlgCat.nilradicalReduction k).obj (PairPoints.alg.obj c))) ⟶ A :=
  (algSpec (CommRingCat.of k)).map ((discreteReductionIso k).hom.app _).op ≫ pairSnd c

/-- It is natural. -/
theorem map_reducedPoint {c c' : PairPoints V A} (f : c ⟶ c') :
    (algSpec (CommRingCat.of k)).map
        ((CommAlgCat.nilradicalReduction k).map (PairPoints.alg.map f)).op ≫ reducedPoint c =
      reducedPoint c' := by
  rw [reducedPoint, reducedPoint, ← map_pairSnd f, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ pairSnd c) ?_
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
    (discreteReductionIso k).hom.naturality]

section Lift

variable [Smooth A.hom] [IsSeparated A.hom]

/-- A lift of the point of `A` of a pair. -/
def pointOfPair (c : PairPoints V A) :
    (algSpec (CommRingCat.of k)).obj (op (PairPoints.alg.obj c)) ⟶ A :=
  (ReductionPoint.exists_lift_of_reduction _ (reducedPoint c)).choose

/-- It is a lift. -/
theorem reductionInclusion_pointOfPair (c : PairPoints V A) :
    ReductionPoint.reductionInclusion (PairPoints.alg.obj c) ≫ pointOfPair c = reducedPoint c :=
  (ReductionPoint.exists_lift_of_reduction _ (reducedPoint c)).choose_spec

/-- A pair with a lift of its second point, as a point of `A × V`. -/
def pairLift (c : PairPoints V A) :
    (Spec (.of (PairPoints.alg.obj c))).asOver (Spec (.of k)) ⟶ A ⊗ V :=
  lift (pointOfPair c) (pairFst c)

/-- The lifts of pairs are close along maps of pairs. -/
theorem isCloseFst_pairLift {c c' : PairPoints V A} (f : c ⟶ c') :
    IsCloseFst (PairPoints.alg.obj c') (pairLift c')
      (algHomEquivSpec (PairPoints.alg.map f).hom ≫ pairLift c) := by
  have h : IsClose (T := PairPoints.alg.obj c') (pointOfPair c')
      (algHomEquivSpec (PairPoints.alg.map f).hom ≫ pointOfPair c) := by
    refine (reductionInclusion_pointOfPair c').trans ((map_reducedPoint f).symm.trans ?_)
    refine (congrArg (_ ≫ ·) (reductionInclusion_pointOfPair c).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pointOfPair c)
      (ReductionPoint.reductionInclusion_naturality (PairPoints.alg.map f))).trans
        (Category.assoc _ _ _))
  have e₁ : pairLift c' ≫ fst A V = pointOfPair c' := lift_fst _ _
  have e₂ : (algHomEquivSpec (PairPoints.alg.map f).hom ≫ pairLift c) ≫ fst A V =
      algHomEquivSpec (PairPoints.alg.map f).hom ≫ pointOfPair c :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_fst _ _))
  refine ⟨?_, ?_⟩
  · rw [e₁, e₂]
    exact h
  · refine (lift_snd _ _).trans ((map_pairFst f).symm.trans ?_)
    exact ((congrArg (_ ≫ ·) (lift_snd _ _).symm).trans (Category.assoc _ _ _).symm)

end Lift

variable [Smooth A.hom] [CharZero k] [IsAlgClosed k] [GrpObj A] [IsAbelianVariety A]
    [IsCommMonObj A]
  {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} {e₀ : V ⟶ E.tot} {Φ : E.Addition e₀}
  (S : Φ.FormalSection) (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))

/-- The coordinate ring of the multiplicative group is smooth. -/
theorem smooth_laurentPolynomial : Algebra.Smooth k (LaurentPolynomial k) :=
  HopfAlgebra.smooth_of_charZero

include he₀ in
/-- **The torsors at the pairs.** -/
def pairTorsors : PairPoints V A ⥤ LocallyTrivialTorsor k (LaurentPolynomial k) :=
  have := smooth_laurentPolynomial (k := k)
  transportedTorsors (Rel := IsCloseFst (A := A) (V := V)) (fun χ h => h.comp χ) (S.transport he₀)
    (fun p a b h h' => S.transport_act he₀ p a b h h') PairPoints.alg pairLift
    fun f => isCloseFst_pairLift f

/-- The nerve of the torsors, over the algebras. -/
def pairTorsorsMap :
    Over.mk (nerveMap (PairPoints.alg (V := V) (A := A)) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (ClassicalPrestack.torsors k (LaurentPolynomial k)).animatedPoints :=
  Over.homMk (nerveMap (pairTorsors S he₀)) (by
    refine (Category.assoc _ _ _).symm.trans ?_
    rfl)

variable {Q Z : Prestack k} {θ : (schemeOrdinaryPoints k).obj V ⟶ Q.obj}

/-- **The transported family is a map to the classifying stack.** -/
theorem exists_transportedFamily (hθ : SSet.IsUniversalMapTo IsDerivedStack θ)
    (hZ : IsDerivedStack Z.obj)
    (ψ : (ClassicalPrestack.torsors k (LaurentPolynomial k)).animatedPoints ⟶ Z.obj) :
    ∃ f : Prestack.prod Q (schemeDeRham A) ⟶ Z,
      AreNaturallyEquivalentOver Z.obj.hom (pairPointsMap (A := A) θ ≫ f.hom).left
        (pairTorsorsMap S he₀ ≫ ψ).left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨f, hf⟩ := (isLocalAlong_pairPointsMap (A := A) θ hθ Z hZ
    ).exists_comp_areNaturallyEquivalentOver Z.property (pairTorsorsMap S he₀ ≫ ψ)
  exact ⟨ObjectProperty.homMk f, hf⟩

end SatakeTheory.RankOne.LanglandsStatement.RankOne

end
