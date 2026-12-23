import Canon.Lemmas.LanglandsTheory.DiscSectionsExamples.SpecialLinear
import Canon.Lemmas.LanglandsTheory.HalfTwist.HeckeWitness
import Canon.Lemmas.LanglandsStatement.ChainPointFixtures
import Canon.Lemmas.MainEquivalence.Isogeny.EdgeValues
import Canon.Lemmas.SatakeTheory.HeckeColourSheaf.PartPoint
import Canon.Lemmas.SatakeTheory.HeckeColourSheaf.TorusRoots

/-!
# A half-twisted sheaf for a torus

For a torus the relative determinants of runs are free, so its local Hecke spaces map to those of
the trivial group by forgetting the bundles.  A half-twisted sheaf there pulls back to one for the
torus, with the same values at the trivial bundles with free roots.

## Main definitions

* `SatakeTheory.FreeRuns.forgetPoints`: the map of spaces.

## Main results

* `SatakeTheory.FreeRuns.exists_isHalfTwisted_ne_zero`: the sheaf and a point where it is not zero.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement LanglandsTheory
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsSpectral (localOperations localAlgebras)
open MainEquivalence (HasEdgeValues simplex_app_app)

noncomputable section

namespace SatakeTheory.FreeRuns

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] (F : FreeRuns.{u, u + 1} k H X)

/-- **Forgetting the bundles** of the points of the local spaces. -/
def forgetPoints : (automorphicPoints k H X).left ⟶ (automorphicPoints k k X).left :=
  pullback.lift (pullback.fst _ _)
    (automorphicPoints.toChains k H X ≫ nerveMap F.forgetBundles) (by
      rw [Category.assoc]
      exact pullback.condition)

/-- It keeps operations and algebras. -/
theorem forgetPoints_hom :
    F.forgetPoints ≫ (automorphicPoints k k X).hom = (automorphicPoints k H X).hom :=
  pullback.lift_fst _ _ _

/-- It keeps operations. -/
theorem forgetPoints_toOperation : F.forgetPoints ≫ automorphicPoints.toOperation k k X =
    automorphicPoints.toOperation k H X :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst _ _) F.forgetPoints_hom)

/-- It keeps algebras. -/
theorem forgetPoints_toAlgebras : F.forgetPoints ≫ automorphicPoints.toAlgebras k k X =
    automorphicPoints.toAlgebras k H X :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd _ _) F.forgetPoints_hom)

/-- It forgets the bundles of the chain of a point. -/
theorem forgetPoints_toChains : F.forgetPoints ≫ automorphicPoints.toChains k k X =
    automorphicPoints.toChains k H X ≫ nerveMap F.forgetBundles :=
  pullback.lift_snd _ _ _

/-- A change of the sign of a root stays one. -/
theorem isNegation_forgetBundles {A : RootedChainPoint.{u, u + 1} k H X} {f : A ⟶ A}
    (hf : RootedChainPoint.IsNegation f) :
    RootedChainPoint.IsNegation (F.forgetBundles.map f) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hf
  have e₁ : f.chain.operation = 𝟙 _ := congrArg ChainPoint.Hom.operation h₃
  have e₂ : f.chain.map = 𝟙 _ := congrArg ChainPoint.Hom.map h₃
  exact ⟨h₁, h₂, bareChain_hom_ext e₁ e₂, h₄⟩

/-- The same on dg points. -/
abbrev forgetDgPoints : dgPointsOver (automorphicPoints.toAlgebras k H X) ⟶
    dgPointsOver (automorphicPoints.toAlgebras k k X) :=
  dgPointsOverMap F.forgetPoints F.forgetPoints_toAlgebras

/-- Loops that change the sign of the root stay such loops. -/
theorem isNegationLoop_forgetDgPoints
    {e : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋1⦌} (he : IsNegationLoop e) :
    IsNegationLoop (F.forgetDgPoints.app _ e) := by
  obtain ⟨h₁, h₂, A, f, hf, h₃⟩ := he
  have e₁ : F.forgetDgPoints ≫ pullback.fst _ _ = pullback.fst _ _ ≫ F.forgetPoints :=
    pullback.lift_fst _ _ _
  have e₂ : F.forgetDgPoints ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hz := simplex_app_app e₁ e
  have hb := (congrArg ((automorphicPoints k k X).hom.app _) hz).trans
    (simplex_app_app F.forgetPoints_hom
      ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ e))
  have hR := simplex_app_app e₂ e
  have hc := (congrArg ((automorphicPoints.toChains k k X).app _) hz).trans
    (simplex_app_app F.forgetPoints_toChains
      ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ e))
  let S : SSet.{u + 1} := nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k
  refine ⟨(congrArg (fun y => y = S.σ 0 (S.δ 1 y)) hb).mpr h₁,
    (congrArg (fun y => y = (DGAlgebra k).σ 0 ((DGAlgebra k).δ 1 y)) hR).mpr h₂, _, _,
    F.isNegation_forgetBundles hf, hc.trans ?_⟩
  rw [NatTrans.comp_app_apply]
  exact (congrArg ((nerveMap F.forgetBundles).app _) h₃).trans (nerveMap_app_mk₁ F.forgetBundles f)

/-- **Half-twisted sheaves pull back to half-twisted sheaves.** -/
theorem isHalfTwisted_pullback [CharZero k] {x : (localHeckeSheaves k k X) _⦋0⦌}
    (hx : IsHalfTwisted x) :
    IsHalfTwisted ((sheafFamily.pullback F.forgetPoints F.forgetPoints_toOperation
      F.forgetPoints_toAlgebras).app _ x) :=
  HasEdgeValues.pullback (R := Prestack.IsNegationEdge) (N := {e | IsNegationLoop e}) hx _
    (pullback.lift_snd _ _ _) fun _ => F.isNegationLoop_forgetDgPoints

/-- It keeps operations. -/
theorem forgetDgPoints_operation :
    F.forgetDgPoints ≫ localOperations k k X = localOperations k H X :=
  (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) F.forgetPoints_toOperation))

/-- It keeps algebras. -/
theorem forgetDgPoints_algebra : F.forgetDgPoints ≫ localAlgebras k k X = localAlgebras k H X :=
  pullback.lift_snd _ _ _

variable [CharZero k]

include F in
/-- **A half-twisted sheaf over a colour of Hecke kind that is not zero at a point.** -/
theorem exists_isHalfTwisted_ne_zero (n : ℕ) (x₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ x : (localHeckeSheaves k H X) _⦋0⦌, x.1 = heckeTuple n ∧ IsHalfTwisted x ∧
      ∃ v : (partPoints (localOperations k H X) x.1) _⦋0⦌, ¬ Prestack.IsNegationEdge
        ((pullback.snd _ _ ≫ localAlgebras k H X :
          partPoints (localOperations k H X) x.1 ⟶ _).app _ v)
        (x.2.1.app _ v) ((moduleFamily k).σ 0 (x.2.1.app _ v)) := by
  have := DiscSections.flat_hopfGroup k H
  have := DiscSections.locallyOfFinitePresentation_hopfGroup k H
  obtain ⟨G, G', r, hG, hr, hG'⟩ := exists_halfTwisted_signedSection (trivialIso k)
  let P : ChainPoint.{u, u + 1} X (hopfGroup k H) := ChainPoint.Sanity.trivialPoint
    (R := ((animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _
      (algebraVertex (groundSemifreeObj k))) : ComposableArrows _ 0).left)
    (heckeIdentity n) (fun _ => toUnit _ ≫ x₀) fun _ _ h => absurd trivial h
  obtain ⟨v, hv, hP⟩ := exists_partPoint n (algebraVertex (groundSemifreeObj k))
    (F.rootedOf P) rfl
  let m := partPoints.map F.forgetDgPoints F.forgetDgPoints_operation (heckeTuple n)
  have hm : m ≫ pullback.snd _ _ = pullback.snd _ _ ≫ F.forgetDgPoints := pullback.lift_snd _ _ _
  have ha : m ≫ partAlgebra X (heckeTuple n) = pullback.snd _ _ ≫ localAlgebras k H X := by
    rw [reassoc_of% hm]
    exact congrArg (_ ≫ ·) F.forgetDgPoints_algebra
  have hv' : (partAlgebra X (heckeTuple n)).app _ (m.app _ v) =
      algebraVertex (groundSemifreeObj k) := (simplex_app_app ha v).trans hv
  have hP' : (partChains X (heckeTuple n)).app _ (m.app _ v) =
      ComposableArrows.mk₀ (TrivialGroupChain.rootedOf (bareChain P)) := by
    have hc : m ≫ partChains X (heckeTuple n) =
        (pullback.snd _ _ ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X) ≫
          nerveMap F.forgetBundles := by
      rw [reassoc_of% hm]
      refine Eq.trans (congrArg (_ ≫ ·) ((pullback.lift_fst_assoc _ _ _ _).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) F.forgetPoints_toChains)))) ?_
      simp only [Category.assoc]
    have hQ : F.forgetBundles.obj (F.rootedOf P) = TrivialGroupChain.rootedOf (bareChain P) :=
      F.bareRooted_rootedOf P
    generalize TrivialGroupChain.rootedOf (bareChain P) = Q' at hQ ⊢
    generalize F.rootedOf P = Q at hP hQ
    subst hQ
    refine (simplex_app_app hc v).trans ?_
    rw [NatTrans.comp_app_apply, hP]
    exact nerveMap_app_mk₀ _ Q
  obtain ⟨z, hz, hgz⟩ := exists_signedPoint n hv' hP'
  refine ⟨_, rfl, F.isHalfTwisted_pullback (isHalfTwisted_heckeSheaf (X := X) n hG), v, ?_⟩
  have hval : (heckeSheaf X n G).2.1.app _ (m.app _ v) = (Prestack.sectionMap _
      ((Prestack.underlyingPullback (deRhamMap (signedToGerbe (trivialIso k)))).app _ G)).app _ z :=
    by
    rw [sectionMap_underlyingPullback_app, hgz]
    rfl
  have key : ¬ Prestack.IsNegationEdge (algebraVertex (groundSemifreeObj k))
      ((heckeSheaf X n G).2.1.app _ (m.app _ v))
      ((moduleFamily k).σ 0 ((heckeSheaf X n G).2.1.app _ (m.app _ v))) := by
    rw [hval]
    refine not_isNegationEdge_value r hr hz ?_
    rw [hG']
    refine (SignTwist.twist_app_zero _ _ _ z).trans ?_
    refine (congrArg ((freeSection fun _ : PUnit.{u + 1} => (0 : ℤ)).app _) hz).trans ?_
    exact (tupleVertex_tupleOf _).symm.trans rfl
  exact fun h => key ((congrArg (Prestack.IsNegationEdge · _ _) hv).mp h)

end SatakeTheory.FreeRuns

end
