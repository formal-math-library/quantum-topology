import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Canon.Lemmas.SatakeTheory.HeckeColourSheaf.ForgetBundles

/-!
# Half-twisted sheaves for a group without Lie algebra from those for the trivial group

Forgetting the bundles maps the local spaces of a group without Lie algebra to those of the trivial
group, and half-twisted sheaves pull back along this map.

## Main definitions

* `SatakeTheory.forgetBundlePoints`: the map of spaces.

## Main results

* `SatakeTheory.isHalfTwisted_forgetBundles`: pullback keeps the half twist.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Subsingleton (HopfAlgebra.PointDerivation k H)] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom]

/-- Forgetting the bundles keeps operations and algebras. -/
theorem nerveMap_forgetBundles : nerveMap (forgetBundles.{u, u + 1} k H X) ≫
    nerveMap (RootedChainPoint.toBase k k X) = nerveMap (RootedChainPoint.toBase k H X) :=
  rfl

variable (k H X) in
/-- **Forgetting the bundles** of the points of the local spaces. -/
def forgetBundlePoints : (automorphicPoints k H X).left ⟶ (automorphicPoints k k X).left :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ nerveMap (forgetBundles k H X))
    ((pullback.condition (f := reducedChains (k := k))
      (g := nerveMap (RootedChainPoint.toBase k H X))).trans
        ((congrArg (_ ≫ ·) nerveMap_forgetBundles.symm).trans (Category.assoc _ _ _).symm))

/-- It keeps operations and algebras. -/
theorem forgetBundlePoints_hom : forgetBundlePoints k H X ≫ (automorphicPoints k k X).hom =
    (automorphicPoints k H X).hom := by
  exact pullback.lift_fst _ _ _

/-- It keeps operations. -/
theorem forgetBundlePoints_toOperation :
    forgetBundlePoints k H X ≫ automorphicPoints.toOperation k k X =
      automorphicPoints.toOperation k H X :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst _ _) forgetBundlePoints_hom)

/-- It keeps algebras. -/
theorem forgetBundlePoints_toAlgebras :
    forgetBundlePoints k H X ≫ automorphicPoints.toAlgebras k k X =
      automorphicPoints.toAlgebras k H X :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd _ _) forgetBundlePoints_hom)

/-- It forgets the bundles of the chain of a point. -/
theorem forgetBundlePoints_toChains :
    forgetBundlePoints k H X ≫ automorphicPoints.toChains k k X =
      automorphicPoints.toChains k H X ≫ nerveMap (forgetBundles k H X) :=
  pullback.lift_snd _ _ _

/-- A change of the sign of a root stays one. -/
theorem isNegation_forgetBundles {A : RootedChainPoint.{u, u + 1} k H X} {f : A ⟶ A}
    (hf : RootedChainPoint.IsNegation f) :
    RootedChainPoint.IsNegation ((forgetBundles k H X).map f) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hf
  have e₁ : f.chain.operation = 𝟙 _ := congrArg ChainPoint.Hom.operation h₃
  have e₂ : f.chain.map = 𝟙 _ := congrArg ChainPoint.Hom.map h₃
  exact ⟨h₁, h₂, bareChain_hom_ext e₁ e₂, h₄⟩

variable (k H X) in
/-- The same on dg points. -/
abbrev forgetBundleDgPoints : dgPointsOver (automorphicPoints.toAlgebras k H X) ⟶
    dgPointsOver (automorphicPoints.toAlgebras k k X) :=
  dgPointsOverMap (forgetBundlePoints k H X) forgetBundlePoints_toAlgebras

/-- It keeps operations. -/
theorem forgetBundleDgPoints_operation : forgetBundleDgPoints k H X ≫
    pullback.fst (automorphicPoints.toAlgebras k k X) (toAnimated k) ≫
      automorphicPoints.toOperation k k X =
    pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X :=
  (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) forgetBundlePoints_toOperation))

/-- Loops that change the sign of the root stay such loops. -/
theorem isNegationLoop_forgetBundles
    {e : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋1⦌} (he : IsNegationLoop e) :
    IsNegationLoop ((forgetBundleDgPoints k H X).app _ e) := by
  obtain ⟨h₁, h₂, A, f, hf, h₃⟩ := he
  have e₁ : forgetBundleDgPoints k H X ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ forgetBundlePoints k H X := pullback.lift_fst _ _ _
  have e₂ : forgetBundleDgPoints k H X ≫ pullback.snd _ _ = pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  have hz := ConcreteCategory.congr_hom (NatTrans.congr_app e₁ (op ⦋1⦌)) e
  let z := (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ e
  have hb := (congrArg ((automorphicPoints k k X).hom.app _) hz).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app forgetBundlePoints_hom (op ⦋1⦌)) z)
  have hR := ConcreteCategory.congr_hom (NatTrans.congr_app e₂ (op ⦋1⦌)) e
  have hc := (congrArg ((automorphicPoints.toChains k k X).app _) hz).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app forgetBundlePoints_toChains (op ⦋1⦌)) z)
  let S : SSet.{u + 1} := nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k
  refine ⟨(congrArg (fun y => y = S.σ 0 (S.δ 1 y)) hb).mpr h₁,
    (congrArg (fun y => y = (DGAlgebra k).σ 0 ((DGAlgebra k).δ 1 y)) hR).mpr h₂, _, _,
    isNegation_forgetBundles hf, hc.trans ?_⟩
  rw [NatTrans.comp_app_apply]
  exact (congrArg ((nerveMap (forgetBundles k H X)).app _) h₃).trans
    (CategoryTheory.nerveMap_app_mk₁ (forgetBundles k H X) f)

/-- **Half-twisted sheaves pull back to half-twisted sheaves.** -/
theorem isHalfTwisted_forgetBundles [CharZero k] {x : (localHeckeSheaves k k X) _⦋0⦌}
    (hx : IsHalfTwisted x) :
    IsHalfTwisted ((sheafFamily.pullback (forgetBundlePoints k H X) forgetBundlePoints_toOperation
      forgetBundlePoints_toAlgebras).app _ x) := by
  intro e hq hr
  let m := partPoints.map (forgetBundleDgPoints k H X) forgetBundleDgPoints_operation x.1
  have h₁ : m ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have h₂ : m ≫ pullback.snd _ _ = pullback.snd _ _ ≫ forgetBundleDgPoints k H X :=
    pullback.lift_snd _ _ _
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋1⦌)) e
  have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋1⦌)) e
  let Q := nerve (SubOperation FactorisationOperad.toFinPtd x.1)
  have key := hx (m.app _ e) ((congrArg (fun y => y = Q.σ 0 (Q.δ 1 y)) e₁).mpr hq)
    ((congrArg IsNegationLoop e₂).mpr (isNegationLoop_forgetBundles hr))
  dsimp only at key
  rw [← SSet.δ_naturality_apply m 1 e] at key
  have h₃ : m ≫ pullback.snd _ _ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.snd _ _ := by
    rw [reassoc_of% h₂]
    exact congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)
  have e₃ := ConcreteCategory.congr_hom (NatTrans.congr_app h₃ (op ⦋0⦌)) ((partPoints _ _).δ 1 e)
  exact (congrArg (fun R => Prestack.IsNegationEdge R _ _) e₃).mp key

end SatakeTheory

end
