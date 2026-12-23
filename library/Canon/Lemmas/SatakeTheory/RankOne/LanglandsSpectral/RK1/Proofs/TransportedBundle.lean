import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.ClassifyingOperation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.TransportedProduct
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.JacobianBundle

/-!
# The multiplicative bundle of a formal section

A torsor on `A × V` with an addition and a formal section gives a map from `V̂ × A_dR` to the
classifying stack of `𝔾ₘ`, read on pairs as the transported torsors.  It takes the addition of
`A` to the multiplication, so every line bundle pulls back along it to a line bundle that is
multiplicative for the addition of `A`.

Original citation: Mazur, Messing, Universal extensions and one dimensional crystalline cohomology.
See more: Cais, Canonical extensions of Néron models of Jacobians, arXiv:0909.1849, Section 2,
(2.1)–(2.2) and Proposition 2.2; Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p.
13.

## Main results

* `LanglandsSpectral.pairPointsMap_prodMap`: pairs are natural in the second scheme.
* `LanglandsSpectral.exists_multiplicative_transportedFamily`: the map and its bundles.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat
  SatakeTheory.RankOne.InfinityCat DeRhamCrystal HopfAlgebra
open LanglandsStatement SatakeTheory.RankOne.LanglandsStatement.RankOne
open SatakeTheory.RankOne.DerivedGeometry.Prestack (pullbackClass sheafClass)
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace SatakeTheory.RankOne.LanglandsSpectral

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {V : Over (Spec (CommRingCat.of k))} {Q : Prestack k}

/-- The pairs in the product are natural in the second scheme. -/
theorem pairPointsMap_prodMap (θ : (schemeOrdinaryPoints k).obj V ⟶ Q.obj)
    {A A' : Over (Spec (CommRingCat.of k))} (g : A' ⟶ A) :
    (pairPointsMap (A := A') θ).left ≫
        (Prestack.prod.map (𝟙 Q) (ClassicalPrestack.deRhamMap (schemePrestackMap g) :
          schemeDeRham A' ⟶ schemeDeRham A)).hom.left =
      nerveMap (pairMap (V := V) g) ≫ (pairPointsMap (A := A) θ).left := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm)
    change (pairPointsMap θ).left ≫ pullback.fst _ _ ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact pullback.lift_fst _ _ _
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ?_)
    rw [← cancel_mono (fibreProduct (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (CommRingCat.of k)).obj A)).pointsProjection
        (animatedAlgebras.reducedPiZero k)).ι]
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    rfl

/-- Two homotopic pairs of maps give homotopic maps into the product, after any operation. -/
theorem areNaturallyEquivalentOver_comp_lift {C T S W : SSet.{u}} [SSet.Quasicategory C]
    {M : Over C}
    (hM : SSet.leftFibrations M.hom) {m : pullback M.hom M.hom ⟶ W} {r : W ⟶ C}
        [SSet.InnerFibration r]
    (hm : m ≫ r = pullback.snd M.hom M.hom ≫ M.hom) {F : T ⟶ S} {a b : S ⟶ M.left}
    {w : a ≫ M.hom = b ≫ M.hom} {a' b' : T ⟶ M.left} {w' : a' ≫ M.hom = b' ≫ M.hom}
    (h₁ : AreNaturallyEquivalentOver M.hom (F ≫ a) a')
    (h₂ : AreNaturallyEquivalentOver M.hom (F ≫ b) b') :
    AreNaturallyEquivalentOver r ((F ≫ pullback.lift a b w) ≫ m)
      (pullback.lift a' b' w' ≫ m) :=
  CatTransfer.areNaturallyEquivalentOver_comp_right m hm
    (areNaturallyEquivalentOver_pairs hM hM
      (by rwa [Category.assoc, pullback.lift_fst, pullback.lift_fst])
      (by rwa [Category.assoc, pullback.lift_snd, pullback.lift_snd]))

variable [CharZero k] [IsAlgClosed k]
  {A : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [IsCommMonObj A]
  [Smooth A.hom]
  {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} {e₀ : V ⟶ E.tot} {Φ : E.Addition e₀}
  (S : Φ.FormalSection) (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))

/-- A morphism of schemes on the second factor of the product with a de Rham prestack. -/
abbrev prodDeRhamMap (Q : Prestack k) {A A' : Over (Spec (CommRingCat.of k))} (g : A' ⟶ A) :
    Prestack.prod Q (schemeDeRham A') ⟶ Prestack.prod Q (schemeDeRham A) :=
  Prestack.prod.map (𝟙 Q) (ClassicalPrestack.deRhamMap (schemePrestackMap g))

/-- **The bundle of a formal section**: a map that on pairs is the transported torsors, along
which every line bundle pulls back to a line bundle multiplicative for the addition. -/
theorem exists_multiplicative_transportedFamily {Z : Prestack k}
    {ζ : classifyingPoints k (LaurentPolynomial k) ⟶ Z.obj}
    (hζ : IsClassifyingStack k (LaurentPolynomial k) ζ)
    {θ : (schemeOrdinaryPoints k).obj V ⟶ Q.obj}
    (hθ : SSet.IsUniversalMapTo IsDerivedStack θ)
    (ψ : (ClassicalPrestack.torsors k (LaurentPolynomial k)).animatedPoints ⟶ Z.obj)
    (hψ : AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k (LaurentPolynomial k)) ≫ ψ).left
        ζ.left) :
    ∃ f : Prestack.prod Q (schemeDeRham A) ⟶ Z,
      AreNaturallyEquivalentOver Z.obj.hom (pairPointsMap (A := A) θ ≫ f.hom).left
        (pairTorsorsMap S he₀ ≫ ψ).left ∧
      ∀ L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌, Prestack.IsLineBundle Z L →
        Prestack.IsLineBundle _ ((Prestack.underlyingPullback f).app (op ⦋0⦌) L) ∧
        pullbackClass (prodDeRhamMap Q μ[A]) (pullbackClass f (sheafClass L)) =
          pullbackClass (prodDeRhamMap Q (fst A A)) (pullbackClass f (sheafClass L)) *
            pullbackClass (prodDeRhamMap Q (snd A A)) (pullbackClass f (sheafClass L)) := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated k
  have hZ := Z.property
  have hq := hZ.isCoCartesianFibration
  obtain ⟨f, hf⟩ := exists_transportedFamily S he₀ hθ hζ.2.1 ψ
  obtain ⟨m, hm, hmul⟩ :=
    exists_operation_groupMul_pullbackClass_eq_mul hζ affineGroupFunctor_mul_comm
  have hpair := areNaturallyEquivalentOver_pairTorsorsMap_mul S he₀
    (fun F hF => ⟨_, _, _, hF.isAugmentedCechConerve_ofAlgebra hT⟩) hζ.2.1 hψ hm
  have := hZ.innerFibration
  have : IsSeparated A.hom := inferInstance
  have : LocallyOfFiniteType (A ⊗ A).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst A.hom A.hom ≫ A.hom))
  have : IsSeparated (A ⊗ A).hom :=
    inferInstanceAs (IsSeparated (pullback.fst A.hom A.hom ≫ A.hom))
  have hloc := isLocalAlong_pairPointsMap (V := V) (A := A ⊗ A) θ hθ Z hζ.2.1
  -- the family at the pairs mapped by a morphism
  have hg : ∀ g : A ⊗ A ⟶ A, AreNaturallyEquivalentOver Z.obj.hom
      ((pairPointsMap (A := A ⊗ A) θ).left ≫ (prodDeRhamMap Q g ≫ f).hom.left)
      (pairFamily S he₀ g ψ).left := fun g => by
    have h := CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap (pairMap (V := V) g)) hf
    have hp : nerveMap (pairMap (V := V) g) ≫ (pairTorsorsMap S he₀).left =
        (ClassicalPrestack.animatedPointsMap (pairTorsorsBased S he₀ g)).left := by
      refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
      rfl
    refine (congrArg₂ (AreNaturallyEquivalentOver Z.obj.hom) ?_
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ψ.left) hp))).mp h
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f.hom.left)
      (pairPointsMap_prodMap θ g).symm).trans (Category.assoc _ _ _))
  let μ' : Prestack.prod Z Z ⟶ Z := ObjectProperty.homMk m
  let R := Prestack.prod.lift (prodDeRhamMap Q (fst A A) ≫ f)
    (prodDeRhamMap Q (snd A A) ≫ f) ≫ μ'
  have key : AreNaturallyEquivalentOver Z.proj
      (Prestack.Hom.points (prodDeRhamMap Q μ[A] ≫ f)) (Prestack.Hom.points R) := by
    refine hloc.areNaturallyEquivalentOver hZ (f := (prodDeRhamMap Q μ[A] ≫ f).hom) (f' := R.hom)
      (CatTransfer.areNaturallyEquivalentOver_trans hq (hg μ[A])
        (CatTransfer.areNaturallyEquivalentOver_trans hq hpair ?_))
    refine CatTransfer.areNaturallyEquivalentOver_symm hq ?_
    exact (congrArg (AreNaturallyEquivalentOver Z.obj.hom · _) (Category.assoc _ _ _)).mp
      (areNaturallyEquivalentOver_comp_lift hZ (Over.w m) (hg (fst A A)) (hg (snd A A)))
  refine ⟨f, hf, fun L hL => ⟨hL.pullback f, ?_⟩⟩
  simp only [Prestack.pullbackClass_pullbackClass]
  rw [
    Prestack.pullbackClass_eq_of_areNaturallyEquivalentOver key,
        ← Prestack.pullbackClass_pullbackClass,
    hmul L hL, map_mul, Prestack.pullbackClass_pullbackClass, Prestack.pullbackClass_pullbackClass,
    Prestack.prod.lift_fst, Prestack.prod.lift_snd]

end SatakeTheory.RankOne.LanglandsSpectral

end
