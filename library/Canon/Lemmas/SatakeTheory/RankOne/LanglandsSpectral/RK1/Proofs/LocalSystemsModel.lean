import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.RigidifiedSplitting
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Proofs.PostnikovLocal
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.GeneratorMultiplicative
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.RigidifiedAssembly

/-!
# Local systems of rank one from models of the rigidified ones

Let `X` be separated and locally of finite type over a field of characteristic zero, let `a` and
`b` be models of the local systems of rank one rigidified at a point in degree zero and in
positive degrees.  Then the local systems are the product of the models and `pt/𝔾ₘ`, and along
this product the class of the universal line bundle is the product of those of the two models and
the bundle on `pt/𝔾ₘ`.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.exists_localSystems_model`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry InfinityCat SatakeTheory.RankOne.InfinityCat
open DGQuotient SquareZeroIdeals MonoidalCategory CartesianMonoidalCategory LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement
open SatakeTheory.RankOne.DerivedGeometry.Prestack (sheafClass pullbackClass)
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {Z T : Prestack k}

omit [CharZero k] in
/-- The family of a map to the local systems is the universal one pulled back along it. -/
theorem prodMap_comp_universalLocalSystem (t : T ⟶ localSystems X Z) :
    Prestack.prod.map t (𝟙 (schemeDeRham X)) ≫
        (ObjectProperty.homMk (universalLocalSystem X Z) :
          Prestack.prod (localSystems X Z) (schemeDeRham X) ⟶ Z) =
      ObjectProperty.homMk (mappingFibration.uncurry t.hom) := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  refine congrArg (· ≫ (universalLocalSystem X Z).left) (pullback.hom_ext ?_ ?_)
  · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  · exact ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).trans
      (pullback.lift_snd _ _ _).symm

attribute [local instance] DivisionRing.toRatAlgebra

/-- **Local systems of rank one are the product of the models and `pt/𝔾ₘ`**, the universal bundle
being the product of the bundles of the three factors. -/
theorem exists_localSystems_model [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj,
      e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (nerveEquiv.symm (CommAlgCat.of k k))) =
        η.left.app (op ⦋0⦌) (trivialTorsor k (AddMonoidAlgebra k ℤ)) ∧
      ∀ {J O : Prestack k}, IsPostnikovLocal J.obj → IsPostnikovLocal O.obj →
        ∀ (a : J.obj ⟶ pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e)
          (b : O.obj ⟶ pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e),
        (∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
          HigherCat.IsWeakEquivalence (overFibreMap a (resolvedPoint B))) →
        (∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
          ∀ z : Δ[0] ⟶ algebraFibre J.obj B,
            HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z))) →
        (∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
          HigherCat.IsWeakEquivalence (toUnit (algebraFibre O.obj B))) →
        (∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
          [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (n : ℕ) x x' y,
          Transports (W := J.obj) (resolvedClass
            (commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) x y →
          Transports (resolvedClass
            (commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) x' y →
          SSet.π₀.mk x = SSet.π₀.mk x') →
        (∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
          [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (n : ℕ),
          Function.Injective (SSet.mapπ₀
              (overFibreMap b (resolvedPoint (squareZeroShift k T N (n + 1 : ℕ))))) ∧
            ∀ r o, Transports (resolvedClass
                (commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) r
                ((overFibreMap b _).app _ o) →
              ∃ o', SSet.π₀.mk ((overFibreMap b
                (resolvedPoint (squareZeroShift k T N (n + 1 : ℕ)))).app _ o') = SSet.π₀.mk r) →
        ∃ Ψ : Prestack.prod (Prestack.prod J O) Z ⟶ localSystems X Z,
          IsEquivalenceOver (Prestack.prod (Prestack.prod J O) Z).obj.hom
              (localSystems X Z).obj.hom Ψ.hom.left ∧
            AreNaturallyEquivalentOver Z.obj.hom
              (Ψ.hom.left ≫ (mappingFibration.evalSection (pointSection p) Z.obj).left)
              (baseProd.snd (baseProd J.obj O.obj) Z.obj).left ∧
            ∀ L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌, Prestack.IsLineBundle Z L →
              pullbackClass (Prestack.prod.map Ψ (𝟙 (schemeDeRham X)))
                  (sheafClass (universalBundle L)) =
                pullbackClass (Prestack.prod.map
                    (Prestack.prod.fst (Prestack.prod J O) Z ≫ Prestack.prod.fst J O ≫
                      (ObjectProperty.homMk (a ≫ pathFibreProduct.fst _ e) : J ⟶ localSystems X Z))
                    (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) *
                  pullbackClass (Prestack.prod.map
                    (Prestack.prod.fst (Prestack.prod J O) Z ≫ Prestack.prod.snd J O ≫
                      (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) : O ⟶ localSystems X Z))
                    (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) *
                  pullbackClass
                    (Prestack.prod.fst (Prestack.prod (Prestack.prod J O) Z) (schemeDeRham X) ≫
                      Prestack.prod.snd (Prestack.prod J O) Z) (sheafClass L) := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated k
  have : Algebra.FiniteType k (AddMonoidAlgebra k ℤ) := inferInstance
  obtain ⟨m, e, hm, he, hc, hv⟩ := ClassicalPrestack.exists_shearMap_translation_classifying
    hT (fun R => inferInstance)
    (fun R g h => @mul_comm (HopfAlgebra.Points k (AddMonoidAlgebra k ℤ) R) _ g h) hη
    fun Y hY => isDerivedStack_mappingPrestack ⟨Y, hY⟩ Z hη.2.1
  have hv' : e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k k))) =
      η.left.app (op ⦋0⦌) (trivialTorsor k (AddMonoidAlgebra k ℤ)) :=
    hv.trans (congrArg (η.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  refine ⟨e, hv', fun {J O} hlJ hlO a b ha hJd hOd hJπ hb => ?_⟩
  have hS : leftFibrations (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _
  have hL : leftFibrations (localSystems X Z).obj.hom := (localSystems X Z).property
  have hR := pathFibreProduct.leftFibrations_hom
    (mappingFibration.evalSection (pointSection p) Z.obj) e hL hS Z.property
  have hlR := IsPostnikovLocal.pathFibreProduct hL hS Z.property
    (isPostnikovLocal_localSystems X hη) (isPostnikovLocal_base k)
    (isPostnikovLocal_classifyingStack hη)
    (mappingFibration.evalSection (pointSection p) Z.obj) e
  obtain ⟨Φ, μ, hΦ, hp, hμ₁, hμ₂, hfam⟩ := exists_rigidified_product (schemeDeRham X).property
    Z.property (pointSection p) e m hm he hc
  have hf := isEquivalenceOver_translated hT J.property O.property hR hlJ hlO hlR μ a b hμ₁ hμ₂
    ha hJd hOd hJπ hb
  have hJO := baseProd.leftFibrations_hom J.property O.property
  let ψ := baseProd.lift (baseProd.fst (baseProd J.obj O.obj) Z.obj ≫ translated μ a b)
    (baseProd.snd (baseProd J.obj O.obj) Z.obj) ≫ Φ
  let Ψ : Prestack.prod (Prestack.prod J O) Z ⟶ localSystems X Z := ObjectProperty.homMk ψ
  refine ⟨Ψ, (hf.prodRight hJO hR Z.property).trans
    (baseProd.leftFibrations_hom hJO Z.property) hL hΦ, ?_, fun L hLb => ?_⟩
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left
      (baseProd.lift (baseProd.fst (baseProd J.obj O.obj) Z.obj ≫ translated μ a b)
        (baseProd.snd (baseProd J.obj O.obj) Z.obj)).left hp
    refine (congrArg₂ (AreNaturallyEquivalentOver Z.obj.hom) ?_ ?_).mp h
    · exact (Category.assoc _ _ _).symm
    · exact pullback.lift_snd _ _ _
  have hmul := RankOne.pullbackClass_translation_eq_mul hη he hc hv' hLb
  let μ' : Prestack.prod Z Z ⟶ Z := ObjectProperty.homMk m
  let P := Prestack.prod (Prestack.prod (Prestack.prod J O) Z) (schemeDeRham X)
  let U : (Prestack.prod (Prestack.prod J O) Z ⟶ localSystems X Z) → (P ⟶ Z) := fun t =>
    ObjectProperty.homMk (mappingFibration.uncurry t.hom)
  have hU : ∀ t, pullbackClass (Prestack.prod.map t (𝟙 (schemeDeRham X)))
      (sheafClass (universalBundle L)) = pullbackClass (U t) (sheafClass L) := fun t => by
    rw [show sheafClass (universalBundle L) = _ from
        (Prestack.pullbackClass_sheafClass _ L).symm,
      Prestack.pullbackClass_pullbackClass, prodMap_comp_universalLocalSystem]
  rw [hU, hU, hU]
  refine (DFunLike.congr_fun (Prestack.pullbackClass_eq_of_areNaturallyEquivalentOver
    (f := U Ψ) (g := Prestack.prod.lift
      (Prestack.prod.lift
        (U (Prestack.prod.fst (Prestack.prod J O) Z ≫ Prestack.prod.fst J O ≫
          (ObjectProperty.homMk (a ≫ pathFibreProduct.fst _ e) : J ⟶ localSystems X Z)))
        (U (Prestack.prod.fst (Prestack.prod J O) Z ≫ Prestack.prod.snd J O ≫
          (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) : O ⟶ localSystems X Z))) ≫ μ')
      (Prestack.prod.fst (Prestack.prod (Prestack.prod J O) Z) (schemeDeRham X) ≫
        Prestack.prod.snd (Prestack.prod J O) Z) ≫ μ') (hfam a b)) (sheafClass L)).trans ?_
  rw [← Prestack.pullbackClass_pullbackClass, hmul, map_mul, Prestack.pullbackClass_pullbackClass,
    Prestack.pullbackClass_pullbackClass, Prestack.prod.lift_fst, Prestack.prod.lift_snd,
    ← Prestack.pullbackClass_pullbackClass, hmul, map_mul, Prestack.pullbackClass_pullbackClass,
    Prestack.pullbackClass_pullbackClass, Prestack.prod.lift_fst, Prestack.prod.lift_snd]

end SatakeTheory.RankOne.LanglandsSpectral

end
