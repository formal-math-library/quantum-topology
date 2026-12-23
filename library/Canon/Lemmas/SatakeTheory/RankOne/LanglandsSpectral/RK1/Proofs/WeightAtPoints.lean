import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.WeightShape
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.DegreeWeight

/-!
# The weight of a Poincaré bundle at a point of the models and of the degree

Let the local systems receive a product `(J × O) × Z`, `Z` being `pt/𝔾ₘ`, with the universal
bundle the product of those of the factors.  Over a point of `J × O` and a line bundle of degree
`d` a Poincaré bundle restricts to `Z` as the `d`-th power of the generating bundle.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.RK1.pullbackClass_universalBundle_at_point`: the class at a point of the curve.
* `LanglandsSpectral.RK1.pullbackClass_poincare_at_point`: the weight is the degree.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat
  LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
open SatakeTheory.RankOne.DerivedGeometry.Prestack (sheafClass pullbackClass)
open ClassicalLanglands SatakeTheory.RankOne.LanglandsStatement.RankOne

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open SatakeTheory.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {Z J O : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  (uJ : J ⟶ LanglandsStatement.localSystems X Z) (uO : O ⟶ LanglandsStatement.localSystems X Z)
  (Ψ : Prestack.prod (Prestack.prod J O) Z ⟶ LanglandsStatement.localSystems X Z)
  (hU : pullbackClass (Prestack.prod.map Ψ (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) =
    pullbackClass (Prestack.prod.map (Prestack.prod.fst (Prestack.prod J O) Z ≫
        Prestack.prod.fst J O ≫ uJ) (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) *
      pullbackClass (Prestack.prod.map (Prestack.prod.fst (Prestack.prod J O) Z ≫
        Prestack.prod.snd J O ≫ uO) (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) *
      pullbackClass (Prestack.prod.fst (Prestack.prod (Prestack.prod J O) Z) (schemeDeRham X) ≫
        Prestack.prod.snd (Prestack.prod J O) Z) (sheafClass L))
  (ρ : Prestack.point k ⟶ Prestack.prod J O)

include hU in
/-- **Over a point of the models and of the curve the universal bundle is the generating one.** -/
theorem pullbackClass_universalBundle_at_point (hL : Prestack.IsLineBundle Z L)
    (x : Prestack.point k ⟶ schemeDeRham X) :
    pullbackClass (Prestack.prod.lift (Prestack.prod.lift (Prestack.toPoint Z ≫ ρ) (𝟙 Z) ≫ Ψ)
        (Prestack.toPoint Z ≫ x)) (sheafClass (universalBundle L)) = sheafClass L := by
  let i := Prestack.prod.lift (Prestack.toPoint Z ≫ ρ) (𝟙 Z)
  let j : Z ⟶ Prestack.prod (Prestack.prod (Prestack.prod J O) Z) (schemeDeRham X) :=
    Prestack.prod.lift i (Prestack.toPoint Z ≫ x)
  have hj : Prestack.prod.lift (i ≫ Ψ) (Prestack.toPoint Z ≫ x) =
      j ≫ Prestack.prod.map Ψ (𝟙 (schemeDeRham X)) := by
    refine Prestack.prod.hom_ext ?_ ?_
    · rw [Category.assoc, Prestack.prod.lift_fst, Prestack.prod.map_fst, ← Category.assoc,
        Prestack.prod.lift_fst]
    · rw [Category.assoc, Prestack.prod.lift_snd, Prestack.prod.map_snd, ← Category.assoc,
        Prestack.prod.lift_snd, Category.comp_id]
  have hUl : Prestack.IsLineBundle _ (universalBundle (X := X) L) := hL.pullback _
  have hone : ∀ v : Prestack.prod J O ⟶ LanglandsStatement.localSystems X Z,
      pullbackClass j (pullbackClass (Prestack.prod.map
          (Prestack.prod.fst (Prestack.prod J O) Z ≫ v)
        (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L))) = 1 := fun v => by
    rw [Prestack.pullbackClass_pullbackClass,
      show j ≫ Prestack.prod.map (Prestack.prod.fst (Prestack.prod J O) Z ≫ v) (𝟙 _) =
        Prestack.toPoint Z ≫ Prestack.prod.lift (ρ ≫ v) x by
        refine Prestack.prod.hom_ext ?_ ?_
        · rw [Category.assoc, Category.assoc, Prestack.prod.lift_fst, Prestack.prod.map_fst,
            ← Category.assoc, Prestack.prod.lift_fst, ← Category.assoc, Prestack.prod.lift_fst,
            Category.assoc]
        · rw [Category.assoc, Category.assoc, Prestack.prod.lift_snd, Prestack.prod.map_snd,
            ← Category.assoc, Prestack.prod.lift_snd, Category.comp_id],
      ← Prestack.pullbackClass_pullbackClass, pullbackClass_point_eq_one hUl, map_one]
  rw [hj, ← Prestack.pullbackClass_pullbackClass, hU, map_mul, map_mul, hone, hone, one_mul,
    one_mul,
    Prestack.pullbackClass_pullbackClass, ← Category.assoc, Prestack.prod.lift_fst,
    Prestack.prod.lift_snd, Prestack.pullbackClass_sheafClass, Prestack.underlyingPullback_id]
  rfl

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : (Prestack.QCoh (Prestack.prod (LanglandsStatement.localSystems X Z)
     (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌}

include hU in
/-- **A Poincaré bundle has the weight of the degree over every point.** -/
theorem pullbackClass_poincare_at_point (hL : Prestack.IsLineBundle Z L)
    {g : (Prestack.SheafClasses Z)ˣ} (hg : Units.val g = sheafClass L)
    (hP : HasPoincareLaws L a m P) (ha : HasPointValues a) (hm : HasTensorValues m)
    (F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory)
    {M : (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).left.Modules}
    (hM : M.IsInvertible)
    (hF : pointBundleClass (F.obj (groundObject k)) (F.w_obj _) = Scheme.LineClass.mk M hM)
    {d : ℤ} (hd : M.HasLineDegree
      (snd X ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))).left d) :
    pullbackClass (Prestack.prod.lift (Prestack.prod.lift (Prestack.toPoint Z ≫ ρ) (𝟙 Z) ≫ Ψ)
        (constantMap Z F)) (sheafClass P) = Units.val (g ^ d) := by
  let h := Prestack.prod.lift (Prestack.toPoint Z ≫ ρ) (𝟙 Z) ≫ Ψ
  have hc : ∀ x : Prestack.point k ⟶ schemeDeRham X,
      familyClass (Prestack.isSymmetricMonoidal_qcoh Z) h P
        ((Prestack.toPoint Z ≫ x) ≫ ClassicalPrestack.deRhamMap a) = sheafClass L := fun x => by
    let α : schemeDeRham X ⟶ (picardPrestack X).deRham := ClassicalPrestack.deRhamMap a
    change sheafClass ((Prestack.underlyingPullback
      (Prestack.prod.lift h ((Prestack.toPoint Z ≫ x) ≫ α))).app (op ⦋0⦌) P) = _
    rw [← Prestack.pullbackClass_sheafClass,
      show Prestack.prod.lift h ((Prestack.toPoint Z ≫ x) ≫ α) =
        Prestack.prod.lift h (Prestack.toPoint Z ≫ x) ≫ Prestack.prod.map (𝟙 _) α by
        refine Prestack.prod.hom_ext ?_ ?_
        · rw [Prestack.prod.lift_fst, Category.assoc, Prestack.prod.map_fst, ← Category.assoc,
            Prestack.prod.lift_fst, Category.comp_id]
        · rw [Prestack.prod.lift_snd, Category.assoc (Prestack.prod.lift h _),
            Prestack.prod.map_snd, ← Category.assoc (Prestack.prod.lift h _),
            Prestack.prod.lift_snd],
      ← Prestack.pullbackClass_pullbackClass]
    refine (congrArg (pullbackClass _) ?_).trans
      (pullbackClass_universalBundle_at_point uJ uO Ψ hU ρ hL x)
    rw [Prestack.pullbackClass_sheafClass]
    exact Prestack.sheafClass_eq_iff.2 hP.2.1
  obtain ⟨q, hq, hqd⟩ := hP.exists_units_familyClass_eq_zpow ha hm
    (Prestack.isSymmetricMonoidal_qcoh Z) h hc F hM hF hd
  obtain rfl : q = g := Units.ext (hq.trans hg.symm)
  exact (Prestack.pullbackClass_sheafClass _ _).trans hqd

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
