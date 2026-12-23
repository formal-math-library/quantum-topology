import Canon.Lemmas.LanglandsStatement.RankOne.ConstantSystem
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.DivisorClasses
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.StandardLine
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.GroupTensor
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.LineBundleMap
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusEquivalence

/-!
# Rank one crystals at the lines of divisors

A line bundle with connection on a curve gives one on the stack of lines. At the line of a divisor
it is the product of the values at the points of the divisor.

## Main result

* `SatakeTheory.MainEquivalence.exists_divisorCharacter`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet ClassicalLanglands DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.BunPicard LanglandsSpectral
  LanglandsStatement SatakeTheory.Tori MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Z : Prestack k}
  {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}

/-- **Rank one crystals at the lines of divisors** are products of their values at the points. -/
theorem exists_divisorCharacter (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
    {M : (QCoh (schemeDeRham X) : SSet.{u + 1}) _⦋0⦌} (hM : IsLineBundle (schemeDeRham X) M) :
    ∃ E : (QCoh (bunStack X (lineUnits k)).deRham : SSet.{u + 1}) _⦋0⦌, IsLineBundle _ E ∧
      ∀ (κ : Type u) [Fintype κ], pullbackClass (divisorOfTuple X κ) (sheafClass E) =
        ∏ i, pullbackClass (entryPoint X i) (sheafClass M) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨L, hL, -⟩ := exists_standardLine hζ
  obtain ⟨m, hm, hm'⟩ := exists_isGroupTensorMap X
  obtain ⟨-, P, hP, -⟩ := exists_isTransformKernel (isCoCartesianFamily_moduleFamilyProj k) hζ hL
    (hasPointValues_divisorMap X) hm
  obtain ⟨f, hf⟩ := exists_map_of_isLineBundle hζ hL hM
  let v := prod.lift (toPoint _ ≫ pointOfSystem f) (𝟙 (bunStack X (lineUnits k)).deRham) ≫
    prod.map (𝟙 (localSystems X Z)) (ClassicalPrestack.deRhamMap (bunLineMap X))
  refine ⟨(underlyingPullback v).app _ P, hP.1.pullback v, fun κ _ => ?_⟩
  let t (Y : Prestack k) : Y ⟶ prod (localSystems X Z) Y :=
    prod.lift (toPoint Y ≫ pointOfSystem f) (𝟙 Y)
  have ht {Y Y' : Prestack k} (g : Y ⟶ Y') : g ≫ t Y' = t Y ≫ prod.map (𝟙 _) g := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, prod.lift_fst, prod.map_fst, Category.comp_id,
        prod.lift_fst, ← Category.assoc, toPoint_ext (g ≫ _)]
    · rw [Category.assoc, Category.assoc, prod.lift_snd, prod.map_snd, ← Category.assoc,
        prod.lift_snd, Category.comp_id, Category.id_comp]
  have e : divisorOfTuple X κ ≫ v = t _ ≫ prod.map (𝟙 (localSystems X Z))
      (divisorOfTuple X κ ≫ ClassicalPrestack.deRhamMap (bunLineMap X)) := by
    rw [← Category.assoc, ht, Category.assoc, prod.map_map, Category.id_comp]
  rw [← pullbackClass_sheafClass, pullbackClass_pullbackClass, e, ← pullbackClass_pullbackClass,
    pullbackClass_divisorOfTuple hP hm' κ, valuesClass, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pullbackClass_pullbackClass, ← Category.assoc, ← ht, Category.assoc, ← hf,
    pullbackClass_pullbackClass]
  exact congrArg (fun g => pullbackClass (entryPoint X i ≫ g) (sheafClass L))
    (lift_pointOfSystem_eval f)

end SatakeTheory.MainEquivalence

end
