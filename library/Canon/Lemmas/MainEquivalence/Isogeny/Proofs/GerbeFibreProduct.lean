import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpTorusSupport
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GerbePoints
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TorsorSquare

/-!
# The fibre product of a gerbe with itself

Let `K = Spec C` be a central subgroup of `G = Spec B` and `G ⟶ Q = Spec A` a torsor under `K`.
For a left fibration that models the map of classifying stacks of `G ⟶ Q`, the pairs of points with
one image form the classifying stack of `K × G`.

## Main result

* `SatakeTheory.MainEquivalence.exists_isUniversalMapTo_strict`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry TensorProduct
open InfinityCat.LeftLocalization RightComodule

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {A B C : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [CommRing C]
  [HopfAlgebra k C] [Algebra.FiniteType k C] {φ : A →ₐc[k] B} {i : B →ₐc[k] C}
  {S W : Over (animatedAlgebras k : SSet.{u + 1})} {φ' : W ⟶ S} {η : classifyingPoints k A ⟶ S}
  {η' : classifyingPoints k B ⟶ W}

/-- **The pairs of points of a gerbe with one image** are points with a torsor under the group of
the gerbe. -/
theorem exists_isUniversalMapTo_strict (hφ : Function.Injective φ)
    (h : (isAlgebraCoaction_subgroupCoaction i).IsTorsor (φ : A →ₐ[k] B).range)
    (hc : ∀ (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k C R) (g : HopfAlgebra.Points k B R),
      Commute (pointsPrecomp i R z) g) {m j : B →ₐc[k] C ⊗[k] B}
    (hm : ∀ b, m b = i.toCoalgHom.toLinearMap.rTensor B (Coalgebra.comul b))
    (hj : ∀ b, j b = 1 ⊗ₜ b) (hη : IsUniversalMapTo IsDerivedStack η)
    (hη' : IsUniversalMapTo IsDerivedStack η') (hφ' : leftFibrations φ'.left)
    (hφη : η' ≫ φ' = classifyingPointsMap φ ≫ η) :
    ∃ θ : classifyingPoints k (C ⊗[k] B) ⟶ pathFibreProduct.strict φ' φ',
      IsUniversalMapTo IsDerivedStack θ ∧
        θ.left ≫ pullback.fst φ'.left φ'.left = (classifyingPointsMap m ≫ η').left ∧
          θ.left ≫ pullback.snd φ'.left φ'.left = (classifyingPointsMap j ≫ η').left := by
  have := animatedAlgebras.quasicategory k
  have hS : leftFibrations S.hom := hη.1
  have hP := isPushout_of_isTorsor h hc hm hj
  have hmj : m.comp φ = j.comp φ := BialgHom.ext fun a => congrArg (fun f => f.hom a) hP.w
  have e : (classifyingPointsMap m ≫ η') ≫ φ' = (classifyingPointsMap j ≫ η') ≫ φ' := by
    rw [Category.assoc, hφη, ← Category.assoc, ← classifyingPointsMap_comp, hmj,
      classifyingPointsMap_comp, Category.assoc, ← hφη, Category.assoc]
  let P := pathFibreProduct.strict φ' φ'
  let pr₁ : P ⟶ W := Over.homMk (pullback.fst φ'.left φ'.left) rfl
  have hw : pullback.snd φ'.left φ'.left ≫ W.hom = pullback.fst φ'.left φ'.left ≫ W.hom := by
    rw [← Over.w φ', pullback.condition_assoc]
  let pr₂ : P ⟶ W := Over.homMk (pullback.snd φ'.left φ'.left) hw
  let θ : classifyingPoints k (C ⊗[k] B) ⟶ P := Over.homMk
    (pullback.lift (classifyingPointsMap m ≫ η').left (classifyingPointsMap j ≫ η').left
      (congrArg Over.Hom.left e)) ((pullback.lift_fst_assoc _ _ _ _).trans (Over.w _))
  have h₁ : θ ≫ pr₁ = classifyingPointsMap m ≫ η' := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have h₂ : θ ≫ pr₂ = classifyingPointsMap j ≫ η' := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  have : Algebra.FiniteType k (C ⊗[k] B) := .trans (S := C) inferInstance inferInstance
  have : Algebra.Smooth k C := HopfAlgebra.smooth_of_finiteType_of_charZero k C
  obtain ⟨T, g, het, hff⟩ := exists_etale_groupFunctionMap hφ h
  have hPW : IsDerivedStack P := by
    have hX : IsDerivedStack (Over.mk (φ'.left ≫ S.hom)) := (Over.w φ').symm ▸ hη'.2.1
    have hX' := isDerivedStack_pullback φ' hφ' hη'.2.1 hη.2.1 φ'.left hφ' hX
    rwa [Over.w φ', hw] at hX'
  exact ⟨θ, isUniversalMapTo_of_loops hPW θ (isStronglyInitial_relationPoint_of_isPullback
    (pr₁ := pr₁) (pr₂ := pr₂) (.of_hasPullback _ _) hS hφ'
      (hP.of_iso (functionIso _) (functionIso _) (functionIso _) (functionIso _)
        (functionIso_naturality _) (functionIso_naturality _) (functionIso_naturality _)
        (functionIso_naturality _)) (flat_groupFunctionMap hφ h) hφη h₁ h₂
      (isStronglyInitial_relationPoint hη) (isStronglyInitial_relationPoint hη'))
    fun w => mem_locallyIn_strict hS hφ' hφη (isStronglyInitial_relationPoint hη) hη' het hff
      (app_torsorVertex h₁) (app_torsorVertex h₂) w, congrArg Over.Hom.left h₁,
    congrArg Over.Hom.left h₂⟩

end SatakeTheory.MainEquivalence
