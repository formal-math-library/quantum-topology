import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteConerves
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Subgroup.Fibre
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Subgroup.Quotient
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientProjection
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.Existence

/-!
# Classifying stacks of linearly reductive subgroups

Let `M` be a linearly reductive closed subgroup of an affine algebraic group `G`, over a field of
characteristic zero.  The quotient `G / M` is affine, so the classifying stack of `M` is affine over
that of `G`.

## Main results

* `SSet.IsUniversalMapTo.exists_isEquivalence_comp_eq`: a map out of the target of a universal map,
  strictly over a left fibration.
* `MainEquivalence.isAffineMorphism_of_isNormalizedIntegral`: the map of classifying stacks.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open InfinityCat.LeftLocalization InfinityCat.mappingFibration

noncomputable section

namespace SSet

variable {B : SSet.{u}} [Quasicategory B] {P : ObjectProperty (Over B)} {T U S W : Over B}

/-- Let `η` and `η'` be universal maps and `φ` a left fibration.  A map `f` that agrees with `φ` on
the source of the universal maps is `φ` after an equivalence. -/
theorem IsUniversalMapTo.exists_isEquivalence_comp_eq {η : T ⟶ U} {η' : T ⟶ W}
    (hη : IsUniversalMapTo P η) (hη' : IsUniversalMapTo P η') (hS : leftFibrations S.hom)
    (hPS : P S) {φ : W ⟶ S} (hφ : leftFibrations φ.left) {f : U ⟶ S}
    (h : AreNaturallyEquivalentOver S.hom (η ≫ f).left (η' ≫ φ).left) :
    ∃ e : U ⟶ W, IsEquivalence e.left ∧ e ≫ φ = f := by
  have := quasicategory_of_leftFibrations hη.1
  have := quasicategory_of_leftFibrations hη'.1
  have := quasicategory_of_leftFibrations hS
  have := hS.innerFibration
  obtain ⟨e, he, h'⟩ := hη.exists_isEquivalenceOver hη'
  have hcS := hS.isCoCartesianFibration
  have h₁ : AreNaturallyEquivalentOver S.hom (η ≫ e ≫ φ).left (η ≫ f).left := by
    refine CatTransfer.areNaturallyEquivalentOver_trans hcS ?_
      (CatTransfer.areNaturallyEquivalentOver_symm hcS h)
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := S.hom) φ.left (Over.w φ) h'
    exact Category.assoc η e φ ▸ h₂
  obtain ⟨K, K₀, K₁, hK, hi⟩ :=
    (hη.areNaturallyEquivalentOver hS hPS h₁).exists_invertibleTransformation
  obtain ⟨L, L₀, hL, hLi⟩ := (isIsofibration_of_isCoCartesianFibration
    hφ.isCoCartesianFibration).exists_lift_transformation e.left K K₀.symm hi
  have hf : (ι₁ ≫ L) ≫ φ.left = f.left :=
    (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hL).trans K₁)
  exact ⟨Over.homMk (ι₁ ≫ L) ((congrArg (_ ≫ ·) (Over.w φ)).symm.trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ S.hom) hf).trans (Over.w f)))),
    he.isEquivalence.of_areNaturallyEquivalent ⟨L, L₀, rfl, hLi⟩, Over.OverMorphism.ext hf⟩

end SSet

namespace MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}

/-- **The classifying stack of a linearly reductive subgroup is affine over that of the group.** -/
theorem isAffineMorphism_of_isNormalizedIntegral {M : Type u} [CommRing M] [HopfAlgebra k M]
    [Algebra.Smooth k M] {BM : Prestack k} {ηM : classifyingPoints k M ⟶ BM.obj}
    (hη : IsClassifyingStack k H η) (hM : IsClassifyingStack k M ηM) {π : H →ₐc[k] M}
    (hπ : Function.Surjective π) {μ : M →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    {f : BM ⟶ BG} (hf : IsInducedClassifyingMap π ηM η f) :
    IsAffineMorphism (Prestack.Hom.points f) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hη.1
  have hc (F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k) (hF : IsEtaleConerve F) :
      ∃ (A B : (animatedAlgebras k) _⦋0⦌) (f : SSet.Edge A B),
        animatedAlgebras.IsEtale f.edge ∧ animatedAlgebras.IsFaithfullyFlat f.edge ∧
          IsAugmentedCechConerve f (conerveDiagram F ≫ animatedAlgebras.ofAlgebraFunctor k) :=
    ⟨_, _, _, hF.isAugmentedCechConerve_ofAlgebra hT⟩
  obtain ⟨B, ι, -, hfib, hcover⟩ := exists_affineCosets π hπ hμ
  obtain ⟨Q, ηQ, hQ⟩ := exists_isUniversalMapTo_isDerivedStack
    (ClassicalPrestack.quotient (cosetAction π)).animatedPoints
  obtain ⟨W, φ, -, η', hφ, -, hη', hfac, -⟩ := exists_quotientModel η ηQ hη.2.1 hQ
  obtain ⟨x, hx, -⟩ := exists_isStronglyInitial_cosetFibre π η η' φ hfac hη.2.1 hη' hφ
    (isStronglyInitial_ofAlgebraFunctor_ground k) (fun V hV =>
      isDerivedStack_relativeMaps_of_isEquivalence hT hη.2.1 hV (leftFibrations_sliceEnd _))
    (isInitialOver_torsorArrows_of_finiteType hη) ι hfib hcover hc
    (Prestack.isDerivedStack_spec hT _)
  have hf' : (classifyingPointsMap π).left ≫ η.left =
      ((ClassicalPrestack.animatedPointsMap (toCosets π) ≫ η') ≫ φ).left :=
    congrArg ((ClassicalPrestack.animatedPointsMap (toCosets π)).left ≫ ·) hfac.symm
  obtain ⟨e, he, hef⟩ := hM.exists_isEquivalence_comp_eq
    (isUniversalMapTo_toCosets_comp π hπ hc hη') hη.1 hη.2.1 hφ (f := f.hom) (hf' ▸ hf)
  have := quasicategory_of_leftFibrations hη'.1
  rw [Prestack.Hom.points, ← hef]
  exact (isAffineMorphism_of_isEquivalence he).comp
    (isAffineMorphism_of_torsorFibre hη hφ hη'.2.1 hx)

end MainEquivalence

end
