import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.ClassifyingArtin
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Corepresented
import Canon.MainEquivalence.AffineQuotient

/-!
# Quotients of affine schemes exist and are affine over the classifying stack

Let an affine algebraic group `G` act on an affine scheme `Spec R`, over a field of characteristic
zero.  The quotient stack exists, and its fibre over the trivial torsor is `Spec R`.  Torsors being
trivial étale locally, the quotient stack is affine over the classifying stack.

## Main results

* `MainEquivalence.exists_isAffineQuotient`: quotient stacks exist.
* `MainEquivalence.isAffineMorphism_of_torsorFibre`: maps to the classifying stack with an affine
  fibre.
* `MainEquivalence.IsAffineQuotient.isAffineMorphism`: they are affine over the classifying stack.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open InfinityCat.LeftLocalization InfinityCat.mappingFibration SatakeTheory.DerivedFoundations

noncomputable section

namespace MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {BG Z : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} {c : AffineCoaction k H R}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ BG}

/-- **Quotient stacks of affine schemes exist.** -/
theorem exists_isAffineQuotient (hη : IsClassifyingStack k H η) (c : AffineCoaction k H R) :
    ∃ (Z : Prestack k) (f : Z ⟶ BG)
      (ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj),
      IsAffineQuotient η c ζ f := by
  obtain ⟨Q, η', hη'⟩ := exists_isUniversalMapTo_isDerivedStack
    (ClassicalPrestack.quotient (affineAction c)).animatedPoints
  obtain ⟨W, φ, -, ζ, hφ, -, hζ, hfac, -⟩ := exists_quotientModel η η' hη.2.1 hη'
  exact ⟨⟨W, hζ.1⟩, ObjectProperty.homMk φ, ζ, hζ, hφ, hfac⟩

variable [CharZero k] [Algebra.FiniteType k H]

/-- **The fibre of the quotient stack of `Spec R` over the trivial torsor is `Spec R`.** -/
theorem IsAffineQuotient.exists_isStronglyInitial_over (hη : IsClassifyingStack k H η)
    (h : IsAffineQuotient η c ζ f) :
    ∃ x : (pullback f.hom.left (sliceEnd (torsorVertex H η)) : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial x ∧
        (pullback.fst f.hom.left (sliceEnd (torsorVertex H η)) ≫ Z.proj).app _ x =
          (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
            (ComposableArrows.mk₀ (CommAlgCat.of k R)) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have := hη.1.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.obj.hom
  obtain ⟨a, ⟨ha⟩, haR⟩ : ∃ a : (affineAction c).space.Elements,
      Nonempty (IsInitial a) ∧ a.1 = .of k R :=
    ⟨_, ⟨Functor.Elements.isInitialOfCorepresentableBy (.coyoneda (op (CommAlgCat.of k R)))⟩, rfl⟩
  obtain ⟨-, e, -, he, -⟩ := exists_isEquivalenceOver_spec_quotientFibre η ζ f.hom h.comp_points
    hη.2.1 h.isUniversalMapTo h.leftFibrations_points (isStronglyInitial_ofAlgebraFunctor_ground k)
    (fun V hV => isDerivedStack_relativeMaps_of_isEquivalence hT hη.2.1 hV
      (leftFibrations_sliceEnd _))
    (isInitialOver_torsorArrows_of_finiteType hη) ha (Prestack.isDerivedStack_spec hT _)
  have := quasicategory_of_leftFibrations (MorphismProperty.comp_mem leftHornInclusions.rlp _ _
    (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) f.hom.left
      (sliceEnd (torsorVertex H η)) h.leftFibrations_points)
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (leftFibrations_sliceEnd (torsorVertex H η)) hη.1))
  have := quasicategory_of_leftFibrations (Prestack.Spec
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ a.1))).property
  refine ⟨_, he.isEquivalence.isStronglyInitial_app
    (AffineOpenPoints.isStronglyInitial_identityPoint _), ?_⟩
  rw [← haR, ← Prestack.Hom.points_proj f, pullback.condition_assoc]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w e) (op ⦋0⦌)) _).trans
    (Prestack.Spec.proj_identityPoint _)

/-- The fibre of the quotient stack over the trivial torsor is affine. -/
theorem IsAffineQuotient.exists_isStronglyInitial (hη : IsClassifyingStack k H η)
    (h : IsAffineQuotient η c ζ f) :
    ∃ x : (pullback f.hom.left (sliceEnd (torsorVertex H η)) : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial x :=
  (h.exists_isStronglyInitial_over hη).imp fun _ hx => hx.1

omit [Algebra.FiniteType k H] in
/-- **A map to the classifying stack is affine if its fibre over the trivial torsor is**: torsors
are trivial étale locally. -/
theorem isAffineMorphism_of_torsorFibre (hη : IsClassifyingStack k H η)
    {W : Over (animatedAlgebras k)} {φ : W ⟶ BG.obj} (hφ : leftFibrations φ.left)
    (hW : IsDerivedStack W)
    {w : (pullback φ.left (sliceEnd (torsorVertex H η)) : SSet.{u + 1}) _⦋0⦌}
    (hw : IsStronglyInitial w) : IsAffineMorphism φ.left := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have := hη.1.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.obj.hom
  let v := torsorVertex H η
  have hv : leftFibrations (sliceEnd v) := leftFibrations_sliceEnd v
  have := quasicategory_of_leftFibrations hv
  have hq := MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hv hη.1
  have hG : IsAffineMorphism (pullback.snd φ.left (sliceEnd v)) :=
    isAffineMorphism_of_isStronglyInitial (animatedAlgebras.hasPushouts k) _ hq
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _
        (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) φ.left _ hφ) hq)
      ⟨w, hw⟩ ⟨_, isStronglyInitial_identityArrow v⟩
  refine isAffineMorphism_of_locally hT
    (fun p r => AffineDescent.exists_isStronglyInitial_of_etale hT p r) hη.2.1 φ.left hφ
    (by rwa [Over.w φ]) fun x => ?_
  obtain ⟨y, e, he, ⟨d⟩⟩ := exists_covering_edge_trivialTorsor hT hη x
  refine ⟨y, e, he, ?_⟩
  obtain ⟨z, -, rfl, -⟩ := hv.exists_edge_lift (identityArrow v)
    (d.ofEq (sliceEnd_identityArrow v).symm rfl)
  exact (exists_isStronglyInitial_underObjects_iff_of_isPullback
    (IsPullback.of_hasPullback φ.left (sliceEnd v)) hv z).1
      (isAffineMorphism_iff_forall_underObjects.1 hG z)

/-- **The quotient stack of an affine scheme is affine over the classifying stack.** -/
theorem IsAffineQuotient.isAffineMorphism (hη : IsClassifyingStack k H η)
    (h : IsAffineQuotient η c ζ f) : IsAffineMorphism (Prestack.Hom.points f) :=
  have ⟨_, hx⟩ := h.exists_isStronglyInitial hη
  isAffineMorphism_of_torsorFibre hη h.leftFibrations_points h.isUniversalMapTo.2.1 hx

end MainEquivalence

end
