import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.InfinityCat.Operators.DualisableEquivalence
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AffineOverPerfect
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.EvaluationFibresAffine

/-!
# Fibres over affines given by spectra

A prestack with a strongly initial dg point is equivalent to the spectrum of the algebra of that
point, and the base change of this equivalence identifies quasi-coherent sheaves.  So a map whose
fibres over spectra have perfect sheaves has perfect sheaves on all fibres over affines.

## Main results

* `StatementNotions.qcoh_perfect_fibres_of_spec`: the reduction.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

namespace StatementNotions

/-- **Perfect fibres over spectra give perfect fibres over all affines.** -/
theorem qcoh_perfect_fibres_of_spec {k : Type u} [Field k] [CharZero k] {X Y : Prestack k}
    (f : X ⟶ Y)
    (h : ∀ (A : (animatedAlgebras k) _⦋0⦌) (u₀ : Spec A ⟶ Y),
      InfinityCat.IsCompactlyGenerated.{u} (QCoh (fibreProduct u₀ f) : SSet.{u + 1}) ∧
        ∀ x : (QCoh (fibreProduct u₀ f) : SSet.{u + 1}) _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
          InfinityCat.IsDualisable (qcohProj (fibreProduct u₀ f)) x)
    (U : Prestack k) (u₀ : U ⟶ Y)
    (hU : ∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) :
    InfinityCat.IsCompactlyGenerated.{u} (QCoh (fibreProduct u₀ f) : SSet.{u + 1}) ∧
      ∀ x : (QCoh (fibreProduct u₀ f) : SSet.{u + 1}) _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
        InfinityCat.IsDualisable (qcohProj (fibreProduct u₀ f)) x := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := hq.1.1
  have := quasicategory_moduleFamily k
  obtain ⟨y, hy⟩ := hU
  have hu : IsStronglyInitial y.1.1 :=
    (isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) U).isStronglyInitial_app hy
  let A := U.proj.app _ y.1.1
  obtain ⟨g, hg, hgu⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial U.property
    (Spec A).proj (AffineOpenPoints.isStronglyInitial_identityPoint A) y.1.1
    (Spec.proj_identityPoint A).symm
  let a : Spec A ⟶ U := ObjectProperty.homMk (Over.homMk g hg)
  have ha : IsPointwiseEquivalence a := fun B =>
    isWeakEquivalence_fibre_of_isEquivalence a
      (SSet.leftFibrations.isEquivalence_of_isStronglyInitial (Spec A).property U.property g hg
        (AffineOpenPoints.isStronglyInitial_identityPoint A) (hgu ▸ hu)) B
  let κ := fibreProduct.mapLeft (g := f) (f := a ≫ u₀) a (rfl : a ≫ u₀ = a ≫ u₀)
  have hκ : IsPointwiseEquivalence κ := LanglandsSpectral.isPointwiseEquivalence_of_isPullback_left
    ha (fibreProduct.leftFibrations_fst u₀ f) (fibreProduct.isPullback_fst_mapLeft a u₀ f).flip
  have he : InfinityCat.IsEquivalence (underlyingPullback κ) :=
    isEquivalence_underlying_pullback_of_fibrewise κ hκ
  obtain ⟨hA, hAc⟩ := h A (a ≫ u₀)
  obtain ⟨hU₀, hA₀, G, hFG, hGF⟩ := id he
  have hG : InfinityCat.IsEquivalence G := ⟨hA₀, hU₀, underlyingPullback κ, hGF.symm, hFG.symm⟩
  refine ⟨⟨hU₀, (hG.isPresentableRelativeTo_iff ℵ₀).1 hA.2⟩, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact InfinityCat.IsEquivalence.isDualisable_of_app (C := qcohMonoidal hq (fibreProduct u₀ f))
      (D := qcohMonoidal hq (fibreProduct (a ≫ u₀) f)) (isSymMonFunctor_pullback hq κ)
      (isEquivalence_pullback_of_fibrewise κ hκ).1
      ((hAc _).1 ((he.isCardinalCompact_iff ℵ₀ x).2 hx))
  · exact (he.isCardinalCompact_iff ℵ₀ x).1 ((hAc _).2
      (Operators.isDualisable_map (C := qcohMonoidal hq (fibreProduct u₀ f))
        (D := qcohMonoidal hq (fibreProduct (a ≫ u₀) f)) (isSymMonFunctor_pullback hq κ) hx))

end StatementNotions
