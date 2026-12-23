import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SchemePresentable
import Canon.Lemmas.MainEquivalence.ProjectiveLine.CovectorDegrees
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Proofs.LinePresentation
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.KeptArrows

/-!
# Covectors of direct images of crystals along the projective line

Let a crystal on the product of a smooth affine scheme with the projective line belong to a covector
of the base at finitely many points of the line only. The maps from the inverse image of the free
crystal to its translates have the covector if and only if there is such a point.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isLeftAdjoint_inverse`: inverse images have right adjoints.
* `SatakeTheory.CoarseFunctor.Joint.exists_mem_primes_iff`: the covectors.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry Polynomial TensorProduct

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] commShiftHoPull

variable {k : Type u} [Field k] [CharZero k] {W : Over (Spec (CommRingCat.of k))}
  [LocallyOfFiniteType W.hom] [IsSeparated W.hom]

/-- **Inverse images of crystals have right adjoints.** -/
theorem isLeftAdjoint_inverse {Y : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType Y.hom]
    [IsSeparated Y.hom] (f : W ⟶ Y) : (inverse (pointsMap f)).IsLeftAdjoint := by
  obtain ⟨_, hW⟩ := LanglandsStatement.RankOne.exists_isPresentable_qcoh_deRham_schemePrestack
    (k := k) W
  obtain ⟨_, hY⟩ := LanglandsStatement.RankOne.exists_isPresentable_qcoh_deRham_schemePrestack
    (k := k) Y
  exact isLeftAdjoint_hoFunctor_map hY hW
    (Prestack.preservesSmallColimits_underlyingPullback_field _)

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R B : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] [CommRing B] [Algebra k B]
  [Algebra.Smooth k B] {n : ℕ} (c : CoordinateSystem k R (Fin n)) {f₀ f₁ : R[X] →ₐ[k] B}
  (h : IsLaurentPair f₀ f₁) {p : W ⟶ spec k R} {i j : spec k R[X] ⟶ W} [IsOpenImmersion i.left]
  [IsOpenImmersion j.left] (hi : i ≫ p = specMap CAlgHom) (hj : j ≫ p = specMap CAlgHom)
  (sq : IsPullback (specMap f₀) (specMap f₁) i j)
  (hcov : ∀ x, x ∈ Set.range i.left ∨ x ∈ Set.range j.left) {A : Type u} [CommRing A] [Algebra k A]
  [IsNoetherianRing A] {G : Crystals ((Scheme.schemePoints (CommRingCat.of k)).obj W)}
  (α : A →ₐ[k] End G) {K : Type u} [Field K] [IsAlgClosed K] {q : A ⊗[k] R →+* K} {ζ : Fin n → K}

include hi hj sq hcov h in
/-- **The covectors of the direct image of a crystal** along the projective line. -/
theorem exists_mem_primes_iff (hqi : (lineValues c α i q ζ).Finite)
    (hqj : (lineValues c α j q ζ).Finite) :
    (∃ d : ℤ, PrimeSpectrum.comap (MvPolynomial.eval₂Hom q ζ) ⊥ ∈
      ActionHom.primes (D := differentialOperators k R) (c.differentialFrame.withCoefficients
        (fun a => (mulOperator (k := k)).commutes a) A) ((inverse (pointsMap p)).mapRight
          (D := differentialOperators k R) (isFreeGenerator_crystalUnit k R).action)
          (translateAction α d)) ↔
      (lineValues c α i q ζ).Nonempty ∨ (lineValues c α j q ζ).Nonempty := by
  obtain ⟨P, hP⟩ : ∃ P : Triangulated.GluedPair (inverse (pointsMap i)) (inverse (pointsMap j))
      (inverse (pointsMap (specMap f₀))) (inverse (pointsMap (specMap f₁))),
        P.CommutesWithShift := by
    exact exists_commutesWithShift sq hcov
  obtain ⟨r₀, r₁, ⟨x⟩⟩ := exists_linePresentation h hi hj P
  have := isSeparated_algSpec (CommAlgCat.of k R[X])
  have : LocallyOfFiniteType (spec k R[X]).hom :=
    locallyOfFiniteType_specOverSpec (R := .of k) (A := .of R[X])
  have (a : spec k R[X] ⟶ W) : (inverse (pointsMap a)).IsLeftAdjoint := isLeftAdjoint_inverse a
  have (a : spec k R[X] ⟶ W) : (inverse (pointsMap a)).IsTriangulated := isTriangulated_hoPull _
  have (a : spec k B ⟶ spec k R[X]) : (inverse (pointsMap a)).IsTriangulated :=
    isTriangulated_hoPull _
  let : Algebra ℚ (A ⊗[k] R) :=
    ((algebraMap k (A ⊗[k] R)).comp DivisionRing.toRatAlgebra.algebraMap).toAlgebra
  have : IsNoetherianRing (A ⊗[k] R) := Algebra.FiniteType.isNoetherianRing A _
  obtain ⟨u, hu⟩ := hqi.infinite_compl.nonempty
  obtain ⟨v, hv⟩ := hqj.infinite_compl.nonempty
  exact x.exists_mem_primes_iff hP α
    (c.isLineFrame_lineFrame A coefficientOperator_monomial (fun _ => rfl))
    (c.isLineFrame_lineFrame A coefficientOperator_monomial (fun _ => rfl)) hu hv

end SatakeTheory.CoarseFunctor.Joint

end
