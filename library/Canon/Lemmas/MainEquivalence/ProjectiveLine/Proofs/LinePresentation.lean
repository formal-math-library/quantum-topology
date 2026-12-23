import Canon.Lemmas.MainEquivalence.Crystals.Proofs.GluedShifts
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Proofs.LinePoints
import Canon.Lemmas.MainEquivalence.ProjectiveLine.SectionPresentation
import Canon.Lemmas.MainEquivalence.ProjectiveLine.VerticalOperators

/-!
# The inverse image of the free crystal on the product with the projective line

The product of a smooth affine scheme with the projective line has two charts. On these the inverse
image of the free crystal is the cone of the derivation along the line on the free crystal, and the
generators agree on the intersection of the charts.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.nonempty_localizedSections`: sections on open parts.
* `SatakeTheory.CoarseFunctor.Joint.exists_isHorizontal`: inverse images along projections.
* `SatakeTheory.CoarseFunctor.Joint.exists_linePresentation`: the presentation on the charts.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry Polynomial

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] commShiftHoPull

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Pullback

variable {A B : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B]
  [Algebra.Smooth k B] (f : A →ₐ[k] B)

/-- **Sections on an open part** are localisations. -/
theorem nonempty_localizedSections (hf : f.toRingHom.FormallyEtale) {s : A}
    (hs : letI := f.toRingHom.toAlgebra; IsLocalization.Away s B) :
    Nonempty (LocalizedSections (inverse (pointsMap (specMap f))) (sectionModule k A)
      (sectionModule k B) (extendAlong f hf) (mulOperator s)) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun c => (f.commutes c).symm
  obtain ⟨ε⟩ := nonempty_sectionModule_iso f (IsLocalization.flat B (Submonoid.powers s))
  exact ⟨localizedSections ε hf s⟩

variable {W : Over (Spec (CommRingCat.of k))} {p : W ⟶ spec k A} {i : spec k B ⟶ W}
  (hi : i ≫ p = specMap f) {φ : differentialOperators k A →ₐ[k] differentialOperators k B}
  (hφ : ∀ P a, (φ P).1 (f a) = f (P.1 a)) {d : differentialOperators k B}
  (hd : ∀ P : differentialOperators k B, (∀ a, P.1 (f a) = 0) ↔ ∃ Q, P = Q * d)

include hi hφ hd in
/-- **The inverse image of the free crystal** along a projection has a horizontal generator. -/
theorem exists_isHorizontal (hf : f.toRingHom.Flat) :
    ∃ x : (sectionModule k B).obj ((inverse (pointsMap i)).obj ((inverse (pointsMap p)).obj
      (freeCrystal k A))), IsFreeGenerator.IsHorizontal (D := differentialOperators k A) φ
        ((inverse (pointsMap i)).mapRight (D := differentialOperators k A)
          ((inverse (pointsMap p)).mapRight (D := differentialOperators k A)
            (isFreeGenerator_crystalUnit k A).action)) d x := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun c => (f.commutes c).symm
  have h : inverse (pointsMap (specMap f)) = inverse (pointsMap p) ⋙ inverse (pointsMap i) := by
    rw [← inverse_comp, ← Functor.map_comp, hi]
  have ε := nonempty_sectionModule_iso f hf
  change Nonempty (_ ≅ inverse (pointsMap (specMap f)) ⋙ _) at ε
  rw [h] at ε
  obtain ⟨ε⟩ := ε
  exact ⟨_, isHorizontal_pullbackSection ε (isFreeGenerator_crystalUnit k A) hφ hd⟩

end Pullback

variable {R B : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] [CommRing B] [Algebra k B]
  [Algebra.Smooth k B] {W : Over (Spec (CommRingCat.of k))} {p : W ⟶ spec k R}

/-- **The inverse image of the free crystal** on a chart of the projective line has a horizontal
generator. -/
theorem exists_isHorizontal_chart {i : spec k R[X] ⟶ W} (hi : i ≫ p = specMap CAlgHom) :
    ∃ x : (sectionModule k R[X]).obj ((inverse (pointsMap i)).obj ((inverse (pointsMap p)).obj
      (freeCrystal k R))), IsFreeGenerator.IsHorizontal (D := differentialOperators k R)
        (coefficientOperator k R) ((inverse (pointsMap i)).mapRight
          (D := differentialOperators k R) ((inverse (pointsMap p)).mapRight
            (D := differentialOperators k R) (isFreeGenerator_crystalUnit k R).action))
              (derivativeOperator k R) x :=
  exists_isHorizontal CAlgHom hi (fun P a => coefficientOperator_monomial P 0 a)
    forall_apply_C_eq_zero_iff ((RingHom.flat_algebraMap_iff (R := R) (S := R[X])).2 inferInstance)

variable {f₀ f₁ : R[X] →ₐ[k] B} (h : IsLaurentPair f₀ f₁) {i j : spec k R[X] ⟶ W}
  (hi : i ≫ p = specMap CAlgHom) (hj : j ≫ p = specMap CAlgHom)
  (P : Triangulated.GluedPair (inverse (pointsMap i)) (inverse (pointsMap j))
    (inverse (pointsMap (specMap f₀))) (inverse (pointsMap (specMap f₁))))

include hi hj in
/-- **The inverse image of the free crystal** on the charts of the projective line. -/
theorem exists_linePresentation :
    ∃ (r₀ : LocalizedSections (inverse (pointsMap (specMap f₀))) (sectionModule k R[X])
      (sectionModule k B) (extendAlong f₀ h.formallyEtale) h.lineOperators.t₀)
      (r₁ : LocalizedSections (inverse (pointsMap (specMap f₁))) (sectionModule k R[X])
      (sectionModule k B) (extendAlong f₁ h.symm.formallyEtale) h.lineOperators.t₁),
      Nonempty ((Triangulated.lineGenerators (isFreeGenerator_crystalUnit k R[X])
        (isFreeGenerator_crystalUnit k R[X]) (isFreeGenerator_crystalUnit k B) r₀ r₁
        (exists_extendAlong_eq_pow_mul h) (exists_extendAlong_eq_pow_mul h.symm)).Presentation P
        ((inverse (pointsMap p)).mapRight (D := differentialOperators k R)
          (isFreeGenerator_crystalUnit k R).action)) := by
  obtain ⟨r₀⟩ := nonempty_localizedSections f₀ h.formallyEtale h.away₀
  obtain ⟨r₁⟩ := nonempty_localizedSections f₁ h.symm.formallyEtale h.away₁
  obtain ⟨x₀, hx₀⟩ := exists_isHorizontal_chart hi
  obtain ⟨x₁, hx₁⟩ := exists_isHorizontal_chart hj
  have hd := h.isGenerated_lineOperators.eq_zero_of_mul_right.1
  exact ⟨r₀, Triangulated.exists_presentation (L := h.lineOperators) _ _ _ r₀ r₁ _ _ P _ hd hd
    hx₀ hx₁ h.symm.exists_unit_smul_eq⟩

end SatakeTheory.CoarseFunctor.Joint

end
