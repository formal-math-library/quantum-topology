import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.NonintegralExponents
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistedPullback

/-!
# Twisted direct images along affine spaces

Let `v_1, .., v_r` and `u_1, .., u_s` be the coordinates of an affine space over a field of
characteristic zero, and `E_i` vector fields with weights on the coordinates such that `v_i` has
weight one for `E_i` and zero for the others. If a complex of modules over the operators has no
integral exponents for the `E_i`, then its direct image, twisted by the exponential of the sum of
the `v_i`, has the cohomology of the direct image of its inverse image to the points where all `v_i`
are one.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_exponentialTwist_directImage_iso`
-/

universe u

noncomputable section

open CategoryTheory Limits DerivedGeometry
open MvPolynomial (X C)
open SatakeTheory.CoarseFunctor.Joint

namespace DerivedGeometry

/-- Constants do not change operators. -/
theorem expTwist_algebraMap {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] (c : k)
    (P : differentialOperators k A) : expTwist (algebraMap k A c) P = P := by
  refine expConj_of_commute _ ?_
  rw [(mulOperator (k := k)).commutes]
  exact Algebra.commute_algebraMap_right c P

end DerivedGeometry

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The twist by a constant is the identity. -/
theorem nonempty_exponentialTwist_const_iso (A : Type u) [CommRing A] [Algebra k A] (c : k) :
    Nonempty (exponentialTwist (k := k) (algebraMap k A c) ≅ 𝟭 _) := by
  let F := ModuleCat.restrictScalars.{u} (R := differentialOperators k A)
    (S := differentialOperators k A) (expTwist (k := k) (algebraMap k A c)).toRingEquiv.toRingHom
  let i : F ≅ 𝟭 _ := ModuleCat.restrictScalarsId' _ (RingHom.ext (expTwist_algebraMap c))
  let e : DerivedCategory.Q ⋙ F.mapDerivedCategory ≅ DerivedCategory.Q :=
    F.mapDerivedCategoryFactors ≪≫ Functor.isoWhiskerRight
      (NatIso.mapHomologicalComplex i (.up ℤ) ≪≫ Functor.mapHomologicalComplexIdIso _ _)
        DerivedCategory.Q
  exact ⟨Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ)) _ _
    F.mapDerivedCategory (𝟭 _) e⟩

variable {s r : ℕ} {c : Fin r → Fin (s + r) → ℤ}
  (hc : ∀ i j : Fin r, c i (first s j) = if i = j then 1 else 0) {α : Fin r → k}

omit [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
include hc in
/-- The operators after the twist by the sum of the coordinates. -/
theorem expTwist_weightOperator (i : Fin r) : expTwist (∑ j : Fin r, X (first s j))
    (weightOperator (c i) (-(X (first s i) + C (α i)))) = weightOperator (c i) (-C (α i)) := by
  have h : weightField k (c i) (∑ j : Fin r, X (first s j)) = X (first s i) := by
    simp [weightField_X, hc]
  rw [weightOperator, map_add, expTwist_mulOperator,
    expTwist_derivation _ (D := weightField k (c i)) fun _ => rfl, h, weightOperator, add_assoc,
    ← map_add]
  congr 2
  ring

include hc in
/-- **Twisted direct images without integral exponents**: let the first `r` coordinates of an affine
space be eigenvectors of vector fields whose exponents on a complex are not integers. Then the
direct image of the complex, twisted by the exponential of the sum of these coordinates, has the
cohomology of the direct image of its restriction to the points where they are one. -/
theorem nonempty_exponentialTwist_directImage_iso (hα : ∀ i (n : ℤ), α i ≠ n)
    {g : MvPolynomial (Fin (s + r)) k →ₐ[k] MvPolynomial (Fin s) k}
    (hg₁ : ∀ i : Fin r, g (X (first s i)) = 1)
    (hg₂ : ∀ j : Fin s, g (X (j.addNat r)) = X j) (p : ℤ) :
    let P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k
      (MvPolynomial (Fin (s + r)) k)))) := fun M =>
        ∀ i, integralExponents (weightOperator (c i) (-C (α i))) M
    Nonempty (P.ι ⋙ exponentialTwist (∑ i : Fin r, X (first s i)) ⋙
        directImage (Algebra.ofId k _) ⋙ shiftFunctor _ (r : ℤ) ⋙
          DerivedCategory.homologyFunctor _ p ≅
      P.ι ⋙ derivedPullback g ⋙ directImage (Algebra.ofId k _) ⋙
        DerivedCategory.homologyFunctor _ p) := by
  intro P
  let ψ : MvPolynomial (Fin (s + r)) k := ∑ i : Fin r, X (first s i)
  let L := (nonintegralExponents c α).lift (P.ι ⋙ exponentialTwist ψ) fun M i =>
    integralExponents_restrictScalars_iff.2 (by
      have h := M.2 i
      rw [← expTwist_weightOperator hc] at h
      exact h)
  have hψ : g ψ = algebraMap k _ (r : k) := by simp [ψ, hg₁]
  obtain ⟨e₁⟩ := nonempty_directImage_homology_iso hc hα hg₁ hg₂ p
  obtain ⟨e₂⟩ := nonempty_exponentialTwist_comp_derivedPullback g ψ
  rw [hψ] at e₂
  obtain ⟨e₃⟩ := nonempty_exponentialTwist_const_iso (MvPolynomial (Fin s) k) (r : k)
  exact ⟨Functor.isoWhiskerLeft L e₁ ≪≫ Functor.isoWhiskerLeft P.ι (Functor.isoWhiskerRight
    (e₂ ≪≫ Functor.isoWhiskerLeft (derivedPullback g) e₃)
      (directImage (Algebra.ofId k _) ⋙ DerivedCategory.homologyFunctor _ p))⟩

end SatakeTheory.MainEquivalence

end
