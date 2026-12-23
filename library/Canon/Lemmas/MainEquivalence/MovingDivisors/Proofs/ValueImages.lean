import Canon.Lemmas.MainEquivalence.Kernels.Proofs.AffineSpaceCover
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ExchangedImages
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.AffineSpaceProducts
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ValuePairs

/-!
# Direct images along pairs with a value

Let the algebra of the point `z` be a polynomial algebra over `S`. Then pairs with a value of `z`
are a product of the pairs over `S` with an affine space, so direct images along them exist and
exchange with left adjoints of pullback.

## Main results

* `SatakeTheory.MainEquivalence.exists_directImage_pairsWith`
* `SatakeTheory.MainEquivalence.nonempty_directImage_comp_iso`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite LanglandsSpectral
open DerivedGeometry (ClassicalPrestack deRhamSpec quasicategory_dgAlgebra)
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (HasPointwisePushforward Hom.points IsUniversallyLeftAdjointable proj)
open BunUnipotent (IsFreeExtension)
open SatakeTheory.CoarseFunctor.Vanishing (hasCompactUnits_algebra hasCompactUnit_affineSpace)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {S : CommAlgCat.{u} k} {T₁ T₂ B : ClassicalPrestack k}
  {τ₁ : T₁.toBasedCategory ⥤ᵇ B.toBasedCategory} {τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {b : (affineBase S).toBasedCategory ⥤ᵇ B.toBasedCategory} {z : (fiberProduct τ₂ b).obj} {n : ℕ}
  {x : Fin n → T₂.p.obj z.fst} (hx : IsFreeExtension (fromBase (fiberProductSnd τ₂ b) z) x)

include hx

/-- The spectrum of a polynomial algebra is a product with an affine space. -/
theorem exists_isPullback_spectrumToBase :
    ∃ a : (affineBase (T₂.p.obj z.fst)).deRham ⟶
        (deRhamSpec k).obj (op (.of k (MvPolynomial (Fin n) k))),
      IsPullback (Hom.points a)
        (Hom.points (deRhamMap (spectrumToBase z)))
        (proj _) (affineBase S).deRham.proj := by
  have h := hx.exists_isPullback_deRhamSpec
  have hz : spectrumToBase z = ofFunctorMap (coyoneda.map (fromBase (fiberProductSnd τ₂ b) z).op) :=
    pointsTo_comp_eq z _
  rw [← hz] at h
  exact h

variable [CharZero k]

/-- Direct images along pairs with a value of a point exist. -/
theorem exists_directImage_pairsWith :
    let e := deRhamMap (fiberProductMap τ₁ b (spectrumToBase z))
    SSet.leftFibrations (Hom.points e) ∧
      HasPointwisePushforward e ∧
        ∃ T, Nonempty (colourPullback e ⊣ T) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨a, ha⟩ := exists_isPullback_spectrumToBase hx
  have h := isPullback_points_comp ha (isPullback_points_deRhamMap
    (isPullback_pointsMap_fiberProductMap τ₁ b (spectrumToBase z)).flip rfl)
  exact ⟨MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) h
    ((deRhamSpec k).obj (op (.of k (MvPolynomial (Fin n) k)))).property,
      exists_rightAdjoint_of_isPullback
      (hasCompactUnits_algebra (hasCompactUnit_affineSpace n)) h⟩

/-- Direct images over polynomial algebras exchange with left adjoints of pullback. -/
theorem nonempty_directImage_comp_iso
    (hb : IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd τ₁ b)))
    {T : sheafColours (pairsWith τ₁ z).deRham ⥤ sheafColours (fiberProduct τ₁ b).deRham}
    (hT : colourPullback (deRhamMap (fiberProductMap τ₁ b (spectrumToBase z))) ⊣ T)
    {T' : sheafColours (affineBase (T₂.p.obj z.fst)).deRham ⥤ sheafColours (affineBase S).deRham}
    (hT' : colourPullback (deRhamMap (spectrumToBase z)) ⊣ T')
    {R' : sheafColours (fiberProduct τ₁ b).deRham ⥤ sheafColours (affineBase S).deRham}
    (hR' : R' ⊣ colourPullback (deRhamMap (fiberProductSnd τ₁ b)))
    {L : sheafColours (pairsWith τ₁ z).deRham ⥤ sheafColours (affineBase (T₂.p.obj z.fst)).deRham}
    (hL : L ⊣ colourPullback (deRhamMap (fiberProductSnd τ₁ ((spectrumToBase z).comp b)))) :
    Nonempty (T ⋙ R' ≅ L ⋙ T') := by
  have := quasicategory_dgAlgebra k
  obtain ⟨Y, c, hc⟩ := exists_isPerfectCover_affineSpace k n
  obtain ⟨a, ha⟩ := exists_isPullback_spectrumToBase hx
  exact nonempty_rightAdjoint_comp_iso_of_isPullback hc
    (hasCompactUnits_algebra (hasCompactUnit_affineSpace n)) hb ha
    (isPullback_points_deRhamMap (isPullback_pointsMap_fiberProductMap τ₁ b (spectrumToBase z)).flip
      rfl) hT hT' hR' hL

end SatakeTheory.MainEquivalence

end
