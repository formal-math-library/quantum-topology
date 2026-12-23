import Canon.Lemmas.ModularExtension.Sixteen.CentralChargeOfInvariant
import Canon.Lemmas.ModularExtension.Sixteen.Classification
import Canon.Lemmas.ModularExtension.Sixteen.SphericalOfType
import Canon.Lemmas.ModularExtension.Sixteen.SphericalTransport
import Canon.Lemmas.TensorCat.CentralChargeZero

/-!
# Positive ribbon structures on the minimal extensions of `sVec`

Let `ι : sVec ⥤ M` be a minimal extension of the category of super vector spaces, with any
choice of duals in `M`.

* `TensorCat.IsMinimalExtension.exists_isPositiveTwist`: `M` has a ribbon structure that gives
  every simple object a positive dimension.
* `TensorCat.IsMinimalExtension.additiveCentralCharge_eq_zero_iff`: for such a ribbon structure
  the multiplicative central charge is the braiding invariant of the extension
  (`TensorCat.IsMinimalExtension.centralCharge_eq_of_isPositiveTwist`), hence the additive
  central charge is `0` exactly when the braiding invariant is `1`.
-/

universe v u

namespace TensorCat.IsMinimalExtension

open CategoryTheory MonoidalCategory Sixteen

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [r : RightRigidCategory M] {ι : SVec.1 ⥤ M} [ι.Braided]

/-- A minimal extension of the category of super vector spaces has, for every choice of its
duals, a ribbon structure that gives every simple object a positive dimension. -/
theorem exists_isPositiveTwist (hι : IsMinimalExtension ι) :
    ∃ θ : 𝟭 M ≅ 𝟭 M, IsPositiveTwist (RingHom.id ℂ) θ := by
  obtain ⟨ξ, hξ⟩ := hι.exists_isInvariant
  obtain ⟨r₀, P₀, h₀⟩ := (hι.hasType hξ).exists_isPositiveSpherical hι
  obtain ⟨P, hP, -⟩ := exists_isPositiveSpherical_of_rightRigid r₀ P₀ h₀ r
  exact ⟨@pivotalTwist M _ _ _ r P.pivotalIso P.pivotalIso_naturality,
    @IsPositiveSpherical.isPositiveTwist_pivotalTwist M _ _ _ _ _ r P hP⟩

/-- For a ribbon structure with positive dimensions on a minimal extension of the category of
super vector spaces, the additive central charge is `0` exactly when the braiding invariant of
the extension is `1`. -/
theorem additiveCentralCharge_eq_zero_iff (hι : IsMinimalExtension ι) {θ : 𝟭 M ≅ 𝟭 M}
    (hp : IsPositiveTwist (RingHom.id ℂ) θ) {ξ : ℂ} (h : IsInvariant ι ξ) :
    additiveCentralCharge θ = 0 ↔ ξ = 1 := by
  rw [(hp.isModular hι.hasTrivialMugerCenter).additiveCentralCharge_eq_zero_iff hp,
    hι.centralCharge_eq_of_isPositiveTwist hp h]

end TensorCat.IsMinimalExtension
