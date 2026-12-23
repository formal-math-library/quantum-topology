/-
Positive spherical structures of a braided fusion category over the complex numbers do not
depend on the choice of the duals.
-/
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.PositiveSphericalTwist
import Canon.Lemmas.TensorCat.SphericalDimNeZero

/-!
# Positive spherical structures and the choice of duals

A positive spherical structure on a braided fusion category over `ℂ`, for the inclusion of the
real cyclotomic numbers into `ℝ`, is the pivotal structure `u ∘ θ` of a positive ribbon
structure `θ`, and being a positive ribbon structure does not depend on the duals that are
used to take traces.  So a braided fusion category that has a
positive spherical structure for one choice of duals has one for every choice of duals, with
the same twist (`TensorCat.exists_isPositiveSpherical_of_rightRigid`); when its Müger centre
is trivial this twist makes it a modular category
(`TensorCat.exists_isPositiveSpherical_isModular_of_rightRigid`).
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- A braided category over `ℂ` with a positive spherical structure for one choice `r₀` of
duals has, for every choice `r` of duals, a positive spherical structure with the same twist. -/
theorem exists_isPositiveSpherical_of_rightRigid (r₀ : RightRigidCategory C)
    (P₀ : @PivotalCategoryB C _ _ r₀)
    (h₀ : @IsPositiveSpherical ℂ _ maxCyclotomicReal.toReal C _ _ _ _ r₀ P₀)
    (r : RightRigidCategory C) :
    ∃ P : @PivotalCategoryB C _ _ r,
      @IsPositiveSpherical ℂ _ maxCyclotomicReal.toReal C _ _ _ _ r P ∧
      @pivotalTwist C _ _ _ r P.pivotalIso P.pivotalIso_naturality =
        @pivotalTwist C _ _ _ r₀ P₀.pivotalIso P₀.pivotalIso_naturality := by
  have hpos₀ : @IsPositiveTwist ℂ _ C _ _ _ _ _ r₀ (RingHom.id ℂ)
    (@pivotalTwist C _ _ _ r₀ P₀.pivotalIso P₀.pivotalIso_naturality) :=
    @IsPositiveSpherical.isPositiveTwist_pivotalTwist C _ _ _ _ _ r₀ P₀ h₀
  have hpos : @IsPositiveTwist ℂ _ C _ _ _ _ _ r (RingHom.id ℂ)
    (@pivotalTwist C _ _ _ r₀ P₀.pivotalIso P₀.pivotalIso_naturality) :=
    (isPositiveTwist_iff_of_rightRigid r₀ r _).1 hpos₀
  have hpre : @IsPremodular ℂ _ C _ _ _ _ _ r
    (@pivotalTwist C _ _ _ r₀ P₀.pivotalIso P₀.pivotalIso_naturality) := hpos.1
  exact ⟨@twistPivotal C _ _ _ r _ hpre.2.1,
    (@isPositiveSpherical_toReal_twistPivotal_iff C _ _ _ _ _ r _ hpre).2 hpos,
    @IsTwist.pivotalTwist_twistPivotal C _ _ _ r _ hpre.2.1⟩

/-- A braided category over `ℂ` with trivial Müger centre and a positive spherical structure
for one choice of duals has, for every choice of duals, a positive spherical structure whose
twist makes it a modular category; the twist is that of the given structure. -/
theorem exists_isPositiveSpherical_isModular_of_rightRigid (hM : HasTrivialMugerCenter C)
    (r₀ : RightRigidCategory C) (P₀ : @PivotalCategoryB C _ _ r₀)
    (h₀ : @IsPositiveSpherical ℂ _ maxCyclotomicReal.toReal C _ _ _ _ r₀ P₀)
    (r : RightRigidCategory C) :
    ∃ P : @PivotalCategoryB C _ _ r,
      @IsPositiveSpherical ℂ _ maxCyclotomicReal.toReal C _ _ _ _ r P ∧
      @IsModular ℂ _ C _ _ _ _ _ r (@pivotalTwist C _ _ _ r P.pivotalIso P.pivotalIso_naturality) ∧
      @pivotalTwist C _ _ _ r P.pivotalIso P.pivotalIso_naturality =
        @pivotalTwist C _ _ _ r₀ P₀.pivotalIso P₀.pivotalIso_naturality := by
  obtain ⟨P, hP, hθ⟩ := exists_isPositiveSpherical_of_rightRigid r₀ P₀ h₀ r
  have hF : IsFusion ℂ C := hP.1
  have hS : @IsSpherical C _ _ r P := hP.2.1
  exact ⟨P, hP, @isModular_pivotalTwist_of_hasTrivialMugerCenter ℂ _ _ _ C _ _ _ _ _ r P hS hF hM,
    hθ⟩

end TensorCat
