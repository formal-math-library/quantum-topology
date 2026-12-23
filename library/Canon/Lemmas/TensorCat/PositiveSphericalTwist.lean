/-
Positive spherical structures and positive ribbon structures on braided fusion categories.
-/
import Canon.Lemmas.TensorCat.CyclotomicReal
import Canon.Lemmas.TensorCat.PositiveSpherical

/-!
# Positive spherical structures and positive ribbon structures

In a braided fusion category over an algebraically closed field `k` of characteristic zero the
dimensions of the simple objects for a spherical structure are real cyclotomic numbers
(`Canon.Lemmas.TensorCat.CyclotomicReal`), so that positivity of the spherical structure for an
embedding `ϕ` of `maxCyclotomicReal k` into `ℝ` is positivity of its twist, in the sense of
`TensorCat.IsPositiveTwist`, for any homomorphism from `k` to `ℂ` that restricts to `ϕ`.

* `TensorCat.isPositiveSpherical_iff_isPositiveTwist_pivotalTwist`,
  `TensorCat.isPositiveSpherical_twistPivotal_iff`: a pivotal structure is a positive spherical
  structure exactly when its twist is a positive ribbon structure, and the spherical structure
  of a ribbon structure is positive exactly when the ribbon structure is.
* `TensorCat.isPositiveSpherical_toReal_iff_isPositiveTwist_pivotalTwist`,
  `TensorCat.isPositiveSpherical_toReal_twistPivotal_iff`: the same over `ℂ`, for the inclusion
  of the real cyclotomic numbers into `ℝ` and the identity of `ℂ`.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

open CategoryTheory MonoidalCategory

namespace TensorCat

section Field

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- Let `φ` be a homomorphism from `k` to `ℂ` whose restriction to the real cyclotomic numbers
is the embedding `ϕ`.  A pivotal structure on a braided category over `k` is a positive
spherical structure for `ϕ` exactly when its twist is a positive ribbon structure for `φ`. -/
theorem isPositiveSpherical_iff_isPositiveTwist_pivotalTwist [PivotalCategoryB C]
    {ϕ : maxCyclotomicReal k →+* ℝ} {φ : k →+* ℂ}
    (hφ : ∀ z : maxCyclotomicReal k, φ z = (ϕ z : ℂ)) :
    IsPositiveSpherical ϕ C ↔ IsPositiveTwist φ (pivotalTwist C
      pivotalIso pivotalIso_naturality) := by
  refine ⟨fun h => h.isPositiveTwist_pivotalTwist_of_map_eq hφ, ?_⟩
  rintro ⟨hpre, hp⟩
  have hS : IsSpherical C := isSpherical_of_isRibbon_pivotalTwist hpre.2
  refine ⟨hpre.1, hS, fun a => ?_⟩
  obtain ⟨r, hr, hd⟩ := hp a
  have hmem := hpre.ribbonScalarDim_mem_maxCyclotomicReal k a.out
  refine ⟨⟨_, hmem⟩, ribbonScalarDim_pivotalTwist k a.out, ?_⟩
  have h1 : ((ϕ ⟨_, hmem⟩ : ℝ) : ℂ) = (r : ℂ) := by rw [← hφ, hd]
  rwa [Complex.ofReal_injective h1]

/-- Let `φ` be a homomorphism from `k` to `ℂ` whose restriction to the real cyclotomic numbers
is the embedding `ϕ`.  In a pre-modular category with ribbon structure `θ`, the spherical
structure `u ∘ θ` of the twist is positive for `ϕ` exactly when `θ` is positive for `φ`. -/
theorem isPositiveSpherical_twistPivotal_iff {ϕ : maxCyclotomicReal k →+* ℝ} {φ : k →+* ℂ}
    (hφ : ∀ z : maxCyclotomicReal k, φ z = (ϕ z : ℂ)) {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ) :
    @IsPositiveSpherical k _ ϕ C _ _ _ _ _ (twistPivotal θ h.2.1) ↔ IsPositiveTwist φ θ := by
  let _ : PivotalCategoryB C := twistPivotal θ h.2.1
  rw [isPositiveSpherical_iff_isPositiveTwist_pivotalTwist hφ, h.2.1.pivotalTwist_twistPivotal]

end Field

section Complex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]

/-- A pivotal structure on a braided category over `ℂ` is a positive spherical structure, for
the inclusion of the real cyclotomic numbers into `ℝ`, exactly when its twist is a positive
ribbon structure: a ribbon structure of a pre-modular category for which every simple object
has a positive real dimension. -/
theorem isPositiveSpherical_toReal_iff_isPositiveTwist_pivotalTwist [PivotalCategoryB C] :
    IsPositiveSpherical maxCyclotomicReal.toReal C ↔
      IsPositiveTwist (RingHom.id ℂ) (pivotalTwist C pivotalIso pivotalIso_naturality) :=
  isPositiveSpherical_iff_isPositiveTwist_pivotalTwist fun z =>
    (RealCyclotomic.ofReal_re z.2).symm

/-- In a pre-modular category over `ℂ` with ribbon structure `θ`, the spherical structure
`u ∘ θ` of the twist is positive, for the inclusion of the real cyclotomic numbers into `ℝ`,
exactly when `θ` is a positive ribbon structure. -/
theorem isPositiveSpherical_toReal_twistPivotal_iff {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular ℂ θ) :
    @IsPositiveSpherical ℂ _ maxCyclotomicReal.toReal C _ _ _ _ _ (twistPivotal θ h.2.1) ↔
      IsPositiveTwist (RingHom.id ℂ) θ :=
  isPositiveSpherical_twistPivotal_iff (fun z => (RealCyclotomic.ofReal_re z.2).symm) h

end Complex

end TensorCat
