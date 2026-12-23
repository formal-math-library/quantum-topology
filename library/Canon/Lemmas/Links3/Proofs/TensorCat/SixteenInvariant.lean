import Canon.Lemmas.ModularExtension.Sixteen.Assembly
import Canon.Lemmas.TensorCat.CyclotomicEmbedding
import Canon.TensorCat.MultiplicativeCentralCharge

/-!
# The invariant of a modular extension of super vector spaces

The proof of the sixteen-fold way attaches to a modular extension `E` of the category of super
vector spaces a sixteenth root of unity, `TensorCat.Sixteen.Interface.inv E`, read off the braiding
of an odd object. It is the official multiplicative central charge of the modular category of `E`,
for the spherical structure with positive dimensions
(`Published3.Links.SixteenInvariant.inv_eq_multiplicativeCentralCharge`).
-/

open CategoryTheory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace Published3.Links.SixteenInvariant

universe v u

/-- Over the complex numbers the two definitions of the multiplicative central charge agree. -/
theorem centralCharge_eq {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) :
    centralCharge (RingHom.id ℂ) θ = multiplicativeCentralCharge (maxCyclotomic ℂ).subtype θ := by
  by_cases h : IsPremodular ℂ θ
  · have := h.1
    rw [multiplicativeCentralCharge, dif_pos ⟨h, h.gaussSum_mem_maxCyclotomic ℂ 1,
      globalDim_mem_maxCyclotomic ℂ C⟩, TensorCat.centralCharge, if_pos h,
      ← h.2.globalDim_eq_premodularDim ℂ]
    rfl
  · rw [TensorCat.centralCharge, if_neg h, multiplicativeCentralCharge, dif_neg fun h' => h h'.1]

/-- **The invariant is the central charge.** For every choice of duals and every spherical structure
with positive dimensions on a modular extension of super vector spaces, its invariant is the
official multiplicative central charge. -/
theorem inv_eq_multiplicativeCentralCharge (I : Sixteen.Interface) (E : ModularExtension SVec.1)
    [RightRigidCategory E.carrier] [PivotalCategoryB E.carrier]
    (h : IsPositiveSpherical maxCyclotomicReal.toReal E.carrier) :
    I.inv E = multiplicativeCentralCharge (maxCyclotomic ℂ).subtype
      (pivotalTwist E.carrier pivotalIso pivotalIso_naturality) := by
  rw [← centralCharge_eq]
  exact (I.centralCharge_eq E.ι E.isMinimalExtension h (I.inv_spec E)).symm

/-- Such a spherical structure exists. -/
theorem exists_isPositiveSpherical (I : Sixteen.Interface) (E : ModularExtension SVec.1)
    [RightRigidCategory E.carrier] : ∃ _ : PivotalCategoryB E.carrier,
      IsPositiveSpherical maxCyclotomicReal.toReal E.carrier :=
  let ⟨P, h, _⟩ := I.spherical E.ι E.isMinimalExtension
  ⟨P, h⟩

end Published3.Links.SixteenInvariant
