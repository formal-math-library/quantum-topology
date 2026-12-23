import Canon.ModularExtension.Basic

/-!
# The sixteen-fold way for super-modular categories: statements

A super-modular category has exactly sixteen modular extensions up to equivalence: first
under the assumption that it has one, then without it.
-/

universe v u

namespace TensorCat

open CategoryTheory

/-- **Sixteen minimal modular extensions once one exists** (Rowell–Wang, §7.1.2).  Let `B`
be a super-modular category: a unitary pre-modular category, with its ribbon structure `θ` of
positive dimensions, whose Müger centre is braided equivalent to the category of super vector
spaces.  If `B` has a unitary minimal modular extension, then the set `Mext B` of its unitary
minimal modular extensions, taken up to equivalence of extensions, has exactly sixteen
elements.

Catalogue: qt-thm-sixteen-minimal-modular-extensions-once-one-exists
First proved or stated (we believe): Lan, Kong, Wen (2016), Modular extensions of unitary braided fusion categories and 2+1D topological/SPT orders with symmetries. -/
theorem card_mext_eq_sixteen_of_nonempty {B : Type u} [Category.{v} B] [Preadditive B]
    [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B] [RightRigidCategory B]
    [IsFusion ℂ B] [DaggerCategory B] [IsUnitaryBraidedFusion B] (θ : 𝟭 B ≅ 𝟭 B)
    (hB : IsSuperModular B θ) (h : Nonempty (ModularExtension B)) :
    Nat.card (Mext B) = 16 := sorry

/-- **The sixteen-fold way** (Rowell–Wang, Conjecture 7.1).  Every super-modular category
`B`, a unitary pre-modular category, with its ribbon structure `θ` of positive dimensions,
whose Müger centre is braided equivalent to the category of super vector spaces, has exactly
sixteen unitary minimal modular extensions up to equivalence of extensions.

Catalogue: qt-prop-16-fold-way-conjecture
First proved or stated (we believe): Bruillard, Galindo, Hagge, Ng, Plavnik, Rowell, Wang (2017), Fermionic modular categories and the 16-fold way (stated); Lan, Kong, Wen (2016), Modular extensions of unitary braided fusion categories and 2+1D topological/SPT orders with symmetries (count, given existence); Johnson-Freyd, Reutter (2024), Minimal nondegenerate extensions (existence). -/
theorem card_mext_eq_sixteen {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B]
    [DaggerCategory B] [IsUnitaryBraidedFusion B] (θ : 𝟭 B ≅ 𝟭 B) (hB : IsSuperModular B θ) :
    Nat.card (Mext B) = 16 := sorry

end TensorCat
