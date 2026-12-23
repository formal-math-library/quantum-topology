import Canon.FieldTheory.MaxCyclotomicReal.ToReal
import Canon.ModularExtension.Basic
import Canon.TensorCat.GaussSum
import Canon.TensorCat.Invertible
import Canon.TensorCat.IsingModular
import Canon.TensorCat.PivotalTwist
import Canon.TensorCat.PositiveSpherical
import Canon.TensorCat.SimpleGroup
import Canon.TensorCat.Simples
import Canon.TensorCat.ToricCode
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.GroupTheory.OrderOfElement

/-!
# The sixteen-fold way: minimal modular extensions of super vector spaces by central charge

A minimal modular extension of the category of super vector spaces, with the spherical
structure in which all dimensions are positive, has central charge `ξ = exp(2πi c/8)` with `c` a
half-integer.  The statement of this file describes the extension in terms of `n = 2c`: an
Ising modular category when `n` is odd, a pointed category of rank four when `n` is even, the
toric code when `c ≡ 0` and the three-fermion category when `c ≡ 4` modulo `8`.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- **The sixteen-fold way: minimal modular extensions of `sVec` by central charge**
(Lan–Kong–Wen, Theorem 4.25, after Kitaev and Drinfeld–Gelaki–Nikshych–Ostrik).  Let `C` be
a modular category with its spherical structure, for which every simple object has positive
dimension; dimensions, twists and the central charge are those of the twist of this structure.
Let `ι : sVec ⥤ C` be a minimal extension of the category of super vector spaces; write `ψ`
for the image of the fermion.  Then `ψ` has dimension `1` and twist `-1`, and the central
charge of `C` is `exp(2πi c/8)` for a half-integer `c = n/2`, determined modulo `8`.  For
every such `n`:

* if `n` is odd, `C` is an Ising modular category, of rank `3`, with simple objects `𝟙`, `ψ`,
  `σ`, where `σ ⊗ σ ≅ 𝟙 ⊕ ψ`, the dimension of `σ` is `√2` and its twist is `exp(2πi c/8)`;
* if `n` is even, `C` is pointed of rank `4`; its group of simple objects is `ℤ/2 × ℤ/2` when
  `c` is even and `ℤ/4` when `c` is odd, with `ψ` an element of order two, the only one in
  the second case; the two simple objects other than `𝟙` and `ψ` have dimension `1` and twist
  `exp(2πi c/8)`;
* if `c ≡ 0` modulo `8`, `C` is braided equivalent to the toric code;
* if `c ≡ 4` modulo `8`, `C` is braided equivalent to the three-fermion category, the pointed
  modular category with group of simple objects `ℤ/2 × ℤ/2` in which the simple objects have
  dimension `1` and the three simple objects other than the unit have twist `-1`.

Catalogue: qt-thm-newst-121
First proved or stated (we believe): Vecsernyés (1994), On the quantum symmetry of the chiral Ising model [Ising case]; Kitaev (2006), Anyons in an exactly solved model and beyond; Drinfeld, Gelaki, Nikshych, Ostrik (2010), On braided fusion categories I. -/
theorem minimalExtension_sVec_of_centralCharge {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] (hmod : IsModular ℂ (pivotalTwist C pivotalIso pivotalIso_naturality))
    (hpos : IsPositiveSpherical maxCyclotomicReal.toReal C)
    (ι : SVec.1 ⥤ C) [ι.Braided] (hι : IsMinimalExtension ι) :
    ribbonScalarDim ℂ (pivotalTwist C pivotalIso pivotalIso_naturality) (ι.obj SVec.fermion) = 1 ∧
    twistScalar ℂ (pivotalTwist C pivotalIso pivotalIso_naturality) (ι.obj SVec.fermion) = -1 ∧
    (∃ n : ℤ, centralCharge (RingHom.id ℂ) (pivotalTwist C pivotalIso pivotalIso_naturality) =
      Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8)) ∧
    (∀ m n : ℤ, centralCharge (RingHom.id ℂ) (pivotalTwist C pivotalIso pivotalIso_naturality) =
        Complex.exp (2 * Real.pi * Complex.I * (m / 2) / 8) →
      centralCharge (RingHom.id ℂ) (pivotalTwist C pivotalIso pivotalIso_naturality) =
        Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8) →
      (16 : ℤ) ∣ m - n) ∧
    ∀ n : ℤ, centralCharge (RingHom.id ℂ) (pivotalTwist C pivotalIso pivotalIso_naturality) =
        Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8) →
      (Odd n →
        IsIsingModular ℂ (pivotalTwist C pivotalIso pivotalIso_naturality) ∧ rank C = 3 ∧
        ∃ σ : C, Simple σ ∧
          (∀ Y : C, Simple Y →
            Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ ι.obj SVec.fermion) ∨ Nonempty (Y ≅ σ)) ∧
          (∃ b : BinaryBicone (𝟙_ C) (ι.obj SVec.fermion),
            Nonempty b.IsBilimit ∧ Nonempty (σ ⊗ σ ≅ b.pt)) ∧
          ribbonScalarDim ℂ (pivotalTwist C pivotalIso pivotalIso_naturality) σ = Real.sqrt 2 ∧
          twistScalar ℂ (pivotalTwist C pivotalIso pivotalIso_naturality) σ =
            Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8)) ∧
      (Even n →
        IsPointed C ∧ rank C = 4 ∧
        ((4 : ℤ) ∣ n →
          ∃ x : Multiplicative (ZMod 2 × ZMod 2) → C, IsGroupOfSimples x ∧
            ∃ g, orderOf g = 2 ∧ Nonempty (x g ≅ ι.obj SVec.fermion)) ∧
        (¬ (4 : ℤ) ∣ n →
          ∃ x : Multiplicative (ZMod 4) → C, IsGroupOfSimples x ∧
            ∃ g, orderOf g = 2 ∧ Nonempty (x g ≅ ι.obj SVec.fermion) ∧
              ∀ h, orderOf h = 2 → h = g) ∧
        ∀ Y : C, Simple Y → IsEmpty (Y ≅ 𝟙_ C) → IsEmpty (Y ≅ ι.obj SVec.fermion) →
          ribbonScalarDim ℂ (pivotalTwist C pivotalIso pivotalIso_naturality) Y = 1 ∧
          twistScalar ℂ (pivotalTwist C pivotalIso pivotalIso_naturality) Y =
            Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8)) ∧
      ((16 : ℤ) ∣ n → IsBraidedEquivalent ℂ C ToricCode.1) ∧
      ((16 : ℤ) ∣ n - 8 → IsBraidedEquivalent ℂ C ThreeFermion.1) :=
  sorry

end TensorCat
