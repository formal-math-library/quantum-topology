/-
The pivotal structure of `K_{2ρ}` on the modules of type 1 of the restricted quantum group is
spherical.
-/
import Canon.Lemmas.TensorCat.PivotalTwistSpherical
import Canon.Lemmas.Tilting.Ribbon.Braided
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The tilting modules form a spherical category

Let `C` be a Cartan datum of finite type and `ζ` a unit of a field of characteristic zero that
is a power `s ^ D` of a unit, `D` the index of connection.  On a class of finite-dimensional
modules of type 1 of the restricted quantum group at `ζ` that contains the trivial module and
is closed under tensor products and duals, the braiding of the R-matrix makes the twist of the
pivotal structure of `K_{2ρ}` a ribbon structure (`RestrictedUq.isRibbon_pivotalTwist`), and a
pivotal structure whose twist is a ribbon structure is spherical.  So the left and the right
trace agree on such a class, in particular on the tilting modules once they are closed under
tensor products.

## Main results

* `QuantumGroup.RestrictedUq.isSpherical_fullSubcategory_of_isTypeOne`: a class of modules of
  type 1 closed under tensor products and duals is spherical.
* `Tilting.isSpherical_isTilting`: over the complex numbers the tilting modules form a
  spherical category.
-/

universe u

namespace QuantumGroup.RestrictedUq

open CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k]

/-- On a class `P` of finite-dimensional modules of type 1 of the restricted quantum group of a
Cartan datum of finite type at `ζ = s ^ D`, which contains the trivial module and is closed
under tensor products and duals, the pivotal structure of `K_{2ρ}` is spherical. -/
theorem isSpherical_fullSubcategory_of_isTypeOne [Fact C.IsFiniteType] (s : kˣ)
    (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))))
    [P.IsMonoidal] [Fact (∀ M, P M → P Mᘁ)] (hP : ∀ M, P M → IsTypeOne M.ρ) :
    IsSpherical P.FullSubcategory := by
  obtain ⟨w₀, hw₀⟩ := (Fact.out : C.IsFiniteType).exists_isLongestWord
  let _ := braidedCategoryOfIsLongestWord C s P hP hw₀
  exact TensorCat.isSpherical_of_isRibbon_pivotalTwist (isRibbon_pivotalTwist C s P hP hw₀)

/-- On a class `P` of finite-dimensional modules of type 1 of the restricted quantum group of a
Cartan datum of finite type at a unit `ζ` that is a power `s ^ D` of a unit, which contains
the trivial module and is closed under tensor products and duals, the pivotal structure of
`K_{2ρ}` is spherical. -/
theorem isSpherical_fullSubcategory_of_exists_zpow_eq [Fact C.IsFiniteType] (ζ : kˣ)
    (hζ : ∃ s : kˣ, s ^ C.index = ζ)
    (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)))
    [P.IsMonoidal] [Fact (∀ M, P M → P Mᘁ)] (hP : ∀ M, P M → IsTypeOne M.ρ) :
    IsSpherical P.FullSubcategory := by
  obtain ⟨s, rfl⟩ := hζ
  exact isSpherical_fullSubcategory_of_isTypeOne C s P hP

end QuantumGroup.RestrictedUq

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- A complex unit is a power of a complex unit with exponent the index of connection of a
Cartan datum of finite type. -/
theorem exists_zpow_index_eq [DecidableEq I] (hC : C.IsFiniteType) (ζ : ℂˣ) :
    ∃ s : ℂˣ, s ^ C.index = ζ := by
  have hpos : 0 < C.index := hC.det_cartan_pos
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hpos.le
  have hn0 : 0 < n := by omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (ζ : ℂ) hn0
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0.ne'] at hz
    exact ζ.ne_zero hz.symm
  refine ⟨Units.mk0 z hz0, Units.ext ?_⟩
  rw [hn, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0, hz]

/-- **The tilting modules form a spherical category.**  For a Cartan datum of finite type and a
complex unit `ζ`, the tilting modules of the restricted quantum group at `ζ`, once they
contain the trivial module and are closed under tensor products and duals, form a spherical
category for the pivotal structure of `K_{2ρ}`. -/
theorem isSpherical_isTilting [Fact C.IsFiniteType] (ζ : ℂˣ)
    [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)] [(isTilting C ζ).IsMonoidal] :
    IsSpherical (isTilting C ζ).FullSubcategory := by
  classical
  exact RestrictedUq.isSpherical_fullSubcategory_of_exists_zpow_eq C ζ
    (exists_zpow_index_eq C Fact.out ζ) (isTilting C ζ) fun _ h => h.1

end Tilting
