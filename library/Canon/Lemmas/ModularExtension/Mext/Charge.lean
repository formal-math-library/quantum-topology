/-
The central charge of a modular extension, as a function on modular extensions that is constant
on the classes of equivalent extensions.
-/
import Canon.Lemmas.TensorCat.CentralChargeZero
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.Unitarise.CStarOfPositive
import Canon.Lemmas.TensorCat.Unitary.PositiveTwist
import Canon.ModularExtension.Basic
import Canon.ModularExtension.EquivalentExtension

/-!
# The central charge of a modular extension

The carrier of a modular extension `E` of `B` is a unitary modular category.  For every choice
of its duals it has exactly one ribbon structure that gives every simple object a positive
dimension; `TensorCat.ModularExtension.charge E` is the multiplicative central charge of the
carrier for it.

* `TensorCat.centralCharge_eq_of_isPositiveTwist_of_equivalence`: two braided fusion categories
  that are equivalent by a `ℂ`-linear braided equivalence have the same multiplicative central
  charge for their positive ribbon structures.
* `TensorCat.ModularExtension.exists_isPositiveTwist`: the positive ribbon structure exists.
* `TensorCat.ModularExtension.charge_eq`: the charge is the central charge for any choice of
  duals and any positive ribbon structure.
* `TensorCat.ModularExtension.charge_eq_centralCharge_of_equivalence`: it is the central charge
  of any braided fusion category with a positive ribbon structure that is equivalent to the
  carrier by a `ℂ`-linear braided equivalence.
* `TensorCat.ModularExtension.charge_eq_of_isEquivalentExtension`: equivalent extensions have
  the same charge.
* `TensorCat.ModularExtension.isOfFinOrder_charge`, `TensorCat.ModularExtension.charge_ne_zero`:
  the charge is a root of unity.
-/

universe v u v₂ u₂

open CategoryTheory MonoidalCategory

namespace TensorCat

section PositiveTwist

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]

variable (C) in
/-- A braided unitary fusion category has, for every choice of its duals, a ribbon structure that
gives every simple object a positive dimension. -/
theorem exists_isPositiveTwist_of_isUnitaryFusion [IsFusion ℂ C] [DaggerCategory C]
    [IsUnitaryFusion C] : ∃ θ : 𝟭 C ≅ 𝟭 C, IsPositiveTwist (RingHom.id ℂ) θ :=
  have := FurtherNotions.isCStarFusion C
  exists_isPositiveTwist_of_isCStarFusion

/-- Two braided fusion categories over `ℂ` that are equivalent by a `ℂ`-linear braided
equivalence have the same multiplicative central charge for their positive ribbon structures:
the equivalence carries the positive ribbon structure of the first to a positive ribbon
structure of the second, which is the given one because positive ribbon structures are
unique. -/
theorem centralCharge_eq_of_isPositiveTwist_of_equivalence {D : Type u₂} [Category.{v₂} D]
    [Preadditive D] [Linear ℂ D] [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear ℂ] [F.IsEquivalence] {θ : 𝟭 C ≅ 𝟭 C}
    {θ' : 𝟭 D ≅ 𝟭 D} (hθ : IsPositiveTwist (RingHom.id ℂ) θ)
    (hθ' : IsPositiveTwist (RingHom.id ℂ) θ') :
    centralCharge (RingHom.id ℂ) θ = centralCharge (RingHom.id ℂ) θ' := by
  obtain ⟨θ'', h⟩ := exists_preservesTwist_of_isEquivalence F θ
  have hp := (isPositiveTwist_map_iff F h).1 hθ
  rw [← IsPositiveTwist.eq_of_isPremodular hp.1 hθ'.1 hp hθ', centralCharge_map F h]

end PositiveTwist

namespace ModularExtension

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- The carrier of a modular extension has, for every choice of its duals, a ribbon structure
that gives every simple object a positive dimension. -/
theorem exists_isPositiveTwist (E : ModularExtension B) [RightRigidCategory E.carrier] :
    ∃ θ : 𝟭 E.carrier ≅ 𝟭 E.carrier, IsPositiveTwist (RingHom.id ℂ) θ :=
  exists_isPositiveTwist_of_isUnitaryFusion E.carrier

/-- The multiplicative central charge of a modular extension: the central charge of its carrier
for a choice of duals and the ribbon structure that gives every simple object a positive
dimension.  It does not depend on the choice (`TensorCat.ModularExtension.charge_eq`). -/
noncomputable def charge (E : ModularExtension B) : ℂ :=
  @centralCharge ℂ _ E.carrier _ _ _ _ _
    (IsMultitensor.rigidCategory ℂ E.carrier).toRightRigidCategory (RingHom.id ℂ)
    (@exists_isPositiveTwist B _ _ _ _ _ E
      (IsMultitensor.rigidCategory ℂ E.carrier).toRightRigidCategory).choose

/-- The charge of a modular extension is the central charge of its carrier for any choice of
duals and any ribbon structure that gives every simple object a positive dimension. -/
theorem charge_eq (E : ModularExtension B) [r : RightRigidCategory E.carrier]
    {θ : 𝟭 E.carrier ≅ 𝟭 E.carrier} (hθ : IsPositiveTwist (RingHom.id ℂ) θ) :
    E.charge = centralCharge (RingHom.id ℂ) θ := by
  let r₀ : RightRigidCategory E.carrier :=
    (IsMultitensor.rigidCategory ℂ E.carrier).toRightRigidCategory
  have h₀ := (@exists_isPositiveTwist B _ _ _ _ _ E r₀).choose_spec
  have h₁ : @IsPositiveTwist ℂ _ E.carrier _ _ _ _ _ r₀ (RingHom.id ℂ) θ :=
    (isPositiveTwist_iff_of_rightRigid r₀ r θ).2 hθ
  have h₂ := @IsPositiveTwist.eq_of_isPremodular E.carrier _ _ _ _ _ r₀ _ _ h₀.1 h₁.1 h₀ h₁
  unfold charge
  rw [h₂]
  exact centralCharge_eq_of_rightRigid r₀ r θ

/-- The charge of a modular extension is the central charge of any braided fusion category with
a ribbon structure of positive dimensions that is equivalent to its carrier by a `ℂ`-linear
braided equivalence. -/
theorem charge_eq_centralCharge_of_equivalence (E : ModularExtension B) {M : Type u₂}
    [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M]
    [RightRigidCategory M] (F : E.carrier ⥤ M) [F.Braided] [F.Additive] [F.Linear ℂ]
    [F.IsEquivalence] {θ : 𝟭 M ≅ 𝟭 M} (hθ : IsPositiveTwist (RingHom.id ℂ) θ) :
    E.charge = centralCharge (RingHom.id ℂ) θ := by
  let r₀ : RightRigidCategory E.carrier :=
    (IsMultitensor.rigidCategory ℂ E.carrier).toRightRigidCategory
  obtain ⟨θ₀, h₀⟩ := E.exists_isPositiveTwist
  rw [E.charge_eq h₀]
  exact centralCharge_eq_of_isPositiveTwist_of_equivalence F h₀ hθ

/-- Two modular extensions of `B` that are equivalent as extensions of `B`, by a `ℂ`-linear
braided equivalence that is not asked to be unitary, have the same charge. -/
theorem charge_eq_of_isEquivalentExtension {E₁ E₂ : ModularExtension B}
    (h : IsEquivalentExtension E₁.ι E₂.ι) : E₁.charge = E₂.charge := by
  obtain ⟨F, hFb, hEq, hAdd, hLin, -⟩ := h
  let r₂ : RightRigidCategory E₂.carrier :=
    (IsMultitensor.rigidCategory ℂ E₂.carrier).toRightRigidCategory
  obtain ⟨θ₂, h₂⟩ := E₂.exists_isPositiveTwist
  rw [E₁.charge_eq_centralCharge_of_equivalence F h₂, E₂.charge_eq h₂]

/-- The charge of a modular extension is a root of unity. -/
theorem isOfFinOrder_charge (E : ModularExtension B) : IsOfFinOrder E.charge := by
  let r₀ : RightRigidCategory E.carrier :=
    (IsMultitensor.rigidCategory ℂ E.carrier).toRightRigidCategory
  obtain ⟨θ₀, h₀⟩ := E.exists_isPositiveTwist
  rw [E.charge_eq h₀]
  exact (h₀.isModular E.isMinimalExtension.hasTrivialMugerCenter).isOfFinOrder_centralCharge h₀

/-- The charge of a modular extension is not zero. -/
theorem charge_ne_zero (E : ModularExtension B) : E.charge ≠ 0 := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 E.isOfFinOrder_charge
  intro h0
  rw [h0, zero_pow hn.ne'] at h
  exact zero_ne_one h

end ModularExtension

end TensorCat
