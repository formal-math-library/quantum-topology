import Canon.Lemmas.LowRank.Classification
import Canon.Lemmas.TensorCat.LowRank.CongruenceData
import Canon.Lemmas.TensorCat.LowRank.GaloisSymmetry
import Canon.Lemmas.TensorCat.LowRank.Labels
import Canon.Lemmas.TensorCat.LowRank.PrimeData

/-!
# The fusion rule of a modular category among the standard rules

The numbers of a modular category over `ℂ` are congruence data
(`TensorCat.IsModular.exists_isCongruenceData`).  When the fusion rule of the category is one of
the twelve standard rules of `ModularData.IsStandardRule`, the rule is found from the rank and
from properties of the simple objects: whether all of them are invertible, whether one other than
the unit object is, and whether all of them are isomorphic to their duals.  There is one theorem
`TensorCat.IsModular.fusionRuleEquiv_*` for each standard rule.  The fusion rule of a prime
modular category over `ℂ` of rank `2` to `5` is standard
(`TensorCat.IsPrimeModular.isStandardRule`).
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory ModularData

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The numbers of a modular category over `ℂ` are congruence data.**  The fusion rule, the
`S`-matrix, the dimensions and the twists of a modular category over `ℂ` form congruence data,
for some square root `D` of the global dimension and some cube root `γ` of the quotient of the
Gauss sum by `D`. -/
theorem IsModular.exists_isCongruenceData [IsFusion ℂ C] [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] (h : IsModular ℂ θ) :
    ∃ D γ : ℂ, IsCongruenceData
      (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
      (SimpleClass.dual ℂ) (SimpleClass.unit ℂ C) (sMatrix ℂ θ)
      (fun x => ribbonScalarDim ℂ θ x.out) (fun x => twistScalar ℂ θ x.out) D γ :=
  h.exists_isCongruenceData_of_galois fun _ _ hD hγ σ => h.exists_perm_sign_galois ℂ hD hγ σ

/-- A modular category over `ℂ` is a fusion category with finitely many classes of simple
objects, as many as its rank, on which its numbers are congruence data. -/
theorem IsModular.exists_isCongruenceData_card (h : IsModular ℂ θ) :
    ∃ (_ : IsFusion ℂ C) (_ : Fintype (SimpleClass C)) (_ : DecidableEq (SimpleClass C))
      (D γ : ℂ), IsCongruenceData
        (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
        (SimpleClass.dual ℂ) (SimpleClass.unit ℂ C) (sMatrix ℂ θ)
        (fun x => ribbonScalarDim ℂ θ x.out) (fun x => twistScalar ℂ θ x.out) D γ ∧
      Fintype.card (SimpleClass C) = rank C := by
  classical
  have hF : IsFusion ℂ C := h.1.1
  obtain ⟨hfin, -⟩ := h.2
  have hft : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨D, γ, hc⟩ := h.exists_isCongruenceData
  exact ⟨hF, hft, inferInstance, D, γ, hc, Nat.card_eq_fintype_card.symm⟩

/-- **The fusion rule of a prime modular category of rank at most five is standard.**  The
fusion rule of a prime modular category over `ℂ` whose rank is between `2` and `5` is one of the
twelve standard rules. -/
theorem IsPrimeModular.isStandardRule (hθ : IsPrimeModular ℂ θ) (h2 : 2 ≤ rank C)
    (h5 : rank C ≤ 5) :
    IsStandardRule fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out := by
  obtain ⟨_, _, _, D, γ, hc, hcard⟩ := hθ.1.exists_isCongruenceData_card
  exact hc.isStandardRule (hθ.isPrimeData ℂ) (hcard ▸ h2) (hcard ▸ h5)

/-- A modular category over `ℂ` of rank `2` that is not pointed and has a standard fusion rule
has the rule of the integer spins of `SU(2)` at level `3`. -/
theorem IsModular.fusionRuleEquiv_psu2Rule_one (h : IsModular ℂ θ)
    (hN : IsStandardRule fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (hr : rank C = 2) (hp : ¬ IsPointed C) :
    FusionRuleEquiv (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
      (psu2Rule 1) := by
  obtain ⟨_, _, _, D, γ, hc, hcard⟩ := h.exists_isCongruenceData_card
  exact hc.fusionRuleEquiv_psu2Rule_one_of_isStandardRule hN (hcard.trans hr)
    (not_forall.mp fun hall => hp ((isPointed_iff_forall_isInvertibleLabel hc).mpr hall))

/-- A pointed modular category over `ℂ` of rank `2` with a standard fusion rule has the rule of
the group of order `2`. -/
theorem IsModular.fusionRuleEquiv_groupRule_zmod_two (h : IsModular ℂ θ)
    (hN : IsStandardRule fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (hr : rank C = 2) (hp : IsPointed C) :
    FusionRuleEquiv (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
      (groupRule (ZMod 2)) := by
  obtain ⟨_, _, _, D, γ, hc, hcard⟩ := h.exists_isCongruenceData_card
  exact hc.fusionRuleEquiv_groupRule_zmod_two_of_isStandardRule hN (hcard.trans hr)
    ((isPointed_iff_forall_isInvertibleLabel hc).mp hp)

/-- A pointed modular category over `ℂ` of rank `3` with a standard fusion rule has the rule of
the group of order `3`. -/
theorem IsModular.fusionRuleEquiv_groupRule_zmod_three (h : IsModular ℂ θ)
    (hN : IsStandardRule fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (hr : rank C = 3) (hp : IsPointed C) :
    FusionRuleEquiv (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
      (groupRule (ZMod 3)) := by
  obtain ⟨_, _, _, D, γ, hc, hcard⟩ := h.exists_isCongruenceData_card
  exact hc.fusionRuleEquiv_groupRule_zmod_three_of_isStandardRule hN (hcard.trans hr)
    ((isPointed_iff_forall_isInvertibleLabel hc).mp hp)

/-- A modular category over `ℂ` of rank `3` with a standard fusion rule, an invertible simple
object not isomorphic to the unit object, and which is not pointed, has the rule of `SU(2)` at
level `2`. -/
theorem IsModular.fusionRuleEquiv_su2Rule_two (h : IsModular ℂ θ)
    (hN : IsStandardRule fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (hr : rank C = 3) (hg : ∃ X : C, Simple X ∧ IsInvertible X ∧ IsEmpty (X ≅ 𝟙_ C))
    (hp : ¬ IsPointed C) :
    FusionRuleEquiv (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
      (su2Rule 2) := by
  obtain ⟨_, _, _, D, γ, hc, hcard⟩ := h.exists_isCongruenceData_card
  exact hc.fusionRuleEquiv_su2Rule_two_of_isStandardRule hN (hcard.trans hr)
    ((exists_ne_unit_isInvertibleLabel_iff hc).mpr hg)
    (not_forall.mp fun hall => hp ((isPointed_iff_forall_isInvertibleLabel hc).mpr hall))

/-- A modular category over `ℂ` of rank `3` with a standard fusion rule in which every
invertible simple object is isomorphic to the unit object has the rule of the integer spins of
`SU(2)` at level `5`. -/
theorem IsModular.fusionRuleEquiv_psu2Rule_two (h : IsModular ℂ θ)
    (hN : IsStandardRule fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (hr : rank C = 3) (hg : ∀ X : C, Simple X → IsInvertible X → Nonempty (X ≅ 𝟙_ C)) :
    FusionRuleEquiv (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
      (psu2Rule 2) := by
  obtain ⟨_, _, _, D, γ, hc, hcard⟩ := h.exists_isCongruenceData_card
  refine hc.fusionRuleEquiv_psu2Rule_two_of_isStandardRule hN (hcard.trans hr) fun x hx => ?_
  by_contra hx1
  obtain ⟨X, hX, hXinv, hXe⟩ := (exists_ne_unit_isInvertibleLabel_iff hc).mp ⟨x, hx1, hx⟩
  exact (hg X hX hXinv).elim fun e => hXe.false e

/-- A pointed modular category over `ℂ` of rank `4` with a standard fusion rule and a simple
object not isomorphic to its dual has the rule of the cyclic group of order `4`. -/
theorem IsModular.fusionRuleEquiv_groupRule_zmod_four (h : IsModular ℂ θ)
    (hN : IsStandardRule fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (hr : rank C = 4) (hp : IsPointed C) (hd : ∃ X : C, Simple X ∧ IsEmpty (X ≅ Xᘁ)) :
    FusionRuleEquiv (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
      (groupRule (ZMod 4)) := by
  obtain ⟨_, _, _, D, γ, hc, hcard⟩ := h.exists_isCongruenceData_card
  refine hc.fusionRuleEquiv_groupRule_zmod_four_of_isStandardRule hN (hcard.trans hr)
    ((isPointed_iff_forall_isInvertibleLabel hc).mp hp) (not_forall.mp fun hall => ?_)
  obtain ⟨X, hX, hXe⟩ := hd
  exact (SimpleClass.forall_dual_eq_self_iff.mp hall X hX).elim fun e => hXe.false e

/-- A pointed modular category over `ℂ` of rank `4` with a standard fusion rule in which every
simple object is isomorphic to its dual has the rule of the Klein four-group. -/
theorem IsModular.fusionRuleEquiv_groupRule_zmod_two_prod (h : IsModular ℂ θ)
    (hN : IsStandardRule fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (hr : rank C = 4) (hp : IsPointed C) (hd : ∀ X : C, Simple X → Nonempty (X ≅ Xᘁ)) :
    FusionRuleEquiv (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
      (groupRule (ZMod 2 × ZMod 2)) := by
  obtain ⟨_, _, _, D, γ, hc, hcard⟩ := h.exists_isCongruenceData_card
  exact hc.fusionRuleEquiv_groupRule_zmod_two_prod_of_isStandardRule hN (hcard.trans hr)
    ((isPointed_iff_forall_isInvertibleLabel hc).mp hp)
    (SimpleClass.forall_dual_eq_self_iff.mpr hd)

/-- A modular category over `ℂ` of rank `4` that is not pointed and has a standard fusion rule
has the rule of the integer spins of `SU(2)` at level `7`. -/
theorem IsModular.fusionRuleEquiv_psu2Rule_three (h : IsModular ℂ θ)
    (hN : IsStandardRule fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (hr : rank C = 4) (hp : ¬ IsPointed C) :
    FusionRuleEquiv (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
      (psu2Rule 3) := by
  obtain ⟨_, _, _, D, γ, hc, hcard⟩ := h.exists_isCongruenceData_card
  exact hc.fusionRuleEquiv_psu2Rule_three_of_isStandardRule hN (hcard.trans hr)
    (not_forall.mp fun hall => hp ((isPointed_iff_forall_isInvertibleLabel hc).mpr hall))

/-- A pointed modular category over `ℂ` of rank `5` with a standard fusion rule has the rule of
the group of order `5`. -/
theorem IsModular.fusionRuleEquiv_groupRule_zmod_five (h : IsModular ℂ θ)
    (hN : IsStandardRule fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (hr : rank C = 5) (hp : IsPointed C) :
    FusionRuleEquiv (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
      (groupRule (ZMod 5)) := by
  obtain ⟨_, _, _, D, γ, hc, hcard⟩ := h.exists_isCongruenceData_card
  exact hc.fusionRuleEquiv_groupRule_zmod_five_of_isStandardRule hN (hcard.trans hr)
    ((isPointed_iff_forall_isInvertibleLabel hc).mp hp)

/-- A modular category over `ℂ` of rank `5` with a standard fusion rule, an invertible simple
object not isomorphic to the unit object, and which is not pointed, has the rule of `SU(2)` at
level `4`. -/
theorem IsModular.fusionRuleEquiv_su2Rule_four (h : IsModular ℂ θ)
    (hN : IsStandardRule fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (hr : rank C = 5) (hg : ∃ X : C, Simple X ∧ IsInvertible X ∧ IsEmpty (X ≅ 𝟙_ C))
    (hp : ¬ IsPointed C) :
    FusionRuleEquiv (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
      (su2Rule 4) := by
  obtain ⟨_, _, _, D, γ, hc, hcard⟩ := h.exists_isCongruenceData_card
  exact hc.fusionRuleEquiv_su2Rule_four_of_isStandardRule hN (hcard.trans hr)
    ((exists_ne_unit_isInvertibleLabel_iff hc).mpr hg)
    (not_forall.mp fun hall => hp ((isPointed_iff_forall_isInvertibleLabel hc).mpr hall))

/-- A modular category over `ℂ` of rank `5` with a standard fusion rule in which every
invertible simple object is isomorphic to the unit object and every simple object is isomorphic
to its dual has the rule of the integer spins of `SU(2)` at level `9`. -/
theorem IsModular.fusionRuleEquiv_psu2Rule_four (h : IsModular ℂ θ)
    (hN : IsStandardRule fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (hr : rank C = 5) (hg : ∀ X : C, Simple X → IsInvertible X → Nonempty (X ≅ 𝟙_ C))
    (hd : ∀ X : C, Simple X → Nonempty (X ≅ Xᘁ)) :
    FusionRuleEquiv (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
      (psu2Rule 4) := by
  obtain ⟨_, _, _, D, γ, hc, hcard⟩ := h.exists_isCongruenceData_card
  refine hc.fusionRuleEquiv_psu2Rule_four_of_isStandardRule hN (hcard.trans hr)
    (fun x hx => ?_) (SimpleClass.forall_dual_eq_self_iff.mpr hd)
  by_contra hx1
  obtain ⟨X, hX, hXinv, hXe⟩ := (exists_ne_unit_isInvertibleLabel_iff hc).mp ⟨x, hx1, hx⟩
  exact (hg X hX hXinv).elim fun e => hXe.false e

/-- A modular category over `ℂ` of rank `5` with a standard fusion rule that is not pointed and
has a simple object not isomorphic to its dual has the rule of the objects of `SU(3)` at level
`4` with weights in the root lattice. -/
theorem IsModular.fusionRuleEquiv_psu3FourRule (h : IsModular ℂ θ)
    (hN : IsStandardRule fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (hr : rank C = 5) (hp : ¬ IsPointed C) (hd : ∃ X : C, Simple X ∧ IsEmpty (X ≅ Xᘁ)) :
    FusionRuleEquiv (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
      psu3FourRule := by
  obtain ⟨_, _, _, D, γ, hc, hcard⟩ := h.exists_isCongruenceData_card
  refine hc.fusionRuleEquiv_psu3FourRule_of_isStandardRule hN (hcard.trans hr)
    (not_forall.mp fun hall => hp ((isPointed_iff_forall_isInvertibleLabel hc).mpr hall))
    (not_forall.mp fun hall => ?_)
  obtain ⟨X, hX, hXe⟩ := hd
  exact (SimpleClass.forall_dual_eq_self_iff.mp hall X hX).elim fun e => hXe.false e

end TensorCat
