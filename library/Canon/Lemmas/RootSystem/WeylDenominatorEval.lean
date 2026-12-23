/-
Weyl's product for the quantum dimensions.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.RootSystem.LatticeMem
import Canon.Lemmas.RootSystem.WeylDenominator
import Canon.QuantumInvariant.WeightForm

/-!
# Weyl's product at a unit

Let `C` be a Cartan datum, `ζ` a unit of a field and `(β, y) = C.form β y` the pairing of an
element `β` of the root lattice with a weight `y`.

* `CartanDatum.qWeylProduct C ζ y`: Weyl's product `∏ β > 0, (ζ ^ (β, y) - ζ ^ (-(β, y)))` over
  the positive roots: the numerator (`y = x + ρ`) and the denominator (`y = ρ`) of the quantum
  dimension of the Weyl module of highest weight `x`.
* `CartanDatum.IsFiniteType.form_apply_of_toWeight_eq`: the pairing is invariant under the Weyl
  group.
* `CartanDatum.IsFiniteType.sum_single_eq_single_twoRho_mul_prod`: the denominator identity
  `∑ w, sgn(w) e^(w (2ρ)) = e^(2ρ) ∏ β > 0, (1 - e^(-2β))` in the group ring of the root lattice.
* `CartanDatum.finsum_weylGroup_zpow_weight_twoRho`: its value at `e^γ ↦ ζ ^ (γ, y)`: the
  alternating sum `∑ w, sgn(w) ζ ^ (2ρ, w y)` over the Weyl group is Weyl's product at `y`.
-/

namespace QuantumGroup

namespace CartanDatum

open AddMonoidAlgebra

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)

/-- Weyl's product `∏ β > 0, (ζ ^ (β, y) - ζ ^ (-(β, y)))` over the positive roots, at a weight
`y`: the numerator (`y = x + ρ`) and the denominator (`y = ρ`) of the quantum dimension of the
Weyl module of highest weight `x`. -/
noncomputable def qWeylProduct (y : I → ℤ) : k :=
  ∏ᶠ β ∈ C.positiveRoots, (((ζ ^ C.form β y : kˣ) : k) - ((ζ ^ (-C.form β y) : kˣ) : k))

variable {C}

/-- In finite type the pairing of the root lattice with the weight lattice is invariant under
the Weyl group: if the weight of `γ` is the image under `w` of the weight of `β`, then
`(γ, w x) = (β, x)`. -/
theorem IsFiniteType.form_apply_of_toWeight_eq (hC : C.IsFiniteType)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) {β γ : I → ℤ}
    (h : C.toWeight γ = w (C.toWeight β)) (x : I → ℤ) : C.form γ (w x) = C.form β x := by
  classical
  refine C.weylGroup_induction (p := fun w => ∀ β γ : I → ℤ, C.toWeight γ = w (C.toWeight β) →
    ∀ x, C.form γ (w x) = C.form β x) ?_ ?_ hw β γ h x
  · intro β γ h x
    rw [LinearEquiv.coe_one, id_eq] at h
    rw [hC.toWeight_injective h, LinearEquiv.coe_one, id_eq]
  · intro i w _ ih β γ h x
    rw [LinearEquiv.mul_apply, simpleReflectionEquiv_apply] at h ⊢
    rw [← form_rootReflection]
    refine ih β _ ?_ x
    rw [toWeight_rootReflection, h, C.simpleReflection_involutive i]

/-- The denominator identity for `2ρ` in the group ring of the root lattice of a Cartan datum of
finite type: `∑ w, sgn(w) e^(w (2ρ)) = e^(2ρ) ∏ β > 0, (1 - e^(-2β))`, where `g w` is the
element of the root lattice of weight `w (2ρ)`. -/
theorem IsFiniteType.sum_single_eq_single_twoRho_mul_prod [DecidableEq I] (hC : C.IsFiniteType)
    [Fintype C.weylGroup] {g : C.weylGroup → I → ℤ}
    (hg : ∀ w : C.weylGroup,
      C.toWeight (g w) = (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (C.toWeight C.twoRho)) :
    ∑ w : C.weylGroup, single (g w) ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) =
      single (⇑C.twoRho) 1 *
        ∏ β ∈ hC.finite_positiveRoots.toFinset, (1 - single (-((2 : ℤ) • β)) (1 : ℤ)) := by
  let ι : AddMonoidAlgebra ℤ (I → ℤ) →+* AddMonoidAlgebra ℤ (I → ℤ) :=
    mapDomainRingHom ℤ (AddMonoidHom.mk' C.toWeight C.toWeight_add)
  let δ : AddMonoidAlgebra ℤ (I → ℤ) →+* AddMonoidAlgebra ℤ (I → ℤ) :=
    mapDomainRingHom ℤ (zsmulAddGroupHom 2)
  have hι : ∀ (γ : I → ℤ) (n : ℤ), ι (single γ n) = single (C.toWeight γ) n :=
    fun γ n => mapDomain_single
  have hδ : ∀ (μ : I → ℤ) (n : ℤ), δ (single μ n) = single ((2 : ℤ) • μ) n :=
    fun μ n => mapDomain_single
  have hinj : Function.Injective ι := mapDomain_injective hC.toWeight_injective
  have h2 : C.toWeight C.twoRho = (2 : ℤ) • C.rho := by
    rw [hC.toWeight_twoRho, ofNat_zsmul]
  apply hinj
  trans δ (C.weylAlternant C.rho)
  · rw [weylAlternant_eq_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hι, hδ, hg, h2, map_smul]
  · rw [hC.weylAlternant_rho_eq_prod, map_mul, map_mul, map_prod, map_prod, hι, hδ, h2]
    congr 1
    refine Finset.prod_congr rfl fun β _ => ?_
    rw [map_sub, map_sub, map_one, map_one, hι, hδ, toWeight_neg, toWeight_smul, smul_neg]

variable (C)

/-- **The denominator identity, evaluated.**  The alternating sum over the Weyl group of the
values `ζ ^ (2ρ, w y)` is Weyl's product at `y`. -/
theorem finsum_weylGroup_zpow_weight_twoRho (hC : C.IsFiniteType) (y : I → ℤ) :
    ∑ᶠ w : C.weylGroup, (((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : k) *
        ((ζ ^ C.weight ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y) C.twoRho : kˣ) : k) =
      C.qWeylProduct ζ y := by
  classical
  have := hC.finite_weylGroup
  let _ : Fintype C.weylGroup := Fintype.ofFinite _
  have hfin := hC.finite_positiveRoots
  choose g hg using fun w : C.weylGroup => C.exists_toWeight_eq_apply w.2 (⇑C.twoRho)
  have key := hC.sum_single_eq_single_twoRho_mul_prod hg
  let e : (I → ℤ) →+ ℤ := AddMonoidHom.mk' (fun γ => C.form γ y) fun β γ => C.form_add_left β γ y
  let Φ : AddMonoidAlgebra ℤ (I → ℤ) →ₐ[ℤ] k :=
    AddMonoidAlgebra.lift ℤ k (I → ℤ)
      ((Units.coeHom k).comp ((zpowersHom kˣ ζ).comp (AddMonoidHom.toMultiplicative e)))
  have hΦ : ∀ (γ : I → ℤ) (n : ℤ), Φ (single γ n) = (n : k) * ((ζ ^ C.form γ y : kˣ) : k) := by
    intro γ n
    rw [AddMonoidAlgebra.lift_single, zsmul_eq_mul]
    rfl
  have hw : ∀ x : I → ℤ, C.weight x C.twoRho = C.form C.twoRho x := by
    intro x
    rw [CartanDatum.weight_apply, Finsupp.sum_fintype _ _ (fun i => by rw [zero_mul])]
    rfl
  have hsum : ∀ S : Finset (I → ℤ),
      ((ζ ^ C.form (∑ β ∈ S, β) y : kˣ) : k) = ∏ β ∈ S, ((ζ ^ C.form β y : kˣ) : k) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, form_zero_left, zpow_zero, Units.val_one, Finset.prod_empty]
    | insert β S hβ ih =>
      rw [Finset.sum_insert hβ, form_add_left, zpow_add, Units.val_mul, Finset.prod_insert hβ, ih]
  have h2ρ : (⇑C.twoRho : I → ℤ) = ∑ β ∈ hfin.toFinset, β := by
    funext i
    rw [C.twoRho_apply_of_finite hfin i, Finset.sum_apply]
  have key' := congrArg Φ key
  rw [map_sum, map_mul, map_prod, hΦ, Int.cast_one, one_mul, h2ρ, hsum,
    ← Finset.prod_mul_distrib] at key'
  rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp (Equiv.inv C.weylGroup), qWeylProduct,
    finprod_mem_eq_finite_toFinset_prod _ hfin]
  refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) (key'.trans ?_)
  · rw [hΦ, Equiv.inv_apply, hw, Subgroup.coe_inv, map_inv, Int.units_inv_eq_self,
      ← hC.form_apply_of_toWeight_eq w.2 (hg w), ← LinearEquiv.mul_apply, mul_inv_cancel,
      LinearEquiv.coe_one, id_eq]
  · refine Finset.prod_congr rfl fun β _ => ?_
    rw [map_sub, map_one, hΦ, Int.cast_one, one_mul, form_neg_left, form_smul_left, mul_sub,
      mul_one, ← Units.val_mul, ← zpow_add]
    congr 3
    ring

end CartanDatum

end QuantumGroup
