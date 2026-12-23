/-
Zeros and symmetries of Weyl's product for the quantum dimensions.
-/
import Canon.Lemmas.RootSystem.PositiveRoots
import Canon.Lemmas.RootSystem.WeylDenominatorEval
import Canon.Lemmas.RootSystem.WeylFacts
import Canon.RootSystem.Highest

/-!
# Zeros and symmetries of Weyl's product

Let `C` be a Cartan datum of finite type, `ζ` a unit of a field and `ℓ` the order of `ζ ^ 2`.
Weyl's product `CartanDatum.qWeylProduct C ζ y = ∏ β > 0, (ζ ^ (β, y) - ζ ^ (-(β, y)))` over the
positive roots vanishes exactly at the weights `y` on a wall, those with `ℓ ∣ (β, y)` for a
positive root `β`; it changes sign under the simple reflections, and it is invariant under the
translations by the weights of the elements `c` of the root lattice with `ℓ ∣ c i * d i` for all
`i`: the translations of the linkage relation at `ℓ`.

## Main results

* `CartanDatum.qWeylProduct_ne_zero_iff`: the zeros of Weyl's product.
* `CartanDatum.qWeylProduct_simpleReflection`, `CartanDatum.qWeylProduct_apply`: Weyl's product
  is alternating under the Weyl group.
* `CartanDatum.qWeylProduct_add_toWeight`: invariance under the translations.
* `CartanDatum.qWeylProduct_apply_add_toWeight`: the two together.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)

omit [Fintype I] in
/-- A factor `ζ ^ n - ζ ^ (-n)` of Weyl's product is not zero exactly when the order of `ζ ^ 2`
does not divide `n`. -/
theorem zpow_sub_zpow_neg_ne_zero_iff (n : ℤ) :
    ((ζ ^ n : kˣ) : k) - ((ζ ^ (-n) : kˣ) : k) ≠ 0 ↔ ¬ ((orderOf (ζ ^ 2) : ℕ) : ℤ) ∣ n := by
  rw [sub_ne_zero, Ne, Units.val_inj, orderOf_dvd_iff_zpow_eq_one, ← zpow_natCast ζ 2, ← zpow_mul,
    Nat.cast_ofNat, two_mul, zpow_add, zpow_neg, eq_inv_iff_mul_eq_one]

/-- Weyl's product as a product over the finite set of the positive roots. -/
theorem qWeylProduct_eq_prod (hC : C.IsFiniteType) (y : I → ℤ) :
    C.qWeylProduct ζ y = ∏ β ∈ hC.finite_positiveRoots.toFinset,
      (((ζ ^ C.form β y : kˣ) : k) - ((ζ ^ (-C.form β y) : kˣ) : k)) :=
  finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots

/-- (Q3) Weyl's product at `y` is not zero exactly when `y` is on no wall: the order of `ζ ^ 2`
divides no `(β, y)`, `β` a positive root. -/
theorem qWeylProduct_ne_zero_iff (hC : C.IsFiniteType) (y : I → ℤ) :
    C.qWeylProduct ζ y ≠ 0 ↔
      ∀ β ∈ C.positiveRoots, ¬ ((orderOf (ζ ^ 2) : ℕ) : ℤ) ∣ C.form β y := by
  rw [C.qWeylProduct_eq_prod ζ hC, Finset.prod_ne_zero_iff]
  refine forall_congr' fun β => ?_
  rw [Set.Finite.mem_toFinset, zpow_sub_zpow_neg_ne_zero_iff]

/-- Weyl's product changes sign under a simple reflection. -/
theorem qWeylProduct_simpleReflection (hC : C.IsFiniteType) (i : I) (y : I → ℤ) :
    C.qWeylProduct ζ (C.simpleReflection i y) = -C.qWeylProduct ζ y := by
  classical
  have hfin := hC.finite_positiveRoots
  have hi : Pi.single i 1 ∈ hfin.toFinset :=
    hfin.mem_toFinset.2 ⟨C.single_mem_roots i, fun j => by
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Pi.single_eq_of_ne hj]⟩
  have hmem : ∀ β ∈ hfin.toFinset.erase (Pi.single i 1),
      C.rootReflection i β ∈ hfin.toFinset.erase (Pi.single i 1) := by
    intro β hβ
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hβ ⊢
    refine ⟨fun h => ?_, hC.rootReflection_mem_positiveRoots hβ.2 hβ.1⟩
    have h1 : β = -Pi.single i 1 := by
      rw [← C.rootReflection_rootReflection i β, h, rootReflection_single]
    have h2 := hβ.2.2 i
    rw [h1] at h2
    simp at h2
  -- the factor of a root at the reflected weight is the factor of the reflected root
  have hform : ∀ β : I → ℤ, C.form β (C.simpleReflection i y) = C.form (C.rootReflection i β) y :=
    fun β => (C.form_rootReflection i β y).symm
  rw [C.qWeylProduct_eq_prod ζ hC, C.qWeylProduct_eq_prod ζ hC, ← Finset.mul_prod_erase _ _ hi,
    ← Finset.mul_prod_erase _ _ hi, ← neg_mul]
  congr 1
  · rw [hform, rootReflection_single, form_neg_left, neg_neg, neg_sub]
  · simp_rw [hform]
    exact Finset.prod_nbij' (C.rootReflection i) (C.rootReflection i) hmem hmem
      (fun β _ => C.rootReflection_rootReflection i β)
      (fun β _ => C.rootReflection_rootReflection i β) fun _ _ => rfl

/-- Weyl's product is alternating under the Weyl group. -/
theorem qWeylProduct_apply (hC : C.IsFiniteType) {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ C.weylGroup) (y : I → ℤ) :
    C.qWeylProduct ζ (w y) = (((LinearEquiv.det w : ℤˣ) : ℤ) : k) * C.qWeylProduct ζ y := by
  refine C.weylGroup_induction (p := fun w => ∀ y, C.qWeylProduct ζ (w y) =
    (((LinearEquiv.det w : ℤˣ) : ℤ) : k) * C.qWeylProduct ζ y) (fun y => by simp)
    (fun i w _ ih y => ?_) hw y
  rw [LinearEquiv.mul_apply, simpleReflectionEquiv_apply, qWeylProduct_simpleReflection C ζ hC,
    ih, map_mul, det_simpleReflectionEquiv]
  push_cast
  ring

/-- The pairing of an element of the root lattice with the weight of an element `c` of the
lattice `{c | ℓ ∣ c i * d i}` is divisible by `ℓ`. -/
theorem dvd_form_toWeight {l : ℤ} {c : I → ℤ} (hc : ∀ i, l ∣ c i * (C.d i : ℤ)) (β : I → ℤ) :
    l ∣ C.form β (C.toWeight c) := by
  rw [form_toWeight_comm, form]
  refine Finset.dvd_sum fun i _ => ?_
  rw [← mul_assoc]
  exact Dvd.dvd.mul_right (hc i) _

/-- Weyl's product is invariant under the translations by the weights of the elements `c` of the
root lattice with `ℓ ∣ c i * d i` for all `i`, where `ℓ` is the order of `ζ ^ 2`. -/
theorem qWeylProduct_add_toWeight (hC : C.IsFiniteType) {c : I → ℤ}
    (hc : ∀ i, ((orderOf (ζ ^ 2) : ℕ) : ℤ) ∣ c i * (C.d i : ℤ)) (y : I → ℤ) :
    C.qWeylProduct ζ (y + C.toWeight c) = C.qWeylProduct ζ y := by
  classical
  have hfin := hC.finite_positiveRoots
  -- the square of `ζ ^ (β, c)` is one
  have hsq : ∀ β : I → ℤ, ζ ^ C.form β (C.toWeight c) * ζ ^ C.form β (C.toWeight c) = 1 := by
    intro β
    have h := (orderOf_dvd_iff_zpow_eq_one (x := ζ ^ 2)).1 (C.dvd_form_toWeight hc β)
    rw [← zpow_natCast ζ 2, ← zpow_mul, Nat.cast_ofNat, two_mul, zpow_add] at h
    exact h
  have hinv : ∀ β : I → ℤ, (ζ ^ C.form β (C.toWeight c))⁻¹ = ζ ^ C.form β (C.toWeight c) :=
    fun β => inv_eq_of_mul_eq_one_left (hsq β)
  -- each factor is multiplied by `ζ ^ (β, c)`
  have hfac : ∀ β : I → ℤ,
      ((ζ ^ C.form β (y + C.toWeight c) : kˣ) : k) -
          ((ζ ^ (-C.form β (y + C.toWeight c)) : kˣ) : k) =
        ((ζ ^ C.form β (C.toWeight c) : kˣ) : k) *
          (((ζ ^ C.form β y : kˣ) : k) - ((ζ ^ (-C.form β y) : kˣ) : k)) := by
    intro β
    rw [form_add_right, neg_add, zpow_add, zpow_add, zpow_neg ζ (C.form β (C.toWeight c)), hinv,
      Units.val_mul, Units.val_mul]
    ring
  -- the product of the `ζ ^ (β, c)` is `ζ ^ (2ρ, c) = 1`
  have hprod : ∏ β ∈ hfin.toFinset, ζ ^ C.form β (C.toWeight c) = 1 := by
    have hpow : ∀ (s : Finset (I → ℤ)) (f : (I → ℤ) → ℤ),
        ∏ β ∈ s, ζ ^ f β = ζ ^ ∑ β ∈ s, f β := fun s f => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
    rw [hpow]
    have h1 : ∑ β ∈ hfin.toFinset, C.form β (C.toWeight c) = C.form c (2 • C.rho) := by
      rw [← hC.finsum_toWeight_positiveRoots, finsum_mem_eq_finite_toFinset_sum _ hfin]
      simp_rw [form_toWeight_comm _ _ c]
      exact (map_sum (AddMonoidHom.mk' (C.form c) (C.form_add_right c)) _ _).symm
    have h2 : ((orderOf (ζ ^ 2) : ℕ) : ℤ) ∣ C.form c C.rho := by
      rw [form]
      refine Finset.dvd_sum fun i _ => ?_
      simpa [rho] using hc i
    have h3 := (orderOf_dvd_iff_zpow_eq_one (x := ζ ^ 2)).1 h2
    rw [← zpow_natCast ζ 2, ← zpow_mul, Nat.cast_ofNat, two_mul] at h3
    rw [h1, two_nsmul, form_add_right]
    exact h3
  rw [C.qWeylProduct_eq_prod ζ hC, C.qWeylProduct_eq_prod ζ hC]
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, ← Units.coe_prod, hprod, Units.val_one, one_mul]

/-- (Q5) Weyl's product is alternating under the Weyl group and invariant under the
translations of the linkage relation at the order of `ζ ^ 2`. -/
theorem qWeylProduct_apply_add_toWeight (hC : C.IsFiniteType) {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ C.weylGroup) {c : I → ℤ}
    (hc : ∀ i, ((orderOf (ζ ^ 2) : ℕ) : ℤ) ∣ c i * (C.d i : ℤ)) (y : I → ℤ) :
    C.qWeylProduct ζ (w y + C.toWeight c) =
      (((LinearEquiv.det w : ℤˣ) : ℤ) : k) * C.qWeylProduct ζ y := by
  rw [C.qWeylProduct_add_toWeight ζ hC hc, C.qWeylProduct_apply ζ hC hw]

end CartanDatum

end QuantumGroup
