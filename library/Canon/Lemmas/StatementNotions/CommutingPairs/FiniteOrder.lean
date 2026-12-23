/-
Points of finite order of a torus that two points of a group fix.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.TorusBasic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Points of finite order

A function on a torus that vanishes at the points whose order is finite and prime to a given number
is zero.  So a function of two points of a group that vanishes at certain commuting pairs vanishes
at all pairs of a coset of a fixed torus.

## Main results

* `StatementNotions.CommutingPairs.eq_zero_of_forall_torsion`
* `StatementNotions.CommutingPairs.productMap_torusPoints_eq_zero`
-/

noncomputable section

open AffineGroup TensorProduct
open HopfAlgebra hiding Points

namespace StatementNotions.CommutingPairs

variable {X : Type} [AddCommGroup X]

/-- The value at a character of the points of a torus. -/
def characterValue (χ : X) : Points ℂ (AddMonoidAlgebra ℂ X) ℂ →* ℂ where
  toFun τ := τ.hom (.single χ 1)
  map_one' := by simp
  map_mul' τ τ' := AddMonoidAlgebra.convMul_algHom_single_one τ τ' χ

/-- Points of a torus with the same values at the characters are equal. -/
theorem ext_characterValue {τ τ' : Points ℂ (AddMonoidAlgebra ℂ X) ℂ}
    (h : ∀ χ, characterValue χ τ = characterValue χ τ') : τ = τ' :=
  WithConv.ofConv_injective (AddMonoidAlgebra.algHom_ext h (Subsingleton.elim _ _))

/-- The points of a torus commute. -/
theorem commute_torus (τ τ' : Points ℂ (AddMonoidAlgebra ℂ X) ℂ) : Commute τ τ' :=
  ext_characterValue fun χ ↦ by rw [map_mul, map_mul, mul_comm]

/-- Characters are told apart by a point whose order is finite and prime to `ℓ`. -/
theorem exists_characterValue_ne [Module.Free ℤ X] {ℓ : ℕ} (hℓ : 0 < ℓ) {χ χ' : X} (h : χ ≠ χ') :
    ∃ τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ, (∃ m, 0 < m ∧ m.Coprime ℓ ∧ τ ^ m = 1) ∧
      characterValue χ τ ≠ characterValue χ' τ := by
  let b := Module.Free.chooseBasis ℤ X
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (b.repr.injective.ne h)
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (ℓ + (b.repr χ i - b.repr χ' i).natAbs + 1)
  have hζ := Complex.isPrimitiveRoot_exp p hprime.ne_zero
  set ζ : ℂˣ := Units.mk0 _ (hζ.ne_zero hprime.ne_zero) with hζ'
  replace hζ : IsPrimitiveRoot ζ p := IsPrimitiveRoot.coe_units_iff.1 hζ
  let τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ := .of (AddMonoidAlgebra.lift ℂ ℂ X
    ((Units.coeHom ℂ).comp ((zpowersHom ℂˣ ζ).comp (b.coord i).toAddMonoidHom.toMultiplicative)))
  have hτ : ∀ χ, characterValue χ τ = (ζ ^ b.repr χ i : ℂˣ) := fun χ ↦
    (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul ℂ _)
  refine ⟨τ, ⟨p, hprime.pos, ?_, ext_characterValue fun χ ↦ ?_⟩, fun he ↦ hi ?_⟩
  · exact hprime.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hℓ (by omega))
  · rw [map_pow, hτ, map_one, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm,
      zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, Units.val_one]
  · rw [hτ, hτ, Units.val_inj, ← mul_inv_eq_one, ← zpow_sub, hζ.zpow_eq_one_iff_dvd] at he
    exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd he (by rw [Int.abs_eq_natAbs]; omega))

/-- A function on a torus is zero when it vanishes at all points of finite order prime to `ℓ`. -/
theorem eq_zero_of_forall_torsion [Module.Free ℤ X] {ℓ : ℕ} (hℓ : 0 < ℓ) {f : AddMonoidAlgebra ℂ X}
    (h : ∀ τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ, (∃ m, 0 < m ∧ m.Coprime ℓ ∧ τ ^ m = 1) →
      τ.hom f = 0) : f = 0 := by
  let Γ : Submonoid (Points ℂ (AddMonoidAlgebra ℂ X) ℂ) :=
    { carrier := {τ | ∃ m, 0 < m ∧ m.Coprime ℓ ∧ τ ^ m = 1}
      one_mem' := ⟨1, one_pos, Nat.coprime_one_left ℓ, one_pow 1⟩
      mul_mem' := by
        rintro τ σ ⟨m, hm, hmℓ, hτ⟩ ⟨n, hn, hnℓ, hσ⟩
        refine ⟨m * n, Nat.mul_pos hm hn, hmℓ.mul_left hnℓ, ?_⟩
        rw [(commute_torus τ σ).mul_pow, pow_mul, hτ, one_pow, mul_comm m n, pow_mul, hσ, one_pow,
          one_mul] }
  have hinj : Function.Injective fun χ : X ↦ (characterValue χ).comp Γ.subtype := fun χ χ' hχ ↦ by
    by_contra hne
    obtain ⟨τ, hτ, hτ'⟩ := exists_characterValue_ne hℓ hne
    exact hτ' (DFunLike.congr_fun hχ ⟨τ, hτ⟩)
  refine AddMonoidAlgebra.coeff_eq_zero.1 (linearIndependent_iff.1
    ((linearIndependent_monoidHom Γ ℂ).comp _ hinj) _ (funext fun τ ↦ ?_))
  refine Eq.trans ?_ (h τ τ.2)
  rw [← (AddMonoidAlgebra.lift ℂ ℂ X).apply_symm_apply τ.1.hom, AddMonoidAlgebra.lift_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
  rfl

/-- A function of two points of a group that vanishes at the commuting pairs with the second point
in `P` vanishes at all pairs of a coset of a maximal fixed torus, if enough points of the coset lie
in `P`. -/
theorem productMap_torusPoints_eq_zero {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Module.Free ℤ X]
    [Module.Finite ℤ X] {ℓ : ℕ} (hℓ : 0 < ℓ) {s t : Points ℂ H ℂ} (hst : Commute s t)
    {φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X} (hφ : IsFixedTorus s t φ) {F : H ⊗[ℂ] H}
    {P : Set (Points ℂ H ℂ)} (hF : ∀ x y : Points ℂ H ℂ, Commute x y → y ∈ P →
      Algebra.TensorProduct.productMap x.hom y.hom F = 0)
    (hP : ∃ τ₀, ∀ τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ, (∃ m, 0 < m ∧ m.Coprime ℓ ∧ τ ^ m = 1) →
      t * torusPoints φ τ₀ * torusPoints φ τ ∈ P) (τ τ' : Points ℂ (AddMonoidAlgebra ℂ X) ℂ) :
    Algebra.TensorProduct.productMap (s * torusPoints φ τ).hom (t * torusPoints φ τ').hom F =
      0 := by
  obtain ⟨τ₀, hτ₀⟩ := hP
  let A := AddMonoidAlgebra ℂ X
  let f : A := Algebra.TensorProduct.productMap
    (Points.map (Algebra.ofId ℂ A) (s * torusPoints φ τ)).hom
    (Points.map (Algebra.ofId ℂ A) (t * torusPoints φ τ₀) *
      torusPoints φ (.of (AlgHom.id ℂ A))).hom F
  have hf : ∀ σ : Points ℂ A ℂ, σ.hom f = Algebra.TensorProduct.productMap
      (s * torusPoints φ τ).hom (t * torusPoints φ τ₀ * torusPoints φ σ).hom F := fun σ ↦ by
    have h1 : ∀ g : Points ℂ H ℂ, Points.map σ.hom (Points.map (Algebra.ofId ℂ A) g) = g := fun g ↦
      Points.ext fun a ↦ σ.hom.commutes (g.hom a)
    have h2 : ∀ x y : Points ℂ H A, σ.hom.comp (Algebra.TensorProduct.productMap x.hom y.hom) =
        Algebra.TensorProduct.productMap (Points.map σ.hom x).hom (Points.map σ.hom y).hom :=
      fun x y ↦ by ext <;> simp
    refine (DFunLike.congr_fun (h2 _ _) F).trans ?_
    rw [h1, map_mul, h1]
    rfl
  have h0 : f = 0 := eq_zero_of_forall_torsion hℓ fun σ hσ ↦ by
    rw [hf]
    refine hF _ _ ?_ (hτ₀ σ hσ)
    have h1 : ∀ σ σ' : Points ℂ A ℂ, Commute (torusPoints φ σ) (torusPoints φ σ') := fun σ σ' ↦
      (commute_torus σ σ').map _
    exact ((hst.mul_right (hφ.commute _).1.symm).mul_right (hφ.commute _).1.symm).mul_left
      (((hφ.commute _).2.mul_right (h1 _ _)).mul_right (h1 _ _))
  have h2 := hf (τ₀⁻¹ * τ')
  rw [h0, map_zero, map_mul, mul_assoc, ← mul_assoc (torusPoints φ τ₀), ← map_mul, mul_inv_cancel,
    map_one, one_mul] at h2
  exact h2.symm

end StatementNotions.CommutingPairs

end
