/-
The value of the Weyl denominator at a root of unity.
-/
import Canon.Lemmas.QHolonomic.SimpleLie.QuantumDim
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.Lemmas.RootSystem.RootRho
import Canon.Lemmas.RootSystem.RootSum
import Canon.Lemmas.RootSystem.WeylDenominatorEval
import Canon.RootSystem.MaxCoxeter

/-!
# The Weyl denominator does not vanish at a root of unity of large order

Let `C` be a Cartan datum of finite type, `ζ` a unit of a field and `ℓ` the order of `ζ ^ 2`.
The quantum dimension of a module is the value of its formal character at
`e^μ ↦ ζ ^ (2ρ, μ)`, and by Weyl's character formula the quantum dimension of a Weyl module is
a quotient of two values of Weyl alternants.  This file shows that the denominator, the value
of the alternant of `ρ`, is not zero as soon as `ℓ` is at least the Coxeter number
`C.maxCoxeterNumber` and prime to the symmetrizers `d i`.

By the denominator identity the value is `ζ ^ (2ρ, ρ) ∏ β > 0, (1 - ζ ^ (-2 (β, ρ)))`, and
`(β, ρ) = d_β ⟨ρ, β^∨⟩` with `0 < ⟨ρ, β^∨⟩ < ℓ` for a positive root `β`, where `d_β` is one of
the symmetrizers: so `ℓ` does not divide `(β, ρ)` and no factor vanishes.

## Main definitions

* `CartanDatum.weightPairing`: the additive form `μ ↦ (ν, μ)` on the weight lattice, for an
  element `ν` of the root lattice.

## Main results

* `CartanDatum.IsFiniteType.not_dvd_form_rho`: `ℓ ∤ (β, ρ)` for every root `β`.
* `CartanDatum.IsFiniteType.expEval_weylAlternant_rho_ne_zero_of_maxCoxeterNumber_le`: the
  value of the alternant of `ρ` at `e^μ ↦ ζ ^ (2ρ, μ)` is not zero.
-/

namespace QuantumGroup

/-- A power `x ^ (2 n)` of an element of a group is `1` exactly when the order of `x ^ 2`
divides `n`. -/
theorem zpow_two_mul_eq_one_iff {G : Type*} [Group G] (x : G) (n : ℤ) :
    x ^ (2 * n) = 1 ↔ ((orderOf (x ^ 2) : ℕ) : ℤ) ∣ n := by
  rw [zpow_mul, zpow_ofNat, orderOf_dvd_iff_zpow_eq_one]

namespace CartanDatum

section Pairing

variable {I : Type*} (C : CartanDatum I)

/-- The pairing with an element `ν` of the root lattice, as an additive form `μ ↦ (ν, μ)` on
the weight lattice: the exponent of the eigenvalue `q ^ (ν, μ)` of `K_ν` on a vector of weight
`μ`. -/
noncomputable def weightPairing (ν : I →₀ ℤ) : (I → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun μ => C.weight μ ν) fun x y => by
    rw [weight_add, AddMonoidHom.add_apply]

@[simp] theorem weightPairing_apply (ν : I →₀ ℤ) (μ : I → ℤ) :
    C.weightPairing ν μ = C.weight μ ν :=
  rfl

end Pairing

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-! ### The Coxeter number and the pairings `(β, ρ)` -/

/-- For a datum of finite type and a number `ℓ` at least the Coxeter number, `⟨ρ, β^∨⟩ < ℓ` for
every root `β`. -/
theorem IsFiniteType.corootPairing_rho_lt (hC : C.IsFiniteType) {ℓ : ℕ}
    (hh : C.maxCoxeterNumber ≤ ℓ) {β : I → ℤ} (hβ : β ∈ C.roots) :
    C.corootPairing β C.rho < ℓ := by
  by_contra hcon
  rw [not_lt] at hcon
  have hb : BddAbove {n : ℕ | ∃ β ∈ C.roots, (n : ℤ) = C.corootPairing β C.rho} := by
    refine ((hC.finite_roots.image fun β => (C.corootPairing β C.rho).toNat).subset ?_).bddAbove
    rintro n ⟨γ, hγ, h⟩
    exact ⟨γ, hγ, by simp only [← h, Int.toNat_natCast]⟩
  have h1 : (C.corootPairing β C.rho).toNat ≤
      sSup {n : ℕ | ∃ β ∈ C.roots, (n : ℤ) = C.corootPairing β C.rho} :=
    le_csSup hb ⟨β, hβ, by omega⟩
  rw [maxCoxeterNumber] at hh
  omega

/-- The pairing of a weight with the coroot of the opposite of a root is the opposite of its
pairing with the coroot of the root. -/
theorem corootPairing_neg_left {β : I → ℤ} (hβ : β ∈ C.roots) (x : I → ℤ) :
    C.corootPairing (-β) x = -C.corootPairing β x := by
  have h1 := C.corootPairing_mul_rootNorm hβ x
  have h2 := C.corootPairing_mul_rootNorm (neg_mem_roots hβ) x
  rw [rootNorm_neg, form_neg_left] at h2
  refine Int.eq_of_mul_eq_mul_right (C.rootNorm_pos_of_mem_roots hβ).ne' ?_
  rw [h2, neg_mul, h1, mul_neg]

/-- For a datum of finite type, a number `ℓ` that is at least the Coxeter number and prime to
the symmetrizers does not divide the pairing `(β, ρ) = d_β ⟨ρ, β^∨⟩` of a root `β` with the Weyl
vector: `d_β` is a symmetrizer and `0 < |⟨ρ, β^∨⟩| < ℓ`. -/
theorem IsFiniteType.not_dvd_form_rho (hC : C.IsFiniteType) {ℓ : ℕ}
    (hh : C.maxCoxeterNumber ≤ ℓ) (hd : ∀ i, ℓ.Coprime (C.d i)) {β : I → ℤ}
    (hβ : β ∈ C.roots) : ¬ (ℓ : ℤ) ∣ C.form β C.rho := by
  intro hdvd
  obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
  have h1 := C.corootPairing_mul_rootNorm hβ C.rho
  rw [hi] at h1
  have h2 : C.form β C.rho = C.corootPairing β C.rho * C.d i := by linarith
  have h3 : (ℓ : ℤ) ∣ C.corootPairing β C.rho := by
    rw [h2] at hdvd
    exact (Nat.isCoprime_iff_coprime.2 (hd i)).dvd_of_dvd_mul_right hdvd
  have h4 := hC.corootPairing_rho_lt hh hβ
  have h5 := hC.corootPairing_rho_lt hh (neg_mem_roots hβ)
  rw [corootPairing_neg_left hβ] at h5
  have h6 : C.corootPairing β C.rho = 0 :=
    Int.eq_zero_of_abs_lt_dvd h3 (abs_lt.2 ⟨by omega, h4⟩)
  exact hC.form_rho_ne_zero hβ (by rw [h2, h6, zero_mul])

/-! ### The values at a root of unity -/

variable {k : Type*} [Field k] (ζ : kˣ)

/-- The pairing of `2ρ` with the weight of an element `β` of the root lattice of a datum of
finite type is `2 (β, ρ)`. -/
theorem IsFiniteType.weightPairing_twoRho_toWeight (hC : C.IsFiniteType) (β : I → ℤ) :
    C.weightPairing C.twoRho (C.toWeight β) = 2 * C.form β C.rho := by
  have h1 : C.weight (C.toWeight β) C.twoRho = C.form C.twoRho (C.toWeight β) := by
    rw [CartanDatum.weight_apply, Finsupp.sum_fintype _ _ (fun i => by rw [zero_mul])]
    rfl
  rw [weightPairing_apply, h1, form_toWeight_comm, hC.toWeight_twoRho,
    show (2 • C.rho : I → ℤ) = (2 : ℤ) • C.rho from (natCast_zsmul _ _).symm, form_smul_right]

variable [DecidableEq I]

/-- **The denominator of the quantum dimensions is not zero.**  For a datum of finite type and
a unit `ζ` such that the order of `ζ ^ 2` is at least the Coxeter number and prime to the
symmetrizers, the value of the Weyl alternant of `ρ` at `e^μ ↦ ζ ^ (2ρ, μ)` is not zero: by the
denominator identity it is `ζ ^ (2ρ, ρ) ∏ β > 0, (1 - ζ ^ (-2 (β, ρ)))`, and the order of
`ζ ^ 2` divides no `(β, ρ)`. -/
theorem IsFiniteType.expEval_weylAlternant_rho_ne_zero_of_maxCoxeterNumber_le
    (hC : C.IsFiniteType) (hh : C.maxCoxeterNumber ≤ orderOf (ζ ^ 2))
    (hd : ∀ i, (orderOf (ζ ^ 2)).Coprime (C.d i)) :
    expEval ζ (C.weightPairing C.twoRho) (C.weylAlternant C.rho) ≠ 0 := by
  rw [hC.weylAlternant_rho_eq_prod, map_mul, map_prod, expEval_single, Int.cast_one, one_mul]
  refine mul_ne_zero (Units.ne_zero _) (Finset.prod_ne_zero_iff.2 fun β hβ h0 => ?_)
  rw [Set.Finite.mem_toFinset] at hβ
  rw [map_sub, map_one, expEval_single, Int.cast_one, one_mul, map_neg,
    hC.weightPairing_twoRho_toWeight, sub_eq_zero] at h0
  refine hC.not_dvd_form_rho hh hd hβ.1 ((zpow_two_mul_eq_one_iff ζ _).1 ?_)
  have h1 : ζ ^ (-(2 * C.form β C.rho)) = 1 := Units.ext h0.symm
  rw [zpow_neg, inv_eq_one] at h1
  exact h1

end CartanDatum

end QuantumGroup
