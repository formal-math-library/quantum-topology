/-
The quasi-R-matrix of quantum `sl₂` at a unit of a commutative ring: the family of its
components, written in the divided powers.
-/
import Canon.Lemmas.QuantumGroup.RankOneQuasiFamily
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Canon.Lemmas.QuantumGroup.IntegralFormHopf

/-!
# The quasi-R-matrix of quantum `sl₂` at a unit of a commutative ring

* `RestrictedUq.rankOneFamily C B ζ`: in rank one, the family
  `Θ_(n α) = (-1) ^ n v ^ (-n (n - 1) / 2) (v - v⁻¹) ⋯ (v ^ n - v ^ (-n)) • F^(n) ⊗ E^(n)`,
  `v = ζ ^ d`, of elements of the tensor square of the restricted quantum group at `ζ`.
* `Uq.genericRankOneFamily C`: the family `Θ_(n α) = c_n • F ^ n ⊗ E ^ n` over `ℚ(X)` with
  the same coefficients, divided by `[n]! ^ 2`.
* `RestrictedUq.exists_rankOneFamily_eq_sum`: each component of the family over `ℚ(X)` is a
  tensor `x ⊗ y` of elements of the integral forms of `U⁻` and `U⁺`, and the component at `ζ` is
  the tensor `(1 ⊗ x) ⊗ (1 ⊗ y)` of their images.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} [Unique I] (C : CartanDatum I)

/-- The family `Θ_(n α) = c_n • F ^ n ⊗ E ^ n` in the tensor square of the quantum group of rank
one over `ℚ(X)` at the parameter `X`, with
`c_n = (-1) ^ n v ^ (-n (n - 1) / 2) (v - v⁻¹) ⋯ (v ^ n - v ^ (-n)) / [n]! ^ 2`, `v = X ^ d`. -/
noncomputable def genericRankOneFamily : (I →₀ ℤ) →
    Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) ⊗[RatFunc ℚ]
      Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) :=
  rankOneFamily (genericParameter ℚ) C fun n =>
    quasiRTermCoeff (genericParameter ℚ ^ C.d default) n *
      ((qFactorial (genericParameter ℚ ^ C.d default) n)⁻¹) ^ 2

/-- No quantum factorial at `X ^ d` vanishes. -/
theorem qFactorial_genericParameter_pow_d_ne_zero (n : ℕ) :
    qFactorial (genericParameter ℚ ^ C.d default) n ≠ 0 :=
  qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
    (C.d_pos default).ne') n

/-- `X ^ d - X ^ (-d) ≠ 0`. -/
theorem genericParameter_pow_d_sub_inv_ne_zero :
    ((genericParameter ℚ ^ C.d default : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      (((genericParameter ℚ ^ C.d default)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 0 := by
  have hX : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d default) ^ n ≠ 1 := fun n hn =>
    Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos default).ne' n hn
  intro h
  refine hX 2 two_ne_zero (Units.ext ?_)
  have h1 := sub_eq_zero.mp h
  rw [Units.val_pow_eq_pow_val, sq, Units.val_one]
  nth_rewrite 2 [h1]
  exact Units.mul_inv _

end Uq

namespace RestrictedUq

section rankOne

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The family `Θ_(n α) = (-1) ^ n v ^ (-n (n - 1) / 2) (v - v⁻¹) ⋯ (v ^ n - v ^ (-n)) •
F^(n) ⊗ E^(n)`, `n ≥ 0`, `v = ζ ^ d`, in the tensor square of a restricted quantum group of rank
one at `ζ`; it is zero in the degrees `n α` with `n < 0`. -/
noncomputable def rankOneFamily : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
    RestrictedUq (RootDatum.rootLattice C) B ζ := fun ν =>
  if 0 ≤ ν default then
    quasiRTermCoeff (ζ ^ C.d default) (ν default).toNat •
      (F (RootDatum.rootLattice C) B ζ default (ν default).toNat ⊗ₜ[B]
        E (RootDatum.rootLattice C) B ζ default (ν default).toNat)
  else 0

variable {C B ζ}

/-- The family in the degree `n α`, `n ≥ 0`. -/
theorem rankOneFamily_of_eq {ν : I →₀ ℤ} {n : ℕ} (hν : ν default = n) :
    rankOneFamily C B ζ ν = quasiRTermCoeff (ζ ^ C.d default) n •
      (F (RootDatum.rootLattice C) B ζ default n ⊗ₜ[B]
        E (RootDatum.rootLattice C) B ζ default n) := by
  unfold rankOneFamily
  rw [if_pos (by omega), hν, Int.toNat_natCast]

/-- The family in the degrees `n α`, `n < 0`. -/
theorem rankOneFamily_of_neg {ν : I →₀ ℤ} (hν : ν default < 0) :
    rankOneFamily C B ζ ν = 0 := by
  unfold rankOneFamily
  rw [if_neg (by omega)]

variable (C B ζ)

/-- Each component of the family `Uq.genericRankOneFamily C` over `ℚ(X)` is a sum of tensors
`x ⊗ y` of an element `x` of the integral form of `U⁻` and an element `y` of the integral form
of `U⁺`, both of the degree of the component, and the component of `rankOneFamily C B ζ` is the
sum of the tensors of their images in the restricted quantum group at `ζ`. -/
theorem exists_rankOneFamily_eq_sum (ν : I →₀ ℤ) :
    ∃ (n : ℕ) (x y : Fin n → Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)),
      (∀ s, (x s).1 ∈ Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) ∧
        (x s).1 ∈ Uq.monomialSpan (RatFunc ℚ) (genericParameter ℚ) C (Uq.F _ _ _) ν ∧
        (y s).1 ∈ Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) ∧
        (y s).1 ∈ Uq.monomialSpan (RatFunc ℚ) (genericParameter ℚ) C (Uq.E _ _ _) ν) ∧
      Uq.genericRankOneFamily C ν = ∑ s, (x s).1 ⊗ₜ[RatFunc ℚ] (y s).1 ∧
      rankOneFamily C B ζ ν = ∑ s, ofLusztigForm (RootDatum.rootLattice C) B ζ (x s) ⊗ₜ[B]
        ofLusztigForm (RootDatum.rootLattice C) B ζ (y s) := by
  unfold Uq.genericRankOneFamily
  rcases lt_or_ge (ν default) 0 with h0 | h0
  · refine ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, ?_, ?_⟩
    · rw [Uq.rankOneFamily_of_neg _ h0]
      rfl
    · rw [rankOneFamily_of_neg h0]
      rfl
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C)
    -- the divided powers in the integral form and the coefficient in `ℤ[X, X⁻¹]`
    set f : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) :=
      ⟨dividedPowerB (genericParameter ℚ ^ C.d default)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) default) n,
        Algebra.subset_adjoin (Or.inl (Or.inr ⟨default, n, rfl⟩))⟩ with hf
    set e : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) :=
      ⟨dividedPowerB (genericParameter ℚ ^ C.d default)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) default) n,
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨default, n, rfl⟩))⟩ with he
    set a : laurentSubalgebra ℤ ℚ := quasiRTermCoeff (parameterUnit ^ C.d default) n with ha
    have ha' : algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) a =
        quasiRTermCoeff (genericParameter ℚ ^ C.d default) n := by
      rw [ha, map_quasiRTermCoeff, map_pow]
      rfl
    have haζ : specializationHom B ζ a = quasiRTermCoeff (ζ ^ C.d default) n := by
      rw [ha, map_quasiRTermCoeff, map_pow, map_parameterUnit]
    have hcoe : ((a • f : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
        Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) =
        quasiRTermCoeff (genericParameter ℚ ^ C.d default) n • f.1 := by
      rw [← ha', algebraMap_smul]
      rfl
    refine ⟨1, fun _ => a • f, fun _ => e, fun _ => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact Subalgebra.smul_mem (Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C))
        (Algebra.subset_adjoin (show f.1 ∈ _ from ⟨default, n, rfl⟩)) a
    · rw [hcoe]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Uq.pow_mem_monomialSpan _ hn))
    · exact Algebra.subset_adjoin (show e.1 ∈ _ from ⟨default, n, rfl⟩)
    · exact Submodule.smul_mem _ _ (Uq.pow_mem_monomialSpan _ hn)
    · rw [Uq.rankOneFamily_of_eq _ hn, Fin.sum_univ_one, hcoe]
      change _ = (_ • (Ring.inverse _ • _)) ⊗ₜ[RatFunc ℚ] (Ring.inverse _ • _)
      simp only [Ring.inverse_eq_inv', TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
        smul_smul]
      congr 1
      ring
    · rw [rankOneFamily_of_eq hn, Fin.sum_univ_one]
      rw [ofLusztigForm_smul, haζ, TensorProduct.smul_tmul']
      rfl

end rankOne

end RestrictedUq

end QuantumGroup
