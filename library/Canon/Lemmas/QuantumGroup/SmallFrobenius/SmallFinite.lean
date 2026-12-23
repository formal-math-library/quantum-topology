/-
The small quantum group in Lusztig's quantum group is finite-dimensional.
-/
import Canon.Lemmas.QuantumGroup.SmallFrobenius.SmallDimension
import Canon.Lemmas.QuantumGroup.RestrictedCartanPower

/-!
# The small quantum group is finite-dimensional

At primitive `ℓ`-th roots of unity `ζ_i`, `ℓ` odd, the small quantum group is spanned by the
products `x_a K_μ y_b` with exponents below `ℓ`.  As `K_i ^ (2 ℓ) = 1`, the finitely many of them
with `0 ≤ μ_i < 2 ℓ` suffice.

* `QuantumGroup.RestrictedUq.K_smul_two_mul_eq_one`: `K_μ = 1` for `μ` in `2 ℓ Q`.
* `QuantumGroup.CartanDatum.finiteDimensional_smallQuantumGroup`: the finiteness.
-/

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  (ζ : kˣ) {ℓ : ℕ}

namespace RestrictedUq

omit [Fintype I] [DecidableEq I] in
/-- At roots of unity of odd order `ℓ` the elements `K_μ`, `μ` a multiple of `2 ℓ`, are `1`. -/
theorem K_smul_two_mul_eq_one (hprim : ∀ i, IsPrimitiveRoot (ζ ^ C.d i) ℓ) (hodd : Odd ℓ)
    (μ : I →₀ ℤ) :
    K (RootDatum.rootLattice C) k ζ (((2 * ℓ : ℕ) : ℤ) • μ) = 1 := by
  let φ : Multiplicative (I →₀ ℤ) →* RestrictedUq (RootDatum.rootLattice C) k ζ :=
    { toFun := fun x => K (RootDatum.rootLattice C) k ζ x.toAdd
      map_one' := K_zero ..
      map_mul' := fun _ _ => (K_mul_K ..).symm }
  let ψ : Multiplicative (I →₀ ℤ) →*
      (RestrictedUq (RootDatum.rootLattice C) k ζ)ˣ := φ.toHomUnits
  suffices h : ∀ μ : I →₀ ℤ, ψ (Multiplicative.ofAdd μ) ^ (2 * ℓ) = 1 by
    change φ (Multiplicative.ofAdd (((2 * ℓ : ℕ) : ℤ) • μ)) = 1
    rw [ofAdd_zsmul, zpow_natCast, map_pow]
    have h1 := congrArg Units.val (h μ)
    rwa [Units.val_pow_eq_pow_val] at h1
  intro μ
  induction μ using Finsupp.induction_linear with
  | zero => rw [ofAdd_zero, map_one, one_pow]
  | add a b ha hb =>
    rw [ofAdd_add, map_mul, ((Commute.all _ _).map ψ).mul_pow, ha, hb, mul_one]
  | single i n =>
    have h1 : ψ (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))) ^ (2 * ℓ) = 1 := by
      refine Units.ext ?_
      rw [Units.val_pow_eq_pow_val]
      exact K_root_pow_eq_one (RootDatum.rootLattice C) k ζ i hodd (hprim i)
    rw [← Finsupp.smul_single_one i n, ofAdd_zsmul, map_zpow, ← zpow_natCast, ← zpow_mul,
      mul_comm, zpow_mul, zpow_natCast, h1, one_zpow]

end RestrictedUq

namespace CartanDatum

open RestrictedUq

/-- The small quantum group at primitive roots of unity of odd order is finite-dimensional. -/
theorem finiteDimensional_smallQuantumGroup (hC : C.IsFiniteType)
    (hprim : ∀ i, IsPrimitiveRoot (ζ ^ C.d i) ℓ) (hodd : Odd ℓ) (hl : 1 < ℓ)
    (hml : ∀ i j, i ≠ j → (-C.cartan i j).toNat < ℓ) :
    FiniteDimensional k (C.smallQuantumGroup k ζ) := by
  obtain ⟨w, hw⟩ := C.exists_isLongestWord_iff.2 hC
  let μ : (I → Fin (2 * ℓ)) → (I →₀ ℤ) := fun m =>
    Finsupp.equivFunOnFinite.symm fun i => ((m i : ℕ) : ℤ)
  let v : (Fin w.length → Fin ℓ) × (I → Fin (2 * ℓ)) × (Fin w.length → Fin ℓ) →
      RestrictedUq (RootDatum.rootLattice C) k ζ := fun p =>
    negMonomial hC ζ hw (fun r => p.1 r) * K (RootDatum.rootLattice C) k ζ (μ p.2.1) *
      posMonomial hC ζ hw fun r => p.2.2 r
  have hspan : Subalgebra.toSubmodule (ofUq (RootDatum.rootLattice C) k ζ
      (RestrictedUq.val_sub_inv_ne_zero ζ hprim hodd hl)).range =
        Submodule.span k (Set.range v) := by
    rw [range_ofUq_eq_span hC ζ hw hprim hodd hl hml]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    swap
    · rintro _ ⟨⟨a, m, b⟩, rfl⟩
      exact ⟨(a, μ m, b), rfl⟩
    rintro _ ⟨⟨a, ν, b⟩, rfl⟩
    have hpos : (0 : ℤ) < ((2 * ℓ : ℕ) : ℤ) := by omega
    let m : I → Fin (2 * ℓ) := fun i => ⟨(ν i % ((2 * ℓ : ℕ) : ℤ)).toNat, by
      have h1 := Int.emod_lt_of_pos (ν i) hpos
      omega⟩
    let ρ : I →₀ ℤ := Finsupp.equivFunOnFinite.symm fun i => ν i / ((2 * ℓ : ℕ) : ℤ)
    have hν : ν = ((2 * ℓ : ℕ) : ℤ) • ρ + μ m := by
      ext i
      simp only [μ, m, ρ, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.coe_equivFunOnFinite_symm, smul_eq_mul,
        Int.toNat_of_nonneg (Int.emod_nonneg (ν i) hpos.ne')]
      exact (Int.mul_ediv_add_emod (ν i) _).symm
    refine Submodule.subset_span ⟨(a, m, b), ?_⟩
    simp only [v]
    rw [hν, ← K_mul_K, K_smul_two_mul_eq_one ζ hprim hodd, one_mul]
  have hfg := Submodule.fg_span (R := k) (Set.finite_range v)
  rw [← hspan] at hfg
  rw [smallQuantumGroup_eq_range_ofUq C ζ hprim hodd hl]
  exact Module.Finite.of_fg hfg

end CartanDatum

end QuantumGroup

end
