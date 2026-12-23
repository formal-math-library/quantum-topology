import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PowerTorsion
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Roots of unity of order `ℓ ^ m`

An algebraically closed field contains compatible primitive roots of unity of order `ℓ ^ m`. Their
multiples are the torsion units of every domain over the field.

## Main definitions

* `WebsterWilliamson.rootOfUnity`: compatible primitive roots of unity.
* `WebsterWilliamson.PowerTorsion.multiples`: the multiples of a torsion element.

## Main results

* `WebsterWilliamson.PowerTorsion.bijective_multiples`: the torsion units of a domain are the
  multiples of a primitive root.
-/

noncomputable section

namespace WebsterWilliamson

/-- An algebraically closed field contains compatible primitive roots of unity. -/
theorem exists_rootOfUnity (k F : Type*) [Field k] [Field F] [Algebra k F] [IsAlgClosed F] (ℓ : ℕ)
    [Fact ℓ.Prime] [NeZero (ℓ : k)] : ∃ ζ : ∀ m, PowerTorsion ℓ m (Additive Fˣ),
    (∀ m, IsPrimitiveRoot (ζ m).val.toMul (ℓ ^ m)) ∧
      ∀ {m' m : ℕ} (h : m' ≤ m), PowerTorsion.map h (.id _) (ζ m) = ζ m' := by
  have : NeZero (ℓ : F) := ⟨by
    rw [← map_natCast (algebraMap k F)]
    exact (map_ne_zero _).2 (NeZero.ne _)⟩
  have hℓ : ℓ.Prime := Fact.out
  have hpow (x : Fˣ) : ∃ y : Fˣ, y ^ ℓ = x := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : F) hℓ.pos
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact x.ne_zero (hy.symm.trans (zero_pow hℓ.ne_zero))
    exact ⟨Units.mk0 y hy0, Units.ext hy⟩
  choose r hr using hpow
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.prim (M := F) (n := ℓ)
  let ξ (n : ℕ) : Fˣ := r^[n] (hz.isUnit hℓ.ne_zero).unit
  have hξ (m n : ℕ) : ξ (m + n) ^ ℓ ^ n = ξ m := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_mul, ← ih, ← hr (ξ (m + n))]
      exact congr_arg (fun x ↦ (x ^ ℓ) ^ ℓ ^ n) (Function.iterate_succ_apply' r _ _)
  have h0 : IsPrimitiveRoot (ξ 0) ℓ := hz.isUnit_unit hℓ.ne_zero
  have h (m : ℕ) : IsPrimitiveRoot (ξ m ^ ℓ) (ℓ ^ m) := by
    have hm := hξ 0 m
    rw [zero_add] at hm
    have h : orderOf (ξ m) = ℓ ^ (m + 1) := orderOf_eq_prime_pow
      (by rw [hm]; exact h0.ne_one hℓ.one_lt) (by rw [pow_succ, pow_mul, hm, h0.pow_eq_one])
    exact (h ▸ IsPrimitiveRoot.orderOf (ξ m)).pow (by positivity [hℓ.pos]) (pow_succ' ℓ m)
  refine ⟨fun m ↦ .mk (.ofMul (ξ m ^ ℓ)) (h m).pow_eq_one, h, fun {m' m} hm ↦
    PowerTorsion.ext ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [PowerTorsion.val_map, Nat.add_sub_cancel_left]
  exact (pow_right_comm _ _ _).trans (congr_arg (· ^ ℓ) (hξ m' n))

section RootOfUnity

variable (k F : Type*) [Field k] [Field F] [Algebra k F] [IsAlgClosed F] (ℓ : ℕ) [Fact ℓ.Prime]
  [NeZero (ℓ : k)]

/-- Compatible generators of the groups of the roots of unity of order `ℓ ^ m`. -/
def rootOfUnity (m : ℕ) : PowerTorsion ℓ m (Additive Fˣ) := (exists_rootOfUnity k F ℓ).choose m

theorem isPrimitiveRoot_rootOfUnity (m : ℕ) :
    IsPrimitiveRoot (rootOfUnity k F ℓ m).val.toMul (ℓ ^ m) :=
  (exists_rootOfUnity k F ℓ).choose_spec.1 m

theorem map_rootOfUnity {m' m : ℕ} (h : m' ≤ m) :
    PowerTorsion.map h (.id _) (rootOfUnity k F ℓ m) = rootOfUnity k F ℓ m' :=
  (exists_rootOfUnity k F ℓ).choose_spec.2 h

end RootOfUnity

variable {ℓ m : ℕ} [Fact ℓ.Prime]

namespace PowerTorsion

/-- The multiples of an element that `ℓ ^ m` kills. -/
def multiples {A : Type*} [AddCommGroup A] (z : PowerTorsion ℓ m A) :
    (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ m) →ₗ[ℤ_[ℓ]] PowerTorsion ℓ m A :=
  Submodule.liftQ _ (.toSpanSingleton ℤ_[ℓ] _ z) fun r hr ↦ by
    rw [Ideal.span_singleton_pow] at hr
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, mul_smul, ← Nat.cast_pow,
      Nat.cast_smul_eq_nsmul, z.pow_smul, smul_zero]

/-- The roots of unity of order `ℓ ^ m` of a domain are the multiples of a primitive root. -/
theorem bijective_multiples {D : Type*} [CommRing D] [IsDomain D]
    {z : PowerTorsion ℓ m (Additive Dˣ)} (hz : IsPrimitiveRoot z.val.toMul (ℓ ^ m)) :
    Function.Bijective z.multiples := by
  have hℓ : ℓ.Prime := Fact.out
  refine ⟨(injective_iff_map_eq_zero _).2 fun r hr ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ r
    have h : (r • z).val = 0 := (congr_arg val hr).trans (map_zero _)
    rw [val_smul] at h
    obtain ⟨c, hc⟩ := hz.dvd_of_pow_eq_one _ h
    have h' := PadicInt.appr_spec m r
    rw [hc, Nat.cast_mul, Nat.cast_pow, ← Ideal.span_singleton_pow] at h'
    rw [Submodule.Quotient.mk_eq_zero]
    refine (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right _ _ ?_)).1 h'
    exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m
  · have : NeZero (ℓ ^ m) := ⟨pow_ne_zero m hℓ.ne_zero⟩
    obtain ⟨i, -, hi⟩ := (IsPrimitiveRoot.coe_units_iff.2 hz).eq_pow_of_pow_eq_one
      (ξ := (x.val.toMul : D)) (congr_arg Units.val x.pow_smul_val)
    refine ⟨Submodule.Quotient.mk (i : ℤ_[ℓ]), ext ?_⟩
    change ((i : ℤ_[ℓ]) • z).val = x.val
    rw [Nat.cast_smul_eq_nsmul, map_nsmul]
    exact Units.ext hi

end PowerTorsion

end WebsterWilliamson
