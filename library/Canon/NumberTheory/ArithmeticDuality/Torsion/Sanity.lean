import Canon.NumberTheory.ArithmeticDuality.Torsion
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Topology.Instances.AddCircle.Defs

open AddCommGroup

namespace TorsionSanity

/-- The prime `2` as an element of `Nat.Primes`. -/
def two : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- Every prime of `Nat.Primes` gives the `Fact` that `ℤ_[ℓ]` needs. -/
local instance (ℓ : Nat.Primes) : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩

/-- Agreement: the cokernel of multiplication by `6` on `ℤ` has exactly six elements.
Catalogue: nt-def-m-torsion-subgroup. -/
theorem natCard_quotientZSMul_int_six : Nat.card (QuotientZSMul ℤ 6) = 6 := by
  have h : (zsmulAddGroupHom (α := ℤ) 6).range = AddSubgroup.zmultiples ((6 : ℕ) : ℤ) := by
    ext x
    simp only [AddMonoidHom.mem_range, zsmulAddGroupHom_apply, AddSubgroup.mem_zmultiples_iff,
      smul_eq_mul]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, by rw [← hy]; push_cast; ring⟩,
      fun ⟨y, hy⟩ => ⟨y, by rw [← hy]; push_cast; ring⟩⟩
  rw [QuotientZSMul, h, Nat.card_congr (Int.quotientZMultiplesNatEquivZMod 6).toEquiv,
    Nat.card_zmod]

/-- Degenerate case: the cokernel of multiplication by `1` is trivial, for every abelian group.
Catalogue: nt-def-m-torsion-subgroup. -/
theorem subsingleton_quotientZSMul_one (M : Type*) [AddCommGroup M] :
    Subsingleton (QuotientZSMul M 1) := by
  refine ⟨fun a b => ?_⟩
  induction a using QuotientAddGroup.induction_on with | H a => ?_
  induction b using QuotientAddGroup.induction_on with | H b => ?_
  rw [QuotientAddGroup.eq]
  exact ⟨-a + b, by simp⟩

/-- Characterisation: `ℚ` is divisible, i.e. its divisible subgroup is all of `ℚ`.
Catalogue: nt-def-m-primary-component. -/
theorem divisibleSubgroup_rat : divisibleSubgroup ℚ = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  simp only [divisibleSubgroup, divisibleSubgroupBy, AddSubgroup.mem_iInf,
    AddMonoidHom.mem_range, zsmulAddGroupHom_apply]
  intro m hm n
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  refine ⟨x / (m : ℚ) ^ n, ?_⟩
  rw [zsmul_eq_mul, Int.cast_pow, mul_div_cancel₀ _ (pow_ne_zero n hm')]

/-- Non-instance: no nonzero integer is divisible by every power of `2`, so `ℤ_{2-div} = 0`.
Catalogue: nt-def-m-primary-component. -/
theorem divisibleSubgroupBy_int_two : divisibleSubgroupBy ℤ 2 = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  simp only [divisibleSubgroupBy, AddSubgroup.mem_iInf, AddMonoidHom.mem_range,
    zsmulAddGroupHom_apply, smul_eq_mul] at hx
  obtain ⟨y, hy⟩ := hx x.natAbs
  have key : ∀ k : ℕ, k < 2 ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  have h2 : |x| < (2 : ℤ) ^ x.natAbs := by
    rw [← Int.natCast_natAbs]; exact_mod_cast key x.natAbs
  exact (AddSubgroup.mem_bot).2 (Int.eq_zero_of_abs_lt_dvd ⟨y, hy.symm⟩ h2)

/-- Non-instance: no nonzero integer is divisible by every nonzero integer, so `ℤ_div = 0`.
Catalogue: nt-def-m-primary-component. -/
theorem divisibleSubgroup_int : divisibleSubgroup ℤ = ⊥ :=
  eq_bot_iff.2 <| le_trans (iInf₂_le (2 : ℤ) two_ne_zero) divisibleSubgroupBy_int_two.le

/-- `ℚ/ℤ` is of cofinite type: it is torsion and each `(ℚ/ℤ)_m` is finite.
Catalogue: nt-def-group-of-cofinite-type. -/
theorem isCofiniteType_ratCircle : IsCofiniteType (AddCircle (1 : ℚ)) := by
  have : Fact ((0 : ℚ) < 1) := ⟨one_pos⟩
  refine ⟨fun u => ?_, fun m hm => ?_⟩
  · obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective u
    have h : addOrderOf ((q : ℚ) : AddCircle (1 : ℚ)) = q.den := by
      simpa using AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := q)
    exact addOrderOf_pos_iff.1 (h ▸ q.pos)
  · have hfin := AddCircle.finite_torsion (1 : ℚ) (Int.natAbs_pos.2 hm)
    refine Set.Finite.to_subtype (s := (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) m : Set _))
      (hfin.subset fun u hu => ?_)
    have hu' : m • u = 0 := (Submodule.mem_torsionBy_iff _ _).1 hu
    exact natAbs_nsmul_eq_zero.2 hu'

/-- Non-instance: `ℤ` is not of cofinite type (its `m`-torsion is finite, but it is not torsion).
Catalogue: nt-def-group-of-cofinite-type. -/
theorem not_isCofiniteType_int : ¬ IsCofiniteType ℤ := by
  rintro ⟨h, -⟩
  obtain ⟨n, hn, hn1⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (h 1)
  simp at hn1
  omega

/-- Degenerate case: the `1`-adic completion of any abelian group is trivial.
Catalogue: nt-def-m-adic-completion. -/
theorem subsingleton_adicCompletionInt_one (M : Type*) [AddCommGroup M] :
    Subsingleton (AdicCompletionInt M 1) := by
  show Subsingleton (AdicCompletion (Ideal.span {(1 : ℤ)}) M)
  rw [Ideal.span_singleton_one]
  exact IsHausdorff.subsingleton
    (inferInstance : IsHausdorff (⊤ : Ideal ℤ) (AdicCompletion (⊤ : Ideal ℤ) M))

/-- Degenerate case: the `0`-adic completion of `ℤ` is `ℤ` (every `M/0ⁿM = M` for `n ≥ 1`).
Catalogue: nt-def-m-adic-completion. -/
theorem nonempty_adicCompletionInt_zero_equiv :
    Nonempty (AdicCompletionInt ℤ 0 ≃ₗ[ℤ] ℤ) := by
  show Nonempty (AdicCompletion (Ideal.span {(0 : ℤ)}) ℤ ≃ₗ[ℤ] ℤ)
  rw [Ideal.span_singleton_eq_bot.2 rfl]
  exact ⟨(AdicCompletion.ofLinearEquiv ⊥ ℤ).symm⟩

/-- Characterisation: the `2`-adic completion of `ℤ` is not killed by `2`; the image of `1`
survives to level `2`, where it is the class of `2` in `ℤ/4`.
Catalogue: nt-def-m-adic-completion. -/
theorem exists_two_smul_ne_zero_adicCompletionInt_two :
    ∃ x : AdicCompletionInt ℤ 2, (2 : ℤ) • x ≠ 0 := by
  refine ⟨AdicCompletion.of _ ℤ 1, fun h => ?_⟩
  have h2 := congrArg (AdicCompletion.eval (Ideal.span {(2 : ℤ)}) ℤ 2) h
  rw [map_smul, AdicCompletion.eval_of, map_zero, ← map_smul, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at h2
  simp only [smul_eq_mul, mul_one, Ideal.span_singleton_pow, Ideal.mul_top,
    Ideal.mem_span_singleton] at h2
  omega

/-- Degenerate case: `ℤ_∅ = 0`.
Catalogue: nt-not-notation-z-m-and-q-m-for-a-set-of-primes-m. -/
theorem subsingleton_intAtPrimes_empty : Subsingleton (IntAtPrimes ∅) :=
  ⟨fun _ _ => funext fun ℓ => absurd ℓ.2 (Set.notMem_empty _)⟩

/-- Agreement: for the single prime `2`, `ℤ_{2}` is (the underlying set of) the `2`-adic
integers `ℤ₂`, not a finite quotient of it.
Catalogue: nt-not-notation-z-m-and-q-m-for-a-set-of-primes-m. -/
theorem nonempty_intAtPrimes_two_equiv :
    Nonempty (IntAtPrimes {two} ≃ ℤ_[(two : ℕ)]) :=
  ⟨{ toFun := fun f => f ⟨two, rfl⟩
     invFun := fun a ℓ => by
       obtain ⟨ℓ, hℓ⟩ := ℓ
       obtain rfl := Set.mem_singleton_iff.1 hℓ
       exact a
     left_inv := fun f => by
       funext ⟨ℓ, hℓ⟩
       obtain rfl := Set.mem_singleton_iff.1 hℓ
       rfl
     right_inv := fun _ => rfl }⟩

/-- Characterisation: `2` is invertible in `ℚ_{2} = ℚ ⊗ ℤ₂` (it is not in `ℤ₂`).
Catalogue: nt-not-notation-z-m-and-q-m-for-a-set-of-primes-m. -/
theorem isUnit_two_ratAtPrimes_two :
    IsUnit (2 : RatAtPrimes {two}) := by
  have h : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.2 two_ne_zero
  have h' := h.map (algebraMap ℚ (RatAtPrimes {two}))
  rwa [map_ofNat] at h'

/-- Degenerate case: `ℚ_∅ = ℚ ⊗ 0 = 0`.
Catalogue: nt-not-notation-z-m-and-q-m-for-a-set-of-primes-m. -/
theorem subsingleton_ratAtPrimes_empty : Subsingleton (RatAtPrimes ∅) :=
  haveI := subsingleton_intAtPrimes_empty
  inferInstance

/-- Non-instance: the `2`-adic Tate module of the finite group `ℤ/2` is zero.
Catalogue: nt-con-tate-module-5. -/
theorem tateModule_zmod_two : tateModule (ZMod 2) 2 = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  rw [mem_tateModule] at hx
  rw [AddSubgroup.mem_bot]
  funext n
  rw [← hx.2 n, zsmul_eq_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]
  rfl

/-- Characterisation: the `2`-adic Tate module of `ℚ/ℤ` is nonzero; it contains the compatible
system `(1/2ⁿ)ₙ`.
Catalogue: nt-con-tate-module-5. -/
theorem tateModule_ratCircle_ne_bot : tateModule (AddCircle (1 : ℚ)) 2 ≠ ⊥ := by
  intro h
  let x : ℕ → AddCircle (1 : ℚ) := fun n => ((1 / 2 ^ n : ℚ) : AddCircle (1 : ℚ))
  have hx : x ∈ tateModule (AddCircle (1 : ℚ)) 2 := by
    refine ⟨fun n => ?_, fun n => ?_⟩
    · simp only [x]
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul,
        show (((2 : ℤ) ^ n : ℤ) : ℚ) * (1 / 2 ^ n) = 1 by push_cast; field_simp]
      exact AddCircle.coe_period _
    · simp only [x]
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
      congr 1
      push_cast
      rw [pow_succ]
      field_simp
  rw [h, AddSubgroup.mem_bot] at hx
  have h1 := congrFun hx 1
  simp only [x, pow_one, Pi.zero_apply] at h1
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).1 h1
  rw [zsmul_eq_mul, mul_one] at hk
  have h3 : (2 : ℚ) * k = 1 := by rw [hk]; norm_num
  have h4 : 2 * k = 1 := by exact_mod_cast h3
  omega

end TorsionSanity
