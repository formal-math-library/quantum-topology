import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Ideal.Operations

/-!
# The glueing sequence at a regular element

Let `t` be regular on the modules `M` and `N` and let `f : M ⟶ N` induce isomorphisms
`M/tⁿM ⟶ N/tⁿN` for all `n`.  Then

`0 ⟶ M ⟶ M[1/t] × N ⟶ N[1/t] ⟶ 0`

is exact.  This applies to the `t`-adic completion.  In the case `M = R` the middle and the last
term are modules over `R[1/t] × R^` resp. over both factors, so `R ⟶ R[1/t] × R^` is descendable
without any Noetherian hypothesis.

## Main results

* `IsLocalizedModule.glueing_injective`, `IsLocalizedModule.glueing_exact`,
  `IsLocalizedModule.glueing_surjective`: the three parts of exactness.
* `AdicCompletion.isSMulRegular`: a regular element stays regular on its completion.
* `AdicCompletion.glueing_shortExact`: the sequence of the completion.
-/

universe u v w

variable {R : Type u} [CommRing R] {t : R}

namespace Submodule

variable {M : Type v} [AddCommGroup M] [Module R M]

/-- Membership in the multiples of a power of a principal ideal. -/
theorem mem_span_singleton_pow_smul_top {n : ℕ} {x : M} :
    x ∈ (Ideal.span {t} : Ideal R) ^ n • (⊤ : Submodule R M) ↔ ∃ y : M, t ^ n • y = x := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp

end Submodule

namespace IsLocalizedModule

variable {M : Type v} [AddCommGroup M] [Module R M] {N : Type w} [AddCommGroup N] [Module R N]
  {M' : Type*} [AddCommGroup M'] [Module R M'] {N' : Type*} [AddCommGroup N'] [Module R N']
  (iM : M →ₗ[R] M') [IsLocalizedModule (Submonoid.powers t) iM]
  (iN : N →ₗ[R] N') [IsLocalizedModule (Submonoid.powers t) iN]
  (f : M →ₗ[R] N)

/-- Localising at the powers of a regular element is injective. -/
theorem injective_of_isSMulRegular (hM : IsSMulRegular M t) : Function.Injective iM := by
  intro a b hab
  obtain ⟨⟨c, n, rfl⟩, hc⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers t) iM).1 hab
  exact hM.pow n hc

/-- The first map of the glueing sequence is injective. -/
theorem glueing_injective (hM : IsSMulRegular M t) : Function.Injective (iM.prod f) :=
  fun _ _ hab ↦ injective_of_isSMulRegular iM hM (congrArg Prod.fst hab)

/-- The glueing sequence is exact in the middle: compatible elements of the localisation and of
`N` come from `M`. -/
theorem glueing_exact (hN : IsSMulRegular N t)
    (hf : ∀ (n : ℕ) (a : M) (y : N), t ^ n • y = f a → ∃ b : M, t ^ n • b = a) :
    Function.Exact (iM.prod f)
      ((IsLocalizedModule.map (Submonoid.powers t) iM iN f).coprod (-iN)) := by
  rintro ⟨m', y⟩
  constructor
  · intro h
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalizedModule.surj (Submonoid.powers t) iM m'
    simp only [LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg, sub_eq_zero] at h
    have hy : t ^ n • y = f a := by
      apply injective_of_isSMulRegular iN hN
      rw [map_smul, ← h, ← map_smul, ← IsLocalizedModule.map_apply (Submonoid.powers t) iM iN f]
      exact congrArg _ ha
    obtain ⟨b, rfl⟩ := hf n a y hy
    refine ⟨b, Prod.ext ?_ (hN.pow n ?_)⟩
    · refine IsLocalizedModule.smul_injective iM (⟨t ^ n, n, rfl⟩ : Submonoid.powers t) ?_
      change t ^ n • iM b = t ^ n • m'
      rw [← map_smul]
      exact ha.symm
    · change t ^ n • f b = t ^ n • y
      rw [← map_smul, hy]
  · rintro ⟨b, hb⟩
    rw [← hb]
    simp

/-- The last map of the glueing sequence is surjective. -/
theorem glueing_surjective
    (hf : ∀ (n : ℕ) (y : N), ∃ (a : M) (y' : N), y = f a + t ^ n • y') :
    Function.Surjective
      ((IsLocalizedModule.map (Submonoid.powers t) iM iN f).coprod (-iN)) := by
  intro z
  obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, hz⟩ := IsLocalizedModule.surj (Submonoid.powers t) iN z
  obtain ⟨a, y', rfl⟩ := hf n y
  refine ⟨(IsLocalizedModule.mk' iM a (⟨t ^ n, n, rfl⟩ : Submonoid.powers t), -y'),
    IsLocalizedModule.smul_injective iN (⟨t ^ n, n, rfl⟩ : Submonoid.powers t) ?_⟩
  have ha : t ^ n • IsLocalizedModule.mk' iM a (⟨t ^ n, n, rfl⟩ : Submonoid.powers t) = iM a :=
    IsLocalizedModule.mk'_cancel' iM a (⟨t ^ n, n, rfl⟩ : Submonoid.powers t)
  have hz' : t ^ n • z = iN (f a + t ^ n • y') := hz
  simp only [LinearMap.coprod_apply, LinearMap.neg_apply, map_neg, neg_neg]
  change t ^ n • (_ + iN y') = t ^ n • z
  rw [smul_add, ← map_smul, ha, IsLocalizedModule.map_apply, hz', map_add, map_smul]

end IsLocalizedModule

namespace AdicCompletion

variable {M : Type v} [AddCommGroup M] [Module R M]

/-- A regular element stays regular on the completion along it. -/
theorem isSMulRegular (hM : IsSMulRegular M t) :
    IsSMulRegular (AdicCompletion (Ideal.span {t}) M) t := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro x hx
  ext n
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  have h0 : t • a ∈ (Ideal.span {t} : Ideal R) ^ (n + 1) • (⊤ : Submodule R M) := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, ha]
    exact congrArg (fun y : AdicCompletion (Ideal.span {t}) M ↦ y.val (n + 1)) hx
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton_pow_smul_top.1 h0
  rw [pow_succ', mul_smul] at hb
  rw [← x.prop n.le_succ, ← ha, val_zero_apply]
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  exact Submodule.mem_span_singleton_pow_smul_top.2 ⟨b, hM hb⟩

/-- For `t` regular on `M` the sequence `0 ⟶ M ⟶ M[1/t] × M^ ⟶ M^[1/t] ⟶ 0` is exact, the
completion being taken along `t`. -/
theorem glueing_shortExact (hM : IsSMulRegular M t) :
    Function.Injective
        ((LocalizedModule.mkLinearMap (Submonoid.powers t) M).prod (of (Ideal.span {t}) M)) ∧
      Function.Exact
        ((LocalizedModule.mkLinearMap (Submonoid.powers t) M).prod (of (Ideal.span {t}) M))
        ((IsLocalizedModule.map (Submonoid.powers t)
            (LocalizedModule.mkLinearMap (Submonoid.powers t) M)
            (LocalizedModule.mkLinearMap (Submonoid.powers t) (AdicCompletion (Ideal.span {t}) M))
            (of (Ideal.span {t}) M)).coprod
          (-LocalizedModule.mkLinearMap (Submonoid.powers t)
            (AdicCompletion (Ideal.span {t}) M))) ∧
      Function.Surjective
        ((IsLocalizedModule.map (Submonoid.powers t)
            (LocalizedModule.mkLinearMap (Submonoid.powers t) M)
            (LocalizedModule.mkLinearMap (Submonoid.powers t) (AdicCompletion (Ideal.span {t}) M))
            (of (Ideal.span {t}) M)).coprod
          (-LocalizedModule.mkLinearMap (Submonoid.powers t)
            (AdicCompletion (Ideal.span {t}) M))) := by
  refine ⟨IsLocalizedModule.glueing_injective _ _ hM,
    IsLocalizedModule.glueing_exact _ _ _ (isSMulRegular hM) fun n a y hy ↦ ?_,
    IsLocalizedModule.glueing_surjective _ _ _ fun n y ↦ ?_⟩
  · refine Submodule.mem_span_singleton_pow_smul_top.1 ((Submodule.Quotient.mk_eq_zero _).1 ?_)
    rw [← Submodule.mkQ_apply, ← eval_of (Ideal.span {t}) M n a, ← hy]
    exact LinearMap.mem_ker.1 (pow_smul_top_le_ker_eval (I := Ideal.span {t}) (M := M) (n := n)
      (Submodule.mem_span_singleton_pow_smul_top.2 ⟨y, rfl⟩))
  · obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (y.val n)
    have hy : y - of (Ideal.span {t}) M a ∈
        (Ideal.span {t} : Ideal R) ^ n • (⊤ : Submodule R (AdicCompletion (Ideal.span {t}) M)) := by
      rw [pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton t), LinearMap.mem_ker, map_sub,
        eval_of, Submodule.mkQ_apply, ha, eval_apply, sub_self]
    obtain ⟨y', hy'⟩ := Submodule.mem_span_singleton_pow_smul_top.1 hy
    exact ⟨a, y', by rw [hy']; abel⟩

end AdicCompletion
