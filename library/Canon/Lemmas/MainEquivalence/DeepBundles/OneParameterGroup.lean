import Canon.Lemmas.MainEquivalence.DeepBundles.Factorisation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# One-parameter groups in unipotent groups

In characteristic zero the powers `g ^ m` of a point of a unipotent group are polynomials in `m`, so
they belong to a one-parameter group.

## Main definitions

* `PositiveGradedBialgebra.evalNat`: the value of a polynomial at a natural number.

## Main results

* `PositiveGradedBialgebra.IsPositiveGrading.exists_flow`: the one-parameter group through a point.
* `PositiveGradedBialgebra.points_ext_evalNat`: it is unique.
-/

noncomputable section

universe u v w u'

open Polynomial WithConv HopfAlgebra
open scoped TensorProduct

namespace PositiveGradedBialgebra

section Values

variable (k : Type*) {B : Type*} [Field k] [CharZero k] [CommRing B] [Algebra k B]

include k in
/-- In characteristic zero polynomials with the same values at the natural numbers are equal. -/
theorem eq_of_forall_eval_natCast {p q : B[X]}
    (h : ∀ m : ℕ, p.eval (m : B) = q.eval (m : B)) : p = q := by
  rw [← sub_eq_zero]
  have h' (m : ℕ) : (p - q).eval (m : B) = 0 := by rw [eval_sub, h, sub_self]
  generalize p - q = r at h'
  ext i
  rw [coeff_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  by_cases hi : i ∈ r.support
  swap
  · rw [notMem_support_iff.1 hi, map_zero]
  have h0 : ∑ j ∈ r.support, monomial j (φ (r.coeff j)) = 0 := by
    refine eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective
      (Nat.cast_injective (R := k))).mono ?_)
    rintro _ ⟨m, rfl⟩
    change eval (m : k) _ = 0
    rw [eval_finsetSum, ← map_zero φ, ← h' m, eval_eq_sum, sum_def, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval_monomial, show (m : B) ^ j = algebraMap k B (m ^ j) by simp, mul_comm,
      ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_comm]
  have h1 := congrArg (fun s : k[X] ↦ s.coeff i) h0
  simpa [finsetSum_coeff, coeff_monomial, hi] using h1

end Values

variable {k : Type*} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H}
  {B : Type u'} [CommRing B] [Algebra k B]

/-- High convolution powers of a form that vanishes at `1` vanish at a homogeneous function. -/
theorem IsPositiveGrading.convPow_eq_zero (hA : IsPositiveGrading deg 𝒜)
    {f : WithConv (H →ₗ[k] B)} (hf : f.ofConv 1 = 0) (n : ℕ) {x : X} (hx : deg x < n) {a : H}
    (ha : a ∈ 𝒜 x) : (f ^ n).ofConv a = 0 := by
  induction n generalizing x a with
  | zero =>
    have h0 : x ≠ 0 := by rintro rfl; simp at hx
    rw [hA.eq_bot x h0 (by simpa using hx.le), Submodule.mem_bot] at ha
    rw [ha, map_zero]
  | succ n ih =>
    rw [pow_succ']
    change LinearMap.mul' k B (TensorProduct.map f.ofConv (f ^ n).ofConv (Coalgebra.comul a)) = 0
    have h := hA.comul_mem x a ha
    generalize Coalgebra.comul (R := k) a = t at h
    induction h using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨y, z, rfl, b, hb, c, hc, rfl⟩ := ht
      rw [TensorProduct.map_tmul, LinearMap.mul'_apply]
      by_cases hy : y = 0
      · subst hy
        obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (hA.zero_le hb)
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hf, smul_zero, zero_mul]
      by_cases hy' : deg y ≤ 0
      · rw [hA.eq_bot y hy hy', Submodule.mem_bot] at hb
        rw [hb, map_zero, zero_mul]
      · rw [ih (by rw [map_add] at hx; push_cast at hx; omega) hc, mul_zero]
    | zero => simp
    | add s t _ _ hs ht => rw [map_add, map_add, hs, ht, add_zero]
    | smul c s _ hs => rw [map_smul, map_smul, hs, smul_zero]

variable [CharZero k] [DecidableEq X] [GradedAlgebra 𝒜]

/-- The values of the powers of a point at a function are those of a polynomial. -/
theorem IsPositiveGrading.exists_eval_eq (hA : IsPositiveGrading deg 𝒜) (g : Points k H B)
    (a : H) : ∃ p : B[X], ∀ m : ℕ, p.eval (m : B) = pointHom (g ^ m) a := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => exact ⟨0, fun m ↦ by simp⟩
  | add a b ha hb =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    exact ⟨p + q, fun m ↦ by rw [eval_add, hp, hq, map_add]⟩
  | @homogeneous x a =>
    let f : WithConv (H →ₗ[k] B) := g.toConvForm - 1
    have hf : f.ofConv 1 = 0 := by
      change g.toAlgHom 1 - (1 : Points k H B).toAlgHom 1 = 0
      rw [map_one, map_one, sub_self]
    let N := (deg x).toNat + 1
    refine ⟨∑ j ∈ Finset.range N, ((j.factorial : k)⁻¹ • (f ^ j).ofConv a) •
      descPochhammer B j, fun m ↦ ?_⟩
    have hpow : (g ^ m).toConvForm = ∑ j ∈ Finset.range (m + 1), m.choose j • f ^ j := by
      have h (m : ℕ) : (g ^ m).toConvForm = g.toConvForm ^ m := by
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ, pow_succ, Points.toConvForm_mul, ih]
      rw [h, show g.toConvForm = f + 1 from (sub_add_cancel _ _).symm,
        (Commute.one_right f).add_pow]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, nsmul_eq_mul']
    have hj (j : ℕ) (hj : N ≤ j) : (f ^ j).ofConv a = 0 :=
      hA.convPow_eq_zero hf j (by omega) a.2
    change _ = (g ^ m).toConvForm.ofConv a
    rw [hpow, ofConv_sum, LinearMap.sum_apply, eval_finsetSum]
    have h₁ : ∑ j ∈ Finset.range N, m.choose j • (f ^ j).ofConv a =
        ∑ j ∈ Finset.range (max N (m + 1)), m.choose j • (f ^ j).ofConv a :=
      Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hj' ↦ by
        rw [hj j (not_lt.1 fun h ↦ hj' (Finset.mem_range.2 h)), smul_zero]
    have h₂ : ∑ j ∈ Finset.range (m + 1), m.choose j • (f ^ j).ofConv a =
        ∑ j ∈ Finset.range (max N (m + 1)), m.choose j • (f ^ j).ofConv a :=
      Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun j _ hj' ↦ by
        rw [Nat.choose_eq_zero_of_lt (not_le.1 fun h ↦ hj' (Finset.mem_range.2
          (Nat.lt_succ_of_le h))), zero_smul]
    refine Eq.trans ?_ (h₁.trans h₂.symm)
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj0 : (j.factorial : k) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    rw [eval_smul, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, smul_eq_mul, smul_mul_assoc, mul_left_comm, ← smul_mul_assoc,
      show (j.factorial : k)⁻¹ • (j.factorial : B) = 1 by
        rw [← map_natCast (algebraMap k B), Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hj0,
          map_one], one_mul, mul_comm, ← nsmul_eq_mul]

/-- The value of a polynomial at a natural number. -/
def evalNat (k B : Type*) [CommSemiring k] [CommSemiring B] [Algebra k B] (m : ℕ) :
    B[X] →ₐ[k] B :=
  (aeval (m : B)).restrictScalars k

omit [CharZero k] in
/-- `evalNat` is evaluation. -/
theorem evalNat_apply (m : ℕ) (p : B[X]) : evalNat k B m p = p.eval (m : B) :=
  congrFun (coe_aeval_eq_eval (m : B)) p

/-- Points with values in polynomials are determined by their values at the natural numbers. -/
theorem points_ext_evalNat {H : Type*} [CommRing H] [HopfAlgebra k H] {γ γ' : Points k H B[X]}
    (h : ∀ m, pointsMap k H (evalNat k B m) γ = pointsMap k H (evalNat k B m) γ') : γ = γ' :=
  Points.toAlgHom_injective (AlgHom.ext fun a ↦ eq_of_forall_eval_natCast k fun m ↦ by
    rw [← evalNat_apply (k := k), ← evalNat_apply (k := k)]
    exact congrArg (fun g : Points k H B ↦ g.toAlgHom a) (h m))

/-- The one-parameter subgroup through a point of a unipotent group exists. -/
theorem IsPositiveGrading.exists_flow (hA : IsPositiveGrading deg 𝒜) (g : Points k H B) :
    ∃ γ : Points k H B[X], ∀ m, pointsMap k H (evalNat k B m) γ = g ^ m := by
  let Θ : B[X] →ₐ[k] ℕ → B := AlgHom.pi (evalNat k B)
  let Ψ : H →ₐ[k] ℕ → B := AlgHom.pi fun m ↦ pointHom (g ^ m)
  have hΘ : Function.Injective Θ := fun p q h ↦
    eq_of_forall_eval_natCast k fun m ↦ by simpa [Θ, evalNat_apply] using congrFun h m
  have hΨ (a : H) : Ψ a ∈ Θ.range := by
    obtain ⟨p, hp⟩ := hA.exists_eval_eq g a
    exact ⟨p, funext fun m ↦ (evalNat_apply (k := k) m p).trans (hp m)⟩
  let e := AlgEquiv.ofInjective Θ hΘ
  refine ⟨Points.ofAlgHom k H (e.symm.toAlgHom.comp (Ψ.codRestrict Θ.range hΨ)), fun m ↦ ?_⟩
  refine Points.toAlgHom_injective (AlgHom.ext fun a ↦ ?_)
  change Θ (e.symm (Ψ.codRestrict Θ.range hΨ a)) m = Ψ a m
  exact congrFun (congrArg Subtype.val (e.apply_symm_apply (Ψ.codRestrict Θ.range hΨ a))) m

end PositiveGradedBialgebra
