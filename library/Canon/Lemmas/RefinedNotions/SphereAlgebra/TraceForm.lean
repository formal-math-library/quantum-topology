/-
A commutative Frobenius algebra whose handle element has natural numbers as moments is semisimple.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Positive moments of the handle element

The handle element of a commutative Frobenius algebra is the product of its Casimir element.  Its
moments are the values of the counit on its powers.  In characteristic zero the handle element is
invertible when the moments are sums of symmetric arrays of natural numbers of rank one.

## Main results

* `RefinedNotions.SphereAlgebra.exists_regular_of_positive`: the positive form of the moments.
* `RefinedNotions.SphereAlgebra.isUnit_of_moments`: invertibility from the moments.
* `RefinedNotions.SphereAlgebra.isUnit_of_idempotents`: moments from a second, semisimple product.
-/

open Polynomial TensorProduct

noncomputable section

universe u

namespace RefinedNotions

namespace SphereAlgebra

/-- **A positive form of finite rank on `ℚ[X]` for which multiplication by `X` is symmetric has
`X` regular modulo its kernel.** -/
theorem exists_regular_of_positive {ι : Type*} [Fintype ι] (L : ℚ[X] →ₗ[ℚ] ℚ) (w : ι → ℚ)
    (hw : ∀ i, 0 ≤ w i) (φ : ι → ℚ[X] →ₗ[ℚ] ℚ)
    (h : ∀ p q, L (p * q) = ∑ i, w i * (φ i p * φ i q)) :
    ∃ q : ℚ[X], ∀ p, L (X * (1 - X * q) * p) = 0 := by
  let I : Ideal ℚ[X] :=
    { carrier := {p | ∀ q, L (p * q) = 0}
      add_mem' := fun {a b} ha hb q => by rw [add_mul, map_add, ha, hb, add_zero]
      zero_mem' := fun q => by rw [zero_mul, map_zero]
      smul_mem' := fun c p hp q => by
        rw [smul_eq_mul, mul_comm c p, mul_assoc]
        exact hp _ }
  have hI : ∀ {p}, p ∈ I ↔ ∀ q, L (p * q) = 0 := Iff.rfl
  have hφ : ∀ p, (∀ i, w i * φ i p = 0) → p ∈ I := fun p hp q => by
    rw [h]
    exact Finset.sum_eq_zero fun i _ => by rw [← mul_assoc, hp, zero_mul]
  have hrad : I.IsRadical := by
    refine (Ideal.isRadical_iff_pow_one_lt 2 (by norm_num)).2 fun p hp => hφ p fun i => ?_
    have h1 := hI.1 hp 1
    rw [mul_one, sq, h, Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hw i) (mul_self_nonneg _)] at h1
    rcases mul_eq_zero.1 (h1 i (Finset.mem_univ i)) with h2 | h2
    · rw [h2, zero_mul]
    · rw [mul_self_eq_zero.1 h2, mul_zero]
  let Φ : ℚ[X] →ₗ[ℚ] (ι → ℚ) := LinearMap.pi fun i => w i • φ i
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := ℚ) (M := ι → ℚ)
    ⟨fun j => OrderDual.toDual (LinearMap.range (Φ ∘ₗ LinearMap.mulLeft ℚ ((X : ℚ[X]) ^ j))),
      fun i j hij => by
        rintro _ ⟨p, rfl⟩
        refine ⟨X ^ (j - i) * p, ?_⟩
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          LinearMap.mulLeft_apply, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hij]⟩
  have hmem : Φ (X ^ n) ∈ LinearMap.range (Φ ∘ₗ LinearMap.mulLeft ℚ ((X : ℚ[X]) ^ (n + 1))) := by
    have e : LinearMap.range (Φ ∘ₗ LinearMap.mulLeft ℚ ((X : ℚ[X]) ^ n)) =
        LinearMap.range (Φ ∘ₗ LinearMap.mulLeft ℚ ((X : ℚ[X]) ^ (n + 1))) := hn (n + 1) n.le_succ
    rw [← e]
    exact ⟨1, by simp⟩
  obtain ⟨q, hq⟩ := hmem
  refine ⟨q, hI.1 (hrad ⟨n + 1, ?_⟩)⟩
  have h1 : X ^ n * (1 - X * q) ∈ I := hφ _ fun i => by
    have h2 : Φ (X ^ n * (1 - X * q)) = 0 := by
      rw [show X ^ n * (1 - X * q) = X ^ n - X ^ (n + 1) * q by ring, map_sub, sub_eq_zero]
      exact hq.symm
    exact congrFun h2 i
  rw [mul_pow, show X ^ (n + 1) * (1 - X * q) ^ (n + 1) =
    (X * (1 - X * q) ^ n) * (X ^ n * (1 - X * q)) by ring]
  exact I.mul_mem_left _ h1

section Frobenius

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] [Module.Finite k R]

/-- **The trace of a multiplication in a Frobenius algebra** is the counit of the product with the
handle element. -/
theorem trace_mulLeft {c : R ⊗[k] R} (hc : ∀ a : R, (a ⊗ₜ[k] 1) * c = (1 ⊗ₜ[k] a) * c)
    {ε : R →ₗ[k] k} (hε : TensorProduct.lid k R (ε.rTensor R c) = 1) (x : R) :
    LinearMap.trace k R (LinearMap.mulLeft k x) =
      ε (Algebra.TensorProduct.lmul' k c * x) := by
  let G : R ⊗[k] R →ₗ[k] Module.End k R := TensorProduct.lift (LinearMap.mk₂ k
    (fun u v => (ε ∘ₗ LinearMap.mulLeft k u).smulRight (x * v))
    (fun u u' v => by ext a; simp [add_mul, add_smul])
    (fun r u v => by ext a; simp [mul_smul])
    (fun u v v' => by ext a; simp [mul_add])
    (fun r u v => by ext a; simp [smul_comm r]))
  have h1 : ∀ t, LinearMap.trace k R (G t) = ε (Algebra.TensorProduct.lmul' k t * x) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.trace_smulRight,
        Algebra.TensorProduct.lmul'_apply_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        mul_assoc, mul_comm x v]
    | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, add_mul, map_add]
  have h2 : ∀ t a, G t a = x * TensorProduct.lid k R (ε.rTensor R ((a ⊗ₜ[k] 1) * t)) :=
      fun t a => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [G, mul_comm a u]
    | add t t' ht ht' =>
      rw [map_add, LinearMap.add_apply, ht, ht', mul_add, map_add, map_add, mul_add]
  have h3 : ∀ t (a : R), TensorProduct.lid k R (ε.rTensor R ((1 ⊗ₜ[k] a) * t)) =
      a * TensorProduct.lid k R (ε.rTensor R t) := fun t a => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp
    | add t t' ht ht' => rw [mul_add, map_add, map_add, ht, ht', map_add, map_add, mul_add]
  rw [← h1]
  congr 1
  ext a
  rw [h2, hc, h3, hε, mul_one, LinearMap.mulLeft_apply]

/-- An element all of whose products with a finite subalgebra containing it have trace zero is
nilpotent. -/
theorem isNilpotent_of_trace_eq_zero [CharZero k] (B : Subalgebra k R) {y : R} (hy : y ∈ B)
    (h : ∀ b ∈ B, LinearMap.trace k R (LinearMap.mulLeft k (y * b)) = 0) : IsNilpotent y := by
  have : IsArtinian B B := isArtinian_of_tower k inferInstance
  obtain ⟨n, ⟨z, hz⟩, hn⟩ := IsArtinian.exists_pow_succ_smul_dvd (⟨y, hy⟩ : B) (1 : B)
  have hn : y ^ (n + 1) * z = y ^ n := by simpa using congrArg Subtype.val hn
  set g := y * z with hg
  have h1 : ∀ m, y ^ n * g ^ m = y ^ n := fun m => by
    induction m with
    | zero => rw [pow_zero, mul_one]
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, hg, ← mul_assoc, ← pow_succ, hn]
  have h2 : ∀ m, g ^ (n + 1) * g ^ m = g ^ (n + 1) := fun m => by
    nth_rw 1 3 [hg]
    rw [mul_pow, pow_succ y, mul_right_comm _ _ (g ^ m), mul_right_comm _ _ (g ^ m), h1]
  have h3 : LinearMap.mulLeft k (g ^ (n + 1)) = 0 := by
    refine LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (LinearMap.ext fun a => ?_) ?_
    · show g ^ (n + 1) * (g ^ (n + 1) * a) = g ^ (n + 1) * a
      rw [← mul_assoc, h2]
    · rw [pow_succ', hg, mul_assoc]
      exact h _ (B.mul_mem hz (B.pow_mem (B.mul_mem hy hz) n))
  refine ⟨n, ?_⟩
  have h4 := LinearMap.congr_fun h3 1
  rw [LinearMap.mulLeft_apply, mul_one, LinearMap.zero_apply] at h4
  rw [← h1 (n + 1), h4, mul_zero]

/-- **A handle element with positive moments is invertible**: its moments are sums of symmetric
arrays of natural numbers of rank one. -/
theorem isUnit_of_moments [CharZero k] {c : R ⊗[k] R}
    (hc : ∀ a : R, (a ⊗ₜ[k] 1) * c = (1 ⊗ₜ[k] a) * c) {ε : R →ₗ[k] k}
    (hε : TensorProduct.lid k R (ε.rTensor R c) = 1) {ι : Type*} [Fintype ι] (n : ι → ℕ → ℕ → ℕ)
    (hsum : ∀ a b, ε (Algebra.TensorProduct.lmul' k c ^ (a + b)) = ∑ i, (n i a b : k))
    (hsymm : ∀ i a b, n i a b = n i b a)
    (hrank : ∀ i a b a' b', n i a b * n i a' b' = n i a b' * n i a' b) :
    IsUnit (Algebra.TensorProduct.lmul' k c) := by
  set h := Algebra.TensorProduct.lmul' k c
  have hwf : ∀ i, ∃ (w : ℚ) (f : ℕ → ℚ), 0 ≤ w ∧ ∀ a b, (n i a b : ℚ) = w * (f a * f b) := by
    intro i
    by_cases H : ∃ a, n i a a ≠ 0
    · obtain ⟨d, hd⟩ := H
      have hd : (n i d d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hd
      refine ⟨(n i d d : ℚ)⁻¹, fun a => n i a d, by positivity, fun a b => ?_⟩
      have h1 : (n i a b * n i d d : ℚ) = n i a d * n i b d := by
        exact_mod_cast (hrank i a b d d).trans (congrArg (n i a d * ·) (hsymm i d b))
      rw [eq_inv_mul_iff_mul_eq₀ hd, mul_comm, h1]
    · push Not at H
      refine ⟨0, 0, le_rfl, fun a b => ?_⟩
      have h1 := hrank i a b b a
      rw [H, zero_mul, hsymm i b a, mul_self_eq_zero] at h1
      rw [h1, Nat.cast_zero, zero_mul]
  choose w f hw hf using hwf
  let M : ℕ → ℕ := fun m => ∑ i, n i m 0
  have hM : ∀ m, ε (h ^ m) = (M m : k) := fun m => by
    rw [← add_zero m, hsum, add_zero]
    exact (Nat.cast_sum _ _).symm
  have hMn : ∀ a b, M (a + b) = ∑ i, n i a b := fun a b => by
    have h1 := (hM (a + b)).symm.trans (hsum a b)
    exact_mod_cast h1
  let L : (ℕ → ℚ) → ℚ[X] →ₗ[ℚ] ℚ := fun g => (Polynomial.basisMonomials ℚ).constr ℚ g
  have hL : ∀ g m r, L g (monomial m r) = r * g m := fun g m r => by
    have h1 : L g (monomial m 1) = g m := by
      have := (Polynomial.basisMonomials ℚ).constr_basis ℚ g m
      rwa [Polynomial.coe_basisMonomials] at this
    rw [← mul_one r, ← smul_eq_mul r 1, ← smul_monomial, map_smul, h1, smul_eq_mul, smul_eq_mul,
      mul_one]
  let ev : ℚ[X] →+* R := (aeval h).toRingHom.comp (mapRingHom (algebraMap ℚ k))
  have hev : ∀ p, ε (ev p) = (L (fun m => M m) p : k) := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Rat.cast_add]
    | monomial m r =>
      have h1 : ev (monomial m r) = (r : k) • h ^ m := by
        simp [ev, aeval_monomial, Algebra.smul_def]
      rw [h1, map_smul, hM, hL, smul_eq_mul]
      push_cast
      ring
  obtain ⟨q, hq⟩ := exists_regular_of_positive (L fun m => M m) w hw (fun i => L (f i))
    fun p q => by
      induction p using Polynomial.induction_on' with
      | add p p' hp hp' =>
        rw [add_mul, map_add, hp, hp', ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [map_add]; ring
      | monomial a r =>
        induction q using Polynomial.induction_on' with
        | add q q' hq hq' =>
          rw [mul_add, map_add, hq, hq', ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [map_add]; ring
        | monomial b s =>
          rw [monomial_mul_monomial, hL, hMn, Nat.cast_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hL, hL, hf]; ring
  have hX : ev X = h := by simp [ev]
  have hB : ∀ p, ev p ∈ Algebra.adjoin k {h} := fun p => aeval_mem_adjoin_singleton k h
  have hy : IsNilpotent (1 - h * ev q) := by
    refine isNilpotent_of_trace_eq_zero (Algebra.adjoin k {h}) ?_ fun b hb => ?_
    · have h1 := hB (1 - X * q)
      rwa [map_sub, map_one, map_mul, hX] at h1
    · rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
      obtain ⟨s, rfl⟩ := hb
      rw [trace_mulLeft hc hε]
      show ε (h * ((1 - h * ev q) * aeval h s)) = 0
      induction s using Polynomial.induction_on' with
      | add s s' hs hs' => rw [map_add, mul_add, mul_add, map_add, hs, hs', add_zero]
      | monomial m r =>
        have h1 : h * ((1 - h * ev q) * aeval h (monomial m r)) =
            r • ev (X * (1 - X * q) * X ^ m) := by
          simp only [map_mul, map_sub, map_one, map_pow, hX, aeval_monomial, Algebra.smul_def]
          ring
        rw [h1, map_smul, hev, hq, Rat.cast_zero, smul_zero]
  have hu := hy.isUnit_one_sub
  rw [sub_sub_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

/-- A finite reduced commutative algebra over an algebraically closed field has a finite family of
idempotents with sum one on each of which it acts by scalars. -/
theorem exists_idempotents (k : Type*) {S : Type u} [Field k] [IsAlgClosed k] [CommRing S]
    [Algebra k S] [Module.Finite k S] [IsReduced S] :
    ∃ (ι : Type u) (_ : Fintype ι) (e : ι → S), (∀ i, IsIdempotentElem (e i)) ∧ ∑ i, e i = 1 ∧
      ∀ i x, ∃ r : k, e i * x = r • e i := by
  classical
  have : IsArtinianRing S := isArtinian_of_tower k inferInstance
  let _ : Fintype (MaximalSpectrum S) := Fintype.ofFinite _
  let E := IsArtinianRing.equivPi S
  have hE : ∀ (i : MaximalSpectrum S) (x : S), E.symm (Pi.single i 1) * x =
      E.symm (Pi.single i (Ideal.Quotient.mk i.asIdeal x)) := fun i x => by
    refine E.injective ?_
    rw [map_mul, E.apply_symm_apply, E.apply_symm_apply]
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same, one_mul]
      rfl
    · rw [Pi.mul_apply, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, zero_mul]
  refine ⟨MaximalSpectrum S, inferInstance, fun i => E.symm (Pi.single i 1), fun i => ?_, ?_,
    fun i x => ?_⟩
  · refine E.injective ?_
    rw [map_mul, E.apply_symm_apply, ← Pi.single_mul, one_mul]
  · refine E.injective ?_
    rw [map_sum, map_one]
    simp only [E.apply_symm_apply]
    exact Finset.univ_sum_single _
  · have : IsDomain (S ⧸ i.asIdeal) := Ideal.Quotient.isDomain _
    obtain ⟨r, hr⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := k) (K := S ⧸ i.asIdeal)).2 (Ideal.Quotient.mk i.asIdeal x)
    refine ⟨r, ?_⟩
    rw [hE, ← hr, Algebra.smul_def, mul_comm, hE]
    rfl

/-- **A handle element is invertible when the idempotents of a second product have natural numbers
as moments.** -/
theorem isUnit_of_idempotents [CharZero k] [IsAlgClosed k] {c : R ⊗[k] R}
    (hc : ∀ a : R, (a ⊗ₜ[k] 1) * c = (1 ⊗ₜ[k] a) * c) {ε : R →ₗ[k] k}
    (hε : TensorProduct.lid k R (ε.rTensor R c) = 1) {S : Type*} [CommRing S] [Algebra k S]
    [IsReduced S] (ψ : R ≃ₗ[k] S)
    (hn : ∀ s : S, IsIdempotentElem s → ∀ a b : ℕ, ∃ n : ℕ,
      ε (Algebra.TensorProduct.lmul' k c ^ b *
        ψ.symm (s * ψ (Algebra.TensorProduct.lmul' k c ^ a))) = n)
    (hs : ∀ (s : S) (a b : ℕ),
      ε (Algebra.TensorProduct.lmul' k c ^ b *
        ψ.symm (s * ψ (Algebra.TensorProduct.lmul' k c ^ a))) =
      ε (Algebra.TensorProduct.lmul' k c ^ a *
        ψ.symm (s * ψ (Algebra.TensorProduct.lmul' k c ^ b)))) :
    IsUnit (Algebra.TensorProduct.lmul' k c) := by
  set h := Algebra.TensorProduct.lmul' k c
  have : Module.Finite k S := Module.Finite.equiv ψ
  obtain ⟨ι, _, e, he, he1, hex⟩ := exists_idempotents k (S := S)
  choose n hn using fun i => hn (e i) (he i)
  choose r hr using fun i a => hex i (ψ (h ^ a))
  have hnr : ∀ i a b, (n i a b : k) = r i a * ε (h ^ b * ψ.symm (e i)) := fun i a b => by
    rw [← hn, hr, map_smul, mul_smul_comm, map_smul, smul_eq_mul]
  refine isUnit_of_moments hc hε n (fun a b => ?_) (fun i a b => ?_) fun i a b a' b' => ?_
  · calc ε (h ^ (a + b)) = ε (h ^ b * ψ.symm ((∑ i, e i) * ψ (h ^ a))) := by
          rw [he1, one_mul, ψ.symm_apply_apply, pow_add, mul_comm]
      _ = ∑ i, (n i a b : k) := by
          rw [Finset.sum_mul, map_sum, Finset.mul_sum, map_sum]
          exact Finset.sum_congr rfl fun i _ => hn i a b
  · have h1 := (hn i a b).symm.trans ((hs (e i) a b).trans (hn i b a))
    exact_mod_cast h1
  · have h1 : (n i a b : k) * n i a' b' = n i a b' * n i a' b := by
      rw [hnr, hnr, hnr, hnr]
      ring
    exact_mod_cast h1

end Frobenius

end SphereAlgebra

end RefinedNotions
