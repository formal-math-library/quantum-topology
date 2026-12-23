/-
The functions vanishing at the generic point near a place, up to an `l`-th power.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch
import Canon.Lemmas.StatementNotions.EtaleCohomology.CurveClassGroup.Expansion
import Mathlib.RingTheory.Nakayama

/-!
# Generators for the functions that vanish at the generic point

Let `t` be a uniformiser at a place `x` and `l` invertible.  The `l`-th root of `1 - X / t` patches
two power series whose `l`-th powers have a simple pole at `x`, vanish at the generic point near `x`
and have no other common zero away from one further place.  By Nakayama's lemma they generate the
functions that vanish at the generic point.

## Main results

* `CurveField.Divisible.exists_generators`
-/

open AlgebraicSet CurveField PowerSeries

namespace StatementNotions.CurveField.Divisible

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Powers of a power series with coefficients of bounded order. -/
theorem pow_mem_series {Q : Place k K} {m : ℤ} {p : K⟦X⟧} (hp : p ∈ series (ordGE Q m)) (i : ℕ) :
    p ^ i ∈ series (ordGE Q (i * m)) := by
  induction i with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← map_one C]
    exact C_mem_series (Or.inr (ord_one Q).ge)
  | succ i ih =>
    rw [pow_succ]
    refine mul_mem_series (fun a ha b hb => ?_) ih hp
    have h := mul_mem_ordGE ha hb
    rwa [← add_one_mul, ← Nat.cast_succ] at h

/-- A multiple of the variable has coefficients in a subspace exactly when the quotient has. -/
theorem X_mul_mem_series {M : Submodule k K} {p : K⟦X⟧} : X * p ∈ series M ↔ p ∈ series M := by
  refine ⟨fun h n => coeff_succ_X_mul n p ▸ h (n + 1), fun h n => ?_⟩
  cases n with
  | zero =>
    rw [coeff_zero_X_mul]
    exact zero_mem M
  | succ n =>
    rw [coeff_succ_X_mul]
    exact h n

/-- The variable is not a zero divisor modulo the series vanishing at the generic point. -/
theorem mem_nearIdeal_of_X_mul_mem {x : Place k K} {t : K} (ht : t ≠ 0) {p : K⟦X⟧}
    (h : X * p ∈ nearIdeal x t) : p ∈ nearIdeal x t := by
  obtain ⟨q, hq, hqp⟩ := h
  rw [LinearMap.mulLeft_apply] at hqp
  have h1 := congrArg constantCoeff hqp
  rw [map_mul, map_sub, constantCoeff_C, constantCoeff_X, sub_zero, map_mul, constantCoeff_X,
    zero_mul, mul_eq_zero, or_iff_right ht] at h1
  obtain ⟨r, rfl⟩ := X_dvd_iff.2 h1
  refine ⟨r, X_mul_mem_series.1 hq, mul_left_cancel₀ (X_ne_zero (R := K)) ?_⟩
  rw [LinearMap.mulLeft_apply, ← hqp]
  ring

/-- The series vanishing at the generic point have regular coefficients. -/
theorem nearIdeal_le {x : Place k K} {t : K} (ht : t ∈ x.ring) :
    nearIdeal x t ≤ series (regular x) := by
  rintro _ ⟨q, hq, rfl⟩
  rw [LinearMap.mulLeft_apply, sub_mul]
  exact sub_mem (mul_mem_series (fun _ ha _ hb => mul_mem (S := ValuationSubring K) ha hb)
    (C_mem_series (M := regular x) ht) hq) (X_mul_mem_series.2 hq)

/-- **Patched functions.**  There are two power series, one reducing to `1` and one to `φ`, whose
products of degree `l` have at most a simple pole at `x` and vanish at the generic point near it. -/
theorem exists_patched {x P : Place k K} (hxP : x ≠ P) {t : K} (ht : ord x t = 1) {l : ℕ}
    (hl : (l : k) ≠ 0) {n : ℤ} (hn : 0 ≤ n) {φ : K}
    (hφ : φ ∈ H0 (divisorLattice (Finsupp.single P n)))
    (hU : ∀ c : K, ∃ u : K, c - u ∈ x.ring ∧
      ∀ Q, Q ≠ x → u ∈ divisorLattice (Finsupp.single P n) Q) :
    ∃ a b : K⟦X⟧, constantCoeff a = 1 ∧ constantCoeff b = φ ∧ ∀ i j : ℕ, i + j = l →
      a ^ i * b ^ j ∈ series (H0 (divisorLattice (Finsupp.single P (l * n) + Finsupp.single x 1))) ∧
      C t * (a ^ i * b ^ j) ∈ nearIdeal x t := by
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht
  have htx : t ∈ x.ring := mem_ring_of_ord_nonneg x (by omega)
  have hlK : (l : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K)]
    exact (_root_.map_ne_zero _).2 hl
  obtain ⟨w, hw, hw1⟩ := exists_pow_eq hlK (p := 1 - C t⁻¹ * X) (by simp)
  let U : Submodule k K := ⨅ Q : {Q : Place k K // Q ≠ x}, divisorLattice (Finsupp.single P n) Q
  have hUB : ∀ c, ∃ u ∈ U, c - u ∈ regular x := fun c => by
    obtain ⟨u, h1, h2⟩ := hU c
    exact ⟨u, (Submodule.mem_iInf _).2 fun Q => h2 Q Q.2, h1⟩
  have hH0 : ∀ f ∈ H0 (divisorLattice (Finsupp.single P n)), f ∈ U ∧ f ∈ regular x := fun f hf => by
    refine ⟨(Submodule.mem_iInf _).2 fun Q => mem_H0.1 hf Q, ?_⟩
    have h := mem_H0.1 hf x
    rwa [divisorLattice, Finsupp.single_eq_of_ne hxP, neg_zero, ordGE_zero] at h
  have h1 : (1 : K) ∈ H0 (divisorLattice (Finsupp.single P n)) := mem_H0.2 fun Q => Or.inr (by
    rw [ord_one, neg_nonpos]
    exact Finsupp.single_nonneg.2 hn Q)
  obtain ⟨b₁, hb₁, ha₁, hb₁0⟩ := exists_patch hUB hw1 (hH0 1 h1).1 (hH0 1 h1).2
  obtain ⟨b₂, hb₂, ha₂, hb₂0⟩ := exists_patch hUB hw1 (hH0 φ hφ).1 (hH0 φ hφ).2
  refine ⟨w * b₁, w * b₂, by rw [map_mul, hw1, hb₁0, one_mul], by rw [map_mul, hw1, hb₂0, one_mul],
    fun i j hij => ?_⟩
  have hreg : ∀ {p : K⟦X⟧}, p ∈ series (regular x) → ∀ m, p ^ m ∈ series (regular x) :=
    fun {p} hp m => by
      rw [← ordGE_zero] at hp ⊢
      simpa using pow_mem_series hp m
  have hβ : b₁ ^ i * b₂ ^ j ∈ series (regular x) :=
    mul_mem_series (fun _ ha _ hb => mul_mem (S := ValuationSubring K) ha hb) (hreg hb₁ i)
      (hreg hb₂ j)
  have h2 : C t * ((w * b₁) ^ i * (w * b₂) ^ j) = (C t - X) * (b₁ ^ i * b₂ ^ j) := by
    have h3 : C t * w ^ l = C t - X := by
      rw [hw, mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ht0, map_one, one_mul]
    rw [← h3, ← hij]
    ring
  have h3 : C t * ((w * b₁) ^ i * (w * b₂) ^ j) ∈ nearIdeal x t := ⟨_, hβ, h2.symm⟩
  refine ⟨fun m => mem_H0.2 fun Q => ?_, h3⟩
  rcases eq_or_ne Q x with rfl | hQ
  · have h4 : (w * b₁) ^ i * (w * b₂) ^ j = C t⁻¹ * (C t * ((w * b₁) ^ i * (w * b₂) ^ j)) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ht0, map_one, one_mul]
    have h5 := mul_mem_series (P := ordGE Q (-1)) (fun a ha b hb => by
      rw [← ordGE_zero] at hb
      simpa using mul_mem_ordGE ha hb) (C_mem_series (M := ordGE Q (-1)) (a := t⁻¹)
        (Or.inr (by rw [ord_inv, ht]))) (nearIdeal_le htx h3)
    rw [← h4] at h5
    rw [divisorLattice, Finsupp.add_apply, Finsupp.single_eq_of_ne hxP, Finsupp.single_eq_same,
      zero_add]
    exact h5 m
  · have h4 : ∀ {p : K⟦X⟧}, p ∈ series U → p ∈ series (ordGE Q (-Finsupp.single P n Q)) :=
      fun hp m => (Submodule.mem_iInf _).1 (hp m) ⟨Q, hQ⟩
    have h5 := mul_mem_series (fun a ha b hb => mul_mem_ordGE ha hb) (pow_mem_series (h4 ha₁) i)
      (pow_mem_series (h4 ha₂) j)
    rw [← add_mul, ← Nat.cast_add, hij] at h5
    rw [divisorLattice, Finsupp.add_apply, Finsupp.single_eq_of_ne hQ, add_zero]
    convert h5 m using 2
    rcases eq_or_ne Q P with rfl | hQP
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_same, mul_neg]
    · rw [Finsupp.single_eq_of_ne hQP, Finsupp.single_eq_of_ne hQP, neg_zero, mul_zero]

variable [IsAlgClosed k] [IsCurveField k K]

/-- A finite-dimensional space of sections has finitely many generators. -/
theorem exists_span_range_eq_H0 (D : Place k K →₀ ℤ) :
    ∃ (m : ℕ) (b : Fin m → K), Submodule.span k (Set.range b) = H0 (divisorLattice D) :=
  Submodule.fg_iff_exists_fin_generating_family.1
    (Module.Finite.iff_fg.1 (isLatticeFamily_divisorLattice D).isFiniteFamily.1)

/-- **Generators** for the functions that vanish at the generic point near `x`. -/
theorem inf_nearIdeal_eq_span {x P : Place k K} (hxP : x ≠ P) {t : K} (ht : ord x t = 1) {m N : ℤ}
    {φ : K} {f g : K⟦X⟧} (hf : constantCoeff f = 1) (hg : constantCoeff g = φ)
    (hfW : f ∈ series (H0 (divisorLattice (Finsupp.single P m + Finsupp.single x 1))))
    (hgW : g ∈ series (H0 (divisorLattice (Finsupp.single P m + Finsupp.single x 1))))
    (hft : C t * f ∈ nearIdeal x t) (hgt : C t * g ∈ nearIdeal x t)
    (hV : ∀ h ∈ H0 (divisorLattice (Finsupp.single P (N + m) - Finsupp.single x 1)),
      ∃ r ∈ H0 (divisorLattice (Finsupp.single P N - Finsupp.single x 1)),
        ∃ r' ∈ H0 (divisorLattice (Finsupp.single P N - Finsupp.single x 1)), h = r + r' * φ) :
    series (H0 (divisorLattice (Finsupp.single P (N + m)))) ⊓ nearIdeal x t =
      Submodule.span k⟦X⟧ {p | ∃ r ∈ H0 (divisorLattice (Finsupp.single P N - Finsupp.single x 1)),
        p = C r * f ∨ p = C r * g} := by
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht
  set L := H0 (divisorLattice (Finsupp.single P (N + m)))
  set V := H0 (divisorLattice (Finsupp.single P N - Finsupp.single x 1))
  set S : Set K⟦X⟧ := {p | ∃ r ∈ V, p = C r * f ∨ p = C r * g}
  have hx : ∀ a : ℤ, Finsupp.single P a x = 0 := fun a => Finsupp.single_eq_of_ne hxP
  -- the generators vanish
  have h1 : ∀ r ∈ V, ∀ h : K⟦X⟧,
      h ∈ series (H0 (divisorLattice (Finsupp.single P m + Finsupp.single x 1))) →
      C t * h ∈ nearIdeal x t → C r * h ∈ series L ⊓ nearIdeal x t := fun r hr h hW hh => by
    refine ⟨mul_mem_series (fun a ha b hb => mem_H0.2 fun Q => ?_) (C_mem_series hr) hW, ?_⟩
    · have h2 := mul_mem_ordGE (mem_H0.1 ha Q) (mem_H0.1 hb Q)
      rwa [← neg_add, ← Finsupp.add_apply, sub_add_add_cancel, ← Finsupp.single_add] at h2
    · have h2 : C r * h = C (r * t⁻¹) * (C t * h) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel_right₀ ht0]
      rw [h2]
      refine mul_mem_nearIdeal (C_mem_series ?_) hh
      have h3 := mul_mem_ordGE (mem_H0.1 hr x) (Or.inr (by rw [ord_inv, ht]) : t⁻¹ ∈ ordGE x (-1))
      rwa [Finsupp.sub_apply, hx, Finsupp.single_eq_same, zero_sub, neg_neg, add_neg_cancel,
        ordGE_zero] at h3
  have hS : Submodule.span k⟦X⟧ S ≤ series L ⊓ nearIdeal x t := Submodule.span_le.2 <| by
    rintro _ ⟨r, hr, rfl | rfl⟩
    · exact h1 r hr f hfW hft
    · exact h1 r hr g hgW hgt
  refine le_antisymm ?_ hS
  have hfg : (series L ⊓ nearIdeal x t).FG := by
    obtain ⟨i, b, hb⟩ := exists_span_range_eq_H0 (k := k) (K := K) (Finsupp.single P (N + m))
    refine Submodule.FG.of_le ?_ inf_le_left
    rw [series_eq_span b hb]
    exact Submodule.fg_span (Set.finite_range _)
  refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg
    (IsAdicComplete.le_jacobson_bot (Ideal.span {(X : k⟦X⟧)})) fun h hh => ?_
  -- the constant coefficient vanishes at `x`
  have h2 : constantCoeff h ∈
      H0 (divisorLattice (Finsupp.single P (N + m) - Finsupp.single x 1)) := by
    refine mem_H0.2 fun Q => ?_
    have h3 := mem_H0.1 (hh.1 0) Q
    rw [coeff_zero_eq_constantCoeff_apply] at h3
    rcases eq_or_ne Q x with rfl | hQ
    · obtain ⟨q, hq, hqh⟩ := hh.2
      rw [← hqh, LinearMap.mulLeft_apply, map_mul, map_sub, constantCoeff_C, constantCoeff_X,
        sub_zero]
      have h4 := hq 0
      rw [coeff_zero_eq_constantCoeff_apply, ← ordGE_zero] at h4
      have h5 := mul_mem_ordGE (Or.inr ht.ge : t ∈ ordGE Q 1) h4
      rwa [divisorLattice, Finsupp.sub_apply, hx, Finsupp.single_eq_same, zero_sub, neg_neg,
        ← add_zero (1 : ℤ)]
    · rwa [divisorLattice, Finsupp.sub_apply, Finsupp.single_eq_of_ne hQ, sub_zero]
  obtain ⟨r, hr, r', hr', hrr⟩ := hV _ h2
  have h3 : C r * f + C r' * g ∈ Submodule.span k⟦X⟧ S :=
    add_mem (Submodule.subset_span ⟨r, hr, Or.inl rfl⟩)
      (Submodule.subset_span ⟨r', hr', Or.inr rfl⟩)
  obtain ⟨q, hq⟩ := X_dvd_iff.2 (show constantCoeff (h - (C r * f + C r' * g)) = 0 by
    rw [map_sub, map_add, map_mul, map_mul, constantCoeff_C, constantCoeff_C, hf, hg, mul_one, hrr,
      sub_self])
  have h4 := sub_mem hh (hS h3)
  rw [hq] at h4
  have h5 : (X : k⟦X⟧) • q ∈ Ideal.span {(X : k⟦X⟧)} • (series L ⊓ nearIdeal x t) :=
    Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _)
      ⟨X_mul_mem_series.1 h4.1, mem_nearIdeal_of_X_mul_mem ht0 h4.2⟩
  rw [Algebra.smul_def, algebraMap_apply'', map_X, ← hq] at h5
  exact Submodule.mem_sup.2 ⟨_, h3, _, h5, add_sub_cancel _ _⟩

end StatementNotions.CurveField.Divisible
