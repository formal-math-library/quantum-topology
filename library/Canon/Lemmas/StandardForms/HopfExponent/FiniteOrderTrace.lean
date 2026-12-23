/-
An endomorphism of finite order with maximal trace, over any field of characteristic zero.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Trace

/-!
# Finite order and maximal trace in characteristic zero

* `StandardForms.HopfExponent.eq_one_of_mem_of_sum_eq_card`: roots of unity in a field with
  `CharZero` whose sum is their number are all `1`.
* `StandardForms.HopfExponent.eq_one_of_pow_eq_one_of_trace_eq_finrank`: an endomorphism `T` with
  `T ^ N = 1`, `N > 0`, and `tr T = dim` is the identity.
* `StandardForms.HopfExponent.mul_eq_self_of_pow_eq_one_of_trace_mul_eq`: the same on the image
  of a commuting idempotent.
* `StandardForms.HopfExponent.exists_trace_eq_natCast`: idempotents have natural trace.
-/

namespace StandardForms.HopfExponent

open Module Polynomial

/-- Roots of unity in a field with `CharZero` whose sum is their number are all `1`: the algebraic
closure of `ℚ` in the field embeds in `ℂ`, where this is the equality case of the triangle
inequality. -/
theorem eq_one_of_mem_of_sum_eq_card {K : Type*} [Field K] [CharZero K] {N : ℕ} (hN : 0 < N)
    {s : Multiset K} (hs : ∀ μ ∈ s, μ ^ N = 1) (hsum : s.sum = s.card) : ∀ μ ∈ s, μ = 1 := by
  let E := algebraicClosure ℚ K
  have hint : ∀ μ ∈ s, μ ∈ E := fun μ hμ =>
    mem_algebraicClosure_iff.mpr ⟨X ^ N - C 1, X_pow_sub_C_ne_zero hN 1, by simp [hs μ hμ]⟩
  set t : Multiset E := s.pmap (fun μ h => (⟨μ, h⟩ : E)) hint
  have ht : t.map (fun x : E => (x : K)) = s := by
    rw [Multiset.map_pmap, Multiset.pmap_eq_map, Multiset.map_id']
  have : Algebra.IsAlgebraic ℚ E := algebraicClosure.isAlgebraic ℚ K
  let σ : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hnorm : ∀ z ∈ t.map σ, ‖z‖ = 1 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
    have hxN : x ^ N = 1 := Subtype.ext <| by
      simpa using hs x (ht ▸ Multiset.mem_map_of_mem _ hx)
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hxN, map_one]) hN.ne'
  have hre : ((t.map σ).map fun z : ℂ => 1 - z.re).sum = 0 := by
    have h0 : t.sum = (t.card : E) := by
      apply Subtype.val_injective
      have hc : t.card = s.card := by rw [← ht, Multiset.card_map]
      have h1 : ((t.sum : E) : K) = s.sum := by
        conv_rhs => rw [← ht]
        exact map_multiset_sum E.val t
      rw [h1, hsum, hc]
      simp
    have h2 := congrArg (fun x => (σ x).re) h0
    simp only [map_multiset_sum, map_natCast, Complex.natCast_re] at h2
    rw [← Complex.coe_reAddGroupHom, map_multiset_sum, Complex.coe_reAddGroupHom] at h2
    simp only [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
      mul_one, Multiset.card_map, h2, sub_self]
  intro μ hμ
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ t, (x : K) = μ := by
    rw [← ht] at hμ
    exact Multiset.mem_map.mp hμ
  have hz := hnorm _ (Multiset.mem_map_of_mem σ hx)
  have h0 : ∀ y ∈ (t.map σ).map fun z : ℂ => 1 - z.re, 0 ≤ y := by
    intro y hy
    obtain ⟨z, hz', rfl⟩ := Multiset.mem_map.mp hy
    linarith [(Complex.re_le_norm z).trans_eq (hnorm z hz')]
  have hxre : (σ x).re = 1 := by
    linarith [Multiset.all_zero_of_le_zero_le_of_sum_eq_zero h0 hre _
      (Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem σ hx))]
  have hxim : (σ x).im = 0 := by
    have := congrArg (· ^ 2) hz
    simp only [Complex.sq_norm, Complex.normSq_apply, hxre, one_pow] at this
    exact mul_self_eq_zero.mp (by linarith)
  have h1 : x = 1 := σ.toRingHom.injective <| by
    simpa using Complex.ext (w := 1) (by simpa using hxre) (by simpa using hxim)
  simp [h1]

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- An endomorphism of finite order with trace the dimension is the identity, over any field
with `CharZero`. -/
theorem eq_one_of_pow_eq_one_of_trace_eq_finrank {T : Module.End k V} {N : ℕ} (hN : 0 < N)
    (hT : T ^ N = 1) (ht : LinearMap.trace k V T = (finrank k V : k)) : T = 1 := by
  let K := AlgebraicClosure k
  set S := T.baseChange K with hS
  have hsplit : S.charpoly.Splits := IsAlgClosed.splits _
  have hcard : S.charpoly.roots.card = finrank k V := by
    rw [splits_iff_card_roots.mp hsplit, LinearMap.charpoly_natDegree, Module.finrank_baseChange]
  have hSN : S ^ N = 1 := by
    rw [hS, ← LinearMap.baseChange_pow, hT, LinearMap.baseChange_one]
  have hroots : ∀ μ ∈ S.charpoly.roots, μ ^ N = 1 := by
    intro μ hμ
    have hroot : S.charpoly.IsRoot μ := (mem_roots'.mp hμ).2
    obtain ⟨v, hv⟩ :=
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly S μ).mpr hroot).exists_hasEigenvector
    have h1 : (S ^ N) v = μ ^ N • v := hv.pow_apply N
    rw [hSN, Module.End.one_apply] at h1
    exact smul_left_injective K hv.2 (by simpa using h1.symm)
  have hsum : S.charpoly.roots.sum = (S.charpoly.roots.card : K) := by
    rw [← Module.End.trace_eq_sum_roots_charpoly_of_splits hsplit, hcard, hS,
      LinearMap.trace_baseChange, ht, map_natCast]
  have hchar : T.charpoly = (X - C 1) ^ finrank k V := by
    refine map_injective (algebraMap k K) (algebraMap k K).injective ?_
    rw [← LinearMap.charpoly_baseChange, ← hS, hsplit.eq_prod_roots_of_monic S.charpoly_monic,
      Multiset.map_congr rfl fun μ hμ => congrArg (fun a => X - C a)
        (eq_one_of_mem_of_sum_eq_card hN hroots hsum μ hμ),
      Multiset.map_const', Multiset.prod_replicate, hcard]
    simp
  rcases Nat.eq_zero_or_pos (finrank k V) with h0 | hpos
  · have := finrank_zero_iff.mp h0
    exact Subsingleton.elim _ _
  have hsq : Squarefree (minpoly k T) := by
    refine Squarefree.squarefree_of_dvd (minpoly.dvd k T (p := X ^ N - C (1 : k)) ?_)
      (separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr hN.ne') one_ne_zero).squarefree
    simp [hT]
  obtain ⟨q, hq⟩ : minpoly k T ∣ X - C 1 :=
    (hsq.dvd_pow_iff_dvd hpos.ne').mp (hchar ▸ LinearMap.minpoly_dvd_charpoly T)
  simpa [map_mul, minpoly.aeval, sub_eq_zero] using congrArg (aeval T) hq

/-- If `X` has finite order, commutes with an idempotent `E`, and `tr (X E) = tr E`, then
`X E = E`, over any field with `CharZero`. -/
theorem mul_eq_self_of_pow_eq_one_of_trace_mul_eq {X E : Module.End k V} {N : ℕ} (hN : 0 < N)
    (hX : X ^ N = 1) (hE : IsIdempotentElem E) (hc : Commute X E)
    (ht : LinearMap.trace k V (X * E) = LinearMap.trace k V E) : X * E = E := by
  have hp : ∀ m : ℕ, (X * E + (1 - E)) ^ m = X ^ m * E + (1 - E) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : X ^ m * E * (X * E) = X ^ (m + 1) * E := by
        rw [mul_assoc, ← mul_assoc E, ← hc.eq, mul_assoc X, hE.eq, ← mul_assoc, ← pow_succ]
      have h2 : X ^ m * E * (1 - E) = 0 := by rw [mul_assoc, hE.mul_one_sub_self, mul_zero]
      have h3 : (1 - E) * (X * E) = 0 := by
        rw [hc.eq, ← mul_assoc, hE.one_sub_mul_self, zero_mul]
      rw [pow_succ, ih, mul_add, add_mul, add_mul, h1, h2, h3, hE.one_sub.eq]
      simp
  have h1 : X * E + (1 - E) = 1 := eq_one_of_pow_eq_one_of_trace_eq_finrank hN
    (by rw [hp N, hX]; simp)
    (by rw [map_add, map_sub, ht, LinearMap.trace_one]; ring)
  exact add_right_cancel (b := 1 - E) (by rw [h1, add_sub_cancel])

omit [CharZero k] in
/-- An idempotent endomorphism has natural trace, which is `0` only for the zero map. -/
theorem exists_trace_eq_natCast {E : Module.End k V} (hE : IsIdempotentElem E) :
    ∃ t : ℕ, LinearMap.trace k V E = t ∧ (E ≠ 0 → t ≠ 0) :=
  ⟨_, (LinearMap.IsIdempotentElem.isProj_range E hE).trace, fun hne h0 => hne <|
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)⟩

end StandardForms.HopfExponent
