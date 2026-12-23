/-
The response of an eigen-idempotent along a path of elements of integer spectrum.
-/
import Canon.Lemmas.Quantum.CommutingProjector.SpectralCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Normed.Algebra.Basic

/-!
# Response of an eigen-idempotent

Along a differentiable path `S` of elements annihilated by `∏_{k ≤ N} (X - k)`, with `G` the
eigen-idempotent for the eigenvalue `m` and a cyclic functional `τ`, the derivative of `τ (G Q)` is
`τ (G [F [S, Q], S'])`, where `F` acts by `j ↦ j⁻²` through the commutator with `S`.

* `CommutingProjector.hasDerivAt_apply_eigIdem_mul`: the derivative.
* `CommutingProjector.eigIdem_eq_zero_iff`: whether an eigen-idempotent vanishes is constant along
  a continuous path.
* `CommutingProjector.apply_commutator_nonneg`: at the least eigenvalue the functional
  `x ↦ τ (G x)` has no elements that lower `S`.
* `CommutingProjector.norm_le_of_periodic`: a periodic function has derivatives near `c` only if
  `c` is small.
-/

open Polynomial Finset

namespace CommutingProjector

/-- The function `j ↦ j⁻²` on the integers, zero at zero. -/
noncomputable def invSq (j : ℤ) : ℂ := ((j : ℂ) ^ 2)⁻¹

/-- Multiplying by `j` turns `j⁻²` into `j⁻¹`, also at zero. -/
theorem invSq_mul (j : ℤ) : invSq j * j = (j : ℂ)⁻¹ := by
  rcases eq_or_ne (j : ℂ) 0 with h | h
  · simp [invSq, h]
  · simp only [invSq]; field_simp

/-- A function with equal values at the ends of an interval has derivatives near `c` only if `c`
is small. -/
theorem norm_le_of_periodic {f f' : ℝ → ℂ} {c : ℂ} {ε T : ℝ} (hT : 0 < T)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hb : ∀ t, ‖f' t - c‖ ≤ ε) (hper : f T = f 0) :
    ‖c‖ ≤ ε := by
  have hd' : ∀ t, HasDerivAt (fun t : ℝ => f t - t • c) (f' t - c) t := fun t =>
    (hd t).sub (by simpa using (hasDerivAt_id t).smul_const c)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd' t).hasDerivWithinAt) (fun t _ => hb t) convex_univ (Set.mem_univ (0 : ℝ))
    (Set.mem_univ T)
  simp only [hper, zero_smul, sub_zero, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_pos hT] at h
  rw [mul_comm] at h
  exact le_of_mul_le_mul_right h hT

section Normed

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] {N : ℕ}

/-- The eigen-idempotents of a differentiable path form a differentiable path. -/
theorem differentiableAt_eigIdem {S : ℝ → B} {t : ℝ} (hS : DifferentiableAt ℝ S t) (k : ℕ) :
    DifferentiableAt ℝ (fun t => eigIdem N (S t) k) t := by
  simp only [eigIdem]
  induction Lagrange.basis (range (N + 1)) (fun j : ℕ => (j : ℂ)) k
    using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | monomial n c => simp only [aeval_monomial]; exact (DifferentiableAt.fun_pow hS n).const_mul _

omit [NormedAlgebra ℂ B] in
/-- An idempotent of norm below one is zero. -/
theorem eq_zero_of_isIdempotentElem_of_norm_lt {p : B} (hp : IsIdempotentElem p) (h : ‖p‖ < 1) :
    p = 0 := by
  have h1 : ‖p‖ ≤ ‖p‖ * ‖p‖ := le_of_eq_of_le (by rw [hp.eq]) (norm_mul_le p p)
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg p])

/-- Along a continuous path of elements annihilated by `∏_{k ≤ N} (X - k)`, an eigen-idempotent
vanishes everywhere or nowhere. -/
theorem eigIdem_eq_zero_iff {S : ℝ → B} (hd : Differentiable ℝ S)
    (hS : ∀ t, aeval (S t) (fallPoly N) = 0) {k : ℕ} (hk : k ≤ N) (s t : ℝ) :
    eigIdem N (S s) k = 0 ↔ eigIdem N (S t) k = 0 := by
  have hc : Continuous fun t => eigIdem N (S t) k :=
    Differentiable.continuous fun t => differentiableAt_eigIdem (hd t) k
  have hopen : IsOpen {t | eigIdem N (S t) k = 0} := by
    have : {t | eigIdem N (S t) k = 0} = {t | ‖eigIdem N (S t) k‖ < 1} := by
      ext t
      exact ⟨fun h => by simp_all, eq_zero_of_isIdempotentElem_of_norm_lt
        (by simpa [IsIdempotentElem] using eigIdem_mul (hS t) hk hk)⟩
    rw [this]
    exact isOpen_lt hc.norm continuous_const
  rcases isClopen_iff.1 ⟨isClosed_eq hc continuous_const, hopen⟩ with h | h
  · have h' : ∀ t, eigIdem N (S t) k ≠ 0 := fun t => Set.eq_empty_iff_forall_notMem.1 h t
    simp [h']
  · have h' : ∀ t, eigIdem N (S t) k = 0 := fun t => Set.eq_univ_iff_forall.1 h t
    simp [h']

variable {S : B} (hS : aeval S (fallPoly N) = 0) {m : ℕ} (hm : m ≤ N) (Q : B)
include hS hm

/-- The components of the commutator with `S` against an eigen-idempotent on the right. -/
theorem eigIdem_mul_commutator_mul {k : ℕ} (hk : k ≤ N) :
    eigIdem N S k * (S * Q - Q * S) * eigIdem N S m =
      ((k : ℂ) - m) • (eigIdem N S k * Q * eigIdem N S m) := by
  rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, eigIdem_mul_self hS hk, mul_assoc _ S,
    mul_eigIdem hS hm, sub_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]

/-- The reduced resolvent of `S` at `m` inverts `S - m` off the eigen-idempotent. -/
theorem resolvent_mul_sub :
    (∑ k ∈ range (N + 1), (((k : ℤ) - m : ℤ) : ℂ)⁻¹ • eigIdem N S k) * (S - (m : ℂ) • 1) =
      1 - eigIdem N S m := by
  conv_rhs => rw [← sum_eigIdem N S]
  rw [sum_mul, eq_sub_iff_add_eq]
  conv_rhs => rw [← add_sum_erase _ _ (mem_range.2 (Nat.lt_succ_iff.2 hm))]
  rw [add_comm]
  refine congr_arg _ ?_
  rw [← sum_erase (range (N + 1)) (a := m) (by simp)]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hkm, hk⟩ := mem_erase.1 hk
  rw [smul_mul_assoc, mul_sub, eigIdem_mul_self hS (Nat.lt_succ_iff.1 (mem_range.1 hk)),
    mul_smul_comm, mul_one, ← sub_smul, smul_smul]
  have hne : ((((k : ℤ) - m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast sub_ne_zero.2 (by omega : (k : ℤ) ≠ m)
  push_cast at hne ⊢
  rw [inv_mul_cancel₀ hne, one_smul]

/-- The action of `j⁻²` on a commutator with `S`, against the eigen-idempotent on the right, is the
reduced resolvent. -/
theorem adCalc_invSq_commutator_mul :
    adCalc N S invSq (S * Q - Q * S) * eigIdem N S m =
      (∑ k ∈ range (N + 1), (((k : ℤ) - m : ℤ) : ℂ)⁻¹ • eigIdem N S k) * Q * eigIdem N S m := by
  simp only [adCalc_apply, sum_mul, smul_mul_assoc]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [sum_eq_single m]
  · rw [mul_assoc _ _ (eigIdem N S m), eigIdem_mul hS hm hm, if_pos rfl,
      eigIdem_mul_commutator_mul hS hm Q hk', smul_smul, ← invSq_mul]
    push_cast
    rfl
  · intro l hl hlm
    rw [mul_assoc _ _ (eigIdem N S m), eigIdem_mul hS (Nat.lt_succ_iff.1 (mem_range.1 hl)) hm,
      if_neg hlm, mul_zero, smul_zero]
  · exact fun h => absurd (mem_range.2 (Nat.lt_succ_iff.2 hm)) h

/-- The action of `j⁻²` on a commutator with `S`, against the eigen-idempotent on the left, is
minus the reduced resolvent. -/
theorem eigIdem_mul_adCalc_invSq_commutator :
    eigIdem N S m * adCalc N S invSq (S * Q - Q * S) =
      -(eigIdem N S m * Q * ∑ k ∈ range (N + 1), (((k : ℤ) - m : ℤ) : ℂ)⁻¹ • eigIdem N S k) := by
  simp only [adCalc_apply, mul_sum, mul_smul_comm, ← sum_neg_distrib, ← neg_smul]
  rw [sum_eq_single m]
  · refine sum_congr rfl fun l hl => ?_
    have hl' : l ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hl)
    rw [← mul_assoc, ← mul_assoc, eigIdem_mul hS hm hm, if_pos rfl,
      eigIdem_mul_commutator_mul hS hl' Q hm, smul_smul]
    congr 1
    have h := invSq_mul ((m : ℤ) - l)
    push_cast at h ⊢
    rw [h, ← inv_neg, neg_sub]
  · intro k hk hkm
    refine sum_eq_zero fun l _ => ?_
    rw [← mul_assoc, ← mul_assoc, eigIdem_mul hS hm (Nat.lt_succ_iff.1 (mem_range.1 hk)),
      if_neg (Ne.symm hkm), zero_mul, zero_mul, smul_zero]
  · exact fun h => absurd (mem_range.2 (Nat.lt_succ_iff.2 hm)) h

omit Q in
/-- The derivative of `τ (G Q)` for the eigen-idempotent `G` of a differentiable path `S`, with
`τ` cyclic: `τ (G (F S' - S' F))`, where `F` is the action of `j⁻²` on `[S, Q]`. -/
theorem hasDerivAt_apply_eigIdem_mul (τ : B →L[ℂ] ℂ) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {path : ℝ → B} {S' : B} {t : ℝ} (hpath : path t = S)
    (hSp : ∀ t, aeval (path t) (fallPoly N) = 0) (hd : HasDerivAt path S' t) (Q : B) :
    HasDerivAt (fun t => τ (eigIdem N (path t) m * Q))
      (τ (eigIdem N S m * (adCalc N S invSq (S * Q - Q * S) * S' -
        S' * adCalc N S invSq (S * Q - Q * S)))) t := by
  set G := eigIdem N S m with hGdef
  set R := ∑ k ∈ range (N + 1), (((k : ℤ) - m : ℤ) : ℂ)⁻¹ • eigIdem N S k with hR
  set F := adCalc N S invSq (S * Q - Q * S) with hF
  obtain ⟨G', hG'⟩ : ∃ G', HasDerivAt (fun t => eigIdem N (path t) m) G' t :=
    ⟨_, (differentiableAt_eigIdem hd.differentiableAt m).hasDerivAt⟩
  have hGt : eigIdem N (path t) m = G := by rw [hpath]
  have h1 : S' * G + S * G' = (m : ℂ) • G' := by
    have h := hd.mul hG'
    rw [hGt, hpath] at h
    exact h.unique ((hG'.const_smul (m : ℂ)).congr_of_eventuallyEq
      (.of_forall fun u => mul_eigIdem (hSp u) hm))
  have h2 : G' * S + G * S' = (m : ℂ) • G' := by
    have h := hG'.mul hd
    rw [hGt, hpath] at h
    exact h.unique ((hG'.const_smul (m : ℂ)).congr_of_eventuallyEq
      (.of_forall fun u => eigIdem_mul_self (hSp u) hm))
  have h3 : G' * G + G * G' = G' := by
    have h := hG'.mul hG'
    rw [hGt] at h
    exact h.unique (hG'.congr_of_eventuallyEq (.of_forall fun u => by
      show eigIdem N (path u) m * eigIdem N (path u) m = eigIdem N (path u) m
      rw [eigIdem_mul (hSp u) hm hm, if_pos rfl]))
  have hres : R * (S - (m : ℂ) • 1) = 1 - G := resolvent_mul_sub hS hm
  have hres' : (S - (m : ℂ) • 1) * R = 1 - G := by
    have hcomm : Commute (S - (m : ℂ) • 1) R :=
      Commute.sum_right _ _ _ fun k _ => (((eigIdem_commute (Commute.refl S) k).symm.sub_left
        ((Commute.one_left _).smul_left _))).smul_right _
    rw [hcomm.eq, hres]
  have hL : G' * G = -(R * S' * G) := by
    calc G' * G = (1 - G) * G' := by rw [sub_mul, one_mul]; exact eq_sub_of_add_eq h3
      _ = R * ((S - (m : ℂ) • 1) * G') := by rw [← mul_assoc, hres]
      _ = R * (-(S' * G)) := by
        congr 1
        rw [sub_mul, smul_mul_assoc, one_mul, ← h1]; abel
      _ = -(R * S' * G) := by rw [mul_neg, mul_assoc]
  have hRgt : G * G' = -(G * S' * R) := by
    calc G * G' = G' * (1 - G) := by rw [mul_sub, mul_one]; exact eq_sub_of_add_eq' h3
      _ = G' * (S - (m : ℂ) • 1) * R := by rw [mul_assoc, hres']
      _ = -(G * S') * R := by
        congr 1
        rw [mul_sub, mul_smul_comm, mul_one, ← h2]; abel
      _ = -(G * S' * R) := neg_mul _ _
  have hFr : F * G = R * Q * G := adCalc_invSq_commutator_mul hS hm Q
  have hFl : G * F = -(G * Q * R) := eigIdem_mul_adCalc_invSq_commutator hS hm Q
  have hfin : τ (G' * Q) = τ (G * (F * S' - S' * F)) := by
    have hGG : G * G = G := by rw [hGdef, eigIdem_mul hS hm hm, if_pos rfl]
    calc τ (G' * Q) = -τ (R * S' * G * Q) - τ (G * S' * R * Q) := by
          conv_lhs => rw [← h3, hL, hRgt]
          simp only [add_mul, neg_mul, map_add, map_neg, sub_eq_add_neg]
      _ = τ (S' * (G * F)) - τ (G * S' * (F * G)) := by
          congr 1
          · rw [hFl, mul_neg, map_neg, mul_assoc, mul_assoc, hτ R]
            simp only [mul_assoc]
          · rw [hFr]
            conv_lhs => rw [← hGG]
            rw [mul_assoc, mul_assoc, mul_assoc, hτ]
            simp only [mul_assoc]
      _ = τ (G * F * S') - τ (G * G * S' * F) := by
          rw [hτ S', ← mul_assoc _ F G, hτ _ G]
          simp only [mul_assoc]
      _ = τ (G * (F * S' - S' * F)) := by
          rw [hGG, mul_sub, map_sub]
          simp only [mul_assoc]
  rw [← hfin]
  exact (τ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hG'.mul_const Q)

end Normed

section Star

open ComplexOrder

variable {B : Type*} [NormedRing B] [StarRing B] [NormedAlgebra ℂ B] [StarModule ℂ B]
  {N : ℕ} {S : B}

/-- At the least eigenvalue `m` of a self-adjoint `S` with eigen-idempotent `G`, a cyclic positive
functional gives `τ (G y* [S, y]) ≥ 0`. -/
theorem apply_commutator_nonneg (hS : aeval S (fallPoly N) = 0) (hs : IsSelfAdjoint S) {m : ℕ}
    (hm : m ≤ N) (hlow : ∀ k < m, eigIdem N S k = 0) (τ : B →L[ℂ] ℂ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (hpos : ∀ x, 0 ≤ τ (star x * x)) (y : B) :
    0 ≤ τ (eigIdem N S m * (star y * (S * y - y * S))) := by
  set G := eigIdem N S m with hG
  have hGG : G * G = G := by rw [hG, eigIdem_mul hS hm hm, if_pos rfl]
  have hsum : S - (m : ℂ) • 1 = ∑ k ∈ range (N + 1), ((k : ℂ) - m) • eigIdem N S k := by
    simp only [sub_smul, sum_sub_distrib, ← smul_sum, sum_eigIdem]
    congr 1
    conv_lhs => rw [← mul_one S, ← sum_eigIdem N S, mul_sum]
    exact sum_congr rfl fun k hk => mul_eigIdem hS (Nat.lt_succ_iff.1 (mem_range.1 hk))
  have key : τ (G * (star y * (S * y - y * S))) =
      τ (G * (star y * ((S - (m : ℂ) • 1) * y))) := by
    have h : τ (G * (star y * (y * S))) = (m : ℂ) * τ (G * (star y * y)) := by
      rw [← mul_assoc (star y), ← mul_assoc G, hτ, ← mul_assoc, hG, mul_eigIdem hS hm,
        smul_mul_assoc, map_smul, smul_eq_mul]
    simp only [mul_sub, map_sub, h, sub_mul, smul_mul_assoc, one_mul, mul_smul_comm, map_smul,
      smul_eq_mul]
  rw [key, hsum]
  simp only [sum_mul, mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
  refine sum_nonneg fun k hk => ?_
  rcases lt_or_ge k m with h | h
  · simp [hlow k h]
  · have hk' : k ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hk)
    refine mul_nonneg ?_ ?_
    · rw [sub_nonneg]; exact_mod_cast h
    · have hx : τ (G * (star y * (eigIdem N S k * y))) =
          τ (star (eigIdem N S k * y * G) * (eigIdem N S k * y * G)) := by
        rw [star_mul, star_mul, star_eigIdem hs, hG, star_eigIdem hs, ← hG]
        conv_lhs => rw [← hGG, mul_assoc, hτ]
        simp only [mul_assoc]
        rw [← mul_assoc (eigIdem N S k) (eigIdem N S k), eigIdem_mul hS hk' hk', if_pos rfl]
      rw [hx]
      exact hpos _

end Star

end CommutingProjector
