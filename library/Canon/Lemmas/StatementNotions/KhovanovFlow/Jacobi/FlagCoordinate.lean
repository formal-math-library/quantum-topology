/-
Coordinates of a flag for every point of a permutohedron.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Jacobi.Cutoff
import Canon.Lemmas.StatementNotions.KhovanovFlow.Jacobi.Orthonormal
import Canon.Lemmas.StatementNotions.KhovanovFlow.Slack
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A flag for every point of a permutohedron

For a point `p` of the permutohedron on `S` this file writes down Plücker coordinates of a flag in
`ℝ^S`, in the form of `StatementNotions.KhovanovFlow.plucker`: the span of the vectors `v`, `lam * v`,
`lam ^ 2 * v`, … for weights `v` that depend on `p`. At the boundary of the permutohedron some of
the weights tend to zero; the coordinates are divided by the powers of the slacks that they have in
common, so that they stay smooth and are not all zero.

On a face of the permutohedron, where the slack of a set `B` is zero, the coordinates are those of
the two points of smaller permutohedra that make up `p`.

## Main definitions

* `StatementNotions.KhovanovFlow.flagCoord lam S p U`: the coordinate on the set `U`.

## Main results

* `StatementNotions.KhovanovFlow.flagCoord_mixed`, `StatementNotions.KhovanovFlow.flagCoord_lower`,
  `StatementNotions.KhovanovFlow.flagCoord_upper`: the coordinates on a face.
-/

open Finset

namespace StatementNotions.KhovanovFlow

variable {ι : Type*} [LinearOrder ι] {lam p q v w : ι → ℝ} {B S T U V : Finset ι} {c : ι} {i : ℕ}

section Plucker

theorem plucker_congr (h : ∀ c ∈ U, v c = w c) : plucker lam v U = plucker lam w U := by
  rw [plucker, plucker, prod_congr rfl h]

theorem plucker_mul : plucker lam (fun c => v c * w c) U = (∏ c ∈ U, v c) * plucker lam w U := by
  rw [plucker, plucker, prod_mul_distrib, mul_assoc]

/-- The Plücker coordinate on a set with one more element, for positive weights. -/
theorem plucker_insert_eq_abs (hlam : StrictMonoOn lam (insert c U : Finset ι))
    (hv : ∀ t ∈ insert c U, 0 < v t) (hc : c ∉ U) :
    plucker lam v (insert c U) = v c * plucker lam v U * ∏ t ∈ U, |lam c - lam t| := by
  have h := congrArg abs (plucker_insert (lam := lam) (v := v) hc)
  rwa [abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (plucker_pos hlam hv), abs_mul, abs_prod,
    abs_of_pos (mul_pos (hv c (mem_insert_self c U)) (plucker_pos
      (hlam.mono (coe_subset.mpr (subset_insert c U))) fun t ht => hv t (mem_insert_of_mem ht)))]
    at h

/-- The Plücker coordinate on the union of two disjoint sets, for positive weights. -/
theorem plucker_union (hlam : StrictMonoOn lam (B ∪ U : Finset ι)) (hv : ∀ t ∈ B ∪ U, 0 < v t)
    (h : Disjoint B U) : plucker lam v (B ∪ U) =
      plucker lam v B * plucker lam v U * ∏ c ∈ U, ∏ t ∈ B, |lam c - lam t| := by
  induction U using Finset.induction_on with
  | empty => simp [plucker]
  | insert c U hc ih =>
    rw [disjoint_insert_right] at h
    rw [union_insert] at hlam hv ⊢
    have h₁ : insert c U ⊆ insert c (B ∪ U) := insert_subset_insert c subset_union_right
    rw [plucker_insert_eq_abs hlam hv (by simp [hc, h.1]),
      plucker_insert_eq_abs (hlam.mono (coe_subset.mpr h₁)) (fun t ht => hv t (h₁ ht)) hc,
      ih (hlam.mono (coe_subset.mpr (subset_insert _ _))) (fun t ht => hv t (mem_insert_of_mem ht))
        h.2, prod_union h.2, prod_insert hc]
    ring

end Plucker

/-- The weight of `c` at the point `p`. It falls with `p c`; the factors `|lam c - lam t|⁻¹` for the
`t` with smaller coordinates make the weights on a face a product of the weights on its factors. -/
noncomputable def weight (lam : ι → ℝ) (S : Finset ι) (p : ι → ℝ) (c : ι) : ℝ :=
  Real.exp (-(p c + ∑ t ∈ S, step (p c - p t) * Real.log (lam c - lam t)))

/-- The Plücker coordinate on `U` of the flag at the point `p`, up to a factor that depends on the
number of elements of `U` only. -/
noncomputable def flagCoord (lam : ι → ℝ) (S : Finset ι) (p : ι → ℝ) (U : Finset ι) : ℝ :=
  plucker lam (weight lam S p) U * ∏ T ∈ S.powerset, ramp (slack p T) ^ min (U \ T).card (T \
      U).card

omit [LinearOrder ι] in
theorem weight_pos : 0 < weight lam S p c :=
  Real.exp_pos _

theorem flagCoord_congr (h : ∀ i ∈ S, p i = q i) (hU : U ⊆ S) :
    flagCoord lam S p U = flagCoord lam S q U := by
  rw [flagCoord, flagCoord, plucker_congr fun c hc => ?_]
  · exact congrArg _ (prod_congr rfl fun T hT => by
      rw [slack_congr fun i hi => h i (mem_powerset.mp hT hi)])
  · rw [weight, weight, h c (hU hc), sum_congr rfl fun t ht => by rw [h t ht]]

section Face

/-- On a face, the coordinates of the sets that are not comparable with that of the face are
zero. -/
theorem flagCoord_mixed (hB : B ⊆ S) (h0 : slack p B = 0) (h₁ : ¬ U ⊆ B) (h₂ : ¬ B ⊆ U) : flagCoord
    lam S p U = 0 := by
  rw [flagCoord, prod_eq_zero (mem_powerset.mpr hB), mul_zero]
  rw [h0, ramp_zero, zero_pow]
  simp [h₁, h₂, sdiff_eq_empty_iff_subset]

variable (hp : IsNearFace p S B) (hB : B ⊆ S)
include hp hB

omit [LinearOrder ι] in
theorem weight_lower (hc : c ∈ B) : weight lam S p c = weight lam B p c := by
  rw [weight, weight, ← sum_subset hB fun t ht ht' => ?_]
  rw [step_of_le (by linarith [hp.half_le_sub t ht ht' c hc]), zero_mul]

theorem weight_upper (hlam : Set.InjOn lam S) (hc : c ∈ S \ B) : weight lam S p c =
    Real.exp (-B.card) * (∏ t ∈ B, |lam c - lam t|)⁻¹ *
      weight lam (S \ B) (fun i => p i - B.card) c := by
  have h₁ : ∏ t ∈ B, |lam c - lam t| = Real.exp (∑ t ∈ B, Real.log (lam c - lam t)) := by
    rw [Real.exp_sum]
    refine prod_congr rfl fun t ht => (Real.exp_log_eq_abs (sub_ne_zero.mpr fun h => ?_)).symm
    exact (mem_sdiff.mp hc).2 (hlam (mem_sdiff.mp hc).1 (hB ht) h ▸ ht)
  have h₂ : ∑ t ∈ B, step (p c - p t) * Real.log (lam c - lam t) =
      ∑ t ∈ B, Real.log (lam c - lam t) := sum_congr rfl fun t ht => by
    rw [step_of_half_le (hp.half_le_sub c (mem_sdiff.mp hc).1 (mem_sdiff.mp hc).2 t ht), one_mul]
  simp only [weight, sub_sub_sub_cancel_right]
  rw [h₁, ← sum_sdiff hB, h₂, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem flagCoord_lower (hU : U ⊆ B) : flagCoord lam S p U = flagCoord lam B p U := by
  rw [flagCoord, flagCoord, plucker_congr fun c hc => weight_lower hp hB (hU hc),
    ← prod_subset (powerset_mono.mpr hB) fun T hT hT' => ?_]
  rw [mem_powerset] at hT hT'
  by_cases h : B ⊆ T
  · rw [sdiff_eq_empty_iff_subset.mpr (hU.trans h), card_empty, Nat.zero_min, pow_zero]
  · rw [ramp_of_half_le (hp.half_le_slack T hT hT' h), one_pow]

theorem flagCoord_upper (h0 : slack p B = 0) (hlam : StrictMonoOn lam S) (hBU : B ⊆ U) (hU : U ⊆ S)
    :
    flagCoord lam S p U = plucker lam (weight lam B p) B * Real.exp (-B.card) ^ (U \ B).card *
      flagCoord lam (S \ B) (fun i => p i - B.card) (U \ B) := by
  have h₁ : ∏ T ∈ (S \ B).powerset,
      ramp (slack (fun i => p i - B.card) T) ^ min ((U \ B) \ T).card (T \ (U \ B)).card =
        ∏ T ∈ S.powerset, ramp (slack p T) ^ min (U \ T).card (T \ U).card := by
    have hd {T : Finset ι} (hT : T ∈ (S \ B).powerset) : Disjoint B T :=
      disjoint_sdiff.mono_right (mem_powerset.mp hT)
    refine prod_of_injOn (fun T => B ∪ T) (fun T hT T' hT' h => ?_) (fun T hT => ?_)
      (fun T hT hT' => ?_) fun T hT => ?_
    · have h' : (B ∪ T) \ B = (B ∪ T') \ B := congrArg (· \ B) h
      rwa [union_sdiff_cancel_left (hd hT), union_sdiff_cancel_left (hd hT')] at h'
    · exact mem_powerset.mpr (union_subset hB ((mem_powerset.mp hT).trans sdiff_subset))
    · rw [mem_powerset] at hT
      by_cases h : B ⊆ T
      · exact absurd ⟨T \ B, mem_powerset.mpr (sdiff_subset_sdiff hT le_rfl),
          union_sdiff_of_subset h⟩ hT'
      · by_cases h' : T ⊆ B
        · rw [sdiff_eq_empty_iff_subset.mpr (h'.trans hBU), card_empty, Nat.min_zero, pow_zero]
        · rw [ramp_of_half_le (hp.half_le_slack T hT h' h), one_pow]
    · have h : T \ (U \ B) = T \ U := by
        ext x
        simp only [mem_sdiff, not_and, not_not]
        exact and_congr_right fun hx => ⟨fun h h' => disjoint_right.mp (hd hT) hx (h h'),
          fun h h' => absurd h' h⟩
      rw [slack_sub_card p (hd hT), h0, sub_zero, sdiff_sdiff_left, union_sdiff_distrib,
        sdiff_eq_empty_iff_subset.mpr hBU, empty_union, h]
      rfl
  have h₂ : plucker lam (weight lam S p) U = plucker lam (weight lam B p) B *
      Real.exp (-B.card) ^ (U \ B).card *
        plucker lam (weight lam (S \ B) fun i => p i - B.card) (U \ B) := by
    have hU' : B ∪ U \ B = U := union_sdiff_of_subset hBU
    have h₃ := plucker_union (lam := lam) (v := weight lam S p) (B := B) (U := U \ B)
      (hlam.mono (coe_subset.mpr (hU'.subset.trans hU))) (fun _ _ => weight_pos) disjoint_sdiff
    rw [hU', plucker_congr fun c hc => weight_lower hp hB hc, plucker_congr fun c hc =>
      weight_upper hp hB hlam.injOn (sdiff_subset_sdiff hU le_rfl hc), plucker_mul,
      prod_mul_distrib, prod_const, prod_inv_distrib] at h₃
    have h₄ : ∏ c ∈ U \ B, ∏ t ∈ B, |lam c - lam t| ≠ 0 :=
      prod_ne_zero_iff.mpr fun c hc => prod_ne_zero_iff.mpr fun t ht => abs_ne_zero.mpr
        (sub_ne_zero.mpr fun h => (mem_sdiff.mp hc).2
          (hlam.injOn (hU (mem_sdiff.mp hc).1) (hB ht) h ▸ ht))
    rw [h₃]
    field_simp
  rw [flagCoord, flagCoord, h₁, h₂, mul_assoc]

end Face

end StatementNotions.KhovanovFlow
