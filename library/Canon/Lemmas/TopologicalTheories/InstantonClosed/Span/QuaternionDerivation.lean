/-
Infinitesimal deformations of a non-abelian monoid of unit quaternions which keep all traces.
-/
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Infinitesimal deformations of a monoid of unit quaternions

A set `Γ` of pairs `(u, I)` of a unit quaternion and an imaginary quaternion, closed under the
product of the semidirect product, stands for a monoid of unit quaternions with an infinitesimal
deformation `δu = -u I`.  When the two first members of some pairs do not commute and all real
parts of `δu` vanish, the deformation is inner.

## Main results

* `FarTopology.InstantonClosed.exists_commutator_of_derivation`: derivations of `ℍ` are inner.
* `FarTopology.InstantonClosed.exists_conj_of_re_mul_eq_zero`: the deformation is inner.
-/

open scoped Quaternion
open Submodule

noncomputable section

namespace FarTopology.InstantonClosed

/-- A linear derivation of the quaternions is the commutator with one imaginary quaternion. -/
theorem exists_commutator_of_derivation (L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])
    (hL : ∀ p q, L (p * q) = L p * q + p * L q) :
    ∃ ξ : ℍ[ℝ], ξ.re = 0 ∧ ∀ q, L q = ξ * q - q * ξ := by
  obtain ⟨i, hi⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨j, hj⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 0 ∧ i.imJ = 1 ∧ i.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨k, hk⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 0 ∧ i.imJ = 0 ∧ i.imK = 1 :=
    ⟨⟨0, 0, 0, 1⟩, rfl, rfl, rfl, rfl⟩
  have hspan : ∀ q : ℍ[ℝ], q = q.re • (1 : ℍ[ℝ]) + q.imI • i + q.imJ • j + q.imK • k := fun q => by
    ext <;> simp [hi, hj, hk]
  have h1 : L 1 = 0 := by
    have h := hL 1 1
    simp only [mul_one, one_mul] at h
    exact left_eq_add.1 h
  set ξ : ℍ[ℝ] := -((1 / 4 : ℝ) • (L i * i + L j * j + L k * k))
  have hij : i * i = -1 ∧ j * j = -1 ∧ k * k = -1 ∧ i * j = k ∧ j * k = i ∧ k * i = j ∧
      j * i = -k ∧ k * j = -i ∧ i * k = -j := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [hi, hj, hk]
  obtain ⟨hii, hjj, hkk, hij, hjk, hki, hji, hkj, hik⟩ := hij
  have key : ∀ u v w : ℍ[ℝ], u * u = -1 → v * v = -1 → w * w = -1 → u * v = w → v * w = u →
      w * u = v → v * u = -w → w * v = -u → u * w = -v →
      L u * u + L v * v + L w * w = L i * i + L j * j + L k * k →
      L u = ξ * u - u * ξ := by
    intro u v w huu hvv hww huv hvw hwu hvu hwv huw hperm
    have hd : L u * u + u * L u = 0 := by
      rw [← hL, huu, map_neg, h1, neg_zero]
    have e1 : L w * v = L u * v * v + u * L v * v := by rw [← huv, hL, add_mul]
    have e2 : L v * w = -(L u * w * w) - u * L w * w := by
      rw [show v = -(u * w) by rw [huw, neg_neg], map_neg, hL]
      simp [add_mul, sub_eq_add_neg]
      abel
    have e3 : L u * v * v = -L u := by rw [mul_assoc, hvv, mul_neg_one]
    have e4 : L u * w * w = -L u := by rw [mul_assoc, hww, mul_neg_one]
    have hS : L u * u * u + L v * v * u + L w * w * u =
        -L u + (-(L v * w)) + L w * v := by
      rw [mul_assoc (L u), huu, mul_neg_one, mul_assoc (L v), hvu, mul_neg, mul_assoc (L w), hwu]
    have hS' : u * (L u * u) + u * (L v * v) + u * (L w * w) =
        L u + u * (L v * v) + u * (L w * w) := by
      rw [← mul_assoc, eq_neg_of_add_eq_zero_right hd]
      simp [mul_assoc, huu]
    simp only [ξ, ← hperm, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, hS,
      hS', e1, e2, e3, e4, mul_assoc u]
    module
  refine ⟨(1 / 2 : ℝ) • (ξ - star ξ), by simp, fun q => ?_⟩
  have hc : ∀ p : ℍ[ℝ], (1 / 2 : ℝ) • (ξ - star ξ) * p - p * ((1 / 2 : ℝ) • (ξ - star ξ)) =
      ξ * p - p * ξ := fun p => by ext <;> simp <;> ring
  rw [hc]
  have hI := key i j k hii hjj hkk hij hjk hki hji hkj hik rfl
  have hJ := key j k i hjj hkk hii hjk hki hij hkj hik hji (by abel)
  have hK := key k i j hkk hii hjj hki hij hjk hik hji hkj (by abel)
  conv_lhs => rw [hspan q]
  conv_rhs => rw [hspan q]
  simp only [map_add, map_smul, h1, hI, hJ, hK, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, smul_sub, smul_zero]
  module

/-- Two quaternions which do not commute and their products span the quaternions. -/
theorem span_eq_top_of_not_commute {u v : ℍ[ℝ]} (h : u * v ≠ v * u) :
    span ℝ ({1, u, v, u * v} : Set ℍ[ℝ]) = ⊤ := by
  have hne : (u.imJ * v.imK - u.imK * v.imJ) ^ 2 + (u.imK * v.imI - u.imI * v.imK) ^ 2 +
      (u.imI * v.imJ - u.imJ * v.imI) ^ 2 ≠ 0 := fun h0 => by
    have h1 : (u.imJ * v.imK - u.imK * v.imJ) = 0 := by nlinarith
    have h2 : (u.imK * v.imI - u.imI * v.imK) = 0 := by nlinarith
    have h3 : (u.imI * v.imJ - u.imJ * v.imI) = 0 := by nlinarith
    refine h ?_
    ext <;> simp <;> linarith
  have hli : LinearIndependent ℝ ![1, u, v, u * v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_four] at hg
    have h0 := congrArg (fun q : ℍ[ℝ] => q.re) hg
    have h1 := congrArg (fun q : ℍ[ℝ] => q.imI) hg
    have h2 := congrArg (fun q : ℍ[ℝ] => q.imJ) hg
    have h3 := congrArg (fun q : ℍ[ℝ] => q.imK) hg
    simp at h0 h1 h2 h3
    have hd : g 3 = 0 := by
      refine (mul_eq_zero.1 (?_ : g 3 * ((u.imJ * v.imK - u.imK * v.imJ) ^ 2 +
        (u.imK * v.imI - u.imI * v.imK) ^ 2 + (u.imI * v.imJ - u.imJ * v.imI) ^ 2) = 0)
          ).resolve_right hne
      linear_combination (u.imJ * v.imK - u.imK * v.imJ) * h1 +
        (u.imK * v.imI - u.imI * v.imK) * h2 + (u.imI * v.imJ - u.imJ * v.imI) * h3
    rw [hd] at h0 h1 h2 h3
    have hb : g 1 = 0 := by
      refine (mul_eq_zero.1 (?_ : g 1 * ((u.imJ * v.imK - u.imK * v.imJ) ^ 2 +
        (u.imK * v.imI - u.imI * v.imK) ^ 2 + (u.imI * v.imJ - u.imJ * v.imI) ^ 2) = 0)
          ).resolve_right hne
      linear_combination
        ((u.imI * v.imJ - u.imJ * v.imI) * v.imJ - (u.imK * v.imI - u.imI * v.imK) * v.imK) * h1 +
        ((u.imJ * v.imK - u.imK * v.imJ) * v.imK - (u.imI * v.imJ - u.imJ * v.imI) * v.imI) * h2 +
        ((u.imK * v.imI - u.imI * v.imK) * v.imI - (u.imJ * v.imK - u.imK * v.imJ) * v.imJ) * h3
    rw [hb] at h0 h1 h2 h3
    have hc : g 2 = 0 := by
      refine (mul_eq_zero.1 (?_ : g 2 * ((u.imJ * v.imK - u.imK * v.imJ) ^ 2 +
        (u.imK * v.imI - u.imI * v.imK) ^ 2 + (u.imI * v.imJ - u.imJ * v.imI) ^ 2) = 0)
          ).resolve_right hne
      linear_combination
        ((u.imK * v.imI - u.imI * v.imK) * u.imK - (u.imI * v.imJ - u.imJ * v.imI) * u.imJ) * h1 +
        ((u.imI * v.imJ - u.imJ * v.imI) * u.imI - (u.imJ * v.imK - u.imK * v.imJ) * u.imK) * h2 +
        ((u.imJ * v.imK - u.imK * v.imJ) * u.imJ - (u.imK * v.imI - u.imI * v.imK) * u.imI) * h3
    rw [hc] at h0
    intro m
    fin_cases m <;> simp_all
  have h4 := hli.span_eq_top_of_card_eq_finrank (by simp [Quaternion.finrank_eq_four])
  rw [← h4]
  congr 1
  ext q
  simp
  tauto

/-- **An infinitesimal deformation of a non-abelian monoid of unit quaternions which keeps all
traces is inner.** -/
theorem exists_conj_of_re_mul_eq_zero {Γ : Set (ℍ[ℝ] × ℍ[ℝ])}
    (hmul : ∀ p ∈ Γ, ∀ r ∈ Γ, (p.1 * r.1, r.2 + star r.1 * p.2 * r.1) ∈ Γ)
    (hunit : ∀ p ∈ Γ, ‖p.1‖ = 1)
    (hre : ∀ p ∈ Γ, (p.1 * p.2).re = 0)
    (hnc : ∃ p ∈ Γ, ∃ r ∈ Γ, p.1 * r.1 ≠ r.1 * p.1) :
    ∃ ξ : ℍ[ℝ], ξ.re = 0 ∧ ∀ p ∈ Γ, p.2 = ξ - star p.1 * ξ * p.1 := by
  have hstar : ∀ p ∈ Γ, star p.1 * p.1 = 1 ∧ p.1 * star p.1 = 1 := fun p hp => by
    rw [Quaternion.star_mul_self, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
      hunit p hp]
    simp
  -- the values of the deformation
  let δ : Γ → ℍ[ℝ] := fun p => -(p.1.1 * p.1.2)
  have hδmul : ∀ p r : Γ, δ ⟨_, hmul _ p.2 _ r.2⟩ = δ p * r.1.1 + p.1.1 * δ r := fun p r => by
    simp only [δ]
    rw [mul_add, neg_add, mul_assoc p.1.1 r.1.1 (star r.1.1 * _ * _), ← mul_assoc r.1.1,
      ← mul_assoc r.1.1, (hstar _ r.2).2, one_mul]
    simp [mul_assoc, add_comm]
  let U : (Γ →₀ ℝ) →ₗ[ℝ] ℍ[ℝ] := Finsupp.linearCombination ℝ fun p : Γ => p.1.1
  let D : (Γ →₀ ℝ) →ₗ[ℝ] ℍ[ℝ] := Finsupp.linearCombination ℝ δ
  obtain ⟨p₁, hp₁, r₁, hr₁, hne⟩ := hnc
  have hU : Function.Surjective U := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, eq_top_iff,
      ← span_eq_top_of_not_commute hne, span_le]
    have hm : ∀ (p : ℍ[ℝ] × ℍ[ℝ]), p ∈ Γ →
        p.1 ∈ span ℝ (Set.range fun p : Γ => p.1.1) := fun p hp =>
      subset_span ⟨⟨p, hp⟩, rfl⟩
    have hmm : ∀ p ∈ Γ, ∀ r ∈ Γ, p.1 * r.1 ∈ span ℝ (Set.range fun p : Γ => p.1.1) :=
      fun p hp r hr => hm (p.1 * r.1, r.2 + star r.1 * p.2 * r.1) (hmul p hp r hr)
    rintro q (rfl | rfl | rfl | rfl)
    · -- the square of `u` is `2 u.re • u - 1`
      have h := (span ℝ (Set.range fun p : Γ => p.1.1)).sub_mem
        (smul_mem _ (2 * p₁.1.re) (hm p₁ hp₁)) (hmm p₁ hp₁ p₁ hp₁)
      have e : (2 * p₁.1.re) • p₁.1 - p₁.1 * p₁.1 = 1 := by
        have hn := Quaternion.normSq_eq_norm_mul_self p₁.1
        rw [Quaternion.normSq_def', hunit _ hp₁] at hn
        ext <;> simp <;> linarith
      rwa [e] at h
    · exact hm _ hp₁
    · exact hm _ hr₁
    · exact hmm _ hp₁ _ hr₁
  have hker : LinearMap.ker U ≤ LinearMap.ker D := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    -- pairing with the first members
    have hw : ∀ w : Γ, (w.1.1 * D c).re = 0 := fun w => by
      have h1 : (w.1.1 * D c).re = -(δ w * U c).re := by
        simp only [D, U, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum,
          mul_smul_comm]
        have hr : ∀ (s : Finset Γ) (F : Γ → ℍ[ℝ]),
            (∑ q ∈ s, F q).re = ∑ q ∈ s, (F q).re := fun s F =>
          map_sum ({ toFun := fun q => q.re, map_add' := fun _ _ => rfl,
                     map_smul' := fun _ _ => rfl } : ℍ[ℝ] →ₗ[ℝ] ℝ) F s
        rw [hr, hr, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        have h := hre _ (hmul _ w.2 _ q.2)
        have h2 := hδmul w q
        have h3 : (δ ⟨_, hmul _ w.2 _ q.2⟩).re = 0 := by
          show (-_ : ℍ[ℝ]).re = 0
          rw [Quaternion.re_neg, h, neg_zero]
        rw [h2, Quaternion.re_add] at h3
        simp only [Quaternion.re_smul, smul_eq_mul]
        linear_combination (c q) * h3
      simpa [hc] using h1
    have hall : ∀ z : ℍ[ℝ], (z * D c).re = 0 := fun z => by
      obtain ⟨b, rfl⟩ := hU z
      induction b using Finsupp.induction_linear with
      | zero => simp
      | add b₁ b₂ h₁ h₂ => simp [map_add, add_mul, h₁, h₂, Quaternion.re_add]
      | single w t =>
        simp [U, Finsupp.linearCombination_single, hw w]
    have h := hall (star (D c))
    rw [Quaternion.star_mul_self, Quaternion.re_coe] at h
    exact Quaternion.normSq_eq_zero.1 h
  obtain ⟨R, hR⟩ := U.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hU)
  have hRq : ∀ q, U (R q) = q := fun q => LinearMap.congr_fun hR q
  set L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := D ∘ₗ R with hLdef
  have hLD : ∀ c, L (U c) = D c := fun c => by
    have h : D (R (U c) - c) = 0 := hker (by simp [hRq])
    rw [map_sub, sub_eq_zero] at h
    exact h
  have hLu : ∀ p : Γ, L p.1.1 = δ p := fun p => by
    simpa [U, D] using hLD (Finsupp.single p 1)
  have hgen : ∀ p r : Γ, L (p.1.1 * r.1.1) = L p.1.1 * r.1.1 + p.1.1 * L r.1.1 := fun p r => by
    rw [hLu p, hLu r, ← hδmul]
    exact hLu ⟨_, hmul _ p.2 _ r.2⟩
  have hder : ∀ p q, L (p * q) = L p * q + p * L q := fun p q => by
    obtain ⟨a, rfl⟩ := hU p
    obtain ⟨b, rfl⟩ := hU q
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a₁ a₂ h₁ h₂ =>
      simp only [map_add, add_mul, h₁, h₂]
      abel
    | single v s =>
      induction b using Finsupp.induction_linear with
      | zero => simp
      | add b₁ b₂ h₁ h₂ =>
        simp only [map_add, mul_add, h₁, h₂]
        abel
      | single w t =>
        simp only [U, Finsupp.linearCombination_single, smul_mul_assoc, mul_smul_comm, map_smul,
          hgen]
        module
  obtain ⟨ξ, hξ, hξL⟩ := exists_commutator_of_derivation L hder
  refine ⟨ξ, hξ, fun p hp => ?_⟩
  have h : -(p.1 * p.2) = ξ * p.1 - p.1 * ξ := (hLu ⟨p, hp⟩).symm.trans (hξL _)
  have h2 : p.2 = -(star p.1 * -(p.1 * p.2)) := by
    rw [mul_neg, neg_neg, ← mul_assoc, (hstar p hp).1, one_mul]
  rw [h2, h, mul_sub, neg_sub, ← mul_assoc (star p.1) p.1, (hstar p hp).1, one_mul, mul_assoc]

end FarTopology.InstantonClosed
