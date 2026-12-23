/-
Extreme solutions of homogeneous linear systems.
-/
import Canon.Lemmas.NormalSurface.Gluing.Indecomposable
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.LinearCombination

/-!
# Extreme solutions

A natural solution of a homogeneous linear system is extreme when every integer solution that
lives on its support is an integer multiple of it: it is the primitive vector of an extreme ray of
the cone of nonnegative solutions.  An extreme solution is indecomposable, and a functional that
is additive on solutions and positive somewhere is positive at an extreme solution.

## Main definitions and results

* `NormalSurfaces.IsExtremeSolution`: the primitive vectors of extreme rays.
* `NormalSurfaces.IsExtremeSolution.isIndecomposableSolution`: they are indecomposable.
* `NormalSurfaces.exists_isExtremeSolution_pos`: one of them is positive under a given functional.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface

namespace NormalSurfaces

variable {ι : Type*} [Fintype ι] {E : List (ι → ℤ)}

/-- Every integer solution on the support of `y` is an integer multiple of `y`, and `y` is a
nonzero solution. -/
def IsExtremeSolution (E : List (ι → ℤ)) (y : ι → ℕ) : Prop :=
  y ≠ 0 ∧ SolvesAll E y ∧ ∀ z : ι → ℤ, (∀ a ∈ E, ∑ i, a i * z i = 0) →
    (∀ i, y i = 0 → z i = 0) → ∃ k : ℤ, ∀ i, z i = k * y i

/-- An extreme solution is indecomposable. -/
theorem IsExtremeSolution.isIndecomposableSolution {y : ι → ℕ} (h : IsExtremeSolution E y) :
    IsIndecomposableSolution E y := by
  refine ⟨h.1, h.2.1, fun z hz hzy => ?_⟩
  obtain ⟨k, hk⟩ := h.2.2 (fun i => (z i : ℤ)) hz
    (fun i hi => by simpa using Nat.le_zero.1 (hi ▸ hzy i))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h.1
  have hpos : (0 : ℤ) < y i := Int.natCast_pos.2 (Nat.pos_of_ne_zero hi)
  have hle : (z i : ℤ) ≤ y i := Int.ofNat_le.2 (hzy i)
  have hk0 : 0 ≤ k := nonneg_of_mul_nonneg_left (hk i ▸ Int.natCast_nonneg (z i)) hpos
  have hk1 : k ≤ 1 := le_of_mul_le_mul_right (by rw [one_mul, ← hk i]; exact hle) hpos
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact Or.inl (funext fun j => by simpa using hk j)
  · exact Or.inr (funext fun j => by simpa using hk j)

/-- A vector with greatest common divisor one has an integer combination equal to one. -/
theorem exists_sum_mul_eq_one {y : ι → ℕ} (h : Finset.univ.gcd y = 1) :
    ∃ c : ι → ℤ, ∑ i, c i * (y i : ℤ) = 1 := by
  have h' : Finset.univ.gcd (fun i => (y i : ℤ)) = 1 := by
    set D := Finset.univ.gcd (fun i => (y i : ℤ))
    have hdvd : D.natAbs ∣ Finset.univ.gcd y :=
      Finset.dvd_gcd fun i hi => by simpa using Int.natAbs_dvd_natAbs.2 (Finset.gcd_dvd hi :
        D ∣ (y i : ℤ))
    have hn : normalize D = D := Finset.normalize_gcd
    have h0 : 0 ≤ D := (Int.nonneg_iff_normalize_eq_self D).1 hn
    rw [h] at hdvd
    rw [← Int.natAbs_of_nonneg h0, Nat.dvd_one.1 hdvd, Nat.cast_one]
  obtain ⟨c, hc⟩ := Finset.gcd_eq_sum_mul Finset.univ (fun i => (y i : ℤ))
  exact ⟨c, by rw [← h', hc]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _⟩

/-- A primitive solution to which all integer solutions on its support are proportional is
extreme. -/
theorem isExtremeSolution_of_proportional {y : ι → ℕ} (hy : SolvesAll E y)
    (h1 : Finset.univ.gcd y = 1)
    (h : ∀ z : ι → ℤ, (∀ a ∈ E, ∑ i, a i * z i = 0) → (∀ i, y i = 0 → z i = 0) →
      ∀ i j, z i * y j = z j * y i) : IsExtremeSolution E y := by
  obtain ⟨c, hc⟩ := exists_sum_mul_eq_one h1
  refine ⟨fun e => ?_, hy, fun z hz hz0 => ⟨∑ j, c j * z j, fun i => ?_⟩⟩
  · simp [e] at hc
  · rw [Finset.sum_mul, ← mul_one (z i), ← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination c j * h z hz hz0 i j

/-- Multiples of a solution are solutions. -/
theorem solvesAll_nsmul_iff {y : ι → ℕ} {d : ℕ} (hd : d ≠ 0) :
    SolvesAll E (d • y) ↔ SolvesAll E y := by
  refine forall₂_congr fun a _ => ?_
  have hsum : ∑ i, a i * ((d • y) i : ℤ) = (d : ℤ) * ∑ i, a i * (y i : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    ring
  rw [hsum]
  simp [hd]

/-- A functional that is additive on solutions sends a multiple of a solution to the multiple. -/
theorem map_nsmul_of_additive (F : (ι → ℕ) → ℤ)
    (hF : ∀ a b, SolvesAll E a → SolvesAll E b → F (a + b) = F a + F b) {a : ι → ℕ}
    (ha : SolvesAll E a) (m : ℕ) : F (m • a) = m * F a := by
  induction m with
  | zero =>
    have h0 : SolvesAll E (0 : ι → ℕ) := fun r _ => by simp
    have := hF 0 0 h0 h0
    simp only [add_zero] at this
    simp only [zero_smul, Nat.cast_zero, zero_mul]
    omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [succ_nsmul, hF _ a ((solvesAll_nsmul_iff hm.ne').2 ha) ha, ih]
      push_cast
      ring

/-- A part of a support that misses one point has fewer points. -/
theorem card_support_lt {x w : ι → ℕ} (hw : ∀ k, x k = 0 → w k = 0) {k₀ : ι} (hk₀ : x k₀ ≠ 0)
    (hw0 : w k₀ = 0) :
    (Finset.univ.filter fun k => w k ≠ 0).card < (Finset.univ.filter fun k => x k ≠ 0).card := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k hk => ?_).2 ⟨k₀, ?_, ?_⟩)
  · exact Finset.mem_filter.2
      ⟨Finset.mem_univ k, fun h => (Finset.mem_filter.1 hk).2 (hw k h)⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ k₀, hk₀⟩
  · exact fun h => (Finset.mem_filter.1 h).2 hw0

/-- A combination of a solution and an integral one is a solution. -/
theorem solvesAll_of_combination {x a : ι → ℕ} (hx : SolvesAll E x) {z : ι → ℤ}
    (hz : ∀ r ∈ E, ∑ i, r i * z i = 0) (u v : ℤ) (ha : ∀ k, (a k : ℤ) = u * x k + v * z k) :
    SolvesAll E a := fun r hr => by
  have h1 := hx r hr
  have h2 := hz r hr
  calc ∑ k, r k * (a k : ℤ) = u * ∑ k, r k * (x k : ℤ) + v * ∑ k, r k * z k := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [ha]; ring
    _ = 0 := by rw [h1, h2]; ring

/-- If a functional that is additive on the solutions is positive at a solution `x`, it is
positive at an extreme solution supported inside the support of `x`. -/
theorem exists_isExtremeSolution_pos (F : (ι → ℕ) → ℤ)
    (hF : ∀ a b, SolvesAll E a → SolvesAll E b → F (a + b) = F a + F b) {x : ι → ℕ}
    (hx : SolvesAll E x) (hpos : 0 < F x) :
    ∃ y, IsExtremeSolution E y ∧ (∀ i, y i ≠ 0 → x i ≠ 0) ∧ 0 < F y := by
  classical
  induction hm : (Finset.univ.filter fun i => x i ≠ 0).card using Nat.strong_induction_on
    generalizing x with
  | _ m ih =>
    have hx0 : x ≠ 0 := fun e => by
      have h := map_nsmul_of_additive F hF hx 0
      simp [← e] at h
      omega
    by_cases hprop : ∀ z : ι → ℤ, (∀ a ∈ E, ∑ i, a i * z i = 0) → (∀ i, x i = 0 → z i = 0) →
        ∀ i j, z i * x j = z j * x i
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hx0
      obtain ⟨y, hy, hy1⟩ := Finset.extract_gcd x ⟨i₀, Finset.mem_univ i₀⟩
      set d := Finset.univ.gcd x with hd
      have hxy : x = d • y := funext fun i => by simpa using hy i (Finset.mem_univ i)
      have hd0 : d ≠ 0 := fun e => hx0 (by simp [hxy, e])
      have hys : SolvesAll E y := (solvesAll_nsmul_iff hd0).1 (hxy ▸ hx)
      have hsupp : ∀ i, y i ≠ 0 → x i ≠ 0 := fun i hi => by simp [hxy, hd0, hi]
      refine ⟨y, isExtremeSolution_of_proportional hys hy1 fun z hz hz0 i j => ?_, hsupp, ?_⟩
      · have h := hprop z hz
          (fun k hk => hz0 k (by simpa [hxy, hd0] using hk)) i j
        simp only [hxy, Pi.smul_apply, smul_eq_mul, Nat.cast_mul] at h
        refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hd0 : (d : ℤ) ≠ 0) ?_
        linear_combination h
      · rw [hxy, map_nsmul_of_additive F hF hys] at hpos
        exact pos_of_mul_pos_right hpos (Int.natCast_nonneg d)
    · push Not at hprop
      obtain ⟨z, hz, hz0, i, j, hij⟩ := hprop
      set S := Finset.univ.filter fun i => x i ≠ 0 with hS
      have hne : S.Nonempty := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hx0
        exact ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀⟩⟩
      obtain ⟨j₁, hj₁, hmax⟩ := Finset.exists_max_image S (fun i => (z i : ℚ) / x i) hne
      obtain ⟨j₂, hj₂, hmin⟩ := Finset.exists_min_image S (fun i => (z i : ℚ) / x i) hne
      have hxS : ∀ k ∈ S, (0 : ℚ) < x k := fun k hk =>
        Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finset.mem_filter.1 hk).2)
      have hle1 : ∀ k, z k * x j₁ ≤ z j₁ * x k := fun k => by
        by_cases hk : x k = 0
        · simp [hk, hz0 k hk]
        · have hkS : k ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩
          exact_mod_cast (div_le_div_iff₀ (hxS k hkS) (hxS j₁ hj₁)).1 (hmax k hkS)
      have hle2 : ∀ k, z j₂ * x k ≤ z k * x j₂ := fun k => by
        by_cases hk : x k = 0
        · simp [hk, hz0 k hk]
        · have hkS : k ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩
          exact_mod_cast (div_le_div_iff₀ (hxS j₂ hj₂) (hxS k hkS)).1 (hmin k hkS)
      let a : ι → ℕ := fun k => (z j₁ * x k - x j₁ * z k).toNat
      let b : ι → ℕ := fun k => (x j₂ * z k - z j₂ * x k).toNat
      have ha : ∀ k, (a k : ℤ) = z j₁ * x k - x j₁ * z k := fun k =>
        Int.toNat_of_nonneg (by linarith [hle1 k, mul_comm (z k) (x j₁ : ℤ)])
      have hb : ∀ k, (b k : ℤ) = x j₂ * z k - z j₂ * x k := fun k =>
        Int.toNat_of_nonneg (by linarith [hle2 k, mul_comm (z k) (x j₂ : ℤ)])
      have has : SolvesAll E a := solvesAll_of_combination hx hz (z j₁) (-x j₁) fun k => by
        rw [ha]; ring
      have hbs : SolvesAll E b := solvesAll_of_combination hx hz (-z j₂) (x j₂) fun k => by
        rw [hb]; ring
      let c : ℕ := (z j₁ * x j₂ - x j₁ * z j₂).toNat
      have hc : (c : ℤ) = z j₁ * x j₂ - x j₁ * z j₂ :=
        Int.toNat_of_nonneg (by linarith [hle1 j₂, mul_comm (z j₂) (x j₁ : ℤ)])
      have hkey : x j₁ • b + x j₂ • a = c • x := funext fun k => Int.ofNat.inj <| by
        show ((x j₁ • b + x j₂ • a) k : ℤ) = ((c • x) k : ℕ)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul, ha, hb, hc]
        ring
      have hcpos : 0 < c := by
        refine Nat.pos_of_ne_zero fun h0 => hij ?_
        have hp : ∀ k, z k * x j₁ = z j₁ * x k := fun k => by
          have e : (z j₁ * x j₂ - x j₁ * z j₂ : ℤ) = 0 := by rw [← hc, h0]; rfl
          have h1 := hle1 k
          have h2 := hle2 k
          have hx2 : (0 : ℤ) < x j₂ := by exact_mod_cast hxS j₂ hj₂
          refine le_antisymm h1 (le_of_mul_le_mul_right ?_ hx2)
          nlinarith [mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg (x j₁))]
        have hx1 : (x j₁ : ℤ) ≠ 0 := by exact_mod_cast (hxS j₁ hj₁).ne'
        refine mul_left_cancel₀ hx1 ?_
        linear_combination (x j : ℤ) * hp i - (x i : ℤ) * hp j
      have hsum : (x j₁ : ℤ) * F b + x j₂ * F a = c * F x := by
        rw [← map_nsmul_of_additive F hF hbs, ← map_nsmul_of_additive F hF has,
          ← map_nsmul_of_additive F hF hx, ← hkey, hF]
        · exact (solvesAll_nsmul_iff (Finset.mem_filter.1 hj₁).2).2 hbs
        · exact (solvesAll_nsmul_iff (Finset.mem_filter.1 hj₂).2).2 has
      have hsub : ∀ w : ι → ℕ, (∀ k, x k = 0 → w k = 0) → ∀ k₀ ∈ S, w k₀ = 0 →
          (Finset.univ.filter fun k => w k ≠ 0).card < m := fun w hw k₀ hk₀ hw0 =>
        hm ▸ card_support_lt hw (Finset.mem_filter.1 hk₀).2 hw0
      have hax : ∀ k, x k = 0 → a k = 0 := fun k hk => by simp [a, hk, hz0 k hk]
      have hbx : ∀ k, x k = 0 → b k = 0 := fun k hk => by simp [b, hk, hz0 k hk]
      have hor : 0 < F a ∨ 0 < F b := by
        by_contra hh
        push Not at hh
        nlinarith [mul_pos (Int.natCast_pos.2 hcpos) hpos,
          mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (x j₁)) hh.2,
          mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (x j₂)) hh.1]
      rcases hor with h | h
      · obtain ⟨y, hy, hys, hyp⟩ :=
          ih _ (hsub a hax j₁ hj₁ (by simp [a, mul_comm])) has h rfl
        exact ⟨y, hy, fun k hk h0 => hys k hk (hax k h0), hyp⟩
      · obtain ⟨y, hy, hys, hyp⟩ :=
          ih _ (hsub b hbx j₂ hj₂ (by simp [b, mul_comm])) hbs h rfl
        exact ⟨y, hy, fun k hk h0 => hys k hk (hbx k h0), hyp⟩

end NormalSurfaces
