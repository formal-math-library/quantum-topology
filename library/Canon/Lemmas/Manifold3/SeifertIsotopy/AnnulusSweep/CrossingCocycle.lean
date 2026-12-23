/-
A subgroup of a free group and an element carrying one of its members to a primitive one.
-/
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Tactic.Linarith

/-!
# A crossing element

Let `P` be a subgroup of a free group containing a power `v ^ k`, `k ≠ 0`, of a member `v` of a
basis, and let `T` carry an element `c` of `P` to it by conjugation. If `c` and `v ^ k` agree up to
sign in every homomorphism of `P` to the integers, then `v ^ j * T` is in `P` for some `j`; for
`k = 1` so is `T`. Counting the visits of a word to the orbit of the base coset along the letter
`v` is such a homomorphism; it is `k` at `v ^ k` and would be `0` at `c`.

## Main results

* `Manifold3.SeifertIsotopy.exists_zpow_mul_mem_of_crossing`
* `Manifold3.SeifertIsotopy.eq_top_of_crossing`

This file contains lemmas and auxiliary definitions only.
-/

open Function MulAction

namespace Manifold3.SeifertIsotopy

variable {ι : Type*} {F : Type*} [Group F]

/-- **A crossing element of a curve that is a power of a primitive.** It lies in the group of
the complement of the curve multiplied on the left by the primitive. -/
theorem exists_zpow_mul_mem_of_crossing (e : FreeGroup ι ≃* F) (i : ι) {P : Subgroup F} {k : ℤ}
    (hk : k ≠ 0) (hv : e (.of i) ^ k ∈ P) {T c : F} (hc : c ∈ P)
    (hT : T * c * T⁻¹ = e (.of i) ^ k)
    (hω : ∀ ω : P →* Multiplicative ℤ,
      ω ⟨c, hc⟩ = ω ⟨_, hv⟩ ∨ ω ⟨c, hc⟩ = (ω ⟨_, hv⟩)⁻¹) :
    ∃ j : ℤ, e (.of i) ^ j * T ∈ P := by
  classical
  by_contra! hTP
  let o : F ⧸ P := (QuotientGroup.mk 1 : F ⧸ P)
  have hfix : ∀ p ∈ P, p • o = o := fun p hp => by
    show QuotientGroup.mk (p * 1) = QuotientGroup.mk (1 : F)
    exact QuotientGroup.eq.2 (by simpa using hp)
  -- the visits to the orbit of the base coset along the letter
  let O : Set (F ⧸ P) := {x | ∃ j : ℤ, e (.of i) ^ j • x = o}
  have hO : ∀ x, e (.of i) • x ∈ O ↔ x ∈ O := fun x => by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j + 1, by rwa [zpow_add_one, mul_smul]⟩
    · rintro ⟨j, hj⟩
      exact ⟨j - 1, by rwa [zpow_sub_one, mul_smul, inv_smul_smul]⟩
  let θ : ι → (F ⧸ P) → ℤ := fun j x => if j = i ∧ x ∈ O then 1 else 0
  let f : ι → Equiv.Perm ((F ⧸ P) × ℤ) := fun j =>
    { toFun := fun p => (e (.of j) • p.1, p.2 + θ j p.1)
      invFun := fun p => ((e (.of j))⁻¹ • p.1, p.2 - θ j ((e (.of j))⁻¹ • p.1))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let Φ : F →* Equiv.Perm ((F ⧸ P) × ℤ) := (FreeGroup.lift f).comp e.symm.toMonoidHom
  have key : ∀ g x n, Φ g (x, n) = (g • x, n + (Φ g (x, 0)).2) := by
    intro g
    obtain ⟨g, rfl⟩ := e.surjective g
    induction g using FreeGroup.induction_on with
    | C1 => simp [Φ]
    | of j => intro x n; simp [Φ, f]
    | inv_of j _ => intro x n; simp [Φ, f, sub_eq_add_neg]
    | mul a b ha hb =>
      intro x n
      simp only [map_mul, Equiv.Perm.mul_apply, mul_smul]
      rw [hb x n, ha _ (n + _), hb x 0, ha _ (0 + _)]
      simp [add_assoc]
  have hmul : ∀ g g' x, (Φ (g * g') (x, 0)).2 = (Φ g' (x, 0)).2 + (Φ g (g' • x, 0)).2 := by
    intro g g' x
    have h1 : Φ g' (x, 0) = (g' • x, (Φ g' (x, 0)).2) := (key g' x 0).trans (by rw [zero_add])
    rw [map_mul, Equiv.Perm.mul_apply]
    conv_lhs => rw [h1]
    exact congrArg Prod.snd (key g _ _)
  have hΦv : ∀ x, (Φ (e (.of i)) (x, 0)).2 = if x ∈ O then 1 else 0 := fun x => by
    simp [Φ, f, θ]
  have hO' : ∀ x, (e (.of i))⁻¹ • x ∈ O ↔ x ∈ O := fun x => by
    rw [← hO, smul_inv_smul]
  have hΦk : ∀ (m : ℤ) x, (Φ (e (.of i) ^ m) (x, 0)).2 = if x ∈ O then m else 0 := by
    intro m
    induction m using Int.induction_on with
    | zero => intro x; simp
    | succ m hm =>
      intro x
      rw [zpow_add_one, hmul, hm, hΦv]
      simp only [hO]
      split_ifs <;> omega
    | pred m hm =>
      intro x
      have h := hm ((e (.of i))⁻¹ • x)
      rw [show (-(m : ℤ)) = (-(m : ℤ) - 1) + 1 by omega, zpow_add_one, hmul, hΦv,
        smul_inv_smul] at h
      simp only [hO'] at h
      split_ifs at h ⊢ <;> omega
  -- the count at the base coset
  let ω : P →* Multiplicative ℤ := MonoidHom.mk' (fun p => .ofAdd (Φ p (o, 0)).2) fun p q => by
    rw [Subgroup.coe_mul, hmul, hfix _ q.2, add_comm]
    rfl
  have hωv : ω ⟨_, hv⟩ = .ofAdd k := congrArg Multiplicative.ofAdd
    ((hΦk k o).trans (if_pos ⟨0, by simp⟩))
  have hωc : ω ⟨c, hc⟩ = 1 := by
    have hne : T • o ∉ O := fun ⟨j, hj⟩ => hTP j (by
      have := QuotientGroup.eq.1 (show QuotientGroup.mk (e (.of i) ^ j * T * 1) =
        QuotientGroup.mk (1 : F) from (mul_smul _ _ _).trans hj)
      simpa using P.inv_mem this)
    have h1 := congrArg (fun g => (Φ g (o, 0)).2) (show T * c = e (.of i) ^ k * T by
      rw [← hT, inv_mul_cancel_right])
    rw [hmul, hmul, hfix c hc, hΦk, if_neg hne, add_zero] at h1
    exact congrArg Multiplicative.ofAdd (show (Φ c (o, 0)).2 = 0 by linarith)
  rcases hω ω with h | h <;> rw [hωc, hωv] at h
  · exact hk (Multiplicative.ofAdd.injective h.symm)
  · exact hk (neg_eq_zero.1 (Multiplicative.ofAdd.injective h.symm))

/-- **A crossing element of a curve that is primitive lies in the group of its complement.** -/
theorem mem_of_crossing (e : FreeGroup ι ≃* F) (i : ι) {P : Subgroup F} (hv : e (.of i) ∈ P)
    {T c : F} (hc : c ∈ P) (hT : T * c * T⁻¹ = e (.of i))
    (hω : ∀ ω : P →* Multiplicative ℤ,
      ω ⟨c, hc⟩ = ω ⟨_, hv⟩ ∨ ω ⟨c, hc⟩ = (ω ⟨_, hv⟩)⁻¹) : T ∈ P := by
  obtain ⟨j, hj⟩ := exists_zpow_mul_mem_of_crossing e i one_ne_zero (by rwa [zpow_one]) hc
    (by rwa [zpow_one]) (by simpa only [zpow_one] using hω)
  exact (P.mul_mem_cancel_left (zpow_mem hv j)).1 hj

/-- The complement of such a curve with a crossing generates nothing new: it is everything. -/
theorem eq_top_of_crossing (e : FreeGroup ι ≃* F) (i : ι) {P : Subgroup F} (hv : e (.of i) ∈ P)
    {T c : F} (hc : c ∈ P) (hT : T * c * T⁻¹ = e (.of i))
    (hω : ∀ ω : P →* Multiplicative ℤ,
      ω ⟨c, hc⟩ = ω ⟨_, hv⟩ ∨ ω ⟨c, hc⟩ = (ω ⟨_, hv⟩)⁻¹)
    (hgen : P ⊔ Subgroup.zpowers T = ⊤) : P = ⊤ := by
  refine top_le_iff.1 (hgen ▸ sup_le le_rfl ?_)
  exact Subgroup.zpowers_le.2 (mem_of_crossing e i hv hc hT hω)

end Manifold3.SeifertIsotopy
