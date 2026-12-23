/-
The powers of the entries of an edge pair at a root of unity.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeEntries
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeSymmetry
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.TwistedPowers

/-!
# `ℓ`-th powers of the generators of one arrow

When `q` is a root of unity of odd order `ℓ > 1`, the `ℓ`-th power of an entry of either matrix of
an edge pair commutes with every entry of both.

* `QuantumGroup.QuiverFrobenius.exch_pow_commute`: within one matrix.
* `QuantumGroup.QuiverFrobenius.IsEdgePair.pow_x_commute_x`, `pow_x_commute_d`, `pow_d_commute_x`,
  `pow_d_commute_d`: in an edge pair.
-/

noncomputable section

open Matrix Finset
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N M ℓ : ℕ}

theorem smul_exchange {r : kˣ} {x y : B}
    (h : x * y = (r : k) • (y * x)) : y * x = (↑r⁻¹ : k) • (x * y) := by
  rw [h, smul_smul, Units.inv_mul, one_smul]

/-- An element exchanging with two others exchanges with their product. -/
theorem mul_exchange {α β : k} {u x y : B} (hx : u * x = α • (x * u))
    (hy : u * y = β • (y * u)) : u * (x * y) = (α * β) • (x * y * u) := by
  rw [← mul_assoc, hx, smul_mul_assoc, mul_assoc, hy, mul_smul_comm, smul_smul, mul_assoc]

theorem pow_two_ne_one (hℓ : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : k) ℓ) :
    (q : k) ^ 2 ≠ 1 ∧ (q : k) ^ 4 ≠ 1 := by
  have hc : Nat.Coprime ℓ 2 := Nat.coprime_two_right.2 hℓ
  have h2 : ¬ℓ ∣ 2 := fun h => by
    have := Nat.le_of_dvd two_pos h
    have : ℓ = 2 := by omega
    subst this
    exact absurd hℓ (by decide)
  refine ⟨fun h => h2 (hq.dvd_of_pow_eq_one 2 h), fun h => h2 ?_⟩
  exact hc.dvd_of_dvd_mul_left (hq.dvd_of_pow_eq_one (2 * 2) h)

variable (hℓ : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : k) ℓ)
include hℓ h1 hq

/-- Within one matrix, the `ℓ`-th power of an entry commutes with every entry. -/
theorem exch_pow_commute {X : Matrix (Fin N) (Fin M) B}
    (h : rMat q N * legTwo N X * legOne X M = legOne X N * legTwo M X * rMat21 q M)
    (i j : Fin N) (a b : Fin M) : Commute (X i a ^ ℓ) (X j b) := by
  obtain ⟨h2, -⟩ := pow_two_ne_one hℓ h1 hq
  have hp : (q : k) ^ ℓ = 1 := hq.pow_eq_one
  have hi : (↑q⁻¹ : k) ^ ℓ = 1 := by rw [Units.val_inv_eq_inv_val, inv_pow, hp, inv_one]
  have hne : (1 : k) ≠ (q : k) * (q : k) := fun e => h2 (by rw [pow_two]; exact e.symm)
  have hne' : (1 : k) ≠ (↑q⁻¹ : k) * (↑q⁻¹ : k) := fun e => hne (by
    calc (1 : k) = (q * q : k) * ((↑q⁻¹ : k) * ↑q⁻¹) := by
          rw [mul_mul_mul_comm, Units.mul_inv, one_mul]
      _ = q * q := by rw [← e, mul_one])
  rcases lt_trichotomy i j with hij | rfl | hij <;> rcases lt_trichotomy a b with hab | rfl | hab
  · exact ((exch_commute h hij hab).symm).pow_left ℓ
  · exact commute_pow_of_one hi (smul_exchange (exch_same_col h hij a))
  · refine commute_pow_of_two (zero_lt_one.trans h1) hne' (one_pow ℓ)
      (by rw [mul_pow, hi, mul_one])
      (e := (-((q : k) - ↑q⁻¹)) • (X j a * X i b))
      (by rw [one_smul, exch_anti h hij hab]; module) ?_
    rw [mul_smul_comm, mul_exchange (smul_exchange (exch_same_col h hij a))
      (smul_exchange (exch_same_row h i hab)), smul_mul_assoc, smul_comm]
  · exact commute_pow_of_one hp (exch_same_row h i hab)
  · exact (Commute.refl _).pow_left ℓ
  · exact commute_pow_of_one hi (smul_exchange (exch_same_row h i hab))
  · refine commute_pow_of_two (zero_lt_one.trans h1) hne (one_pow ℓ)
      (by rw [mul_pow, hp, mul_one])
      (e := ((q : k) - ↑q⁻¹) • (X i b * X j a))
      (by rw [one_smul, exch_anti h hij hab]) ?_
    rw [mul_smul_comm, mul_exchange (exch_same_row h i hab) (exch_same_col h hij a),
      smul_mul_assoc, smul_comm]
  · exact commute_pow_of_one hp (exch_same_col h hij a)
  · exact (exch_commute h hij hab).pow_left ℓ

namespace IsEdgePair

variable {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B} (h : IsEdgePair q X D)
include h

theorem pow_x_commute_x (i j : Fin N) (a b : Fin M) : Commute (X i a ^ ℓ) (X j b) :=
  exch_pow_commute hℓ h1 hq h.xx i j a b

theorem pow_d_commute_d (i j : Fin M) (a b : Fin N) : Commute (D i a ^ ℓ) (D j b) :=
  exch_pow_commute hℓ h1 hq h.dd i j a b

theorem pow_x_commute_d (i j : Fin N) (a p : Fin M) : Commute (X i a ^ ℓ) (D p j) := by
  obtain ⟨h2, h4⟩ := pow_two_ne_one hℓ h1 hq
  have hp : (q : k) ^ ℓ = 1 := hq.pow_eq_one
  have hi : (↑q⁻¹ : k) ^ ℓ = 1 := by rw [Units.val_inv_eq_inv_val, inv_pow, hp, inv_one]
  have hmul : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
  have hne : (↑q⁻¹ : k) ≠ (q : k) := fun e => h2 (by grind)
  have hne₁ : (↑q⁻¹ : k) * ↑q⁻¹ ≠ 1 := fun e => h2 (by grind)
  have hne₂ : (↑q⁻¹ : k) * ↑q⁻¹ ≠ (q : k) * q := fun e => h4 (by grind)
  have hne₃ : (1 : k) ≠ (q : k) * q := fun e => h2 (by grind)
  set c : k := (q : k) - ↑q⁻¹ with hc
  set u := X i a with hu
  have hrow : ∀ t : Fin M, a < t → u * X i t = (q : k) • (X i t * u) := fun t ht =>
    exch_same_row h.xx i ht
  have hcol : ∀ s : Fin N, s < i → u * X s a = (q : k) • (X s a * u) := fun s hs =>
    exch_same_col h.xx hs a
  have hcomm : ∀ (s : Fin N) (t : Fin M), s ≠ i → t ≠ a → u * D t s = (1 : k) • (D t s * u) :=
    fun s t hs ht => by rw [one_smul]; exact h.commute_entries hs.symm ht.symm
  rcases eq_or_ne a p with rfl | hap <;> rcases eq_or_ne i j with rfl | hij
  · set P := ∑ s ∈ Iio i, D a s * X s a with hP
    set S := ∑ t ∈ Ioi a, X i t * D t i with hS
    set G := ∑ s ∈ Iio i, ∑ t ∈ Ioi a, X i t * D t s * X s a with hG
    have hud : ∀ s : Fin N, s < i → u * D a s =
        (↑q⁻¹ : k) • (D a s * u) +
          (-((↑q⁻¹ : k) * c)) • ∑ t ∈ Ioi a, X i t * D t s := fun s hs => by
      rw [h.sameIndex_col hs.ne' a, smul_add, smul_smul, Units.inv_mul, one_smul, smul_smul, ← hc]
      module
    have huP : u * P = (1 : k) • (P * u) + (-((↑q⁻¹ : k) * c)) • G := by
      rw [hP, hG, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [← mul_assoc, hud s (Finset.mem_Iio.1 hs), add_mul, smul_mul_assoc, smul_mul_assoc,
        mul_assoc (D a s) u, hcol s (Finset.mem_Iio.1 hs), mul_smul_comm, smul_smul,
        Units.inv_mul, ← mul_assoc, Finset.sum_mul]
    have huS : u * S = (1 : k) • (S * u) + (-((q : k) * c)) • G := by
      rw [hS, hG, Finset.sum_comm, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_Ioi.1 ht
      rw [← mul_assoc, hrow t ht', smul_mul_assoc, mul_assoc (X i t) u, h.sameIndex_row i ht'.ne,
        mul_add, mul_smul_comm, mul_smul_comm, smul_add, smul_smul, Units.mul_inv, ← mul_assoc,
        Finset.mul_sum, smul_smul]
      simp only [mul_assoc]
      rw [hc]
      module
    refine commute_pow_of_three (γ := (q : k) * q) (f := (c * c * ((↑q⁻¹ : k) * ↑q⁻¹ + 1)) • G)
      (e := (-(↑q⁻¹ : k)) • (c • (P + S) + 1)) h1 hne₁ hne₂ hne₃
      (by rw [mul_pow, hi, mul_one]) (one_pow ℓ) (by rw [mul_pow, hp, mul_one]) ?_ ?_ ?_
    · have hb := congrArg ((↑q⁻¹ : k) • ·) (h.sameIndex_both i a)
      simp only [smul_add, smul_smul, Units.inv_mul, one_smul, ← hP, ← hS, ← hu] at hb
      rw [hc]
      linear_combination (norm := module) -hb
    · simp only [smul_add, mul_add, mul_smul_comm, smul_mul_assoc, add_mul, huP, huS, mul_one,
        one_mul]
      match_scalars <;> grind
    · rw [mul_smul_comm, smul_mul_assoc, smul_comm _ (c * c * _)]
      congr 1
      rw [hG, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hs' := Finset.mem_Iio.1 hs
      have ht' := Finset.mem_Ioi.1 ht
      rw [mul_exchange (mul_exchange (hrow t ht') (hcomm s t hs'.ne ht'.ne')) (hcol s hs'), mul_one]
  · refine commute_pow_of_two (zero_lt_one.trans h1) hne hi hp
      (e := (-((↑q⁻¹ : k) * c)) • ∑ t ∈ Ioi a, X i t * D t j) ?_ ?_
    · rw [h.sameIndex_col hij a, smul_add, smul_smul, Units.inv_mul, one_smul, smul_smul, ← hc]
      module
    · rw [mul_smul_comm, smul_mul_assoc, smul_comm _ (-_), Finset.mul_sum, Finset.sum_mul]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_Ioi.1 ht
      rw [mul_exchange (hrow t ht') (hcomm j t hij.symm ht'.ne'), mul_one]
  · refine commute_pow_of_two (zero_lt_one.trans h1) hne hi hp (h.sameIndex_row i hap) ?_
    rw [mul_smul_comm, smul_mul_assoc, smul_comm _ (_ - _ : k), Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_Iio.1 hs
    rw [mul_exchange (hcomm s p hs'.ne hap.symm) (hcol s hs'), one_mul]
  · exact (h.commute_entries hij hap).pow_left ℓ

theorem pow_d_commute_x (p : Fin M) (j i : Fin N) (a : Fin M) :
    Commute (D p j ^ ℓ) (X i a) := by
  have hq' : IsPrimitiveRoot ((q⁻¹ : kˣ) : k) ℓ := by
    rw [Units.val_inv_eq_inv_val]
    exact hq.inv
  have e := pow_x_commute_d hℓ h1 hq' h.symm p.rev a.rev j.rev i.rev
  simpa [hℓ.neg_pow] using e

end IsEdgePair

end QuantumGroup.QuiverFrobenius
