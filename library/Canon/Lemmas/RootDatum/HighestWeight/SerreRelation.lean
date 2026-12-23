import Canon.Lemmas.RootDatum.HighestWeight.Representation
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas

/-!
# The commutators of the Serre elements with the raising operators

For simple roots `i ≠ j` of a based root datum the iterated bracket
`θ n = (ad f i)ⁿ (f j)` of lowering operators commutes with every raising operator when
`n = 1 - ⟨αⱼ, αᵢ^∨⟩`, in every weighted representation. It follows that `θ n` is zero in any
representation in which the vectors killed by all raising operators are few.

## Main results

* `RootPairing.Base.WeightRep.serre_commute`: the commutation.
* `RootPairing.Base.WeightRep.f_pow_f_apply_eq_zero`: local nilpotency of `f i` passes through
  `f j` when the Serre relation holds.
-/

noncomputable section

open Function

namespace RootPairing.Base.WeightRep

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type*} [Field k] {b : P.Base} {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : WeightRep k b V) (i j : b.support)

/-- The iterated bracket `(ad f i)ⁿ (f j)`. -/
def lowerBracket : ℕ → Module.End k V
  | 0 => ρ.f j
  | n + 1 => ρ.f i * lowerBracket n - lowerBracket n * ρ.f i

/-- The weight of the iterated bracket. -/
theorem lowerBracket_mem : ∀ (n : ℕ) (μ : X) (x : V), x ∈ ρ.wt μ →
    ρ.lowerBracket i j n x ∈ ρ.wt (μ - P.root j - n • P.root i)
  | 0, μ, x, hx => by simpa [lowerBracket] using ρ.f_mem j μ x hx
  | n + 1, μ, x, hx => by
    simp only [lowerBracket, LinearMap.sub_apply, Module.End.mul_apply]
    refine sub_mem ?_ ?_
    · convert ρ.f_mem i _ _ (lowerBracket_mem n μ x hx) using 2
      rw [succ_nsmul]; abel
    · convert lowerBracket_mem n _ _ (ρ.f_mem i μ x hx) using 2
      rw [succ_nsmul]; abel

/-- The commutator of `e i` with the iterated bracket. -/
theorem e_lowerBracket_same (hij : i ≠ j) :
    ∀ (n : ℕ) (μ : X) (x : V), x ∈ ρ.wt μ →
      ρ.e i (ρ.lowerBracket i j n x) - ρ.lowerBracket i j n (ρ.e i x) =
        (((n : ℤ) * (-P.pairing j i - n + 1) : ℤ) : k) • ρ.lowerBracket i j (n - 1) x
  | 0, μ, x, _ => by simp [lowerBracket, ρ.e_f_apply_of_ne hij]
  | n + 1, μ, x, hx => by
    have ih := e_lowerBracket_same hij n μ x hx
    have ihf := e_lowerBracket_same hij n _ _ (ρ.f_mem i μ x hx)
    have h1 := ρ.e_f_apply i (ρ.lowerBracket_mem i j n μ x hx)
    have h2 := ρ.e_f_apply i hx
    rw [sub_eq_iff_eq_add] at ih ihf
    have hval : P.coroot' i (μ - P.root j - n • P.root i) =
        P.coroot' i μ - P.pairing j i - 2 * n := by
      rw [coroot'_sub_nsmul, map_sub, P.root_coroot'_eq_pairing]
    rw [hval] at h1
    simp only [lowerBracket, LinearMap.sub_apply, Module.End.mul_apply, Nat.add_sub_cancel,
      map_sub, h1, ihf, ih, h2, map_add, map_smul]
    rcases n with _ | n
    · simp only [Nat.cast_zero, zero_mul, Int.cast_zero, zero_smul, lowerBracket]
      push_cast
      module
    · simp only [lowerBracket, LinearMap.sub_apply, Module.End.mul_apply, Nat.add_sub_cancel,
        smul_sub, map_sub]
      push_cast
      module

/-- The commutator of `e j` with the iterated bracket, in degree at least one. -/
theorem e_lowerBracket_other (hij : i ≠ j) :
    ∀ (n : ℕ) (μ : X) (x : V), x ∈ ρ.wt μ →
      ρ.e j (ρ.lowerBracket i j (n + 1) x) - ρ.lowerBracket i j (n + 1) (ρ.e j x) =
        if n = 0 then ((P.pairing i j : ℤ) : k) • ρ.f i x else 0
  | 0, μ, x, hx => by
    have h2 := ρ.e_f_apply j hx
    have h3 := ρ.e_f_apply j (ρ.f_mem i μ x hx)
    rw [map_sub, P.root_coroot'_eq_pairing, Int.cast_sub] at h3
    simp only [lowerBracket, LinearMap.sub_apply, Module.End.mul_apply, map_sub,
      ρ.e_f_apply_of_ne hij.symm, h2, h3, map_add, map_smul, if_pos]
    module
  | n + 1, μ, x, hx => by
    have ih := e_lowerBracket_other hij n μ x hx
    have ihf := e_lowerBracket_other hij n _ _ (ρ.f_mem i μ x hx)
    rw [sub_eq_iff_eq_add] at ih ihf
    rw [lowerBracket]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub, ρ.e_f_apply_of_ne hij.symm,
      ih, ihf, map_add, n.succ_ne_zero, if_false]
    split_ifs
    · rw [map_smul]; abel
    · simp

/-- The commutator of any further `e m` with the iterated bracket. -/
theorem e_lowerBracket_third {m : b.support} (hi : m ≠ i) (hj : m ≠ j) :
    ∀ (n : ℕ) (x : V), ρ.e m (ρ.lowerBracket i j n x) = ρ.lowerBracket i j n (ρ.e m x)
  | 0, x => ρ.e_f_apply_of_ne hj x
  | n + 1, x => by
    simp only [lowerBracket, LinearMap.sub_apply, Module.End.mul_apply, map_sub,
      ρ.e_f_apply_of_ne hi, e_lowerBracket_third hi hj n]

/-- The exponent in the Serre relation of `i` and `j`. -/
def serreExponent : ℕ := (1 - P.pairing j i).toNat

/-- The pairing of two different simple roots is not positive. -/
theorem serreExponent_eq [Finite ι] (hij : i ≠ j) :
    (serreExponent i j : ℤ) = 1 - P.pairing j i := by
  have h := b.pairingIn_le_zero_of_ne (Subtype.coe_ne_coe.2 hij.symm) j.2 i.2
  have h' : P.pairingIn ℤ j i = P.pairing j i := P.algebraMap_pairingIn ℤ (j : ι) i
  rw [h'] at h
  rw [serreExponent, Int.toNat_of_nonneg (by omega)]

/-- **The Serre element commutes with all raising operators.** -/
theorem serre_commute [Finite ι] (hij : i ≠ j) (m : b.support) (x : V) :
    ρ.e m (ρ.lowerBracket i j (serreExponent i j) x) =
      ρ.lowerBracket i j (serreExponent i j) (ρ.e m x) := by
  have hN := serreExponent_eq i j hij
  suffices ρ.e m ∘ₗ ρ.lowerBracket i j (serreExponent i j) =
      ρ.lowerBracket i j (serreExponent i j) ∘ₗ ρ.e m from LinearMap.congr_fun this x
  refine ρ.hom_ext fun μ y hy => sub_eq_zero.1 ?_
  simp only [LinearMap.comp_apply]
  by_cases hi : m = i
  · subst hi
    rw [e_lowerBracket_same ρ m j hij _ μ y hy,
      show -P.pairing j m - (serreExponent m j : ℤ) + 1 = 0 by omega, mul_zero, Int.cast_zero,
      zero_smul]
  by_cases hj : m = j
  · subst hj
    obtain ⟨n, hn⟩ : ∃ n, serreExponent i m = n + 1 := by
      have h := b.pairingIn_le_zero_of_ne (Subtype.coe_ne_coe.2 hij.symm) m.2 i.2
      have h' : P.pairingIn ℤ m i = P.pairing m i := P.algebraMap_pairingIn ℤ (m : ι) i
      exact ⟨serreExponent i m - 1, by omega⟩
    rw [hn, e_lowerBracket_other ρ i m hij n μ y hy]
    split_ifs with h0
    · have hz : P.pairing i m = 0 := by
        have := Module.IsReflexive.of_isPerfPair P.toLinearMap
        rw [P.pairing_eq_zero_iff]
        omega
      simp [hz]
    · rfl
  rw [e_lowerBracket_third ρ i j hi hj, sub_self]

/-- If the Serre relation holds and a power of `f i` kills `x`, a power kills `f j x`. -/
theorem f_pow_f_apply_eq_zero {N : ℕ} (hN : ρ.lowerBracket i j N = 0) :
    ∀ (p : ℕ) (x : V), (ρ.f i ^ p) x = 0 → (ρ.f i ^ (p + N)) (ρ.f j x) = 0 := by
  suffices ∀ (d p n : ℕ) (x : V), n + d = N → (ρ.f i ^ p) x = 0 →
      (ρ.f i ^ (p + d)) (ρ.lowerBracket i j n x) = 0 from
    fun p x hx => this N p 0 x (zero_add N) hx
  intro d
  induction d with
  | zero =>
    intro p n x hn _
    obtain rfl : n = N := hn
    simp [hN]
  | succ d ih =>
    intro p
    induction p with
    | zero =>
      intro n x _ hx
      rw [pow_zero, Module.End.one_apply] at hx
      simp [hx]
    | succ p ihp =>
      intro n x hn hx
      have h1 := ih (p + 1) (n + 1) x (by omega) hx
      have h2 := ihp n (ρ.f i x) hn (by rwa [pow_succ, Module.End.mul_apply] at hx)
      rw [lowerBracket, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, map_sub,
        sub_eq_zero] at h1
      rw [show p + 1 + (d + 1) = p + 1 + d + 1 by omega, pow_succ, Module.End.mul_apply, h1,
        show p + 1 + d = p + (d + 1) by omega]
      exact h2

end RootPairing.Base.WeightRep
