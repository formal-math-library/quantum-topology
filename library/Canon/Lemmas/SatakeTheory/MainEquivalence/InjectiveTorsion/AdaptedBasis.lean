/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Operations

/-!
# Bases adapted to the powers of an ideal

A finite-dimensional space with a finite filtration has a basis with the deepest vectors first. So a
nilpotent ideal of a finite-dimensional algebra has a basis that its multiplications lower.

## Main results

* `SatakeTheory.MainEquivalence.exists_basis_of_antitone`: bases adapted to a filtration
* `SatakeTheory.MainEquivalence.exists_basis_idealPower`: bases adapted to the powers of an ideal
-/

open Module Submodule

namespace SatakeTheory.MainEquivalence

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A basis of a space between two steps of a filtration, with the deepest vectors last. -/
private theorem exists_basis_between {P : ℕ → Submodule k V} (hP : Antitone P) {n : ℕ}
    (hn : P n = ⊥) (j : ℕ) (U : Submodule k V) [FiniteDimensional k U] (hj : finrank k U ≤ j)
    (m : ℕ) (h1 : P (m + 1) ≤ U) (h2 : U ≤ P m) : ∃ (d : ℕ) (b : Basis (Fin d) k U), ∀ i,
      ∃ m, (b i : V) ∈ P m ∧ P (m + 1) ≤ span k ((fun l => (b l : V)) '' {l | i < l}) := by
  classical
  induction j generalizing U m with
  | zero => exact ⟨0, finBasisOfFinrankEq k U (by omega), fun i => i.elim0⟩
  | succ j ih =>
    by_cases hU : U = ⊥
    · exact ⟨0, finBasisOfFinrankEq k U (by rw [hU, finrank_bot]), fun i => i.elim0⟩
    -- the deepest step that contains `U`
    have h3 : ∃ n, ¬ U ≤ P n := ⟨n, fun h => hU (le_bot_iff.1 (hn ▸ h))⟩
    obtain ⟨m', hm'⟩ : ∃ m', Nat.find h3 = m' + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
      have h4 := Nat.find_spec h3
      rw [h] at h4
      exact h4 (h2.trans (hP (Nat.zero_le m)))
    have h4 : U ≤ P m' := not_not.1 (Nat.find_min h3 (hm' ▸ Nat.lt_succ_self m'))
    have h5 : ¬ U ≤ P (m' + 1) := hm' ▸ Nat.find_spec h3
    have h6 : P (m' + 1) ≤ U := by
      refine (hP ?_).trans h1
      by_contra h
      exact h5 (h2.trans (hP (by omega)))
    -- a hyperplane of `U` that contains the next step
    obtain ⟨v, hv, hv'⟩ := SetLike.not_le_iff_exists.1 h5
    obtain ⟨f, hf, hfP⟩ := exists_le_ker_of_notMem hv'
    let H : Submodule k V := U ⊓ f.ker
    have hH : H < U := lt_of_le_of_ne inf_le_left fun h => hf ((h.symm ▸ hv : v ∈ H).2)
    have : FiniteDimensional k H := finiteDimensional_of_le hH.le
    obtain ⟨d, b, hb⟩ := ih H (by have := finrank_lt_finrank_of_lt hH; omega) m'
      (le_inf h6 hfP) (hH.le.trans h4)
    have h7 (c : k) (x : V) (hx : x ∈ H) (h : c • v + x = 0) : c = 0 := by
      have h8 := congrArg f h
      rw [map_add, map_smul, LinearMap.mem_ker.1 hx.2, add_zero, map_zero, smul_eq_mul] at h8
      exact (mul_eq_zero.1 h8).resolve_right hf
    have h8 (z : V) (hz : z ∈ U) : ∃ c : k, z + c • v ∈ H :=
      ⟨-(f z / f v), U.add_mem hz (U.smul_mem _ hv), show f _ = 0 by
        rw [map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hf, add_neg_cancel]⟩
    have h9 : span k (Set.range (H.subtype ∘ b)) = H := by
      rw [Set.range_comp, span_image, b.span_eq, Submodule.map_top, H.range_subtype]
    refine ⟨d + 1, .mkFinConsOfLE v hv b hH.le h7 h8, Fin.cases ⟨m', by simpa using h4 hv, ?_⟩
      fun i => (hb i).imp fun m h => ⟨by simpa using h.1, h.2.trans (span_mono ?_)⟩⟩
    · refine (le_inf h6 hfP).trans (h9.ge.trans (span_mono ?_))
      rintro _ ⟨l, rfl⟩
      exact ⟨l.succ, l.succ_pos, by simp⟩
    · rintro _ ⟨l, hl, rfl⟩
      exact ⟨l.succ, Fin.succ_lt_succ_iff.2 hl, by simp⟩

/-- **Bases adapted to a filtration**, with the deepest vectors first. -/
theorem exists_basis_of_antitone {P : ℕ → Submodule k V} [FiniteDimensional k (P 0)]
    (hP : Antitone P) {n : ℕ} (hn : P n = ⊥) : ∃ (d : ℕ) (b : Basis (Fin d) k (P 0)), ∀ i,
      ∃ m, (b i : V) ∈ P m ∧ P (m + 1) ≤ span k ((fun l => (b l : V)) '' {l | l < i}) := by
  obtain ⟨d, b, hb⟩ := exists_basis_between hP hn _ (P 0) le_rfl 0 (hP zero_le_one) le_rfl
  refine ⟨d, b.reindex Fin.revPerm, fun i => (hb i.rev).imp fun m h => ⟨by simpa using h.1,
    h.2.trans (span_mono ?_)⟩⟩
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨l.rev, Fin.rev_lt_iff.1 hl, by simp⟩

variable {E : Type*} [Ring E] [Algebra k E] {N : Ideal E}

variable (k V N) in
/-- The product `N × V`, and then the powers `N ^ 2`, `N ^ 3`, … of the ideal `N`. -/
def idealPower : ℕ → Submodule k (E × V)
  | 0 => (N.restrictScalars k).prod ⊤
  | m + 1 => ((N ^ (m + 2)).restrictScalars k).prod ⊥

private theorem fst_mem_of_mem_idealPower {m : ℕ} {x : E × V} (hx : x ∈ idealPower k V N m) :
    x.1 ∈ N ^ (m + 1) := by
  cases m with
  | zero =>
    rw [zero_add, Submodule.pow_one]
    exact hx.1
  | succ m => exact hx.1

/-- **Bases adapted to the powers of an ideal**: multiplication by the ideal lowers the index. -/
theorem exists_basis_idealPower [N.IsTwoSided] [FiniteDimensional k E] [FiniteDimensional k V]
    (hN : IsNilpotent N) : ∃ (d : ℕ) (b : Basis (Fin d) k (idealPower k V N 0)), ∀ i, ∀ x ∈ N,
      (x * (b i).1.1, 0) ∈ span k ((fun l => (b l : E × V)) '' {l | l < i}) ∧
        ((b i).1.1 * x, 0) ∈ span k ((fun l => (b l : E × V)) '' {l | l < i}) := by
  have hP : Antitone (idealPower k V N) := antitone_nat_of_succ_le fun m x hx => by
    have h1 := Ideal.pow_le_pow_right (Nat.le_succ _) (fst_mem_of_mem_idealPower hx)
    cases m with
    | zero =>
      rw [zero_add, Submodule.pow_one] at h1
      exact ⟨h1, trivial⟩
    | succ m => exact ⟨h1, hx.2⟩
  obtain ⟨n, hn⟩ := hN
  obtain ⟨d, b, hb⟩ := exists_basis_of_antitone hP (n := n + 1) <| eq_bot_iff.2 fun x hx =>
    Prod.ext (by
      have h1 := Ideal.pow_le_pow_right (m := n) (by omega) (fst_mem_of_mem_idealPower hx)
      rwa [hn] at h1) hx.2
  refine ⟨d, b, fun i x hx => ?_⟩
  obtain ⟨m, h1, h2⟩ := hb i
  replace h1 := fst_mem_of_mem_idealPower h1
  refine ⟨h2 ⟨?_, rfl⟩, h2 ⟨?_, rfl⟩⟩
  · change x * (b i).1.1 ∈ N ^ (m + 1 + 1)
    rw [Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul hx h1
  · change (b i).1.1 * x ∈ N ^ (m + 1 + 1)
    rw [Submodule.pow_succ]
    exact Ideal.mul_mem_mul h1 hx

end SatakeTheory.MainEquivalence
