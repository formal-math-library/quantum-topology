/-
A periodic curve cut at the finitely many times it meets a set.
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Card

/-!
# Cut times of a periodic curve

A curve of period one that meets a set at finitely many times of a period, and at one at least,
is cut by them into segments that miss the set inside.

## Main results

* `Manifold3.SeifertIsotopy.exists_cut_times`
-/

open Set Function

namespace Manifold3.SeifertIsotopy

/-- **The cut times.** -/
theorem exists_cut_times {X : Type*} {e : ℝ → X} (hper : Periodic e 1) {S : Set X}
    (hfin : {t ∈ Ico (0 : ℝ) 1 | e t ∈ S}.Finite) (hne : ∃ t, e t ∈ S) :
    ∃ (n : ℕ) (ν : ℕ → ℝ), 0 < n ∧ StrictMono ν ∧ (∀ i, ν (i + n) = ν i + 1) ∧
      ν 0 ∈ Ico (0 : ℝ) 1 ∧ (∀ i < n, ν i ∈ Ico (0 : ℝ) 1) ∧
      {t ∈ Ico (0 : ℝ) 1 | e t ∈ S}.ncard = n ∧
      (∀ i, e (ν i) ∈ S) ∧ ∀ i, ∀ t ∈ Ioo (ν i) (ν (i + 1)), e t ∉ S := by
  classical
  set T := hfin.toFinset
  set n := T.card with hn
  have hmem : ∀ t, t ∈ T ↔ t ∈ Ico (0 : ℝ) 1 ∧ e t ∈ S := fun t => hfin.mem_toFinset
  have hpos : 0 < n := by
    obtain ⟨t, ht⟩ := hne
    refine Finset.card_pos.2 ⟨Int.fract t, (hmem _).2 ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_⟩⟩
    have := hper.sub_int_mul_eq ⌊t⌋ (x := t)
    rw [mul_one, Int.self_sub_floor] at this; rwa [this]
  let f := T.orderEmbOfFin hn.symm
  have hf : ∀ j : Fin n, f j ∈ Ico (0 : ℝ) 1 ∧ e (f j) ∈ S := fun j =>
    (hmem _).1 (T.orderEmbOfFin_mem _ j)
  set ν : ℕ → ℝ := fun i => f ⟨i % n, Nat.mod_lt _ hpos⟩ + (i / n : ℕ) with hν
  have hνlt : ∀ i < n, ν i = f ⟨i % n, Nat.mod_lt _ hpos⟩ := fun i hi => by
    simp [hν, Nat.div_eq_of_lt hi]
  have hshift : ∀ i, ν (i + n) = ν i + 1 := fun i => by
    simp only [hν, Nat.add_mod_right, Nat.add_div_right _ hpos]
    push_cast
    ring
  have hmono : StrictMono ν := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    simp only [hν]
    rcases lt_or_ge (i % n + 1) n with h | h
    · have h1 : (i + 1) % n = i % n + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt h]
      have h2 : (i + 1) / n = i / n := Nat.succ_div_of_not_dvd fun hd => by
        have := Nat.mod_eq_zero_of_dvd hd
        omega
      rw [h2]
      gcongr 1
      exact f.strictMono (by simp [Fin.lt_def, h1])
    · have h2 : (i + 1) / n = i / n + 1 := Nat.succ_div_of_dvd <| by
        have hlt := Nat.mod_lt i hpos
        refine ⟨i / n + 1, ?_⟩
        have := Nat.div_add_mod i n
        rw [Nat.mul_add, mul_one]
        omega
      rw [h2]
      push_cast
      linarith [(hf ⟨i % n, Nat.mod_lt _ hpos⟩).1.2, (hf ⟨(i + 1) % n, Nat.mod_lt _ hpos⟩).1.1]
  refine ⟨n, ν, hpos, hmono, hshift, hνlt 0 hpos ▸ (hf _).1, fun i hi => hνlt i hi ▸ (hf _).1,
    ncard_eq_toFinset_card _ hfin, fun i => ?_, fun i t ht hS => ?_⟩
  · show e (f _ + (i / n : ℕ)) ∈ S
    have := hper.nat_mul (i / n) (f ⟨i % n, Nat.mod_lt _ hpos⟩)
    rw [mul_one] at this
    rw [this]
    exact (hf _).2
  · -- the time is a cut time, but none lies between neighbours
    obtain ⟨j, hj⟩ : ∃ j : Fin n, f j = Int.fract t := by
      have hr : Int.fract t ∈ T := (hmem _).2 ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, by
        have := hper.sub_int_mul_eq ⌊t⌋ (x := t)
        rw [mul_one, Int.self_sub_floor] at this
        rwa [this]⟩
      rw [← T.image_orderEmbOfFin_univ hn.symm, Finset.mem_image] at hr
      obtain ⟨j, -, hj⟩ := hr
      exact ⟨j, hj⟩
    have hν0 : (0 : ℝ) ≤ ν i := by
      simp only [hν]
      linarith [(hf ⟨i % n, Nat.mod_lt _ hpos⟩).1.1, (Nat.cast_nonneg (i / n) : (0 : ℝ) ≤ (i / n : ℕ))]
    have hfl : 0 ≤ ⌊t⌋ := Int.floor_nonneg.2 (hν0.trans ht.1.le)
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le hfl
    have htν : t = ν (j + q * n) := by
      simp only [hν, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2, Nat.add_mul_div_right _ _ hpos,
        Nat.div_eq_of_lt j.2, zero_add, Fin.eta, hj]
      rw [Int.fract, hq]
      push_cast
      ring
    rw [htν] at ht
    have := hmono.lt_iff_lt.1 ht.1
    have := hmono.lt_iff_lt.1 ht.2
    omega

end Manifold3.SeifertIsotopy
