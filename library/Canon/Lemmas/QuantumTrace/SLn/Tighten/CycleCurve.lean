/-
The closed curve through a cycle of arcs.
-/
import Canon.Lemmas.QuantumTrace.SLn.Tighten.ChordPosition
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# The closed curve through a cycle of arcs

Arcs `α j : ℝ → S`, `j : Fin m`, each continued beyond the parameter `1` by the next one, are
joined to one curve `cycleCurve α` of period `m`, which near every point is one of them.

## Main statements

* `Surface.cycleCurve_eq`: on the interval of an arc, and a margin around it, the curve is the
  arc.
* `Surface.cycleCurve_add_natCast`: the period.
-/

open Set

noncomputable section

namespace Surface

variable {S : Type*} {m : ℕ} [NeZero m]

/-- The place in the cycle of the integer `k`. -/
def cycleIdx (m : ℕ) [NeZero m] (k : ℤ) : Fin m :=
  ⟨(k % (m : ℤ)).toNat, by
    have h1 := Int.emod_nonneg k (Int.natCast_ne_zero.2 (NeZero.ne m))
    have h2 := Int.emod_lt_of_pos k (Int.natCast_pos.2 (NeZero.pos m))
    omega⟩

/-- The place of the next integer is the next place. -/
theorem next_cycleIdx (k : ℤ) : next (cycleIdx m k) = cycleIdx m (k + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := NeZero.pos m; omega⟩
  apply Fin.ext
  rw [next, finRotate_apply, Fin.val_add, Fin.val_one']
  simp only [cycleIdx]
  have h1 := Int.emod_nonneg k (show ((n + 1 : ℕ) : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_nonneg (k + 1) (show ((n + 1 : ℕ) : ℤ) ≠ 0 by omega)
  apply Int.ofNat_inj.1
  push_cast
  rw [Int.toNat_of_nonneg (by exact_mod_cast h1), Int.toNat_of_nonneg (by exact_mod_cast h2)]
  simp only [Int.emod_add_emod, Int.add_emod_emod]

/-- The place of the place is the place itself. -/
theorem cycleIdx_natCast {j : ℕ} (hj : j < m) : cycleIdx m (j : ℤ) = ⟨j, hj⟩ := by
  apply Fin.ext
  simp only [cycleIdx]
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hj)]
  simp

/-- Integers which differ by `m` have the same place. -/
theorem cycleIdx_add_mul (k q : ℤ) : cycleIdx m (k + q * m) = cycleIdx m k := by
  apply Fin.ext
  simp [cycleIdx]

/-- The curve through the arcs. -/
def cycleCurve (α : Fin m → ℝ → S) (u : ℝ) : S :=
  α (cycleIdx m ⌊u⌋) (u - ⌊u⌋)

/-- The arcs are continued by each other beyond their ends. -/
def IsCycleJoin (α : Fin m → ℝ → S) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 ∧ ∀ j x, |x| < ρ → α j (1 + x) = α (next j) x

/-- Near the interval of an arc the curve is the arc. -/
theorem cycleCurve_eq {α : Fin m → ℝ → S} {ρ : ℝ} (h : IsCycleJoin α ρ) (k : ℤ) {u : ℝ}
    (hu : u ∈ Ioo ((k : ℝ) - ρ) (k + 1 + ρ)) : cycleCurve α u = α (cycleIdx m k) (u - k) := by
  obtain ⟨h0, h1, hj⟩ := h
  have hfl := Int.floor_le u
  have hlt := Int.lt_floor_add_one u
  rcases lt_trichotomy ⌊u⌋ k with hk | hk | hk
  · have hk' : ⌊u⌋ = k - 1 := by
      have : (⌊u⌋ : ℝ) > (k : ℝ) - 2 := by linarith [hu.1]
      have : ⌊u⌋ > k - 2 := by exact_mod_cast this
      omega
    rw [cycleCurve, hk', show cycleIdx m k = next (cycleIdx m (k - 1)) by
      rw [next_cycleIdx, sub_add_cancel], ← hj _ (u - k) ?_]
    · congr 1
      push_cast
      ring
    · rw [abs_lt]
      rw [hk'] at hlt
      push_cast at hlt
      constructor <;> linarith [hu.1]
  · rw [cycleCurve, hk]
  · have hk' : ⌊u⌋ = k + 1 := by
      have : (⌊u⌋ : ℝ) < (k : ℝ) + 2 := by linarith [hu.2]
      have : ⌊u⌋ < k + 2 := by exact_mod_cast this
      omega
    rw [cycleCurve, hk', ← next_cycleIdx, ← hj _ _ ?_]
    · congr 1
      push_cast
      ring
    · rw [abs_lt]
      rw [hk'] at hfl
      push_cast at hfl ⊢
      constructor <;> linarith [hu.2]

/-- The curve has period `m`. -/
theorem cycleCurve_add_natCast (α : Fin m → ℝ → S) (u : ℝ) :
    cycleCurve α (u + m) = cycleCurve α u := by
  have h1 := cycleIdx_add_mul (m := m) ⌊u⌋ 1
  rw [one_mul] at h1
  unfold cycleCurve
  rw [Int.floor_add_natCast, h1]
  congr 1
  push_cast
  ring

end Surface
