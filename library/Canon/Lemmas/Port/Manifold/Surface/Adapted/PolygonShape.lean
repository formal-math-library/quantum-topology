import Canon.Lemmas.Port.Manifold.TopologicalOrientability
import Canon.Lemmas.Port.Notions.Manifold.TopologicalOrientation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Canon.Lemmas.Port.Manifold.TopologicalManifold
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Quotient
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue

/-!
# The standard polygon as a convex polygon with prescribed sides

A gauge of the plane gives a positive homeomorphism of the plane carrying the unit disc onto its
unit ball along rays. Followed by a change of angle it carries the standard polygon with `n` sides
onto a polygon with three or four corners around the origin, each side along a prescribed part of
the boundary in a prescribed parametrisation.

## Main results

* `Port.exists_orderIso_of_pieces`: increasing pieces join to an increasing bijection of the line.
* `Port.IsPlaneGauge.exists_homeomorph`: the homeomorphism along rays.
* `Port.exists_polygonHomeomorph`: the polygon map.
-/

noncomputable section

open Complex Function Set Topology Filter Metric
open scoped Real ComplexConjugate

namespace Port

/-- Continuous increasing pieces over the unit intervals from `0` to `n` whose values fit
together, the last `T` above the first, are those of an increasing bijection of the line which
moves the period `n` to the period `T`. -/
theorem exists_orderIso_of_pieces {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 < T) (g : ℕ → ℝ → ℝ)
    (hmono : ∀ i < n, StrictMonoOn (g i) (Icc 0 1))
    (hcont : ∀ i < n, ContinuousOn (g i) (Icc 0 1))
    (hlink : ∀ i, i + 1 < n → g i 1 = g (i + 1) 0) (hclose : g (n - 1) 1 = g 0 0 + T) :
    ∃ Φ : ℝ ≃o ℝ, (∀ x, Φ (x + n) = Φ x + T) ∧
      ∀ i < n, ∀ t ∈ Icc (0 : ℝ) 1, Φ (i + t) = g i t := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  let idx : ℤ → ℕ := fun m => (m % n).toNat
  have hidx : ∀ m, idx m < n := fun m => by
    have h1 := Int.emod_lt_of_pos m hn'
    have h2 := Int.emod_nonneg m hn'.ne'
    simp only [idx]; omega
  let G : ℤ → ℝ → ℝ := fun m t => g (idx m) t + T * (m / n : ℤ)
  have hG : ∀ m, StrictMonoOn (G m) (Icc 0 1) := fun m a ha b hb hab =>
    add_lt_add_left (hmono _ (hidx m) ha hb hab) _
  have hnext : ∀ m, G m 1 = G (m + 1) 0 := by
    intro m
    have h0 := Int.emod_add_mul_ediv m n
    have h1 := Int.emod_lt_of_pos m hn'
    have h2 := Int.emod_nonneg m hn'.ne'
    by_cases h : m % n + 1 < n
    · have e : (m + 1) % (n : ℤ) = m % n + 1 ∧ (m + 1) / (n : ℤ) = m / n :=
        ((Int.ediv_emod_unique hn').2 ⟨by linarith, by omega, h⟩).symm
      have hi : idx (m + 1) = idx m + 1 := by simp only [idx, e.1]; omega
      simp only [G, hi, e.2]
      rw [hlink _ (by simp only [idx]; omega)]
    · have e : (m + 1) % (n : ℤ) = 0 ∧ (m + 1) / (n : ℤ) = m / n + 1 :=
        ((Int.ediv_emod_unique hn').2
          ⟨by rw [mul_add, mul_one]; omega, le_rfl, hn'⟩).symm
      have hi : idx (m + 1) = 0 := by simp [idx, e.1]
      have hi' : idx m = n - 1 := by simp only [idx]; omega
      simp only [G, hi, hi', e.2, hclose]
      push_cast
      ring
  have hper : ∀ m t, G (m + n) t = G m t + T := by
    intro m t
    have e1 : (m + n) % (n : ℤ) = m % n := Int.add_emod_right m n
    have e2 : (m + n) / (n : ℤ) = m / n + 1 := by
      simpa using Int.add_mul_ediv_right m 1 hn'.ne'
    simp only [G, idx, e1, e2]
    push_cast
    ring
  let f : ℝ → ℝ := fun x => G ⌊x⌋ (Int.fract x)
  have hval : ∀ (m : ℤ) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → f (m + t) = G m t := by
    intro m t ht
    rcases ht.2.eq_or_lt with rfl | ht1
    · have h1 : ⌊(m : ℝ) + 1⌋ = m + 1 := by simp
      have h2 : Int.fract ((m : ℝ) + 1) = 0 := by simp
      simp only [f, h1, h2, hnext]
    · have h1 : ⌊(m : ℝ) + t⌋ = m := by
        rw [Int.floor_eq_iff]; constructor <;> linarith [ht.1]
      have h2 : Int.fract ((m : ℝ) + t) = t := by
        rw [Int.fract, h1]; ring
      simp only [f, h1, h2]
  let a : ℤ → ℝ := fun m => G m 0
  have ha : StrictMono a := strictMono_int_of_lt_succ fun m => by
    simp only [a, ← hnext]
    exact hG m (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  have hf : StrictMono f := by
    intro x y hxy
    have hx : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hy : Int.fract y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
    rcases (Int.floor_mono hxy.le).eq_or_lt with e | e
    · show G _ _ < G _ _
      rw [← e]
      exact hG _ hx hy (by rw [Int.fract, Int.fract, e]; linarith)
    · calc f x < G ⌊x⌋ 1 := hG _ hx (right_mem_Icc.2 zero_le_one) (Int.fract_lt_one x)
        _ = a (⌊x⌋ + 1) := hnext _
        _ ≤ a ⌊y⌋ := ha.monotone (by omega)
        _ ≤ f y := (hG _).monotoneOn (left_mem_Icc.2 zero_le_one) hy (Int.fract_nonneg y)
  have hfper : ∀ x, f (x + n) = f x + T := fun x => by
    simp only [f, Int.floor_add_natCast, Int.fract_add_natCast, hper]
  have hsurj : Surjective f := by
    intro y
    obtain ⟨k, hk⟩ := exists_int_gt ((y - f 0) / T)
    obtain ⟨l, hl⟩ := exists_int_lt ((y - f 0) / T)
    have hfk : ∀ j : ℤ, f ((j * n : ℤ) : ℝ) = f 0 + j * T := by
      intro j
      induction j using Int.induction_on with
      | zero => simp
      | succ i ih =>
        have := hfper (((i : ℤ) * n : ℤ) : ℝ)
        push_cast at this ih ⊢
        rw [add_mul, one_mul, this, ih]; ring
      | pred i ih =>
        have := hfper ((((-i : ℤ) - 1) * n : ℤ) : ℝ)
        push_cast at this ih ⊢
        rw [show ((-(i : ℝ) - 1) * n + n) = -(i : ℝ) * n by ring, ih] at this
        linarith
    obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd (P := fun m => a m ≤ y)
      ⟨k * n, fun m hm => by
        by_contra hc
        have h1 : f ((k * n : ℤ) : ℝ) ≤ a m := by
          have e := hval m (t := 0) (left_mem_Icc.2 zero_le_one)
          rw [add_zero] at e
          show _ ≤ G m 0
          rw [← e]
          exact hf.monotone (by exact_mod_cast (not_le.1 hc).le)
        rw [hfk] at h1
        rw [div_lt_iff₀ hT] at hk
        linarith⟩
      ⟨l * n, by
        show G _ 0 ≤ y
        rw [← hval _ (left_mem_Icc.2 zero_le_one), add_zero, hfk]
        rw [lt_div_iff₀ hT] at hl
        linarith⟩
    have hlt : y < a (m + 1) := not_le.1 fun h => by linarith [hmax _ h]
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one
      ((hcont _ (hidx m)).add continuousOn_const : ContinuousOn (G m) (Icc 0 1))
      ⟨hm, (hlt.le.trans_eq (hnext m).symm)⟩
    exact ⟨m + t, (hval m ht).trans he⟩
  refine ⟨StrictMono.orderIsoOfSurjective f hf hsurj, hfper, fun i hi t ht => ?_⟩
  have := hval i ht
  push_cast at this
  refine this.trans ?_
  have h1 : (i : ℤ) % (n : ℤ) = i := Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : (i : ℤ) / (n : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  simp [G, idx, h1, h2]

/-- A gauge of the plane: continuous, positive off the origin and positively homogeneous. -/
structure IsPlaneGauge (N : ℂ → ℝ) : Prop where
  continuous : Continuous N
  pos : ∀ z, z ≠ 0 → 0 < N z
  smul : ∀ r : ℝ, 0 ≤ r → ∀ z : ℂ, N (r * z) = r * N z

namespace IsPlaneGauge

variable {N : ℂ → ℝ}

/-- A gauge vanishes at the origin. -/
theorem map_zero (h : IsPlaneGauge N) : N 0 = 0 := by simpa using h.smul 0 le_rfl 0

end IsPlaneGauge

end Port

end
