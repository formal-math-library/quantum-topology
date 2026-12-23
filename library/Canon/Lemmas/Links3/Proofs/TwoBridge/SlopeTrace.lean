/-
Farey parents and traces of slopes on the four-holed sphere.
-/
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.SlopeTrace
import Canon.Published3.Farey.Parent
import Canon.Published3.Farey.SlopeTrace

/-!
# Farey parents and traces of slopes

The recursion for the trace of a slope of a four-holed sphere goes from a fraction to its Farey
parents.  On primitive vectors it gives the traces found by Euclid's algorithm.

## Main results

* `Published3.Links.SlopeTrace.isSlopeParent_iff`: Farey parents.
* `Published3.Links.SlopeTrace.slopeTrace_eq`: traces of slopes.
-/

namespace Published3.Links.SlopeTrace

open Canon.UnorientedVirtualTangleDiagram Published3.Farey

/-- A slope parent is the Farey parent on the side of the smaller fractions. -/
theorem isSlopeParent_iff (p v : ℤ × ℤ) :
    IsSlopeParent p v ↔ IsParent p v ∧ p.1 * v.2 - p.2 * v.1 = 1 := by
  rw [IsSlopeParent, IsParent, slopeDet, mul_comm p.2 v.1]
  refine ⟨fun ⟨h, h', h1⟩ => ⟨⟨?_, by omega⟩, h1⟩, fun ⟨⟨h, _⟩, h1⟩ => ⟨?_, by omega, h1⟩⟩
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with h | h <;> omega
  · rcases h with h | h <;> nlinarith

variable {R : Type*} [CommRing R]

private theorem slopeDet_add_right (v w : ℤ × ℤ) : slopeDet v (v + w) = slopeDet v w := by
  simp only [slopeDet, Prod.fst_add, Prod.snd_add]
  ring

private theorem slopeDet_add_left (v w : ℤ × ℤ) : slopeDet (v + w) w = slopeDet v w := by
  simp only [slopeDet, Prod.fst_add, Prod.snd_add]
  ring

/-- Traces with the relation of all neighbours are found by Euclid's algorithm. -/
private theorem traceRecursion_eq {κ : R} {τ : ℤ × ℤ → R} (hneg : ∀ v, τ (-v) = τ v)
    (hτ : ∀ v w, (slopeDet v w).natAbs = 1 → τ (v + w) + τ (v - w) = κ - τ v * τ w) {m n : ℕ}
    (h : m.Coprime n) {v w : ℤ × ℤ} (hvw : (slopeDet v w).natAbs = 1) :
    traceRecursion κ (τ v) (τ w) (τ (v - w)) m n = τ (m • v + n • w) := by
  induction hN : m + n using Nat.strong_induction_on generalizing m n v w with
  | _ N ih =>
    have hadd : κ - τ v * τ w - τ (v - w) = τ (v + w) := by rw [← hτ v w hvw]; ring
    rcases m with _ | m
    · obtain rfl : n = 1 := by simpa using h
      simp [traceRecursion]
    rcases n with _ | n
    · obtain rfl : m = 0 := by simpa using h
      simp [traceRecursion]
    rw [traceRecursion, hadd]
    split_ifs with hnm
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hnm
      have := ih (d + (n + 1)) (by omega) (by simpa [add_assoc] using h)
        (show (slopeDet v (v + w)).natAbs = 1 by rwa [slopeDet_add_right]) rfl
      rw [show v - (v + w) = -w by abel, hneg] at this
      rw [Nat.add_sub_cancel, this]
      congr 1
      module
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (not_le.1 hnm).le
      have := ih (m + 1 + d) (by omega) (by simpa [add_assoc] using h)
        (show (slopeDet (v + w) w).natAbs = 1 by rwa [slopeDet_add_left]) rfl
      rw [add_sub_cancel_right] at this
      rw [Nat.add_sub_cancel, this]
      congr 1
      module

/-- **The trace of a slope**, computed from the Farey parents, is the trace found by Euclid's
algorithm, at every primitive vector. -/
theorem slopeTrace_eq (c y : R) {v : ℤ × ℤ} (hv : IsCoprime v.1 v.2) :
    Canon.UnorientedVirtualTangleDiagram.slopeTrace c y v = Published3.Farey.slopeTrace c y v := by
  have key : ∀ s t : ℤ, s.natAbs = 1 → t.natAbs = 1 →
      traceRecursion (2 * c) y 2 (c - y) v.1.natAbs v.2.natAbs =
        Canon.UnorientedVirtualTangleDiagram.slopeTrace c y (v.1.natAbs * s, v.2.natAbs * t) := by
    intro s t hs ht
    have := traceRecursion_eq (slopeTrace_neg c y) (fun v w => slopeTrace_add_add_sub c y)
      (Int.isCoprime_iff_gcd_eq_one.1 hv) (v := (s, 0)) (w := (0, t))
      (by simp [slopeDet, Int.natAbs_mul, hs, ht])
    rw [slopeTrace_of_natAbs_le_one c y (by simp [hs]), slopeTrace_of_natAbs_le_one c y (by simp),
      slopeTrace_of_natAbs_le_one c y (by simp [hs])] at this
    simpa [show s ≠ 0 by omega, show ¬ Even t by rw [← Int.natAbs_even, ht]; decide] using this
  have hsign : ∀ x : ℤ, ∃ s : ℤ, s.natAbs = 1 ∧ x.natAbs * s = x := fun x =>
    (le_total 0 x).elim (fun h => ⟨1, rfl, by omega⟩) fun h => ⟨-1, rfl, by omega⟩
  obtain ⟨s, hs, hs'⟩ := hsign v.1
  obtain ⟨t, ht, ht'⟩ := hsign v.2
  rw [Published3.Farey.slopeTrace, key s t hs ht, hs', ht']

end Published3.Links.SlopeTrace
