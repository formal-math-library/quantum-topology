/-
A row of edges carried onto one edge.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ConvexFan
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# A path carried onto an edge

The members of a path are sent to points of an edge at equal steps.  Linearly extended this
carries the edges of the path bijectively onto the edge.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.endsWeight`, `pathEdges`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.bijOn_linearCombination_path`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- The weights at the share `r` of the way from `a` to `b`. -/
def endsWeight (a b : X) (r : ℝ) : X → ℝ :=
  Pi.single a (1 - r) + Pi.single b r

/-- The edges of a path. -/
def pathEdges (L : List X) : Set (Finset X) :=
  {s | ∃ p ∈ sidesFrom L, s = {p.1, p.2}}

theorem endsWeight_swap (a b : X) (r : ℝ) : endsWeight b a (1 - r) = endsWeight a b r := by
  rw [endsWeight, endsWeight, sub_sub_cancel, add_comm]

@[simp] theorem endsWeight_zero (a b : X) : endsWeight a b 0 = Pi.single a 1 := by
  simp [endsWeight]

@[simp] theorem endsWeight_one (a b : X) : endsWeight a b 1 = Pi.single b 1 := by
  simp [endsWeight]

variable [Fintype X]

/-- The weights on an edge are those at the shares of the way. -/
theorem mem_weightsOn_pair {a b : X} (hab : a ≠ b) {x : X → ℝ} :
    x ∈ weightsOn ({a, b} : Finset X) ↔ ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ x = endsWeight a b r := by
  constructor
  · rintro ⟨h0, h1, hz⟩
    have hsum : x a + x b = 1 := by
      rw [← Finset.sum_pair hab (f := x), Finset.sum_subset (Finset.subset_univ _)
        fun v _ hv => hz v hv, h1]
    refine ⟨x b, h0 b, by linarith [h0 a], funext fun v => ?_⟩
    by_cases hva : v = a
    · subst hva
      rw [endsWeight, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab]
      linarith
    by_cases hvb : v = b
    · subst hvb
      simp [endsWeight, hva]
    · simp [endsWeight, hva, hvb, hz v (by simp [hva, hvb])]
  · rintro ⟨r, h0, h1, rfl⟩
    refine ⟨fun v => add_nonneg ?_ ?_, ?_, fun v hv => ?_⟩
    · rw [Pi.single_apply]; split_ifs <;> linarith
    · rw [Pi.single_apply]; split_ifs <;> linarith
    · simp [endsWeight, Finset.sum_add_distrib]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [endsWeight, hv.1, hv.2]

omit [Fintype X] in
theorem endsWeight_injective {a b : X} (hab : a ≠ b) :
    Function.Injective (endsWeight a b) := fun r s h => by
  simpa [endsWeight, hab.symm] using congrFun h b

omit [DecidableEq Y] in
theorem linearCombination_endsWeight (f : X → Y → ℝ) (a b : X) (r : ℝ) :
    Fintype.linearCombination ℝ f (endsWeight a b r) = (1 - r) • f a + r • f b := by
  simp [endsWeight]

variable [Fintype Y]

/-- **The edges of the path are carried onto the edge.** -/
theorem bijOn_linearCombination_path {L : List X} (hnd : L.Nodup) {n : ℕ} (hn : 1 ≤ n)
    (hlen : L.length = n + 1) {f : X → Y → ℝ} {a b : Y} (hab : a ≠ b)
    (hf : ∀ (i : ℕ) (h : i < L.length), f L[i] = endsWeight a b (i / n)) :
    BijOn (Fintype.linearCombination ℝ f) (trianglesSpace (pathEdges L))
      (weightsOn ({a, b} : Finset Y)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- the points of the path by their edge and share
  have hrep : ∀ x, x ∈ trianglesSpace (pathEdges L) ↔ ∃ (i : ℕ) (h : i + 1 < L.length) (s : ℝ),
      0 ≤ s ∧ s ≤ 1 ∧ x = endsWeight L[i] L[i + 1] s := fun x => by
    constructor
    · intro hx
      obtain ⟨σ, ⟨p, hp, rfl⟩, hx⟩ := mem_iUnion₂.1 hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      simp only [sidesFrom, List.getElem_zip, List.getElem_tail] at hx ⊢
      have hi' : i + 1 < L.length := by
        simp [sidesFrom] at hi
        omega
      exact ⟨i, hi', (mem_weightsOn_pair fun e =>
        absurd ((List.Nodup.getElem_inj_iff hnd).1 e) (by omega)).1 hx⟩
    · rintro ⟨i, h, s, h0, h1, rfl⟩
      refine mem_iUnion₂.2 ⟨_, ⟨(L[i], L[i + 1]), List.mem_iff_getElem.2 ⟨i, ?_, ?_⟩, rfl⟩,
        (mem_weightsOn_pair fun e =>
          absurd ((List.Nodup.getElem_inj_iff hnd).1 e) (by omega)).2 ⟨s, h0, h1, rfl⟩⟩
      · simp [sidesFrom]; omega
      · simp [sidesFrom]
  have himage : ∀ (i : ℕ) (h : i + 1 < L.length) (s : ℝ),
      Fintype.linearCombination ℝ f (endsWeight L[i] L[i + 1] s) =
        endsWeight a b ((i + s) / n) := fun i h s => by
    rw [linearCombination_endsWeight, hf, hf]
    funext v
    simp only [endsWeight, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    push_cast
    split_ifs <;> field_simp <;> ring
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · obtain ⟨i, h, s, h0, h1, rfl⟩ := (hrep x).1 hx
    rw [himage]
    refine (mem_weightsOn_pair hab).2 ⟨_, by positivity, ?_, rfl⟩
    rw [div_le_one hn0]
    have : (i : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : i + 1 ≤ n)
    linarith
  · obtain ⟨i, h, s, hs0, hs1, rfl⟩ := (hrep x).1 hx
    obtain ⟨j, h', r, hr0, hr1, rfl⟩ := (hrep y).1 hy
    rw [himage, himage] at hxy
    have heq : (i : ℝ) + s = j + r := by
      have := endsWeight_injective hab hxy
      rwa [div_left_inj' hn0.ne'] at this
    rcases lt_trichotomy i j with hij | rfl | hij
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      obtain rfl : s = 1 := by linarith
      obtain rfl : r = 0 := by linarith
      obtain rfl : j = i + 1 := by
        exact_mod_cast (by linarith : (j : ℝ) = i + 1)
      simp
    · rw [show s = r by linarith]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hij
      obtain rfl : r = 1 := by linarith
      obtain rfl : s = 0 := by linarith
      obtain rfl : i = j + 1 := by
        exact_mod_cast (by linarith : (i : ℝ) = j + 1)
      simp
  · obtain ⟨r, hr0, hr1, rfl⟩ := (mem_weightsOn_pair hab).1 hy
    set i := min ⌊r * n⌋₊ (n - 1) with hi
    have hin : i + 1 < L.length := by omega
    have hle : (i : ℝ) ≤ r * n :=
      le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le (by positivity))
    have hge : r * n - i ≤ 1 := by
      rcases min_choice ⌊r * n⌋₊ (n - 1) with e | e <;> rw [hi, e]
      · linarith [Nat.lt_floor_add_one (r * n)]
      · have : ((n - 1 : ℕ) : ℝ) = n - 1 := by push_cast [Nat.cast_sub hn]; ring
        rw [this]
        nlinarith
    refine ⟨_, (hrep _).2 ⟨i, hin, r * n - i, by linarith, hge, rfl⟩, ?_⟩
    rw [himage]
    congr 1
    field_simp
    ring

end LowDimensionalTopology.Tower.Bundle
