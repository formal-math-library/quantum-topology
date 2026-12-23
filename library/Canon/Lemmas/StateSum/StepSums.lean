/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Sums over the runs of a changing step

States run through finite sets that change with the time, with a weight for every step.  The sum
over the runs between two states composes like a product of matrices; the sum over closed runs
is its trace.  This is how a state sum of a layered space is regrouped into segments.

## Main definitions

* `StateSum.stepSum`: the sum over the runs of a given length.

## Main results

* `StateSum.stepSum_add`: two runs in turn.
* `StateSum.stepSum_mul`: runs in blocks of one length.
* `StateSum.stepSum_map`: states named anew at every time.
* `StateSum.sum_stepSum_smul_eq`: vectors carried back along the runs.
* `StateSum.sum_closedRuns`, `StateSum.sum_closedRuns_of_ne_zero`: the sum over closed runs.
-/

noncomputable section

namespace StateSum

variable {X R : Type*} [CommSemiring R]

open scoped Classical in
/-- The sum, over the runs of `m` steps from `x` at the time `p` to `y` through states in the
sets `B`, of the products of the weights of the steps. -/
def stepSum (B : ℕ → Finset X) (step : ℕ → X → X → R) (p : ℕ) : ℕ → X → X → R
  | 0, x, y => if x = y then 1 else 0
  | m + 1, x, y => ∑ z ∈ B (p + m), stepSum B step p m x z * step (p + m) z y

variable (B : ℕ → Finset X) (step : ℕ → X → X → R)

/-- One step. -/
theorem stepSum_one (p : ℕ) {x y : X} (hx : x ∈ B p) : stepSum B step p 1 x y = step p x y := by
  classical
  simp [stepSum, hx]

/-- A run depends only on the sets and steps during it. -/
theorem stepSum_congr {B' : ℕ → Finset X} {step' : ℕ → X → X → R} {p : ℕ} :
    ∀ {m : ℕ}, (∀ q, p ≤ q → q < p + m → B q = B' q) →
      (∀ q, p ≤ q → q < p + m → ∀ x y, step q x y = step' q x y) →
      ∀ x y, stepSum B step p m x y = stepSum B' step' p m x y
  | 0, _, _, _, _ => rfl
  | m + 1, hB, hs, x, y => by
    simp only [stepSum]
    rw [hB _ (Nat.le_add_right p m) (by omega)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [stepSum_congr (m := m) (fun q h₁ h₂ => hB q h₁ (by omega))
      (fun q h₁ h₂ => hs q h₁ (by omega)) x z, hs _ (Nat.le_add_right p m) (by omega)]

/-- **Two runs in turn.** -/
theorem stepSum_add (p m : ℕ) : ∀ (m' : ℕ) {x y : X}, y ∈ B (p + m + m') →
    stepSum B step p (m + m') x y =
      ∑ z ∈ B (p + m), stepSum B step p m x z * stepSum B step (p + m) m' z y
  | 0, x, y, hy => by
    classical
    simp only [stepSum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Nat.add_zero] at hy ⊢
    rw [if_pos hy]
  | m' + 1, x, y, _ => by
    rw [← Nat.add_assoc]
    simp only [stepSum]
    rw [← Nat.add_assoc]
    rw [Finset.sum_congr rfl fun z hz => by rw [stepSum_add p m m' hz, Finset.sum_mul],
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => mul_assoc _ _ _

/-- **Runs in blocks of one length.** -/
theorem stepSum_mul (p c : ℕ) : ∀ (m : ℕ) {x y : X}, y ∈ B (p + c * m) →
    stepSum B step p (c * m) x y =
      stepSum (fun j => B (p + c * j)) (fun j => stepSum B step (p + c * j) c) 0 m x y
  | 0, x, y, _ => rfl
  | m + 1, x, y, hy => by
    rw [Nat.mul_succ] at hy ⊢
    rw [stepSum_add B step p (c * m) c (by rwa [Nat.add_assoc])]
    simp only [stepSum, Nat.zero_add]
    exact Finset.sum_congr rfl fun z hz => by rw [stepSum_mul p c m hz]

open scoped Classical in
/-- **States named anew at every time.** -/
theorem stepSum_map {Y : Type*} (e : ℕ → Y ≃ X) (p : ℕ) : ∀ (m : ℕ) (x y : Y),
    stepSum (fun q => (B q).map (e q).symm.toEmbedding)
        (fun q x y => step q (e q x) (e (q + 1) y)) p m x y =
      stepSum B step p m (e p x) (e (p + m) y)
  | 0, x, y => by simp [stepSum]
  | m + 1, x, y => by
    simp only [stepSum, Finset.sum_map, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [stepSum_map e p m x ((e (p + m)).symm z), Equiv.apply_symm_apply, Nat.add_assoc]

/-- **Vectors carried back along the runs**: when every step carries the vectors `T (t + 1)` of
some states back to those of `T t`, so do the runs. -/
theorem sum_stepSum_smul_eq {Q Z : Type*} [AddCommMonoid Q] [Module R Q] :
    ∀ (m p : ℕ) (c : ℕ → Z → X) (T : ℕ → Z → Q),
    (∀ t < m, ∀ z, c t z ∈ B (p + t) → ∀ F : X → Q,
      (∀ z', c (t + 1) z' ∈ B (p + t + 1) → F (c (t + 1) z') = T (t + 1) z') →
      ∑ y ∈ B (p + t + 1), step (p + t) (c t z) y • F y = T t z) →
    ∀ z, c 0 z ∈ B p → ∀ F : X → Q,
      (∀ z', c m z' ∈ B (p + m) → F (c m z') = T m z') →
      ∑ y ∈ B (p + m), stepSum B step p m (c 0 z) y • F y = T 0 z
  | 0, p, c, T, _, z, hz, F, hF => by
    rw [Nat.add_zero] at hF ⊢
    rw [Finset.sum_eq_single_of_mem _ hz fun y _ hy => by simp [stepSum, Ne.symm hy]]
    simp [stepSum, hF z hz]
  | m + 1, p, c, T, h, z, hz, F, hF => by
    have hstep := h 0 m.succ_pos z hz
      (fun u => ∑ y ∈ B (p + 1 + m), stepSum B step (p + 1) m u y • F y) fun z' hz' =>
      sum_stepSum_smul_eq m (p + 1) (fun t => c (t + 1)) (fun t => T (t + 1))
        (fun t ht z'' => by
          have := h (t + 1) (Nat.succ_lt_succ ht) z''
          simpa only [Nat.add_assoc, Nat.add_comm 1] using this)
        z' hz' F (fun z'' => by simpa only [Nat.add_assoc, Nat.add_comm 1] using hF z'')
    rw [← hstep, show p + (m + 1) = p + 1 + m by omega]
    simp only [Nat.add_zero, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Nat.add_comm m 1, stepSum_add B step p 1 m hy, Finset.sum_smul]
    exact Finset.sum_congr rfl fun u _ => by rw [stepSum_one B step p hz]

open scoped Classical in
/-- The runs between two states as sequences of states. -/
theorem stepSum_eq_sum : ∀ (m : ℕ) {x y : X}, x ∈ B 0 → y ∈ B m →
    stepSum B step 0 m x y =
      ∑ S ∈ (Fintype.piFinset fun k : Fin (m + 1) => B k).filter
          (fun S => S 0 = x ∧ S (Fin.last m) = y),
        ∏ k : Fin m, step k (S k.castSucc) (S k.succ)
  | 0, x, y, hx, _ => by
    have hset : (Fintype.piFinset fun k : Fin 1 => B k).filter
        (fun S => S 0 = x ∧ S (Fin.last 0) = y) = if x = y then {fun _ => x} else ∅ := by
      ext S
      simp only [Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨-, h₀, h₁⟩
        rw [if_pos (h₀.symm.trans h₁), Finset.mem_singleton]
        exact funext fun k => by rw [Subsingleton.elim k 0, h₀]
      · intro h
        split_ifs at h with e
        · rw [Finset.mem_singleton] at h
          subst h
          exact ⟨fun k => by rwa [show (k : ℕ) = 0 by omega], rfl, e⟩
        · exact absurd h (Finset.notMem_empty S)
    rw [hset, stepSum]
    split_ifs <;> simp
  | m + 1, x, y, hx, hy => by
    simp only [stepSum, Nat.zero_add]
    rw [Finset.sum_congr rfl fun z hz => by rw [stepSum_eq_sum m hx hz, Finset.sum_mul]]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => Fin.snoc p.2 y)
      (fun S _ => ⟨S (Fin.last m).castSucc, fun k => S k.castSucc⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨z, S⟩ h
      simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at h ⊢
      refine ⟨fun k => ?_, by rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact h.2.2.1,
        Fin.snoc_last ..⟩
      induction k using Fin.lastCases with
      | last => rwa [Fin.snoc_last, Fin.val_last]
      | cast k => rw [Fin.snoc_castSucc, Fin.val_castSucc]; exact h.2.1 k
    · intro S h
      simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at h ⊢
      refine ⟨by simpa using h.1 (Fin.last m).castSucc, fun k => by simpa using h.1 k.castSucc, ?_,
        trivial⟩
      rw [Fin.castSucc_zero]
      exact h.2.1
    · rintro ⟨z, S⟩ h
      simp only [Finset.mem_sigma, Finset.mem_filter] at h
      simp only [Fin.snoc_castSucc, h.2.2.2]
    · intro S h
      simp only [Finset.mem_filter] at h
      funext k
      induction k using Fin.lastCases with
      | last => rw [Fin.snoc_last, h.2.2]
      | cast k => rw [Fin.snoc_castSucc]
    · rintro ⟨z, S⟩ h
      simp only [Finset.mem_sigma, Finset.mem_filter] at h
      rw [Fin.prod_univ_castSucc]
      simp only [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, h.2.2.2,
        Fin.val_castSucc, Fin.val_last]

open scoped Classical in
/-- **The sum over closed runs is a trace.** -/
theorem sum_closedRuns (m : ℕ) (e : X → X) :
    ∑ S ∈ (Fintype.piFinset fun k : Fin (m + 1) => B k).filter
        (fun S => S (Fin.last m) = e (S 0)),
      ∏ k : Fin m, step k (S k.castSucc) (S k.succ) =
      ∑ x ∈ (B 0).filter (fun x => e x ∈ B m), stepSum B step 0 m x (e x) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Fin (m + 1) → X => S 0)
    (t := (B 0).filter fun x => e x ∈ B m)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter] at hx
    rw [stepSum_eq_sum B step m hx.1 hx.2]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h, h₁⟩, h₀⟩
      exact ⟨h, h₀, h₀ ▸ h₁⟩
    · rintro ⟨h, h₀, h₁⟩
      exact ⟨⟨h, h₁.trans (congrArg e h₀.symm)⟩, h₀⟩
  · intro S hS
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hS ⊢
    refine ⟨hS.1 0, hS.2 ▸ ?_⟩
    simpa using hS.1 (Fin.last m)

open scoped Classical in
/-- **The sum over closed runs in larger sets is the trace in smaller ones**, when the runs with
a nonzero weight stay in the smaller sets. -/
theorem sum_closedRuns_of_ne_zero (m : ℕ) (e : X → X) {A : ℕ → Finset X}
    {s : Finset (Fin (m + 1) → X)}
    (hs : ∀ S, S ∈ s ↔ (∀ k : Fin (m + 1), S k ∈ A k) ∧ S (Fin.last m) = e (S 0))
    {g : (Fin (m + 1) → X) → R}
    (hg : ∀ S, g S = ∏ k : Fin m, step k (S k.castSucc) (S k.succ))
    (hBA : ∀ k ≤ m, B k ⊆ A k) (hne : ∀ S ∈ s, g S ≠ 0 → ∀ k : Fin (m + 1), S k ∈ B k)
    (hend : ∀ x ∈ B 0, e x ∈ B m) :
    ∑ S ∈ s, g S = ∑ x ∈ B 0, stepSum B step 0 m x (e x) := by
  conv_rhs => rw [← Finset.filter_true_of_mem hend, ← sum_closedRuns B step m e]
  refine ((Finset.sum_subset (fun S hS => ?_) fun S hS hS' => ?_).symm).trans
    (Finset.sum_congr rfl fun S _ => hg S)
  · simp only [Finset.mem_filter, Fintype.mem_piFinset] at hS
    exact (hs S).2 ⟨fun k => hBA k (Nat.le_of_lt_succ k.isLt) (hS.1 k), hS.2⟩
  · by_contra h
    exact hS' (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 (hne S hS h), ((hs S).1 hS).2⟩)

end StateSum

end
