/-
Rows of neighbours in the bundles of a fat map.
-/
import Canon.Lemmas.Surface.FatGraph.CompositePinching
import Canon.Lemmas.Surface.FatGraph.SubdivideGrowth

/-!
# Rows of neighbours

A pinched turn of a tight map is a row of neighbours in one bundle.

* `Surface.FatGraph.FatMap.PinchedRun.exists_adjacent`: a pinched turn is a row of neighbours.
* `Surface.FatGraph.FatMap.lt_first_pow`, `FatMap.base_pow_eq`: the strands of a row.
* `Surface.FatGraph.FatMap.exists_eq_first_of_between`: no other strand lies inside a row.
-/

noncomputable section

namespace Surface

namespace FatGraph

open FatMap

variable {G H : FatGraph}

/-- A run over a vertex of valence two pinches it. -/
theorem IsTwoValent.pinchedDarts_of_run {g : FatMap G H} {d : G.Dart} (h : IsTwoValent G d)
    (hr : g.PinchedRun d (G.σ d) ∨ g.PinchedRun (G.σ d) d) : g.PinchedDarts d (G.σ d) := by
  have key : ∀ x y, g.PinchedRun x y → G.SameVertex x d →
      g.Pinched (g.first x) (g.first y) := by
    rintro x y ⟨hv, hlt, hu⟩ hxd
    exact ⟨Or.inl ⟨rfl, rfl, hv⟩, hlt, fun u hm h₁ h₂ =>
      h.1 (((hu u hm h₁ h₂).trans hxd).mem_marked.1 hm.2)⟩
  exact hr.imp (key _ _ · (SameVertex.refl G d)) (key _ _ · (sameVertex_σ d).symm)

/-- Neighbours in a row make up a bundle which only their strands meet. -/
theorem FatMap.exists_eq_first_of_between {g : FatMap G H} {a : G.Dart} :
    ∀ (m : ℕ), (∀ i < m, g.Adjacent ((G.σ ^ i) a)) → ∀ u : g.Strands,
      g.lt (g.first a) u → g.lt u (g.first ((G.σ ^ m) a)) →
      ∃ k, k < m ∧ u = g.first ((G.σ ^ k) a) := by
  intro m
  induction m with
  | zero => exact fun _ u h h' => absurd h' (g.lt_asymm (by simpa using h))
  | succ m ih =>
    intro hf u h h'
    have hm := hf m (Nat.lt_succ_self m)
    rw [pow_succ', Equiv.Perm.mul_apply] at h'
    by_cases e : u = g.first ((G.σ ^ m) a)
    · exact ⟨m, Nat.lt_succ_self m, e⟩
    rcases g.lt_total u (g.first ((G.σ ^ m) a))
      ((g.lt_over _ _ h').trans (g.lt_over _ _ hm.1).symm) e with l | l
    · obtain ⟨k, hk, rfl⟩ := ih (fun i hi => hf i (hi.trans (Nat.lt_succ_self m))) u h l
      exact ⟨k, hk.trans (Nat.lt_succ_self m), rfl⟩
    · exact absurd ⟨l, h'⟩ (hm.2 u)

/-- The order along a row of neighbours. -/
theorem FatMap.lt_first_pow {g : FatMap G H} {a : G.Dart} {m : ℕ}
    (hf : ∀ i < m, g.Adjacent ((G.σ ^ i) a)) {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    g.lt (g.first ((G.σ ^ i) a)) (g.first ((G.σ ^ j) a)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := (hf j (by omega)).1
    rw [← Equiv.Perm.mul_apply, ← pow_succ'] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h' | rfl
    · exact g.lt_trans _ _ _ (ih h' (by omega)) h
    · exact h

/-- A pinched turn in a tight map is a row of neighbours. -/
theorem FatMap.PinchedRun.exists_adjacent {g : FatMap G H} (ht : g.IsTight) {x y : G.Dart}
    (hr : g.PinchedRun x y) :
    ∃ m, 0 < m ∧ (G.σ ^ m) x = y ∧ ∀ i < m, g.Adjacent ((G.σ ^ i) x) := by
  induction hn : G.steps x y using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    subst hn
    by_cases hσ : G.σ x = y
    · refine ⟨1, one_pos, by simpa using hσ, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      exact hr.adjacent ht
    · have hv : G.SameVertex (G.σ x) y := Equiv.Perm.sameCycle_apply_left.2 hr.1
      have hlt : G.steps (G.σ x) y < G.steps x y := by
        have h2 := steps_pos hr.1
        have h3 : G.steps x y ≠ 1 := fun e => hσ (by simpa [e] using pow_steps hr.1)
        have : G.steps (G.σ x) y ≤ G.steps x y - 1 := steps_le (by omega) (by
          rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (by omega),
            pow_steps hr.1])
        omega
      obtain ⟨m, hm, hy, hf⟩ := ih _ hlt (hr.tail hσ) rfl
      refine ⟨m + 1, m.succ_pos, by rw [pow_succ, Equiv.Perm.mul_apply, hy], fun i hi => ?_⟩
      obtain _ | i := i
      · exact hr.adjacent ht
      · rw [pow_succ, Equiv.Perm.mul_apply]
        exact hf i (by omega)

/-- The map of a subdivided map makes neighbours of what the map does. -/
theorem FatMap.Adjacent.unit {g : FatMap G H} {a : G.Dart} (h : g.Adjacent a) :
    g.unit.Adjacent (g.first a) := by
  refine ⟨?_, fun u hu => ?_⟩
  · rw [g.σ_first]
    exact h.1
  · rw [g.σ_first] at hu
    exact h.2 u.1 hu

/-- The darts of a row of neighbours have one first image. -/
theorem FatMap.base_pow_eq {g : FatMap G H} {a : G.Dart} {m : ℕ}
    (hf : ∀ i < m, g.Adjacent ((G.σ ^ i) a)) {i : ℕ} (hi : i ≤ m) :
    g.base ((G.σ ^ i) a) = g.base a := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rfl
  · simpa only [over_first, pow_zero, Equiv.Perm.one_apply] using
      (g.lt_over _ _ (lt_first_pow hf h0 hi)).symm

end FatGraph

end Surface

end
