import Canon.Lemmas.ToricCode.SpaceTime
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The minimum-weight decoder of a history of syndromes

The decoder gives to every possible boundary of a history chain an edge set of least size with
that boundary.  Its probability of leaving a chain that does not bound a set of faces tends to
zero for small error probability.
-/

open Finset Filter Topology EdgeTrail

namespace EdgeTrail

variable {V ι : Type*} [DecidableEq V] [Fintype V] [DecidableEq ι] [Fintype ι] (s t : ι → V)

open Classical in
/-- An edge set of least size with the boundary `d`, or the empty set if there is none. -/
noncomputable def minChain (d : V → ZMod 2) : Finset ι :=
  if h : {S : Finset ι | boundary s t (chain S) = d}.toFinset.Nonempty then
    (exists_min_image _ card h).choose
  else ∅

variable {s t}

/-- The chosen edge set has the boundary of any edge set that has it, and is no larger. -/
theorem minChain_spec (E : Finset ι) :
    boundary s t (chain (minChain s t (boundary s t (chain E)))) = boundary s t (chain E) ∧
      ∀ S, boundary s t (chain S) = boundary s t (chain E) →
        #(minChain s t (boundary s t (chain E))) ≤ S.card := by
  classical
  have h : {S : Finset ι | boundary s t (chain S) = boundary s t (chain E)}.toFinset.Nonempty :=
    ⟨E, by simp⟩
  rw [minChain, dif_pos h]
  obtain ⟨h1, h2⟩ := (exists_min_image _ card h).choose_spec
  exact ⟨by simpa using h1, fun S hS => h2 S (by simpa using hS)⟩

/-- The residual of minimum-weight decoding is a cycle. -/
theorem isCycle_symmDiff_minChain (E : Finset ι) :
    IsCycle s t (symmDiff E (minChain s t (boundary s t (chain E)))) := by
  rw [isCycle_iff_boundary_eq_zero]
  intro v
  rw [chain_symmDiff, boundary_add, (minChain_spec E).1, CharTwo.add_self_eq_zero]

/-- Changing the chosen edge set by a cycle does not make it smaller. -/
theorem card_minChain_le (E : Finset ι) {Z : Finset ι} (hZ : IsCycle s t Z) :
    #(minChain s t (boundary s t (chain E))) ≤
      #(symmDiff (minChain s t (boundary s t (chain E))) Z) := by
  refine (minChain_spec E).2 _ (funext fun v => ?_)
  rw [chain_symmDiff, boundary_add, isCycle_iff_boundary_eq_zero.mp hZ, add_zero,
    (minChain_spec E).1]

end EdgeTrail

namespace TorusChain

variable {L T : ℕ} [NeZero L]

open Classical in
/-- The edge sets of the history for which minimum-weight decoding leaves a chain that does not
bound a set of faces. -/
noncomputable def failures (L T : ℕ) [NeZero L] : Finset (Finset (History L T)) :=
  univ.filter fun E => ¬ ∃ x, faceBoundary x = proj (chain E) +
    proj (chain (minChain (histSrc src) (histTgt tgt) (boundary (histSrc src) (histTgt tgt)
      (chain E))))

/-- The failure probability of minimum-weight decoding on the torus with `T` noisy rounds. -/
theorem sum_chainWeight_failures_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hr : 12 * Real.sqrt p < 1) :
    ∑ E ∈ failures L T, chainWeight p E ≤
      (L : ℝ) ^ 2 * (T + 1) * ((12 * Real.sqrt p) ^ L / (1 - 12 * Real.sqrt p)) := by
  refine sum_chainWeight_le_of_minWeight h0 h1 hr _ fun E hE => ?_
  refine ⟨_, isCycle_symmDiff_minChain E, fun Z hZ => card_minChain_le E hZ, ?_⟩
  have := (mem_filter.mp hE).2
  rwa [chain_symmDiff, show proj (chain E + _) = proj (chain E) + proj _ from
    funext fun e => sum_add_distrib]

omit [NeZero L] in
/-- The bound for `L` rounds tends to zero with the size of the torus. -/
theorem tendsto_failure_bound {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ 2 * (L + 1) * (r ^ L / (1 - r))) atTop (𝓝 0) := by
  have h2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := r) (by rwa [abs_of_nonneg h0])
  have h3 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 (r := r) (by rwa [abs_of_nonneg h0])
  have := (h3.add h2).div_const (1 - r)
  simp only [add_zero, zero_div] at this
  refine this.congr fun L => ?_
  ring

end TorusChain
