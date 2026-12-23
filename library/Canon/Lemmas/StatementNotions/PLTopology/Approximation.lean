/-
Approximation by piecewise-linear functions.
-/
import Canon.Lemmas.StatementNotions.PLTopology.Affine
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Approximation by piecewise-linear functions

The piecewise-linear functions are dense among the continuous functions on a compact set.

## Main results

* `PLTopology.exists_isPLOn_abs_sub_lt`: the approximation.
* `PLTopology.exists_isPLOn_abs_sub_lt_of_nonneg`: that of a function that is nowhere negative by
  functions that vanish where it does.
-/

open Set

namespace PLTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} [CompactSpace X]

/-- Continuous functions on compact sets are near to piecewise-linear ones. -/
theorem exists_isPLOn_abs_sub_lt (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, IsPLOn g univ ∧ ∀ x : X, |g x - f x| < ε := by
  let L : Set C(X, ℝ) := {f | ∃ g : E → ℝ, IsPLOn g univ ∧ ∀ x : X, g x = f x}
  have hL : closure L = ⊤ := by
    refine ContinuousMap.sublattice_closure_eq_top L ⟨0, 0, isPLOn_const 0 _, fun _ => rfl⟩ ?_ ?_
      fun v x y => ?_
    · rintro f ⟨g, hg, hgf⟩ f' ⟨g', hg', hgf'⟩
      exact ⟨_, hg.min hg', fun x => by rw [hgf, hgf']; rfl⟩
    · rintro f ⟨g, hg, hgf⟩ f' ⟨g', hg', hgf'⟩
      exact ⟨_, hg.max hg', fun x => by rw [hgf, hgf']; rfl⟩
    · rcases eq_or_ne x y with rfl | hxy
      · exact ⟨.const X (v x), ⟨_, isPLOn_const (v x) _, fun _ => rfl⟩, rfl, rfl⟩
      obtain ⟨l, hl⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) (Subtype.coe_ne_coe.2 hxy)
      let a : E →L[ℝ] ℝ := ((v y - v x) / (l y - l x)) • l
      have ha : IsPLOn (fun z => v x - a x + a z) univ := (isPLOn_const _ _).add
        (isPLOn_continuousAffineMap a.toContinuousAffineMap univ)
      refine ⟨⟨fun z => v x - a x + a z, by fun_prop⟩, ⟨_, ha, fun _ => rfl⟩, by simp, ?_⟩
      have : l y - l x ≠ 0 := sub_ne_zero.2 hl.symm
      simp only [a, ContinuousMap.coe_mk, smul_apply, smul_eq_mul]
      field_simp
      ring
  obtain ⟨k, ⟨g, hg, hgk⟩, hk⟩ := Metric.mem_closure_iff.1 (hL.ge (mem_univ f)) ε hε
  refine ⟨g, hg, fun x => ?_⟩
  rw [hgk, ← Real.dist_eq, dist_comm]
  exact (ContinuousMap.dist_apply_le_dist x).trans_lt hk

/-- Continuous functions that are nowhere negative are near to piecewise-linear ones that vanish
where they do. -/
theorem exists_isPLOn_abs_sub_lt_of_nonneg {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, IsPLOn g univ ∧ (∀ x, 0 ≤ g x) ∧
      ∀ x : X, |g x - f x| < ε ∧ (f x = 0 → g x = 0) := by
  obtain ⟨g, hg, hgf⟩ := exists_isPLOn_abs_sub_lt f (half_pos hε)
  refine ⟨fun x => max (g x - ε / 2) 0, (hg.sub (isPLOn_const _ _)).max (isPLOn_const _ _),
    fun x => le_max_right _ _, fun x => ?_⟩
  have h := abs_lt.1 (hgf x)
  have h0 := hf x
  constructor
  · rw [abs_lt]
    rcases max_cases (g x - ε / 2) 0 with h' | h' <;> constructor <;> linarith
  · intro hx
    exact max_eq_right (by linarith)

end PLTopology
