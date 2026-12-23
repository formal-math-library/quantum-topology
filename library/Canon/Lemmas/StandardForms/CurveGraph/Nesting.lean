/-
Nested sets of vertices and the rate at which an automorphism moves a point.
-/
import Mathlib.Algebra.Order.Group.End
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.RCLike.Basic

/-!
# The rate of nesting

If an automorphism `e` of a connected graph carries a set `U` into itself and the neighbours of
`e ^ N` of a point of `U` stay in `U`, then a point of `U` is moved by `e ^ k` at least `k / N` up
to a constant, as soon as some point lies outside `U`.  The rate depends on `N` alone.

* `StandardForms.CurveGraph.exists_div_sub_le_dist_of_nesting`.
-/

namespace StandardForms.CurveGraph

variable {V : Type*} {Γ : SimpleGraph V} {e : Γ ≃g Γ} {U : Set V} {N : ℕ}

/-- A set carried into itself by an automorphism is carried into itself by its powers. -/
theorem pow_apply_mem (hU : ∀ u ∈ U, e u ∈ U) {u : V} (hu : u ∈ U) : ∀ k : ℕ, (e ^ k) u ∈ U
  | 0 => by simpa using hu
  | k + 1 => by
    rw [pow_succ', RelIso.mul_apply]
    exact hU _ (pow_apply_mem hU hu k)

/-- A walk shorter than the depth of its start stays in the set. -/
theorem mem_of_walk_of_depth (hU : ∀ u ∈ U, e u ∈ U)
    (hadj : ∀ u ∈ U, ∀ v, Γ.Adj ((e ^ N) u) v → v ∈ U) {x y : V} (w : Γ.Walk x y) :
    ∀ m : ℕ, w.length ≤ m → x ∈ (e ^ (m * N)) '' U → y ∈ U := by
  induction w with
  | nil =>
    rintro m - ⟨u, hu, rfl⟩
    exact pow_apply_mem hU hu _
  | @cons x z y h q ih =>
    rintro m hm ⟨u, hu, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by rintro rfl; simp at hm)
    rw [Nat.succ_mul, pow_add, RelIso.mul_apply] at h
    refine ih m (by simpa using hm) ⟨(e ^ (m * N)).symm z, hadj u hu _ ?_, by simp⟩
    rw [← (e ^ (m * N)).map_rel_iff]
    simpa using h

/-- **Nesting moves points at the rate `1 / N`.** -/
theorem exists_div_sub_le_dist_of_nesting (hG : Γ.Connected) (hN : 0 < N)
    (hU : ∀ u ∈ U, e u ∈ U) (hadj : ∀ u ∈ U, ∀ v, Γ.Adj ((e ^ N) u) v → v ∈ U)
    {α γ : V} (hα : α ∈ U) (hγ : γ ∉ U) :
    ∃ b : ℝ, ∀ k : ℕ, (k : ℝ) / N - b ≤ Γ.dist α ((e ^ k) α) := by
  refine ⟨Γ.dist γ α + 1, fun k => ?_⟩
  have hfar : k / N < Γ.dist ((e ^ k) α) γ := by
    by_contra! hle
    obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist ((e ^ k) α) γ
    refine hγ (mem_of_walk_of_depth hU hadj w (k / N) (hw.trans_le hle)
      ⟨(e ^ (k % N)) α, pow_apply_mem hU hα _, ?_⟩)
    rw [← RelIso.mul_apply, ← pow_add, Nat.div_add_mod' k N]
  have htri : Γ.dist γ ((e ^ k) α) ≤ Γ.dist γ α + Γ.dist α ((e ^ k) α) := hG.dist_triangle
  have hle : k < (Γ.dist γ α + Γ.dist α ((e ^ k) α) + 1) * N :=
    (Nat.div_lt_iff_lt_mul hN).1 (by rw [SimpleGraph.dist_comm] at hfar; omega)
  have h2 : (k : ℝ) ≤ (Γ.dist γ α + Γ.dist α ((e ^ k) α) + 1) * N := by exact_mod_cast hle.le
  linarith [(div_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)).2 h2]

end StandardForms.CurveGraph
