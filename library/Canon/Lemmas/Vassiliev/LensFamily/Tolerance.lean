/-
The tolerances for the polygon of a normal form.
-/
import Canon.Lemmas.Vassiliev.LensFamily.Transversal
import Canon.Lemmas.Braid.ConfLoop

/-!
# The tolerances for the polygon of a normal form

Positive bounds, by continuity and finiteness, for the constants of the polygon of a normal
form.
-/

open scoped Manifold ContDiff

namespace Vassiliev

open PolyLink Knot

variable {k : ℕ}

/-- Points horizontally near two points at different angles are at different angles. -/
theorem exists_pos_cross2_ne {p p' : R3} (h : cross2 p p' ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ z z' : R3, |z 0 - p 0| ≤ r → |z 1 - p 1| ≤ r → |z' 0 - p' 0| ≤ r →
      |z' 1 - p' 1| ≤ r → cross2 z z' ≠ 0 := by
  have hopen : IsOpen {u : (ℝ × ℝ) × (ℝ × ℝ) | u.1.1 * u.2.2 - u.1.2 * u.2.1 ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen ((p 0, p 1), (p' 0, p' 1)) h
  refine ⟨ε / 2, by positivity, fun z z' h0 h1 h0' h1' => ?_⟩
  have hmem : ((z 0, z 1), (z' 0, z' 1)) ∈ Metric.ball ((p 0, p 1), (p' 0, p' 1)) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    simp only [Real.dist_eq, max_lt_iff]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  exact hball hmem

/-- A common tolerance for the angles of finitely many points at pairwise different angles. -/
theorem exists_pos_forall_cross2_ne {p : Fin k → R3}
    (h : ∀ l l', l ≠ l' → cross2 (p l) (p l') ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ l l', l ≠ l' → ∀ z z' : R3, |z 0 - p l 0| ≤ r → |z 1 - p l 1| ≤ r →
      |z' 0 - p l' 0| ≤ r → |z' 1 - p l' 1| ≤ r → cross2 z z' ≠ 0 := by
  have hex : ∀ q : Fin k × Fin k, ∃ r : ℝ, 0 < r ∧ (q.1 ≠ q.2 → ∀ z z' : R3,
      |z 0 - p q.1 0| ≤ r → |z 1 - p q.1 1| ≤ r → |z' 0 - p q.2 0| ≤ r →
      |z' 1 - p q.2 1| ≤ r → cross2 z z' ≠ 0) := by
    intro q
    by_cases hq : q.1 = q.2
    · exact ⟨1, one_pos, fun hne => absurd hq hne⟩
    · obtain ⟨r, hr, H⟩ := exists_pos_cross2_ne (h q.1 q.2 hq)
      exact ⟨r, hr, fun _ => H⟩
  choose r hr H using hex
  obtain ⟨δ, hδ, hle⟩ := Braid.exists_pos_le_of_finite r hr
  refine ⟨δ, hδ, fun l l' hne z z' h0 h1 h0' h1' => ?_⟩
  exact H (l, l') hne z z' (h0.trans (hle _)) (h1.trans (hle _)) (h0'.trans (hle _))
    (h1'.trans (hle _))

/-- A continuous function is within a tolerance of its value at a point, near the point. -/
theorem exists_pos_forall_abs_sub_le {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t - c| ≤ δ → |f t - f c| ≤ ε := by
  obtain ⟨δ, hδ, H⟩ := Metric.continuousAt_iff.1 hf.continuousAt ε hε
  refine ⟨δ / 2, by positivity, fun t ht => ?_⟩
  have h1 : dist t c < δ := by
    rw [Real.dist_eq]
    linarith
  have h2 := H h1
  rw [Real.dist_eq] at h2
  exact h2.le

/-- The coordinates of a continuous curve in `ℝ³` are continuous. -/
theorem continuous_coord {κ : ℝ → R3} (hκ : Continuous κ) (i : Fin 3) :
    Continuous fun t => κ t i := by
  fun_prop

end Vassiliev
