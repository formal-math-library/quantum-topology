/-
The volume budget of a bubbling-off solution on a bounded horizon.
-/
import Canon.Lemmas.Riemannian.Geometrisation.VolumeDecay
import Canon.Lemmas.Riemannian.Global.Variation

/-!
# Finitely many surgeries before a horizon

With `R ≥ -n / (2 (t + d))` the normalised volume `V (t + d) ^ (-n/2)` does not increase along the
flow. A surgery before time `T` that removes the volume `v` lowers it by at least
`v (T + d) ^ (-n/2)`. So an induction over bubbling-off solutions on `[0, T]` is an induction on
this budget.

* `Riemannian.Surgery.induction_on_budget`: induction on a non-negative budget that drops by a
  definite amount.
* `Riemannian.Surgery.normalisedVolume_add_le`: the drop at a surgery after a smooth flow.
-/

open Bundle Set
open scoped Manifold ContDiff

namespace Riemannian.Surgery

/-- **Induction on a budget.** If the budget is nowhere negative and a property holds at a state
once it holds at all states whose budget is smaller by `v > 0`, then it holds everywhere. -/
theorem induction_on_budget {S : Type*} {P : S → Prop} {budget : S → ℝ} {v : ℝ} (hv : 0 < v)
    (hnonneg : ∀ s, 0 ≤ budget s)
    (hstep : ∀ s, (∀ s', budget s' + v ≤ budget s → P s') → P s) (s : S) : P s := by
  suffices h : ∀ (k : ℕ) (s : S), budget s < k * v → P s by
    obtain ⟨k, hk⟩ := exists_nat_gt (budget s / v)
    exact h k s ((div_lt_iff₀ hv).1 hk)
  intro k
  induction k with
  | zero => exact fun s hs => absurd hs (by simpa using hnonneg s)
  | succ k ih => exact fun s hs => hstep s fun s' hs' => ih s' (by push_cast at hs; linarith)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {a b d T v V : ℝ}

/-- **The budget after a surgery.** Let a flow on `[a, b]`, `b ≤ T`, have `R ≥ -n / (2 (a + d))`
at time `a`. A volume `V` with `V + v` at most the volume at time `b` has normalised value at most
the initial one less `v (T + d) ^ (-n/2)`. -/
theorem normalisedVolume_add_le (h : IsRicciFlowOn g (Icc a b)) (hn : 0 < n) (hd : 0 < a + d)
    (hbT : b ≤ T) (h0 : ∀ x, -(n : ℝ) / (2 * (a + d)) ≤ Global.scal (g a) x) (hv : 0 ≤ v)
    (hV : V + v ≤ (Riemannian.volumeMeasure (g b)).real univ) :
    V * (b + d) ^ (-(n : ℝ) / 2) + v * (T + d) ^ (-(n : ℝ) / 2) ≤
      (Riemannian.volumeMeasure (g a)).real univ * (a + d) ^ (-(n : ℝ) / 2) := by
  have hab : a ≤ b := by
    obtain ⟨x, hx, -⟩ := h.nontrivial
    exact hx.1.trans hx.2
  have hanti := h.antitoneOn_normalisedVolume hn hd
    (fun t ht => (Global.hasDerivWithinAt_volume h ht).continuousWithinAt)
    (fun t ht => (Global.hasDerivWithinAt_volume h (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)) h0
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have hbd : 0 < b + d := by linarith
  have hp : (T + d) ^ (-(n : ℝ) / 2) ≤ (b + d) ^ (-(n : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hbd (by linarith)
      (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
  have h1 := mul_le_mul_of_nonneg_left hp hv
  have h2 := mul_le_mul_of_nonneg_right hV (Real.rpow_nonneg hbd.le (-(n : ℝ) / 2))
  simp only at hanti
  linarith

end Riemannian.Surgery
