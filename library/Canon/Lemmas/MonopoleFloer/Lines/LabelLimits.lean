/-
The labels of the limits of a trajectory of monopole Floer theory.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Labels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits

/-!
# Labels of limits

If the labels do not rise along trajectories, the limit of a trajectory at its end has a label which
is not above that of its limit at the start.

## Main result

* `FurtherProofs.MonopoleKnot.KeepsLabels.exists_le_of_tendsToField`
-/

open Filter Manifold MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {Λ : Type*} [Preorder Λ]
  {lab : Λ → Set (MonopoleFloer.Field Y)} (hlab : IsLabelling he u lab)
  {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
include hlab hz

/-- A path has the label of its limit. -/
theorem IsLabelling.eventually_mem {f : Filter ℝ} {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hzx : TendsToField e f z x) {l : Λ} (hl : x ∈ lab l) : ∀ᶠ t in f, z t ∈ lab l := by
  have hs := isSmoothField_slice hz
  obtain ⟨k, r, hr, h⟩ := hlab.exists_forall_mem hl hx
  filter_upwards [((tendsToField_iff he hs hx).1 hzx k).eventually_lt_const hr] with t ht
  exact h _ (hs t) ht

/-- **The labels of the limits** of a trajectory. -/
theorem KeepsLabels.exists_le_of_tendsToField {κ : Type*} [Fintype κ]
    {q : κ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {B : ℕ → ℝ} {n : ℕ} {ρ E : ℝ}
    (h : KeepsLabels he u lab q B n ρ E) {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp : IsBlend e q B n ρ p) (hzp : ∀ t, timeDeriv 1 z t = -gradient he u (p t) (z t))
    (hE : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E)
    {x y : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hzx : TendsToField e atBot z x)
    (hzy : TendsToField e atTop z y) {i : κ} (hy : IsStationary he u (q i) y) {l : Λ}
    (hl : x ∈ lab l) : ∃ m ≤ l, y ∈ lab m := by
  classical
  have hs := isSmoothField_slice hz
  obtain ⟨m, hm, h1⟩ := h.exists_le hp ⟨hz, fun t _ => hzp t⟩ hE (hlab.eventually_mem hz hx hzx hl)
  obtain ⟨m', hm'⟩ := h.exists_mem (w := Pi.single i 1) (x := y) (fun j => by
      obtain rfl | hj := eq_or_ne j i
      · simp
      · simp [hj]) (by simp) (by
        convert hy using 2 with x
        simp [Pi.single_apply]) fun k r hr => by
    obtain ⟨t, ht, ht'⟩ := (h1.and
      (((tendsToField_iff he hs hy.smooth).1 hzy k).eventually_lt_const hr)).exists
    exact ⟨m, z t, ht, hs t, ht'⟩
  obtain ⟨t, ht, ht'⟩ := (h1.and (hlab.eventually_mem hz hy.smooth hzy hm')).exists
  exact ⟨m, hm, hlab.eq_of_mem ht ht' ▸ hm'⟩

end FurtherProofs.MonopoleKnot
