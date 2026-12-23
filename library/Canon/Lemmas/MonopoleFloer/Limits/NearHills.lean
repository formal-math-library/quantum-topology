/-
The filter of the perturbations near a tame one, up to small hills.
-/
import Canon.Lemmas.MonopoleFloer.Limits.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Perturbations near a tame one, up to hills

Statements that hold for all sequences of perturbations which tend to a tame one, up to hills whose
radii tend to zero, are statements on a filter.

## Main definition

* `MonopoleFloer.nearHills`: this filter.

## Main results

* `MonopoleFloer.eventually_nearHills_iff`: the filter in terms of sequences.
* `MonopoleFloer.TendsToPerturbation.tendsto_nearHills`: the sequences tend to it.
-/

open scoped Manifold ContDiff
open Set Manifold Filter FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- Perturbations near the tame perturbation `q`, up to hills whose radii are small. -/
def nearHills (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y) : Filter (Field Y → Field Y) :=
  ⨆ (Q : TameFamily he u (lp (fun _ : ℕ => ℝ) 1)) (k : ℝ → ℝ) (ε : ℕ → lp (fun _ : ℕ => ℝ) 1)
    (δ : ℕ → ℝ) (q' : ℕ → Field Y → Field Y) (_ : TendsToPerturbation Q k q ε δ q'), map q' atTop

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **The filter in terms of sequences.** -/
theorem eventually_nearHills_iff {p : (Field Y → Field Y) → Prop} :
    (∀ᶠ q' in nearHills he u q, p q') ↔ ∀ (Q : TameFamily he u (lp (fun _ : ℕ => ℝ) 1))
      (k : ℝ → ℝ) (ε : ℕ → lp (fun _ : ℕ => ℝ) 1) (δ : ℕ → ℝ) (q' : ℕ → Field Y → Field Y),
        TendsToPerturbation Q k q ε δ q' → ∀ᶠ n in atTop, p (q' n) := by
  simp only [nearHills, eventually_iSup, eventually_map]

theorem TendsToPerturbation.tendsto_nearHills {Q : TameFamily he u (lp (fun _ : ℕ => ℝ) 1)}
    {k : ℝ → ℝ} {ε : ℕ → lp (fun _ : ℕ => ℝ) 1} {δ : ℕ → ℝ} {q' : ℕ → Field Y → Field Y}
    (h : TendsToPerturbation Q k q ε δ q') : Tendsto q' atTop (nearHills he u q) :=
  fun _ hs => eventually_nearHills_iff.1 hs Q k ε δ q' h

end MonopoleFloer
