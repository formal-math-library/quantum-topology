/-
Moduli spaces at translates of trajectories.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Families
import Canon.MonopoleFloer.Trajectory

/-!
# Translates of trajectories

A translation of time carries the solutions of the linearised equation along a path of the blow-up
to the solutions along the translate.  So the moduli space has the same dimension at both.

## Main results

* `MonopoleFloer.linearisedFlow_comp_add_const`: the linearised equation along a translate.
* `MonopoleFloer.HasDimensionWithin.comp_add_const`: **the dimension** at a translate.
-/

open scoped Manifold ContDiff
open Set Manifold Filter
open FurtherProofs.MonopoleKnot (isSmoothFamily_comp)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {γ : ℝ → BlownUp Y}
  {v : ℝ → Tangent Y}

/-- Translates of decaying variations decay along the translate of the path. -/
private theorem isDecaying_comp_add_const (h : IsDecaying (e := e) he u γ v) (s : ℝ) :
    IsDecaying (e := e) he u (fun t => γ (t + s)) fun t => v (t + s) := by
  have hs : ContDiff ℝ ∞ fun t : ℝ => t + s := contDiff_id.add contDiff_const
  have key {l : Filter ℝ} (hl : Tendsto (fun t => t + s) l l)
      (h : ∃ c w, TendsToPoint e l γ c ∧ IsOrbitTangent he u c w ∧ TendsToTangent e l v w) :
      ∃ c w, TendsToPoint e l (fun t => γ (t + s)) c ∧ IsOrbitTangent he u c w ∧
        TendsToTangent e l (fun t => v (t + s)) w := by
    obtain ⟨c, w, h1, h2, h3⟩ := h
    exact ⟨c, w, ⟨fun w ε hε => hl.eventually (h1.1 w ε hε), h1.2.1.comp hl,
      fun w ε hε => hl.eventually (h1.2.2 w ε hε)⟩, h2,
      fun w ε hε => hl.eventually (h3.1 w ε hε), h3.2.1.comp hl,
      fun w ε hε => hl.eventually (h3.2.2 w ε hε)⟩
  exact ⟨⟨⟨isSmoothFamily_comp h.1.1.1 hs, h.1.1.2.comp hs⟩, fun t => h.1.2 (t + s)⟩,
    key (tendsto_atBot_add_const_right _ s tendsto_id) h.2.1,
    key (tendsto_atTop_add_const_right _ s tendsto_id) h.2.2⟩

/-- The linearised equation along a translate. -/
theorem linearisedFlow_comp_add_const (s t : ℝ) :
    linearisedFlow he u q (fun t => γ (t + s)) (fun t => v (t + s)) t =
      linearisedFlow he u q γ v (t + s) := by
  refine congrArg (· + _) (Prod.ext (funext fun y => funext fun k => ?_)
    (Prod.ext ?_ (funext fun y => ?_)))
  · exact deriv_comp_add_const (fun r => (v r).1 y k) s t
  · exact deriv_comp_add_const (fun r => (v r).2.1) s t
  · exact deriv_comp_add_const (fun r => (v r).2.2 y) s t

/-- **The moduli spaces have the same dimension** at the translates of a path. -/
theorem HasDimensionWithin.comp_add_const {T : Set (ℝ → Tangent Y)} {n : ℕ}
    (hT : ∀ v ∈ T, ∀ s : ℝ, (fun t => v (t + s)) ∈ T) (h : HasDimensionWithin he u q T γ n)
    (s : ℝ) : HasDimensionWithin he u q T (fun t => γ (t + s)) n := by
  obtain ⟨v, hv, h1⟩ := h
  refine ⟨fun i t => v i (t + s), fun i => ⟨hT _ (hv i).1 s,
    isDecaying_comp_add_const (hv i).2.1 s, funext fun t => ?_⟩, fun w hw hd h0 => ?_⟩
  · rw [linearisedFlow_comp_add_const, (hv i).2.2]
    rfl
  · have h2 := isDecaying_comp_add_const hd (-s)
    have h3 := h1 (fun t => w (t + -s)) (hT w hw _) (by simpa using h2) (funext fun t => ?_)
    · refine (existsUnique_congr fun x => exists_congr fun f => and_congr_right fun _ => ?_).1 h3
      refine ⟨fun h t => ?_, fun h t => ?_⟩
      · simpa using h (t + s)
      · simpa using h (t + -s)
    · have h4 := linearisedFlow_comp_add_const (he := he) (u := u) (q := q)
        (γ := fun t => γ (t + s)) (v := w) (-s) t
      rw [h0] at h4
      simpa using h4

end MonopoleFloer
