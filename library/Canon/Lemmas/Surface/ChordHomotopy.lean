/-
Paths in the image of a chart are homotopic to chords.
-/
import Canon.Lemmas.Surface.ChordPath
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Homotopy.Path
import Mathlib.Tactic

/-!
# Paths in a chart are homotopic to chords

Let `W` be an embedding of the Euclidean plane into a space.  A path in the image of `W` is
homotopic, relative to its end points, to the chord between its end points carried by `W`
(`Surface.homotopic_chordPath_of_forall_mem_range`): read in the plane, the path is joined to
the straight segment by the straight-line homotopy.
-/

namespace Surface

variable {S : Type*} [TopologicalSpace S]

/-- **Paths in a chart are homotopic to chords.**  Let `W` be an embedding of the Euclidean plane
into a space and `p`, `q` two points of the plane.  Every path from `W p` to `W q` that stays in
the image of `W` is homotopic, relative to its end points, to the chord from `p` to `q` carried
by `W`. -/
theorem homotopic_chordPath_of_forall_mem_range {W : EuclideanSpace ℝ (Fin 2) → S}
    (hW : Topology.IsEmbedding W) {p q : EuclideanSpace ℝ (Fin 2)}
    (γ : Path (W p) (W q)) (hγ : ∀ t, γ t ∈ Set.range W) :
    γ.Homotopic (chordPath W hW.continuous p q) := by
  -- the path read in the chart
  choose c hWc using hγ
  have hcont : Continuous c := by
    rw [hW.continuous_iff]
    exact γ.continuous.congr fun t => (hWc t).symm
  have hc0 : c 0 = p := hW.injective ((hWc 0).trans γ.source)
  have hc1 : c 1 = q := hW.injective ((hWc 1).trans γ.target)
  -- the straight-line homotopy to the chord
  refine ⟨{ toFun := fun x => W ((1 - (x.1 : ℝ)) • c x.2 + (x.1 : ℝ) •
              AffineMap.lineMap p q (x.2 : ℝ))
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · refine hW.continuous.comp ?_
    have h1 : Continuous fun x : unitInterval × unitInterval => (x.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun x : unitInterval × unitInterval => (x.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have h3 : Continuous fun x : unitInterval × unitInterval => c x.2 :=
      hcont.comp continuous_snd
    have h4 : Continuous fun x : unitInterval × unitInterval =>
        (AffineMap.lineMap p q (x.2 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
      have : Continuous fun s : ℝ => (AffineMap.lineMap p q s : EuclideanSpace ℝ (Fin 2)) := by
        fun_prop
      exact this.comp h2
    exact ((continuous_const.sub h1).smul h3).add (h1.smul h4)
  · intro t
    simp [hWc t]
  · intro t
    simp [chordPath_apply]
  · intro s t ht
    rcases ht with rfl | rfl
    · have e : (1 - (s : ℝ)) • p + (s : ℝ) • p = p :=
        Convex.combo_self (sub_add_cancel (1 : ℝ) _) p
      simp [hc0, e]
    · have e : (1 - (s : ℝ)) • q + (s : ℝ) • q = q :=
        Convex.combo_self (sub_add_cancel (1 : ℝ) _) q
      simp [hc1, e]

end Surface
