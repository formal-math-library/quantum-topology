/-
Vertical bands over the chord loops of the torus.
-/
import Canon.Lemmas.Surface.PolygonIntersection.Chords
import Canon.Skein.Surface.SimpleDiagram

/-!
# Chord loops as loops and as diagrams

The chord loops of the polygon surface, read in the surface without punctures, and the framed links
on the torus whose components are parallel vertical bands over chord loops of one side pair.
-/

open Set Topology SurfaceFramedLink Surface.PolygonIntersection
open scoped Real

namespace ChordBands

variable {g : ℕ}

/-- A loop of the closed surface, as a loop of the surface without punctures. -/
noncomputable abbrev up (γ : C(Circle, ClosedSurface g)) : C(Circle, FiniteTypeSurface g ∅) :=
  ⟨fun θ => ⟨γ θ, Finset.notMem_empty _⟩, by fun_prop⟩

/-- Parallel vertical bands over chord loops of the torus through the side `k`, one for each
element of `ι`. -/
noncomputable def chordBands {k : ℕ} (hk : k % 4 < 2 ∧ k + 3 ≤ 4 * 1) {ι : Type} [Fintype ι]
    (c : ι → ℝ) (hc : ∀ i, c i ∈ Icc (1 / 8 : ℝ) (5 / 16))
    (hd : ∀ i j, i ≠ j → 1 / 8 < |c i - c j|) :
    FramedLink (FiniteTypeSurface 1 ∅ × Ioo (-1 : ℝ) 1) where
  ι := ι
  toFun i :=
    { toFun := fun x => (⟨chordFun 1 k (c i + (x.2.2 : ℝ) / 8) x.1, Finset.notMem_empty _⟩,
        ⟨(x.2.1 : ℝ) - 1 / 2, by linarith [x.2.1.2.1], by linarith [x.2.1.2.2]⟩)
      continuous_toFun := by
        have h := continuous_chordFun (g := 1) hk.1 hk.2 (A := unitInterval)
          (r := fun u => c i + (u : ℝ) / 8) (by fun_prop)
          fun u => ⟨by linarith [(hc i).1, u.2.1], by linarith [(hc i).2, u.2.2]⟩
        exact Continuous.prodMk (Continuous.subtype_mk
          (h.comp (continuous_snd.comp continuous_snd |>.prodMk continuous_fst)) _)
          (Continuous.subtype_mk (by fun_prop) _) }
  injective := by
    rintro ⟨i, θ, s, u⟩ ⟨j, θ', s', u'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl : s = s' := Subtype.ext (by linarith [congrArg Subtype.val h2])
    have hm : ∀ i (u : unitInterval), c i + (u : ℝ) / 8 ∈ Ioo (0 : ℝ) (1 / 2) := fun i u =>
      ⟨by linarith [(hc i).1, u.2.1], by linarith [(hc i).2, u.2.2]⟩
    have hm1 : ∀ i (u : unitInterval), c i + (u : ℝ) / 8 ∈ Ioo (0 : ℝ) 1 := fun i u =>
      ⟨(hm i u).1, by linarith [(hm i u).2]⟩
    have h1' : chord 1 k (c i + (u : ℝ) / 8) θ = chord 1 k (c j + (u' : ℝ) / 8) θ' := by
      rw [chord, dif_pos ⟨hk.1, hk.2, hm1 i u⟩, chord, dif_pos ⟨hk.1, hk.2, hm1 j u'⟩]
      exact h1
    by_cases hr : c i + (u : ℝ) / 8 = c j + (u' : ℝ) / 8
    · obtain rfl : i = j := by
        by_contra hne
        have := hd i j hne
        rw [show c i - c j = ((u' : ℝ) - u) / 8 by linarith] at this
        have : |((u' : ℝ) - u) / 8| ≤ 1 / 8 := abs_le.2
          ⟨by linarith [u.2.2, u'.2.1], by linarith [u.2.1, u'.2.2]⟩
        linarith
      obtain rfl : u = u' := Subtype.ext (by linarith)
      rw [chord_injective hk.1 hk.2 (hm1 i u) h1']
    · exact absurd h1' (chord_ne_chord hk.1 hk.2 (hm1 i u) (hm1 j u') hr
        (fun e => by linarith [(hm i u).2, (hm j u').2]) _ _)

/-- The loop of a band is the chord loop in its middle. -/
theorem coreLoop_chordBands {k : ℕ} (hk : k % 4 < 2 ∧ k + 3 ≤ 4 * 1) {ι : Type} [Fintype ι]
    (c : ι → ℝ) (hc : ∀ i, c i ∈ Icc (1 / 8 : ℝ) (5 / 16))
    (hd : ∀ i j, i ≠ j → 1 / 8 < |c i - c j|) (i : ι) :
    coreLoop (chordBands hk c hc hd) i = up (chord 1 k (c i + 1 / 16)) := by
  refine ContinuousMap.ext fun θ => Subtype.ext ?_
  show chordFun 1 k (c i + (1 / 2 : ℝ) / 8) θ = chord 1 k (c i + 1 / 16) θ
  rw [chord, dif_pos ⟨hk.1, hk.2, by linarith [(hc i).1], by linarith [(hc i).2]⟩]
  norm_num

end ChordBands
