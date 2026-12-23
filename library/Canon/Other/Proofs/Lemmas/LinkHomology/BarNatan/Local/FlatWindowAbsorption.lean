import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.DiscMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.FlatWindowValue
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ValueEuler

/-!
# Values inside a flat window

Small columns inside a flat window of a fine surface give over its disc a map made of surfaces that
reach the end of the window's side, of a degree equal to the change of the Euler characteristic
below the time. So such a map is known from that change alone.

## Main results

* `LinkCobordism.IsFlatWindow.exists_reachingMap`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open CategoryTheory BarNatan

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b u v : ℝ}
  {X Y : DrawnDiagram}

namespace IsFlatWindow

/-- Over the disc of a flat window every section of a cut during its time is crossingless. -/
theorem isEmpty_section (h : T.IsFlatWindow centre radius a b) (huv : Icc u v ⊆ Icc a b)
    {K : T.ColumnCut centre radius u v X.drawing Y.drawing} {t : ℝ} {W : DrawnDiagram}
    (S : K.Section t W) : IsEmpty (Fin (S.tangle K.discHole).numCrossings) := by
  have := S.isFilling K.discHole
  rw [show (K.regionAt t).hole K.discHole = .disc centre radius from K.regionAt_hole_disc t] at this
  exact h.isEmpty_crossings (huv S.time_mem) S.isSliceAt subset_rfl this

/-- A value during the time of a flat window of a fine surface by columns that lie inside its disc
or miss the picture is the map given by one that reaches the end of the window's side, whose degree
is the change of the Euler characteristic below the time. -/
theorem exists_reachingMap (h : T.IsFlatWindow centre radius a b) (hT : T.IsFine)
    (huv : Icc u v ⊆ Icc a b) {side : Bool}
    (hside : ∀ p ∈ T.columnPiece centre radius a b,
      if side then ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p
      else ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p)
    (K : T.ColumnCut centre radius u v X.drawing Y.drawing)
    (hcol : T.IsColumn centre radius u v) (hX : T.IsSliceAt u X.link) (hY : T.IsSliceAt v Y.link)
    {P : ℝ × ℝ → ℝ → ℝ → ℝ → Prop}
    (allowed : ∀ {c : ℝ × ℝ} {r s t : ℝ}, P c r s t → 0 < r → u ≤ s → t ≤ v →
      roundDisc c r ⊆ openRoundDisc centre radius ∨
        ∀ p ∈ T.carrier, p.2 ∈ Icc s t → shadowPoint p ∉ roundDisc c r)
    {φ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ} (hφ : T.HasValueWithin P u X v Y φ) :
    ∃ (d : ℤ) (f : K.discBracket ⟶ K.discBracket'), φ = K.map f ∧ IsReachingMap side d f ∧
      ∀ χ, HasEulerChar (T.below u) χ → HasEulerChar (T.below v) (χ + d) := by
  obtain ⟨f, ⟨d, hf, hd⟩, rfl⟩ := K.exists_disc_map hcol hX hY
    (fun {s t _ _} S S' f => ∃ d, IsReachingMap side d f ∧
      ∀ χ, HasEulerChar (T.below s) χ → HasEulerChar (T.below t) (χ + d))
    (fun S S' S'' f g _ _ hf hg => by
      obtain ⟨d, hf, hd⟩ := hf
      obtain ⟨e, hg, he⟩ := hg
      have := h.isEmpty_section huv S
      have := h.isEmpty_section huv S'
      exact ⟨d + e, hf.comp hg, fun χ hχ => add_assoc χ d e ▸ he _ (hd χ hχ)⟩)
    (fun S S' f hst hgen hf => by
      obtain ⟨σ, τ, hσ, hsign, hent⟩ := hf
      have := h.isEmpty_section huv S
      have := h.isEmpty_section huv S'
      refine ⟨0, isReachingMap_of_renumber hσ hsign fun r B => (hent r B).1, fun χ hχ => ?_⟩
      rw [add_zero]
      exact hasEulerChar_below_of_regular hst
        ((Icc_subset_Icc S.time_mem.1 S'.time_mem.2).trans (huv.trans h.subset))
        (fun p hp hpt => ((hgen _ hpt).1 p ⟨hp, rfl, mem_univ _⟩).1) hχ)
    (fun {s t c r d W W'} S S' _ hel hin K' {m} ρ hρ {E} cE cE' hsame _ f hf => by
      have := h.isEmpty_section huv S
      have := h.isEmpty_section huv S'
      exact ⟨d, h.isReachingMap_of_column_slot hside hel
        (hin.trans fun _ (hz : _ < radius ^ 2) => hz.le)
        ((Icc_subset_Icc S.time_mem.1 S'.time_mem.2).trans huv) S.isSliceAt S'.isSliceAt K' hρ cE
            cE' hsame hf,
        fun χ hχ => hel.hasEulerChar_below hT hχ⟩)
    allowed hφ
  exact ⟨d, f, rfl, hf, hd⟩

end IsFlatWindow

end Canon.LinkCobordism

end
