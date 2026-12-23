/-
The values of the readings of a web made up of two stacked parts.
-/
import Canon.Lemmas.Skein.SLnCounit.ReadingValue
import Canon.Lemmas.Skein.SLnCounit.StackedDrawings

/-!
# Values of stacked readings

A reading of a web made up of two stacked parts, and the readings of the parts, have the values of
one pair of stacked resolved drawings and of its two members.

## Main results

* `Skein.SLnCounit.Net.Part.Cover.exists_isStacked`: the pair of drawings.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein Placement

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] (v : Rˣ) {N N' M : Net n}

omit [NeZero n] in
/-- A drawing near a reading restricts to a drawing near the restricted reading. -/
theorem Net.Part.near_pullDrawing (ι : N.Part M) {γ : Reading M} {m : ℝ} {D : Drawing M}
    (hn : γ.Near m D) : (ι.pull γ).Near m (ι.pullDrawing D) :=
  ⟨fun i s hs => hn.1 (ι.loops i) s hs, fun j s hs => hn.2 (ι.edges j) s hs⟩

/-- **The values of stacked readings** are those of stacked resolved drawings. -/
theorem Net.Part.Cover.exists_isStacked {ι : N.Part M} {κ : N'.Part M} {γ : Reading M}
    (hc : ι.Cover κ) (hγ : γ.IsWeb) (hι : (ι.pull γ).IsWeb) (hκ : (κ.pull γ).IsWeb)
    (habove : ∀ z ∈ (ι.pull γ).framedPoints, ∀ z' ∈ (κ.pull γ).framedPoints,
      z.1.2 = z'.1.2 → z'.1.1 < z.1.1)
    (hends : ∀ i k, (γ.pos (M.freeEnd (κ.ends k))).1 < (γ.pos (M.freeEnd (ι.ends i))).1 ∨
      (γ.pos (M.freeEnd (ι.ends i))).2.1 < (γ.pos (M.freeEnd (κ.ends k))).2.1) :
    ∃ (D : Drawing N) (C : Choice N) (η δ : ℝ) (r : Fin N.vertices → ℝ) (D' : Drawing N')
      (C' : Choice N') (η' δ' : ℝ) (r' : Fin N'.vertices → ℝ)
      (T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v M))
      (T₁ : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N))
      (T₂ : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N')),
      SLnCounit.Fits D C η δ r ∧ SLnCounit.Fits D' C' η' δ' r' ∧
      IsStacked D C η (slot M.ends ∘ ι.ends) D' C' η' (slot M.ends ∘ κ.ends) ∧
      (topBoundary (R := R) v M).pts = (stage₀ D η (slot M.ends ∘ ι.ends)).targetPts v ∪
        (stage₀ D' η' (slot M.ends ∘ κ.ends)).targetPts v ∧
      T.shape = pairShape v (stage₀ D η (slot M.ends ∘ ι.ends))
        (stage₀ D' η' (slot M.ends ∘ κ.ends)) D C η D' C' η' ∧
      readingVal v γ = T.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty
        (isCentred_topBoundary v M) ∧
      T₁.shape = resolvedShape v D C η ∧
      readingVal v (ι.pull γ) = T₁.presentedVal (VectorCat.isRibbon_twist v)
        Boundary.isCentred_empty (isCentred_topBoundary v N) ∧
      T₂.shape = resolvedShape v D' C' η' ∧
      readingVal v (κ.pull γ) = T₂.presentedVal (VectorCat.isRibbon_twist v)
        Boundary.isCentred_empty (isCentred_topBoundary v N') := by
  obtain ⟨a, ha, hγv⟩ := readingVal_eq v hγ
  obtain ⟨b, hb, hιv⟩ := readingVal_eq v hι
  obtain ⟨c, hc', hκv⟩ := readingVal_eq v hκ
  obtain ⟨D, C, η, δ, δ', r, r', T, T₁, T₂, ⟨hn, hD, hC⟩, hf, hf', hst, hpts, hT, hTv,
    ⟨hT₁, hT₁v⟩, hT₂, hT₂v⟩ :=
    hc.exists_stacked_drawing v hγ hι hκ habove hends (lt_min ha (lt_min hb hc'))
  refine ⟨_, _, η, δ, r, _, _, η, δ', r', T, T₁, T₂, hf, hf', hst, hpts, hT, ?_, hT₁, ?_, hT₂, ?_⟩
  · rw [hTv, drawingVal_eq_goodVal v hD hC,
      (hγv D (hn.mono (min_le_left _ _)) hD.toIsShaped).2]
  · rw [hT₁v, drawingVal_eq_goodVal v (ι.isGood_pullDrawing hD) (ι.isAdapted_pullChoice hC),
      (hιv _ (ι.near_pullDrawing (hn.mono ((min_le_right _ _).trans (min_le_left _ _))))
        (ι.isShaped_pullDrawing hD.toIsShaped)).2]
  · rw [hT₂v, drawingVal_eq_goodVal v (κ.isGood_pullDrawing hD) (κ.isAdapted_pullChoice hC),
      (hκv _ (κ.near_pullDrawing (hn.mono ((min_le_right _ _).trans (min_le_right _ _))))
        (κ.isShaped_pullDrawing hD.toIsShaped)).2]

end Skein.SLnCounit

end
