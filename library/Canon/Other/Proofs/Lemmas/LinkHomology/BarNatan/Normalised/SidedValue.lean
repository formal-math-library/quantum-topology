import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.EulerChange
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.CircleFreeEnds
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.StretchValue

/-!
# Normalised values on the disc of a window without maxima or without minima

When the critical points over the disc of a window are no maxima of the time, all elementary
columns during a column on that disc begin with arcs alone; when they are no minima, all end so.
So normalised values over such a column are normalised classes of formal values that force the
colouring on that side.

## Main definitions

* `LinkCobordism.HasSide`.

## Main results

* `LinkCobordism.HasSide.of_isIsotopyWindow`, `LinkCobordism.IsMorseWindow.exists_hasSide`;
* `LinkCobordism.HasSide.exists_forced`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open CategoryTheory BarNatan LinkHomology VirtualTangleDiagram

variable {L₀ L₁ : Link}

/-- The critical points over the disc are no maxima of the time, or no minima. -/
def HasSide (T : LinkCobordism L₀ L₁) (side : Bool) (c : ℝ × ℝ) (r a b : ℝ) : Prop :=
  ∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
    if side then ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p
    else ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p

variable {T : LinkCobordism L₀ L₁} {side : Bool} {c : ℝ × ℝ} {r a b s t : ℝ}

/-- An isotopy window has both sides. -/
theorem HasSide.of_isIsotopyWindow (h : T.IsIsotopyWindow c r a b) : T.HasSide side c r a b :=
  fun p hp hpc => absurd hpc (h.regular p hp)

/-- A Morse window has one side. -/
theorem IsMorseWindow.exists_hasSide (h : T.IsMorseWindow c r a b) :
    ∃ side, T.HasSide side c r a b := by
  obtain ⟨p, -, hnd, huniq, ⟨hmin, -, -⟩ | ⟨hmax, -, -⟩ | ⟨-, hmax, -, -⟩⟩ := h.exists_critical
  · exact ⟨true, fun q hq hqc => huniq q hq hqc ▸ fun hmax =>
      hnd.not_isLocalMinOn_and_isLocalMaxOn ⟨hmin, hmax⟩⟩
  · exact ⟨false, fun q hq hqc => huniq q hq hqc ▸ fun hmin =>
      hnd.not_isLocalMinOn_and_isLocalMaxOn ⟨hmin, hmax⟩⟩
  · exact ⟨true, fun q hq hqc => huniq q hq hqc ▸ hmax⟩

/-- With a side all elementary columns during a column on the disc are circle-free there. -/
private theorem HasSide.descending (h : T.HasSide side c r a b) (hcol : T.IsColumn c r s t)
    (hsub : Icc s t ⊆ Icc a b) {c' : ℝ × ℝ} {r' u v : ℝ} {d : ℤ}
    (hel : T.IsElementaryColumn c' r' u v d) (huv : Icc u v ⊆ Icc s t) :
    if side then T.IsSteadilyDescendingOver u c' r' 0
    else T.IsSteadilyDescendingOver v c' r' 0 := by
  rcases hel.kind with ⟨-, hI⟩ | ⟨hM, -⟩
  · cases side
    exacts [hI.descending_end, hI.descending_start]
  obtain ⟨p, hp, hnd, -, hk⟩ := hM.exists_critical
  have hp' := hcol.mem_columnPiece hnd.1 (huv hp.2.2)
  have hs := h p ⟨hp'.1, hp'.2.1, hsub hp'.2.2⟩ hnd.1
  cases side
  · rw [if_neg Bool.false_ne_true] at hs ⊢
    rcases hk with ⟨hmin, -, -⟩ | ⟨-, -, h0⟩ | ⟨-, -, -, h0⟩
    exacts [absurd hmin hs, h0, h0]
  · rw [if_pos rfl] at hs ⊢
    rcases hk with ⟨-, h0, -⟩ | ⟨hmax, -, -⟩ | ⟨-, -, h0, -⟩
    exacts [h0, absurd hmax hs, h0]

variable {κ : ∀ X : DrawnDiagram, PointColouring X.diagram}
  {B : ∀ X : DrawnDiagram, (ofLinkDiagram X.diagram).Layer 0}
  {hκ : ∀ X, IsCanonicalColour X.diagram (B X).1 (κ X)}

/-- **Normalised values over a column on the disc** are classes of formal values that force the
colouring on the side. -/
theorem HasSide.exists_forced (h : T.HasSide side c r a b) (hout : IsKeptOutside κ)
    (hre : IsKeptByRedrawing κ) (hT : T.IsFine) (hcol : T.IsColumn c r s t)
    (hsub : Icc s t ⊆ Icc a b) {X Y : DrawnDiagram}
    {ψ : (normalisedTheory (colouringCycles hκ)).obj X ⟶
      (normalisedTheory (colouringCycles hκ)).obj Y}
    (hψ : (normalisedTheory (colouringCycles hκ)).HasValue T s X t Y ψ) :
    ∃ f : drawnBracket X ⟶ drawnBracket Y,
      formalKhTheory.HasValue T s X t Y ((toKobUpToSign ℤ).map f) ∧
        ψ = normalised (colouringCycles hκ X) (colouringCycles hκ Y) f ∧
          (side = true → IsSourceForced (κ X) (κ Y) f) ∧
          (side = false → IsTargetForced (κ X) (κ Y) f) ∧
          colourPairing (colouringCycles hκ X) (colouringCycles hκ Y) f ≠ 0 := by
  cases side
  · obtain ⟨f, hf, rfl, hf', hV⟩ := HasValueWithin.exists_targetForced hout hre hT
      (fun c' r' u v d hel huv => h.descending hcol hsub hel huv) hψ
    exact ⟨f, hf, rfl, fun e => absurd e Bool.false_ne_true, fun _ => hf', hV⟩
  · obtain ⟨f, hf, rfl, hf', hV⟩ := HasValueWithin.exists_sourceForced hout hre hT
      (fun c' r' u v d hel huv => h.descending hcol hsub hel huv) hψ
    exact ⟨f, hf, rfl, fun _ => hf', fun e => absurd e (by simp), hV⟩

end Canon.LinkCobordism

end
