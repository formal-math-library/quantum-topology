import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.MovieSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SaddleStep
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.DrawnColour
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Multiplies

/-!
# Morse steps keep the winding colour

Points that a cut reads at one spot outside its disc have the same colours at corresponding
states, once colours are kept outside discs. A birth, a death and a saddle read the points that
they carry along so, and keep the oriented resolution, so they keep the winding colour.

## Main results

* `BarNatan.Cut.colour_eq_of_readOutside`: points read at one spot outside have one colour;
* `LinkCobordism.IsCirclePiece.keepsColours_birth`,
  `LinkCobordism.IsCirclePiece.keepsColours_death`,
  `LinkCobordism.IsSaddlePiece.keepsColours_saddle`.
-/

noncomputable section

open Set

namespace Canon

open BarNatan LinkHomology
open VirtualTangleDiagram (ofLinkDiagram)

namespace BarNatan.Cut

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : LinkDiagram} {c : Cut A T (ofLinkDiagram D)} {c' : Cut A T' (ofLinkDiagram D')}
  {i₀ : Fin d} {hsame : ∀ i, i ≠ i₀ → T i = T' i} [IsEmpty (Fin (T i₀).numCrossings)]
  {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
  {old : Fin D.numCrossings → Fin D'.numCrossings}

/-- Points read at one spot outside the hole have one colour in colourings of corresponding states
that agree outside. -/
theorem colour_eq_of_readOutside (hold : ∀ i (h : i ≠ i₀) x,
      old (c.crossing ⟨i, x⟩) = c'.crossing ⟨i,
        finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i h)) x⟩)
    (hD : (ofLinkDiagram D).IsPlanar) (hD' : (ofLinkDiagram D').IsPlanar)
    {S : Finset (Fin D.numCrossings)} {S' : Finset (Fin D'.numCrossings)} (hS : S' = S.image old)
    {κ : PointColouring D} {μ : PointColouring D'} (hκ : IsColoured D S κ)
    (hμ : IsColoured D' S' μ)
    (hout : ∀ s, κ (c.spotPoint hT (c.outsideSpot s)) =
      μ (c'.spotPoint hT' (outsideSpot' hsame c' s)))
    {p : MarkedPoint D.toUnorientedDiagram} {q : MarkedPoint D'.toUnorientedDiagram}
    (h : ∀ B, ReadOutside hsame c c' (hT := hT) (hT' := hT') B p q) : μ q = κ p := by
  obtain ⟨B, rfl⟩ := c.exists_state_eq S
  have hS' : S' = c'.state (moveState hsame B ∅) :=
    hS.trans (state_moveState_empty hsame c c' hold B).symm
  subst hS'
  obtain ⟨s, hs, hs'⟩ := h B
  rw [← colour_spotPoint_closedPoint (hT := hT) hκ hD p,
    ← colour_spotPoint_closedPoint (hT := hT') hμ hD' q,
    ← colour_spotPoint_eq hκ hD hs, ← colour_spotPoint_eq hμ hD' hs']
  exact (hout s).symm

end BarNatan.Cut

namespace LinkCobordism

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {D : LinkDiagram}

/-- A birth keeps the winding colour. -/
theorem IsCirclePiece.keepsColours_birth (hout : IsKeptOutside windingColour) {V : D.Drawing L}
    {V' : D.addCircle.Drawing L'} (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (h : T.IsCirclePiece a b V V') (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L') :
    (MovieStep.birth D).KeepsColours (windingColour ⟨L, D, V⟩)
      (windingColour ⟨L', D.addCircle, V'⟩) := by
  obtain ⟨c, r, hcol, hinj, -, -, hrest, hmiss, -, hcp, hkeep, -, -⟩ :=
    h.exists_morseColumn hab hsub
  let X : DrawnDiagram := ⟨L, D, V⟩
  let Y : DrawnDiagram := ⟨L', D.addCircle, V'⟩
  obtain ⟨K⟩ := hcol.exists_columnCut hL hL' X.drawing Y.drawing
  obtain ⟨_, -⟩ := K.isEmpty_crossings_of_injOn hcol hL hL' hrest hinj
  exact fun p => Cut.colour_eq_of_readOutside (c := K.cut) (c' := K.cut') (old := id)
    (fun i hi x => K.isCutBy.crossing_eq (K.isCutBy' hcol hrest) K.hole_discHole.1
      K.hole_discHole.2 (e := id) (fun x _ => hcp x) hi (K.tangle_eq_of_ne hi) x)
    V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram Finset.image_id.symm
    (isCanonicalColour_windingColour X).toIsColoured
    (isCanonicalColour_windingColour Y).toIsColoured (hout K hcol hL hL')
    fun B => K.readOutside_birth hcol hL' hrest hmiss hcp hkeep B p

/-- A death keeps the winding colour. -/
theorem IsCirclePiece.keepsColours_death (hout : IsKeptOutside windingColour) {V : D.Drawing L}
    {V' : D.addCircle.Drawing L'} (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (h : T.IsCirclePiece a b V V') (hL' : T.IsSliceAt a L') (hL : T.IsSliceAt b L) :
    (MovieStep.death D).KeepsColours (windingColour ⟨L', D.addCircle, V'⟩)
      (windingColour ⟨L, D, V⟩) := by
  obtain ⟨c, r, hcol, hinj, -, -, hrest, hmiss, -, hcp, hkeep, -, -⟩ :=
    h.exists_morseColumn hab hsub
  let X : DrawnDiagram := ⟨L', D.addCircle, V'⟩
  let Y : DrawnDiagram := ⟨L, D, V⟩
  have hrest' : ∀ t ∈ Icc a b, ∀ z : EuclideanSpace ℝ (Fin 3), (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ X.link.image) := fun t ht z hz =>
    (hrest t ht z hz).trans ⟨fun hz' => hL'.1.subset ((hrest a (left_mem_Icc.2 hab.le) z hz).2 hz'),
      fun hz' => (hrest a (left_mem_Icc.2 hab.le) z hz).1 (hL'.1.superset hz')⟩
  obtain ⟨K⟩ := hcol.exists_columnCut hL' hL X.drawing Y.drawing
  obtain ⟨_, -⟩ := K.isEmpty_crossings_of_injOn hcol hL' hL hrest' hinj
  exact fun p => (Cut.colour_eq_of_readOutside (c := K.cut) (c' := K.cut') (old := id)
    (fun i hi x => K.isCutBy.crossing_eq (K.isCutBy' hcol hrest') K.hole_discHole.1
      K.hole_discHole.2 (e := id) (fun x _ => (hcp x).symm) hi (K.tangle_eq_of_ne hi) x)
    V'.isPlanar_ofLinkDiagram V.isPlanar_ofLinkDiagram Finset.image_id.symm
    (isCanonicalColour_windingColour X).toIsColoured
    (isCanonicalColour_windingColour Y).toIsColoured (hout K hcol hL' hL)
    fun B => K.readOutside_death hcol hL' hrest hmiss hcp hkeep B p).symm

/-- A saddle keeps the winding colour. -/
theorem IsSaddlePiece.keepsColours_saddle (hout : IsKeptOutside windingColour)
    {band : D.SaddleBand} {V : D.Drawing L} {V' : (D.saddle band).Drawing L'} (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (h : T.IsSaddlePiece a b band V V') :
    (MovieStep.saddle D band).KeepsColours (windingColour ⟨L, D, V⟩)
      (windingColour ⟨L', D.saddle band, V'⟩) := by
  obtain ⟨c, r, K, hcol, -, -, _, -, hold, -, hkept, hends⟩ := h.exists_readOutside hab hsub
  exact fun p q hpq => Cut.colour_eq_of_readOutside (c := K.cut) (c' := K.cut') (old := id) hold
    V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram Finset.image_id.symm
    (isCanonicalColour_windingColour ⟨L, D, V⟩).toIsColoured
    (isCanonicalColour_windingColour ⟨L', D.saddle band, V'⟩).toIsColoured
    (hout K hcol h.1.1 h.1.2) fun B => hpq.elim (fun e => e ▸ hkept B p)
      fun e => hends B p q e.1 e.2

end LinkCobordism

end Canon

end
