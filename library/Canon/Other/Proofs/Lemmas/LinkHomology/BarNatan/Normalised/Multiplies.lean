import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.ForcedEnd
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.Steps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Absorption
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Forced

/-!
# Values multiply at columns and changes of drawing

For canonical colourings of drawn diagrams that keep colours outside the discs of columns and
along changes of drawing, values multiply next to a column with arcs alone over its disc: such a
column forces the colouring in the middle.

## Main definitions

* `Canon.LinkCobordism.IsKeptOutside`, `Canon.LinkCobordism.IsKeptByRedrawing`.

## Main results

* `Canon.LinkCobordism.ColumnCut.isSourceForced`, `Canon.LinkCobordism.ColumnCut.isTargetForced`,
  `Canon.LinkCobordism.IsRedrawing.isForced`: forced colourings;
* `Canon.LinkCobordism.multipliesAtColumns_colourCycle`.
-/

noncomputable section

namespace Canon.LinkCobordism

open CategoryTheory BarNatan LinkHomology VirtualTangleDiagram Sum

variable (κ : ∀ X : DrawnDiagram, PointColouring X.diagram)

/-- Columns keep the colours at the points outside their discs. -/
def IsKeptOutside : Prop :=
  ∀ {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}
    (K : T.ColumnCut c r a b X.drawing Y.drawing), T.IsColumn c r a b → T.IsSliceAt a X.link →
      T.IsSliceAt b Y.link →
        ∀ s : K.code.FillSpot fun i => {_w : (K.tangle i).Spot // i ≠ K.discHole},
          κ X (K.cut.spotPoint K.isPlanar (K.cut.outsideSpot s)) =
            κ Y (K.cut'.spotPoint K.isPlanar'
              (Cut.outsideSpot' (fun _ => K.tangle_eq_of_ne) K.cut' s))

/-- Changes of drawing keep colours. -/
def IsKeptByRedrawing : Prop :=
  ∀ {X Y : DrawnDiagram} {M : X.diagram.Relabelling Y.diagram}, IsRedrawing X Y M →
    ∀ p, κ Y (M.point p) = κ X p

variable {κ} {B : ∀ X : DrawnDiagram, (ofLinkDiagram X.diagram).Layer 0}

/-- The map of a column that begins with arcs alone over its disc forces the colouring at its
source. -/
theorem ColumnCut.isSourceForced {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
    {X Y : DrawnDiagram} (K : T.ColumnCut c r a b X.drawing Y.drawing) (hout : IsKeptOutside κ)
    (hκ : ∀ X, IsCanonicalColour X.diagram (B X).1 (κ X)) (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hfree : IsEmpty (Fin (K.tangle K.discHole).numFreeCircles))
    (hrim : ∀ x, ∃ o, generatedSetoid (K.tangle K.discHole).edge (K.tangle K.discHole).opposite x
      (Sum.inr o)) (g : K.discBracket ⟶ K.discBracket') :
    IsSourceForced (κ X) (κ Y) (K.cut.map K.cut' X.drawing.isPlanar_ofLinkDiagram
      Y.drawing.isPlanar_ofLinkDiagram
      (slotFamily (hT := K.isPlanar) (hT' := K.isPlanar') K.discHole g)) := by
  intro C C' l hl hY' hne
  refine Cut.eq_of_agree_outside (hT := K.isPlanar) (c := K.cut)
    X.drawing.isPlanar_ofLinkDiagram hl (hκ X) hfree hrim fun s => ?_
  exact (Cut.agree_outside_of_ne_zero K.cut K.cut' K.isPlanar K.isPlanar'
    (fun _ => K.tangle_eq_of_ne) g hl.toIsColoured hY'.toIsColoured hne s).trans
    (hout K hcol hX hY s).symm

/-- The map of a column that ends with arcs alone over its disc forces the colouring at its
target. -/
theorem ColumnCut.isTargetForced {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
    {X Y : DrawnDiagram} (K : T.ColumnCut c r a b X.drawing Y.drawing) (hout : IsKeptOutside κ)
    (hκ : ∀ X, IsCanonicalColour X.diagram (B X).1 (κ X)) (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hfree : IsEmpty (Fin (K.tangle' K.discHole).numFreeCircles))
    (hrim : ∀ x, ∃ o, generatedSetoid (K.tangle' K.discHole).edge (K.tangle' K.discHole).opposite x
      (Sum.inr o)) (g : K.discBracket ⟶ K.discBracket') :
    IsTargetForced (κ X) (κ Y) (K.cut.map K.cut' X.drawing.isPlanar_ofLinkDiagram
      Y.drawing.isPlanar_ofLinkDiagram
      (slotFamily (hT := K.isPlanar) (hT' := K.isPlanar') K.discHole g)) := by
  intro C C' l hX' hl hne
  refine Cut.eq_of_agree_outside (hT := K.isPlanar') (c := K.cut')
    Y.drawing.isPlanar_ofLinkDiagram hl (hκ Y) hfree hrim fun s => ?_
  have key : ∀ t, l (K.cut'.spotPoint K.isPlanar'
        (Cut.outsideSpot' (fun _ => K.tangle_eq_of_ne) K.cut' t)) =
      κ Y (K.cut'.spotPoint K.isPlanar'
        (Cut.outsideSpot' (fun _ => K.tangle_eq_of_ne) K.cut' t)) := fun t =>
    (Cut.agree_outside_of_ne_zero K.cut K.cut' K.isPlanar K.isPlanar'
      (fun _ => K.tangle_eq_of_ne) g hX'.toIsColoured hl.toIsColoured hne t).symm.trans
      (hout K hcol hX hY t)
  rcases s with (⟨i, w, hi⟩ | z) | q
  · obtain ⟨v, rfl⟩ : ∃ v, castSpot (K.tangle_eq_of_ne hi).symm v = w :=
      ⟨castSpot (K.tangle_eq_of_ne hi) w, by simp [castSpot]⟩
    exact key (inl (inl ⟨i, v, hi⟩))
  exacts [key (inl (inr z)), key (inr q)]

/-- The map of a change of drawing forces the colourings at both ends. -/
theorem IsRedrawing.isForced {X Y : DrawnDiagram} {M : X.diagram.Relabelling Y.diagram}
    (hM : IsRedrawing X Y M) (hre : IsKeptByRedrawing κ)
    {ψ : (ofLinkDiagram X.diagram).bracket ℤ X.drawing.isPlanar_ofLinkDiagram ⟶
      (ofLinkDiagram Y.diagram).bracket ℤ Y.drawing.isPlanar_ofLinkDiagram}
    (hψ : (MovieStep.relabel M).IsFormalStepMap ℤ X.drawing.isPlanar_ofLinkDiagram
      Y.drawing.isPlanar_ofLinkDiagram ψ) :
    IsSourceForced (κ X) (κ Y) ψ ∧ IsTargetForced (κ X) (κ Y) ψ := by
  refine ⟨fun C C' l hl hY hne => funext fun p => ?_, fun C C' l hX hl hne => funext fun q => ?_⟩
  · rw [hψ 0 C C'] at hne
    exact (MovieStep.colour_eq_of_relabelEntry M hl.toIsColoured hY.toIsColoured hne p).symm
      |>.trans (hre hM p)
  · rw [hψ 0 C C'] at hne
    obtain ⟨p, rfl⟩ : ∃ p, M.point p = q :=
      ((M.crossing.prodCongr (Equiv.refl _)).sumCongr M.circle).surjective q
    exact (MovieStep.colour_eq_of_relabelEntry M hX.toIsColoured hl.toIsColoured hne p).trans
      (hre hM p).symm

variable (hκ : ∀ X, IsCanonicalColour X.diagram (B X).1 (κ X))

/-- **Values multiply at columns with arcs alone over the disc and at changes of drawing.** -/
theorem multipliesAtColumns_colourCycle (hout : IsKeptOutside κ) (hre : IsKeptByRedrawing κ) :
    MultipliesAtColumns fun X => (hκ X).colourCycle X.drawing.isPlanar_ofLinkDiagram where
  right K hcol hX hY hfree hrim g W _ :=
    (K.isSourceForced hout hκ hcol hX hY hfree hrim g).colourPairing_comp (hκ W) (hκ _) (hκ _)
  left K hcol hX hY hfree hrim g Z _ :=
    (K.isTargetForced hout hκ hcol hX hY hfree hrim g).colourPairing_comp (hκ _) (hκ _) (hκ Z)
  redraw hM _ hψ :=
    ⟨fun W _ => (hM.isForced hre hψ).1.colourPairing_comp (hκ W) (hκ _) (hκ _),
      fun Z _ => (hM.isForced hre hψ).2.colourPairing_comp (hκ _) (hκ _) (hκ Z)⟩

end Canon.LinkCobordism

end
