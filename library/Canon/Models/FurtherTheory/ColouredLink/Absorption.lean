/-
A projector before a crossing of cables absorbs one behind it, in either direction.
-/
import Canon.Lemmas.FurtherTheory.ColouredLink.KeptBoxes
import Canon.Lemmas.FurtherTheory.ColouredLink.ReadCrossing
import Canon.Lemmas.FurtherTheory.ColouredLink.SlideThrough
import Canon.Models.FurtherTheory.CobordismDual.Tangle

/-!
# Absorption at a crossing of cables

With rising differentials a projector on a band before a crossing of cables absorbs another one
behind it.  With falling differentials the dual complexes have rising ones, and the dual of a
crossing is the other crossing, so the same holds there.

## Main results

* `FurtherTheory.ColouredLink.absorbs_cabledCrossing`: absorption in either direction.
* `FurtherTheory.ColouredLink.nonempty_readAlong_cabledCrossing_iso`: the cabled crossing is a grid
  of crossings in either direction.
-/

namespace FurtherTheory

namespace ColouredLink

open BarNatan BarNatan.ArcDiagram CategoryTheory CobordismDual

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {m : ℕ}

/-- **The dual of a crossing with a box beside it** is the dual crossing with the dual box. -/
theorem nonempty_dualComplex_attach_iso (hc : StepsByOne sh) (hc' : StepsByOne sh.symm)
    (out : Bool) (p : Fin 4) {K : HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh}
    (hK : boundedAbove K) {C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh}
    (hC : boundedAbove C) :
    Nonempty (attach hc' out p (dualComplex K) (boundedAbove_dualComplex hK) (dualComplex C)
        (boundedAbove_dualComplex hC) ≅ dualComplex (attach hc out p K hK C hC)) := by
  have key : ∀ Ω (hΩ : ∀ i, boundedAbove (Ω i)),
      Ω = (fun i => dualComplex (boxFill (κ := Fin 1) (fun _ : Fin 1 => K) C i)) →
      Nonempty ((boxedCable (fun _ => rfl) (sideBox out p)).aboveComplexOp
        (isDrawable_cable _ (isDrawable_turnedSideBox 0 out p)) hc' Ω hΩ ≅
          dualComplex (attach hc out p K hK C hC)) := by
    rintro _ _ rfl
    exact nonempty_dualComplex_aboveComplexOp_iso _ _ hc hc' _ _
  exact key _ _ (funext (by rintro (i | j) <;> rfl))

/-- **A moved crossing with a box beside it** is the crossing with the box, moved. -/
theorem nonempty_attach_shiftedComplex_iso (hc : StepsByOne sh) (out : Bool) (p : Fin 4) (s a : ℤ)
    {K : HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh} (hK : boundedAbove K)
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh} (hC : boundedAbove C) :
    Nonempty (attach hc out p (shiftedComplex (ShiftedDotted.shiftBy R _ s) a hc K)
        (boundedAbove_shiftedComplex _ a hc hK) C hC ≅
      shiftedComplex (ShiftedDotted.shiftBy R _ s) a hc (attach hc out p K hK C hC)) := by
  let D : ArcDiagram (Fin 1 ⊕ₗ Fin 1) (cutSizes (fun _ => 4 * m) fun _ => m) (4 * m) :=
    boxedCable (fun _ => rfl) (sideBox out p)
  have hD : D.IsDrawable := isDrawable_cable _ (isDrawable_turnedSideBox 0 out p)
  have hF := isSlotAdditive_shiftedDotOp R D hD
  -- the moves of the crossing and of the box
  let move (a : ℤ) : Fin 1 ⊕ₗ Fin 1 → ℤ := fun i => Sum.elim (fun _ => a) (fun _ => 0) (ofLex i)
  have hmove : ∀ a, ∑ i, move a i = a := fun a => by
    rw [← (toLex : Fin 1 ⊕ Fin 1 ≃ _).sum_comp, Fintype.sum_sum_type]
    exact (congrArg₂ (· + ·) (Fin.sum_univ_one _) (Fin.sum_univ_one _)).trans (add_zero a)
  have hb := boundedAbove_boxFill (κ := Fin 1) (fun _ : Fin 1 => hK) hC
  obtain ⟨e⟩ := nonempty_boundedAboveOperation_shift
    (fun i => ShiftedDotted.shiftBy R (cutSizes (fun _ => 4 * m) (fun _ => m) i) (move s i))
    (ShiftedDotted.shiftBy R (4 * m) (∑ i, move s i)) (D.shiftedDotOpShiftIso hD (move s)) hF hF hc
    (move a) (boxFill (fun _ => K) C) hb
  obtain ⟨z⟩ := nonempty_shiftedComplex_zero (m + m) hc C
  rw [hmove, hmove] at e
  let α : ∀ i, boxFill (κ := Fin 1)
      (fun _ : Fin 1 => shiftedComplex (ShiftedDotted.shiftBy R (4 * m) s) a hc K) C i ≅
        shiftedComplex (ShiftedDotted.shiftBy R _ (move s i)) (move a i) hc
          (boxFill (fun _ => K) C i) := fun
    | Sum.inl _ => Iso.refl _
    | Sum.inr _ => z.symm
  exact ⟨boundedAboveMapIso _ _ hF hc α ≪≫ e⟩

/-- With falling differentials a projector before a crossing of cables absorbs one behind it. -/
theorem absorbs_down (hd : StepsByOne (ComplexShape.down ℤ))
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) (ComplexShape.down ℤ)}
    (hC : IsCategorifiedProjector hd C) :
    Absorbs hd (fun ov => readAlong hd (cabledCrossing R m ov))
      (boundedAbove_readAlong_cabledCrossing R hd m) C hC.boundedAbove := by
  intro p ov
  have hu : StepsByOne (ComplexShape.down ℤ).symm := Or.inl rfl
  have hC' := isCategorifiedProjector_dualComplex hu hC
  have up : Nonempty (HomotopyEquiv _ _) :=
    nonempty_attach_attach_cabledCrossing (C := ⟨_, hC'.boundedAbove⟩)
      ⟨_, hC', ⟨HomotopyEquiv.refl _⟩⟩ p (!ov)
  obtain ⟨e⟩ := nonempty_dualComplex_readAlong_cabledCrossing_iso (R := R) hd m (!ov)
  rw [Bool.not_not] at e
  -- the dual of the crossing with one box
  have hX := boundedAbove_readAlong_cabledCrossing R hd m ov
  have hX' := boundedAbove_cabledCrossing R m (!ov)
  have hA := boundedAbove_attach hd false (p + 2) hX hC.boundedAbove
  have hA' := boundedAbove_attach hu false (p + 2) hX' hC'.boundedAbove
  obtain ⟨a₁⟩ := nonempty_dualComplex_attach_iso hd hu false (p + 2) hX hC.boundedAbove
  obtain ⟨a₂⟩ := nonempty_attach_congr hu false (p + 2) (boundedAbove_dualComplex hX)
    (boundedAbove_shiftedComplex _ _ hu hX') hC'.boundedAbove hC'.boundedAbove
    ⟨HomotopyEquiv.ofIso e⟩ ⟨HomotopyEquiv.refl _⟩
  obtain ⟨a₃⟩ := nonempty_attach_shiftedComplex_iso hu false (p + 2) (-(m * m)) (-(m * m)) hX'
    hC'.boundedAbove
  have a := ((HomotopyEquiv.ofIso a₁.symm).trans a₂).trans (HomotopyEquiv.ofIso a₃)
  -- the dual of the crossing with two boxes
  obtain ⟨b₁⟩ := nonempty_dualComplex_attach_iso hd hu true p hA hC.boundedAbove
  obtain ⟨b₂⟩ := nonempty_attach_congr hu true p (boundedAbove_dualComplex hA)
    (boundedAbove_shiftedComplex _ _ hu hA') hC'.boundedAbove hC'.boundedAbove
    ⟨a⟩ ⟨HomotopyEquiv.refl _⟩
  obtain ⟨b₃⟩ := nonempty_attach_shiftedComplex_iso hu true p (-(m * m)) (-(m * m)) hA'
    hC'.boundedAbove
  obtain ⟨b₄⟩ := nonempty_homotopyEquiv_shiftedComplex (ShiftedDotted.shiftBy R (4 * m) (-(m * m)))
    (-(m * m)) hu up
  have b := (((HomotopyEquiv.ofIso b₁.symm).trans b₂).trans (HomotopyEquiv.ofIso b₃)).trans b₄
  obtain ⟨d₁⟩ := nonempty_dualComplex_dualComplex_iso (attach hd true p _ hA C hC.boundedAbove)
  obtain ⟨d₂⟩ :=
    nonempty_dualComplex_dualComplex_iso (attach hd false (p + 2) _ hX C hC.boundedAbove)
  exact ⟨((HomotopyEquiv.ofIso d₁.symm).trans (dualHomotopyEquiv (a.trans b.symm))).trans
    (HomotopyEquiv.ofIso d₂)⟩

/-- **A projector before a crossing of cables absorbs one behind it** on the same band, in either
direction of the differentials. -/
theorem absorbs_cabledCrossing (hc : StepsByOne sh)
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh}
    (hC : IsCategorifiedProjector hc C) :
    Absorbs hc (fun ov => readAlong hc (cabledCrossing R m ov))
      (boundedAbove_readAlong_cabledCrossing R hc m) C hC.boundedAbove := by
  rcases hc with rfl | rfl
  · have key : ∀ X hX, X = cabledCrossing R m → Absorbs (Or.inl rfl) X hX C hC.boundedAbove := by
      rintro _ _ rfl
      exact nonempty_attach_attach_cabledCrossing (C := ⟨C, hC.boundedAbove⟩)
        ⟨C, hC, ⟨HomotopyEquiv.refl C⟩⟩
    exact key _ _ (funext fun ov => readAlong_up _ _)
  · exact absorbs_down _ hC

/-- **The cabled crossing** is a grid of crossings, in either direction of the differentials. -/
theorem nonempty_readAlong_cabledCrossing_iso (hc : StepsByOne sh) {d : ℤ} (hd : sh.Rel 0 d)
    (ov : Bool) : Nonempty (readAlong hc (cabledCrossing R m ov) ≅
      (gridArcs m).aboveComplexOp (isDrawable_gridArcs m) hc (fun _ => crossingHole R hd ov)
        fun _ => boundedAbove_crossingHole R hd ov) := by
  have key : ∀ K (hK : boundedAbove K), readAlong hc (crossingBracket R ov) = K →
      Nonempty (readAlong hc (cabledCrossing R m ov) ≅
        (gridArcs m).aboveComplexOp (isDrawable_gridArcs m) hc (fun _ => K) fun _ => hK) := by
    rintro _ hK rfl
    obtain ⟨e⟩ := nonempty_readAlong_boundedAboveOperation_iso
      (isSlotAdditive_shiftedDotOp R (gridArcs m) (isDrawable_gridArcs m)) hc
      (fun _ => crossingBracket R ov) (fun _ => boundedAbove_crossingBracket R ov) fun _ => hK
    exact ⟨e.symm⟩
  exact key _ _ (readAlong_crossingBracket hc hd ov)

end ColouredLink

end FurtherTheory
