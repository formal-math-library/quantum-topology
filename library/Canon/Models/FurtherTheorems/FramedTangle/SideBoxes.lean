/-
Projectors on the two sides of a crossing of cables.
-/
import Canon.Lemmas.FurtherTheorems.FramedTangle.CableBands
import Canon.Models.FurtherTheory.ColouredLink.Absorption

/-!
# Projectors beside a crossing

A projector turned by half a turn is a projector again, so a box beside a crossing may be put on its
strand upside down.  Hence a projector behind a crossing absorbs one before it, as one before the
crossing absorbs one behind it.  A box with an identity tangle changes nothing.

## Main results

* `FurtherTheorems.FramedTangle.nonempty_attach_flip`: a projector upside down.
* `FurtherTheorems.FramedTangle.nonempty_attach_of_absorbs`: absorption of the projector before a
  crossing.
* `FurtherTheorems.FramedTangle.nonempty_attach_id`: an identity tangle beside a crossing.
-/

open CategoryTheory BarNatan BarNatan.ArcDiagram FurtherTheory.ColouredLink
open FurtherTheory.CobordismDual

namespace FurtherTheorems.FramedTangle

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {m : ℕ}

section Flip

/-- Turning by half a turn exchanges the two edges. -/
theorem turnedRadial_finAddFlip (m : ℕ) :
    turnedRadial (finAddFlip : Fin (m + m) ≃ Fin (m + m)) = turnArcs m m := by
  refine ArcDiagram.ext (fun x => ?_) rfl
  rcases x with q | ⟨i, p⟩
  · rfl
  · exact congrArg Sum.inl ((Equiv.symm_apply_eq _).2 (finAddFlip_finAddFlip p).symm)

/-- **A projector turned by half a turn** is homotopy equivalent to it. -/
theorem nonempty_turnArcs_projector (hc : StepsByOne sh)
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh}
    (hC : IsCategorifiedProjector hc C) :
    Nonempty (HomotopyEquiv ((turnArcs m m).aboveComplexOp (isDrawable_turnArcs m m) hc (fun _ => C)
      fun _ => hC.boundedAbove) C) := by
  have up : ∀ (hu : StepsByOne (ComplexShape.up ℤ)) {C : CochainComplex _ ℤ}
      (hC : IsCategorifiedProjector hu C), Nonempty (HomotopyEquiv ((turnArcs m m).aboveComplexOp
        (isDrawable_turnArcs m m) hu (fun _ => C) fun _ => hC.boundedAbove) C) := fun hu C hC => by
    have : (Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDotted R (m + m))) ⋙
        (turnArcs m m).shiftedDotOp (isDrawable_turnArcs m m)).Additive :=
      oneHoleOp_additive (turnArcs m m) _
    obtain ⟨i⟩ := nonempty_boundedAboveOperation_unique
      (isSlotAdditive_shiftedDotOp R (turnArcs m m) (isDrawable_turnArcs m m)) hu C hC.boundedAbove
    obtain ⟨e⟩ := hC.nonempty_turnOp
    exact ⟨(HomotopyEquiv.ofIso i).trans e⟩
  rcases hc with rfl | rfl
  · exact up _ hC
  · have hu : StepsByOne (ComplexShape.down ℤ).symm := Or.inl rfl
    obtain ⟨e⟩ := up hu (isCategorifiedProjector_dualComplex hu hC)
    obtain ⟨i⟩ := nonempty_dualComplex_aboveComplexOp_iso (turnArcs m m) (isDrawable_turnArcs m m)
      (Or.inr rfl) hu (fun _ => C) fun _ => hC.boundedAbove
    obtain ⟨d₁⟩ := nonempty_dualComplex_dualComplex_iso ((turnArcs m m).aboveComplexOp
      (isDrawable_turnArcs m m) (Or.inr rfl) (fun _ => C) fun _ => hC.boundedAbove)
    obtain ⟨d₂⟩ := nonempty_dualComplex_dualComplex_iso C
    exact ⟨((HomotopyEquiv.ofIso d₁.symm).trans (dualHomotopyEquiv
      ((HomotopyEquiv.ofIso i.symm).trans e).symm)).trans (HomotopyEquiv.ofIso d₂)⟩

/-- How the points of a disk with a box are renumbered when the box is turned. -/
def flipPoints (a b : ℕ) : ∀ i : Fin 1 ⊕ₗ Fin 1,
    Fin (cutSizes (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) i) ≃
      Fin (cutSizes (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) i)
  | Sum.inl _ => Equiv.refl _
  | Sum.inr _ => finAddFlip

/-- The marked points, those of the box turned. -/
abbrev flipEnd (a b k : ℕ) (x : ArcEnd (Fin 1 ⊕ₗ Fin 1) (cutSizes (fun _ => a) fun _ => b) k) :
    ArcEnd (Fin 1 ⊕ₗ Fin 1) (cutSizes (fun _ => a) fun _ => b) k :=
  Sum.map id (Sigma.map id fun i => flipPoints a b i) x

/-- A box of one strand that is put on its strand upside down. -/
theorem sideBox_pair_flipEnd : ∀ (out : Bool) (p : Fin 4) x,
    (sideBox out p).pair (flipEnd 4 1 4 x) = flipEnd 4 1 4 ((sideBox (!out) p).pair x) := by
  decide +kernel

/-- A box of `m` strands that is put on its band upside down. -/
theorem boxedCable_pair_flipEnd (out : Bool) (p : Fin 4)
    (x : ArcEnd (Fin 1 ⊕ₗ Fin 1) (cutSizes (fun _ => 4 * m) fun _ => m) (4 * m)) :
    (boxedCable (fun _ => rfl) (sideBox out p)).pair (flipEnd (4 * m) m (4 * m) x) =
      flipEnd (4 * m) m (4 * m) ((boxedCable (fun _ => rfl) (sideBox (!out) p)).pair x) := by
  have key : ∀ (x : ArcEnd (Fin 1 ⊕ₗ Fin 1) (cutSizes (fun _ => 4) fun _ => 1) 4) (t : Fin m),
      flipEnd (4 * m) m (4 * m) (cableEnd m (boxedCable_sizes fun _ => rfl) (x, t)) =
        cableEnd m (boxedCable_sizes fun _ => rfl) (flipEnd 4 1 4 x, t) := by
    have hbox : ∀ (i : Fin 1) (q : Fin (m + m)), flipEnd (4 * m) m (4 * m)
        (cutBox (fun _ => m) (fun _ => 4 * m) (4 * m) i q) =
          cutBox (fun _ => m) (fun _ => 4 * m) (4 * m) i (finAddFlip q) := fun _ _ => rfl
    rintro (q | ⟨i | i, q⟩) t
    · rfl
    · rfl
    · obtain rfl | rfl := (show ∀ q : Fin 2, q = 0 ∨ q = 1 by decide) q
      · refine (congrArg _ (cableEnd_botEnd (fun _ => rfl) i t)).trans ((hbox i _).trans ?_)
        rw [finAddFlip_apply_castAdd]
        exact (cableEnd_topEnd (fun _ => rfl) i t).symm
      · refine (congrArg _ (cableEnd_topEnd (fun _ => rfl) i t)).trans ((hbox i _).trans ?_)
        rw [finAddFlip_apply_natAdd]
        exact (cableEnd_botEnd (fun _ => rfl) i t).symm
  obtain ⟨⟨x, t⟩, rfl⟩ := (cableEnd m (boxedCable_sizes fun _ => rfl)).surjective x
  rw [key, cable_pair_cableEnd, cable_pair_cableEnd, key, sideBox_pair_flipEnd]

variable (hc : StepsByOne sh) {K : HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh}
  (hK : boundedAbove K) {C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh}
  (hC : IsCategorifiedProjector hc C)

/-- **A projector beside a crossing may be put on its strand upside down.** -/
theorem nonempty_attach_flip (out : Bool) (p : Fin 4) :
    Nonempty (HomotopyEquiv (attach hc out p K hK C hC.boundedAbove)
      (attach hc (!out) p K hK C hC.boundedAbove)) := by
  have hturn : (turnedRadial (finAddFlip : Fin (m + m) ≃ Fin (m + m))).IsDrawable :=
    turnedRadial_finAddFlip m ▸ isDrawable_turnArcs m m
  obtain ⟨e⟩ := nonempty_boundedAboveOperation_turnHoles (R := R) (Equiv.refl (Fin 1 ⊕ₗ Fin 1))
    (flipPoints (4 * m) m) (fun
      | Sum.inl _ => isDrawable_turnedRadial _ fun _ => rfl
      | Sum.inr _ => hturn)
    (boxedCable (fun _ => rfl) (sideBox (!out) p))
    (isDrawable_cable _ (isDrawable_turnedSideBox 0 _ p))
    (boxedCable (fun _ => rfl) (sideBox out p))
    (isDrawable_cable _ (isDrawable_turnedSideBox 0 _ p)) (boxedCable_pair_flipEnd out p) rfl hc
    (boxFill (fun _ => K) C) (boundedAbove_boxFill (fun _ => hK) hC.boundedAbove)
  refine ⟨(HomotopyEquiv.ofIso e).trans (nonempty_homotopyEquiv_aboveComplexOp _ _ hc _ _ ?_).some⟩
  rintro (i | i)
  · obtain ⟨r⟩ := nonempty_boundedAboveOperation_radial (R := R) (isDrawable_radial (4 * m)) hc K hK
    exact ⟨HomotopyEquiv.ofIso r⟩
  · have key : ∀ (D : ArcDiagram (Fin 1) (fun _ => m + m) (m + m)) (hD : D.IsDrawable),
        D = turnArcs m m → Nonempty (HomotopyEquiv
          (D.aboveComplexOp hD hc (fun _ => C) fun _ => hC.boundedAbove) C) := by
      rintro _ _ rfl
      exact nonempty_turnArcs_projector hc hC
    exact key _ hturn (turnedRadial_finAddFlip m)

/-- **The projector before a crossing can be absorbed** by the one behind it when this holds with
the two exchanged. -/
theorem nonempty_attach_of_absorbs {p q : Fin 4} (h : Nonempty (HomotopyEquiv
      (attach hc true p (attach hc false q K hK C hC.boundedAbove)
        (boundedAbove_attach hc false q hK hC.boundedAbove) C hC.boundedAbove)
      (attach hc false q K hK C hC.boundedAbove))) :
    Nonempty (HomotopyEquiv
      (attach hc false p (attach hc true q K hK C hC.boundedAbove)
        (boundedAbove_attach hc true q hK hC.boundedAbove) C hC.boundedAbove)
      (attach hc true q K hK C hC.boundedAbove)) := by
  obtain ⟨h⟩ := h
  obtain ⟨e⟩ := nonempty_attach_flip hc hK hC false q
  obtain ⟨e₁⟩ := nonempty_attach_congr hc true p (boundedAbove_attach hc false q hK hC.boundedAbove)
    (boundedAbove_attach hc true q hK hC.boundedAbove) hC.boundedAbove hC.boundedAbove ⟨e⟩
    ⟨.refl _⟩
  obtain ⟨e₂⟩ := nonempty_attach_flip hc (boundedAbove_attach hc true q hK hC.boundedAbove) hC
    true p
  exact ⟨e₂.symm.trans (e₁.symm.trans (h.trans e))⟩

end Flip

variable (R sh m) in
/-- The identity tangle on `m` strands as a complex. -/
noncomputable abbrev idComplex : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh :=
  diagramComplex R sh (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id m))

/-- **An identity tangle in a box beside a crossing** changes nothing. -/
theorem nonempty_attach_id (hc : StepsByOne sh) (out : Bool) (p : Fin 4)
    {K : HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh} (hK : boundedAbove K) :
    Nonempty (HomotopyEquiv (attach hc out p K hK (idComplex R sh m)
      (boundedAbove_diagramComplex R sh _)) K) := by
  have hQ := isDrawable_cable (m := m) (fun _ => rfl) (isDrawable_quarter 0)
  have hb := isCut_bandCuts (m := m) (fun _ => rfl) (isCut_sideArc 0 out p)
  have hfill := boundedAbove_boxFill (κ := Fin 1) (fun _ : Fin 1 => hK)
    (boundedAbove_diagramComplex R sh (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id m)))
  have empty : ∀ (D : ArcDiagram (Fin 1 ⊕ₗ Fin 1) (cutSizes (fun _ => 4 * m) fun _ => m) (4 * m))
      (hD : D.IsDrawable), D = cutBands ((quarter 0).cable m fun _ => rfl) _ hb →
      Nonempty (D.aboveComplexOp hD hc _ hfill ≅
        ((quarter 0).cable m fun _ => rfl).aboveComplexOp hQ hc (fun _ => K) fun _ => hK) := by
    rintro _ hD rfl
    exact nonempty_boundedAboveOperation_cutBands_id hc hQ hb hD (by simp [bandCuts]; rfl) _ hfill
      fun _ => rfl
  have radial : ∀ (D : ArcDiagram (Fin 1) (fun _ => 4 * m) (4 * m)) (hD : D.IsDrawable),
      D = turnedRadial (Equiv.refl _) →
      Nonempty (D.aboveComplexOp hD hc (fun _ => K) (fun _ => hK) ≅ K) := by
    rintro _ hD rfl
    exact nonempty_boundedAboveOperation_radial (R := R) (isDrawable_radial (4 * m)) hc K hK
  have h₀ : turnPoints m 0 = Equiv.refl _ := Equiv.ext fun q => by
    obtain ⟨⟨s, t⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [turnPoints_finProdFinEquiv, add_zero]
    rfl
  obtain ⟨e⟩ := empty _ _ (boxedCable_cutBands _ _)
  obtain ⟨e'⟩ := radial _ hQ ((cable_quarter m 0).trans (by rw [h₀]))
  exact ⟨HomotopyEquiv.ofIso (e ≪≫ e')⟩

end FurtherTheorems.FramedTangle
