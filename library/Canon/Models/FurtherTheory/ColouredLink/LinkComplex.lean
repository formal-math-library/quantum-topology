/-
The coloured complex of a link diagram as that of a tangle diagram without ends.
-/
import Canon.BarNatan.LinkCode.Sanity
import Canon.Lemmas.BarNatan.CodeRecord
import Canon.Lemmas.FurtherTheory.ColouredLink.ClosedDiagram
import Canon.Models.FurtherTheory.ColouredLink.Absorption

/-!
# Coloured complexes of links and of tangles without ends

A tangle diagram without ends is a link diagram.  Its complex as a tangle, with a projector on every
arc, is its coloured complex as a link, with one projector on every component, once this is moved by
the global shifts.  So the place of the projectors on the components does not matter.

## Main definitions

* `FurtherTheory.ColouredLink.shiftedLinkComplex`: the coloured complex with its global shifts.

## Main results

* `FurtherTheory.ColouredLink.nonempty_homotopyEquiv_projectorComplex`: the two complexes.
* `FurtherTheory.ColouredLink.nonempty_homotopyEquiv_colouredComplex_cutPoints`: the projectors may
  stand anywhere.
-/

namespace FurtherTheory

namespace ColouredLink

open BarNatan CategoryTheory CobordismDual Diagram Diagram.PD OrientedTangleDiagram

variable (R : Type) [CommRing R] {sh : ComplexShape ℤ} {m : ℕ}

/-- **The coloured complex with its global shifts**, those of `Diagram.PD.colouredHomology`: by
`-n₋` in the homological degree and by `n₊ - 2 n₋` in the quantum degree, where `n₊` and `n₋` are
the numbers of positive and of negative crossings of the cable. -/
noncomputable def shiftedLinkComplex {P : PD} {o : P.Orientation} {k : ℕ}
    (e : P.Component ≃ Fin k) (hm : 0 < m) (cut : P.CutPoints o) (hc : StepsByOne sh) :
    HomologicalComplex (Mat_ (ShiftedDotted R 0)) sh :=
  shiftedComplex
    (ShiftedDotted.shiftBy R 0 (cableNumPositive P o (colourMult e fun _ => m) -
      2 * cableNumNegative P o (colourMult e fun _ => m)))
    (sh.next 0 * -cableNumNegative P o (colourMult e fun _ => m)) hc
    (colouredComplex R e (fun _ => m) (fun _ => hm) cut hc)

variable {R} in
/-- Moving a complex and renumbering the points of the disk. -/
theorem cast_shiftedComplex {k k' : ℕ} (h : k = k') (s a : ℤ) (hc : StepsByOne sh)
    (K : HomologicalComplex (Mat_ (ShiftedDotted R k)) sh) :
    (h ▸ shiftedComplex (ShiftedDotted.shiftBy R k s) a hc K :
      HomologicalComplex (Mat_ (ShiftedDotted R k')) sh) =
        shiftedComplex (ShiftedDotted.shiftBy R k' s) a hc (h ▸ K) := by
  subst h
  rfl

variable {R} in
/-- Complexes that are equivalent after being moved are equivalent. -/
theorem nonempty_homotopyEquiv_of_shiftedComplex {k : ℕ} (s a : ℤ) (hc : StepsByOne sh)
    {K L : HomologicalComplex (Mat_ (ShiftedDotted R k)) sh}
    (h : Nonempty (HomotopyEquiv (shiftedComplex (ShiftedDotted.shiftBy R k s) a hc K)
      (shiftedComplex (ShiftedDotted.shiftBy R k s) a hc L))) : Nonempty (HomotopyEquiv K L) := by
  have back : ∀ K : HomologicalComplex (Mat_ (ShiftedDotted R k)) sh,
      Nonempty (HomotopyEquiv (shiftedComplex (ShiftedDotted.shiftBy R k (-s)) (-a) hc
        (shiftedComplex (ShiftedDotted.shiftBy R k s) a hc K)) K) := fun K => by
    obtain ⟨e⟩ := nonempty_shiftedComplex_shiftedComplex_iso (-s) s (-a) a hc K
    obtain ⟨z⟩ := nonempty_shiftedComplex_zero k hc K
    rw [add_neg_cancel, neg_add_cancel] at e
    exact ⟨HomotopyEquiv.ofIso (e ≪≫ z)⟩
  obtain ⟨e⟩ := back K
  obtain ⟨e'⟩ := back L
  obtain ⟨f⟩ := nonempty_homotopyEquiv_shiftedComplex (ShiftedDotted.shiftBy R k (-s)) (-a) hc h
  exact ⟨(e.symm.trans f).trans e'⟩

/-- The crossings of a sign in the cable of a diagram without ends. -/
theorem card_filter_sign_cable (T : OrientedTangleDiagram []) {k : ℕ}
    (e : (toPD T).Component ≃ Fin k) (ε : ℤ) :
    (Finset.univ.filter fun x : ((toPD T).cable (colourMult e fun _ => m)).Crossing =>
      (toPD T).sign (toOrientation T)
        ((toPD T).cableTriple (colourMult e fun _ => m) x).1 = ε).card =
      m * m * (Finset.univ.filter fun c => T.sign c = ε).card := by
  rw [card_filter_cableTriple e fun c => (toPD T).sign (toOrientation T) c = ε]
  exact congrArg (fun f : Fin T.numCrossings → ℤ =>
    m * m * (Finset.univ.filter fun c => f c = ε).card) (funext (LinkCodeSanity.sign_toCode T))

/-- **The complex of a tangle diagram without ends** is the coloured complex of its link diagram with
its global shifts. -/
theorem nonempty_homotopyEquiv_projectorComplex (T : OrientedTangleDiagram []) (hm : 0 < m)
    {k : ℕ} (e : (toPD T).Component ≃ Fin k) (cut : (toPD T).CutPoints (toOrientation T))
    (hc : StepsByOne sh) :
    Nonempty (HomotopyEquiv
      (Nat.zero_mul m ▸ projectorComplex R T m hc :
        HomologicalComplex (Mat_ (ShiftedDotted R 0)) sh) (shiftedLinkComplex R e hm cut hc)) := by
  have hC := isCategorifiedProjector_categorifiedProjector R hc m
  obtain ⟨f⟩ := nonempty_homotopyEquiv_boxedBracketAlong T hc hm e cut
    (absorbs_cabledCrossing hc hC) (rel_next_of_stepsByOne hc 0) fun ov =>
      (nonempty_readAlong_cabledCrossing_iso hc (rel_next_of_stepsByOne hc 0) ov).map
        HomotopyEquiv.ofIso
  have h₁ : ((m * m : ℤ) * (T.numPositive - 2 * T.numNegative)) =
      cableNumPositive (toPD T) (toOrientation T) (colourMult e fun _ => m) -
        2 * cableNumNegative (toPD T) (toOrientation T) (colourMult e fun _ => m) := by
    rw [cableNumPositive, cableNumNegative, card_filter_sign_cable, card_filter_sign_cable,
      numPositive, numNegative]
    push_cast
    ring
  have h₂ : ((m * m : ℤ) * T.numNegative) =
      cableNumNegative (toPD T) (toOrientation T) (colourMult e fun _ => m) := by
    rw [cableNumNegative, card_filter_sign_cable, numNegative]
    push_cast
    ring
  rw [show (Nat.zero_mul m ▸ projectorComplex R T m hc :
    HomologicalComplex (Mat_ (ShiftedDotted R 0)) sh) = _ from
      cast_shiftedComplex (Nat.zero_mul m) _ _ hc _, h₁, h₂]
  exact nonempty_homotopyEquiv_shiftedComplex _ _ hc ⟨f⟩

/-- **A projector may stand anywhere on its component**, and the numbering of the components does
not matter. -/
theorem nonempty_homotopyEquiv_colouredComplex_cutPoints {P : PD} {o : P.Orientation} (hm : 0 < m)
    {k : ℕ} (e e' : P.Component ≃ Fin k) (cut cut' : P.CutPoints o) (hc : StepsByOne sh) :
    Nonempty (HomotopyEquiv (colouredComplex R e (fun _ => m) (fun _ => hm) cut hc)
      (colouredComplex R e' (fun _ => m) (fun _ => hm) cut' hc)) := by
  obtain ⟨T, hT⟩ := exists_toCode_eq P o
  have key : ∀ X : Σ P : PD, P.Orientation, toCode T = X → ∀ (e e' : X.1.Component ≃ Fin k)
      (cut cut' : X.1.CutPoints X.2), Nonempty (HomotopyEquiv
        (colouredComplex R e (fun _ => m) (fun _ => hm) cut hc)
        (colouredComplex R e' (fun _ => m) (fun _ => hm) cut' hc)) := by
    rintro _ rfl e e' cut cut'
    obtain ⟨f⟩ := nonempty_homotopyEquiv_projectorComplex R T hm e cut hc
    obtain ⟨f'⟩ := nonempty_homotopyEquiv_projectorComplex R T hm e' cut' hc
    exact nonempty_homotopyEquiv_of_shiftedComplex _ _ hc ⟨f.symm.trans f'⟩
  have h := key _ hT e e' ⟨cut.dart, cut.mk_dart, cut.out_dart⟩
    ⟨cut'.dart, cut'.mk_dart, cut'.out_dart⟩
  simp only [colouredComplex, FurtherNotions.CutCable.cutCable_eq] at h ⊢
  exact h

end ColouredLink

end FurtherTheory
