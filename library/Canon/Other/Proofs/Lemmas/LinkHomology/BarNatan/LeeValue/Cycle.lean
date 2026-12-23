import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.Composition
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.ColourPairing

/-!
# Colour cycles of canonical colourings

A canonical colouring at a state of height zero is a colour cycle of the formal bracket. The
pairing of two such cycles multiplies under composition when no other canonical colouring in the
middle gives both maps a value.

## Main definitions

* `LinkHomology.IsCanonicalColour.colourCycle`.

## Main results

* `LinkHomology.IsCanonicalColour.colourPairing_comp`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' D'' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {hD'' : (ofLinkDiagram D'').IsPlanar}
  {B : (ofLinkDiagram D).Layer 0} {B' : (ofLinkDiagram D').Layer 0}
  {B'' : (ofLinkDiagram D'').Layer 0} {k : PointColouring D} {k' : PointColouring D'}
  {k'' : PointColouring D''}

variable (hD) in
/-- The colour cycle of a canonical colouring at a state of height zero. -/
def IsCanonicalColour.colourCycle (h : IsCanonicalColour D B.1 k) :
    ColourCycle ((ofLinkDiagram D).bracket ℤ hD) Fin.elim0 where
  index := B
  colour := circleValue hD B.1 k
  arc j := j.elim0
  edge_out C w := (congrArg _ (bracket_d ℤ hD 0 B C)).trans (h.undottedColour_edgeEntry_left w)
  edge_in C w := (congrArg _ (bracket_d ℤ hD (-1) C B)).trans (h.undottedColour_edgeEntry_right w)

theorem IsCanonicalColour.colourPairing_eq (h : IsCanonicalColour D B.1 k)
    (h' : IsCanonicalColour D' B'.1 k')
    (φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD') :
    colourPairing (h.colourCycle hD) (h'.colourCycle hD') φ =
      colourEntry k k' (chainEntry ℤ hD hD' φ 0 B B') :=
  rfl

/-- Values multiply when no other canonical colouring in the middle gives both maps a value. -/
theorem IsCanonicalColour.colourPairing_comp (h : IsCanonicalColour D B.1 k)
    (h' : IsCanonicalColour D' B'.1 k') (h'' : IsCanonicalColour D'' B''.1 k'')
    (φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD')
    (ψ : (ofLinkDiagram D').bracket ℤ hD' ⟶ (ofLinkDiagram D'').bracket ℤ hD'')
    (hforced : ∀ (C : (ofLinkDiagram D').Layer 0) (l : PointColouring D'),
      IsCanonicalColour D' C.1 l → colourEntry k l (chainEntry ℤ hD hD' φ 0 B C) ≠ 0 →
        colourEntry l k'' (chainEntry ℤ hD' hD'' ψ 0 C B'') ≠ 0 → l = k') :
    colourPairing (h.colourCycle hD) (h''.colourCycle hD'') (φ ≫ ψ) =
      colourPairing (h.colourCycle hD) (h'.colourCycle hD') φ *
        colourPairing (h'.colourCycle hD') (h''.colourCycle hD'') ψ := by
  classical
  rw [h.colourPairing_eq h'', h.colourPairing_eq h', h'.colourPairing_eq h'',
    colourEntry_comp_eq_sum_canonical φ ψ h h'', Finset.sum_eq_single_of_mem B' (Finset.mem_univ _)]
  · refine Finset.sum_eq_single_of_mem k' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
      fun l hl hne => ?_
    by_contra h0
    exact hne (hforced B' l (Finset.mem_filter.1 hl).2 (left_ne_zero_of_mul h0)
      (right_ne_zero_of_mul h0))
  · intro C _ hne
    refine Finset.sum_eq_zero fun l hl => ?_
    by_contra h0
    obtain rfl := hforced C l (Finset.mem_filter.1 hl).2 (left_ne_zero_of_mul h0)
      (right_ne_zero_of_mul h0)
    exact hne (Subtype.ext (h'.eq_of_isColoured (Finset.mem_filter.1 hl).2.toIsColoured))

end Canon.LinkHomology
