import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Listing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.InvertibleMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.DescendingGenerator
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MoveColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.RestingStep

/-!
# Equivalences over the column of a move

The slices at the two ends of an isotopy window are descending arcs over its disc, so the
identity of the bracket of either piece there generates the maps of degree zero. An equivalence
of the two brackets then has a stable value over a resting column, in both directions.

## Main definitions

* `LinkCobordism.IsWindowMap`: the classes of the maps of such equivalences.

## Main results

* `LinkCobordism.ColumnCut.isDegreeGenerator_id`, `LinkCobordism.IsWindowMap.isStableValue`.
-/

noncomputable section

open CategoryTheory Set

namespace Canon

open BarNatan

namespace LinkCobordism

namespace ColumnCut

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}
  (K : T.ColumnCut c r a b X.drawing Y.drawing)

/-- Over a window whose first slice is descending arcs the identity of the piece there generates
the maps of degree zero. -/
theorem isDegreeGenerator_id (hwin : T.IsIsotopyWindow c r a b) (hL : T.IsSliceAt a X.link) :
    IsDegreeGenerator 0 (𝟙 K.discBracket) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hwin.lt.le
  obtain ⟨m, ⟨A⟩⟩ := IsSteadilyDescendingOver.exists_descendingArcs
    hwin.descending_start hL hwin.radius_pos
    (fun p hp hpt => hwin.rim_transverse p hp (hpt.symm ▸ ha))
    (fun p hp q hq hpt => hwin.rim_injective p hp q hq (hpt.symm ▸ ha))
  have hfill := K.isCutBy.isFilling_disc K.hole_discHole.1
  obtain ⟨_, _, f, hf⟩ := A.hasGenerator X.drawing.generic
    ⟨hfill.isPiece, hfill.isPositive_eq, hfill.isInward_eq⟩
  exact IsDegreeGenerator.id_of_endo (by simpa using hf)

end ColumnCut

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- The class of a map is that of an equivalence of the pieces over a resting isotopy window,
homogeneous of the degree of the shift of signs. -/
def IsWindowMap (a : ℝ) (X : DrawnDiagram) (b : ℝ) (Y : DrawnDiagram)
    (φ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ) : Prop :=
  ∃ (c : ℝ × ℝ) (r : ℝ) (K : T.ColumnCut c r a b X.drawing Y.drawing)
    (E : HomotopyEquiv K.discBracket K.discBracket'),
    T.IsColumn c r a b ∧ T.IsIsotopyWindow c r a b ∧
      (∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
        ((z, t) ∈ T.carrier ↔ z ∈ X.link.image)) ∧
      IsHomogeneousMap K.signShift E.hom ∧ IsHomogeneousMap (-K.signShift) E.inv ∧
      φ = K.map E.hom

variable {T}

/-- The class of the map of an equivalence over a resting isotopy window is a stable value. -/
theorem IsWindowMap.isStableValue {a b : ℝ} {X Y : DrawnDiagram}
    {φ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ} (h : T.IsWindowMap a X b Y φ)
    (hL : T.IsSliceAt a X.link) (hL' : T.IsSliceAt b Y.link) : T.IsStableValue a X b Y φ := by
  obtain ⟨c, r, K, E, hcol, hwin, hrest, hE, hE', rfl⟩ := h
  exact K.isStableValue_map_of_isotopy hcol hwin hL hL' hrest
    ((K.isDegreeGenerator_id hwin hL).homotopyEquiv E hE hE')

end LinkCobordism

end Canon
