import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DottedMovieMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.MovieSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.CircleFreeEnds
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MovieSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Multiplies

/-!
# Isotopy steps keep colours

Let canonical colourings of drawn diagrams be kept outside the discs of columns. The map of an
equivalence over a column that begins with arcs alone over its disc then has a value other than
zero: its inverse after it is the identity, and the colouring in between is forced. So a
relabelling swept out by an isotopy of the plane and a move swept out by a local isotopy, either
way, keep the colours at the points that they carry along.

## Main results

* `LinkCobordism.ColumnCut.colourEntry_map_ne_zero`: the value of an equivalence;
* `LinkCobordism.IsPlanarIsotopyPiece.keepsColours`,
  `LinkCobordism.IsWindowMap.keepsColours`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open CategoryTheory BarNatan LinkHomology
open VirtualTangleDiagram (ofLinkDiagram)

variable {κ : ∀ X : DrawnDiagram, PointColouring X.diagram}
  {B : ∀ X : DrawnDiagram, (ofLinkDiagram X.diagram).Layer 0}
  (hκ : ∀ X, IsCanonicalColour X.diagram (B X).1 (κ X)) (hout : IsKeptOutside κ)
  {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}

include hκ hout

/-- **The map of an equivalence over a column that begins with arcs alone has a value other than
zero.** -/
theorem ColumnCut.colourEntry_map_ne_zero (K : T.ColumnCut c r a b X.drawing Y.drawing)
    (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hstart : T.IsSteadilyDescendingOver a c r 0)
    (E : HomotopyEquiv K.discBracket K.discBracket') :
    colourEntry (κ X) (κ Y) (chainEntry ℤ X.drawing.isPlanar_ofLinkDiagram
      Y.drawing.isPlanar_ofLinkDiagram (K.cut.map K.cut' X.drawing.isPlanar_ofLinkDiagram
        Y.drawing.isPlanar_ofLinkDiagram (slotFamily (hT := K.isPlanar) (hT' := K.isPlanar')
          K.discHole E.hom)) 0 (B X) (B Y)) ≠ 0 := by
  obtain ⟨hfree, hrim⟩ := K.exists_rim_of_descending_start hcol hX hstart
  obtain ⟨h⟩ := K.cut.nonempty_homotopy_map_slot_inv K.cut' X.drawing.isPlanar_ofLinkDiagram
    Y.drawing.isPlanar_ofLinkDiagram (fun i hi => K.tangle_eq_of_ne hi) E
  obtain ⟨C, l, hl, -, hne⟩ := exists_canonical_of_comp_ne_zero (hκ Y) (hκ Y)
    (colourEntry_ne_zero_congr (.inl ⟨h⟩) (hκ Y) (hκ Y)
      (isUnit_colourEntry_id (hκ Y).toIsColoured).ne_zero)
  obtain rfl := K.isSourceForced hout hκ hcol hX hY hfree hrim E.hom C (B Y) l hl (hκ Y) hne
  obtain rfl : C = B X := Subtype.ext ((hκ X).eq_of_isColoured hl.toIsColoured)
  exact hne

/-- A step with the class of an equivalence over a column that begins with arcs alone keeps
colours. -/
theorem ColumnCut.keepsColours (K : T.ColumnCut c r a b X.drawing Y.drawing)
    (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hstart : T.IsSteadilyDescendingOver a c r 0)
    (E : HomotopyEquiv K.discBracket K.discBracket') {s : MovieStep X.diagram Y.diagram} {φ : _}
    (hφ : s.IsFormalStepMap ℤ X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram φ)
    (h : (toKobUpToSign ℤ).map φ = K.map E.hom) : s.KeepsColours (κ X) (κ Y) :=
  hφ.keepsColours (hκ X) (hκ Y) (colourEntry_ne_zero_congr (homotopic_of_toKobUpToSign_map_eq h)
    (hκ X) (hκ Y) (K.colourEntry_map_ne_zero hκ hout hcol hX hY hstart E))

/-- **A step with the class of an equivalence over a resting isotopy window keeps colours.** -/
theorem IsWindowMap.keepsColours {s : MovieStep X.diagram Y.diagram} {φ : _}
    (hφ : s.IsFormalStepMap ℤ X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram φ)
    (h : T.IsWindowMap a X b Y ((toKobUpToSign ℤ).map φ)) (hX : T.IsSliceAt a X.link)
    (hY : T.IsSliceAt b Y.link) : s.KeepsColours (κ X) (κ Y) := by
  obtain ⟨c, r, K, E, hcol, hwin, -, -, -, hmap⟩ := h
  exact K.keepsColours hκ hout hcol hX hY hwin.descending_start E hφ hmap

/-- **An isotopy of the plane keeps colours.** -/
theorem IsPlanarIsotopyPiece.keepsColours {M : X.diagram.Relabelling Y.diagram}
    (h : T.IsPlanarIsotopyPiece a b X.drawing Y.drawing M) (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link) :
    (MovieStep.relabel M).KeepsColours (κ X) (κ Y) := by
  obtain ⟨c, r, hcol, hout'⟩ := h.exists_column hab hsub
  obtain ⟨K⟩ := hcol.exists_columnCut hX hY X.drawing Y.drawing
  have hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ := fun _ hτ => h.isGenericOver hτ
  obtain ⟨χ, hχ⟩ := exists_isFormalStepMap_relabel ℤ X.drawing.isPlanar_ofLinkDiagram
    Y.drawing.isPlanar_ofLinkDiagram M
  obtain ⟨f, hf, hmap⟩ := K.exists_renumberingMap hcol hX hY hgen
    (h.crossingPoint_eq K.motion hX hgen) (h.circleSet_eq K.motion hX hY hgen) hχ
  obtain ⟨g, rfl, -, -⟩ := hf.exists_iso
  exact K.keepsColours hκ hout hcol hX hY
    (isSteadilyDescendingOver_of_missed fun p hp _ => hout' p hp) (HomotopyEquiv.ofIso g) hχ hmap

end Canon.LinkCobordism

end
