import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MoveStepColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.DescendingColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InverseMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ThirdMoveMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.StepHomotopy

/-!
# A swept out third move has the map of an equivalence over its column

Over the column of a third move, or of its inverse, both slices are descending arcs, and the
formal map of the step is the map of a homotopy equivalence of degree zero.

## Main results

* `LinkCobordism.IsLocalIsotopyPiece.isWindowMap_three`,
  `LinkCobordism.IsLocalIsotopyPiece.isWindowMap_three_inverse`,
  `LinkCobordism.IsLocalIsotopyPiece.isWindowMap_mirrorThree`,
  `LinkCobordism.IsLocalIsotopyPiece.isWindowMap_mirrorThree_inverse`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism.IsLocalIsotopyPiece

open CategoryTheory BarNatan LinkHomology

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {D D' : LinkDiagram}
  {V : D.Drawing L} {V' : D'.Drawing L'} {c : ℝ × ℝ} {r₀ : ℝ}

/-- The radius of a disc over which a move is drawn is not zero. -/
private theorem radius_ne_zero {m : ReidemeisterMove D D'}
    (hm : m.IsDrawnOver V V' (openRoundDisc c r₀)) : r₀ ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx⟩ := hm.nonempty
  have : (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < (0 : ℝ) ^ 2 := hx
  nlinarith [sq_nonneg (x.1 - c.1), sq_nonneg (x.2 - c.2)]

/-- Along a sweep through a column outside which the cobordism rests the three runs of a
triangle keep their order. -/
private theorem sameRunOrder (γ : T.Sweep a b L L') {r : ℝ} (hcol : T.IsColumn c r a b)
    (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ L.image)) :
    V.SameRunOrder V' c r :=
  γ.sameRunOrder V V'
    (fun τ hτ z hz => (Set.ext_iff.1 (γ.isSliceAt τ hτ).1 z).symm.trans (hrest τ hτ z hz))
    fun τ hτ => hcol.radialSpeed_ne_zero hτ (γ.isSliceAt τ hτ)

/-- A swept out third move has the class of an equivalence over its column. -/
theorem isWindowMap_three (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (h : T.IsLocalIsotopyPiece a b L L' (openRoundDisc c r₀)) (hb : T.IsSliceAt b L')
    {M : ReidemeisterThreeData D D'}
    (hm : (ReidemeisterMove.three M).IsDrawnOver V V' (openRoundDisc c r₀))
    {φ : _}
    (hφ : (ReidemeisterMove.three M).IsFormalMoveMap ℤ V.isPlanar_ofLinkDiagram
      V'.isPlanar_ofLinkDiagram φ) :
    T.IsWindowMap a ⟨L, D, V⟩ b ⟨L', D', V'⟩ ((toKobUpToSign ℤ).map φ) := by
  obtain ⟨r, γ, hU, hcol, hwin, hrest, ⟨hB, hB'⟩, ⟨hesc, hesc'⟩, ⟨hE, hE'⟩, hruns, hstat⟩ :=
    h.exists_stepColumn (radius_ne_zero hm) hb V V' fun ρ hρ =>
      h.exists_isotopyWindow_of_move hab hsub hb hm hρ
  obtain ⟨K⟩ := hcol.exists_columnCut γ.isSliceAt_left hb V V'
  let K' : T.ColumnCut c r a b (DrawnDiagram.mk L D V).drawing (DrawnDiagram.mk L' D' V').drawing :=
    K
  obtain ⟨hd, hout⟩ := K'.hole_discHole
  obtain ⟨hsum, E, hE₁, hE₂, hmap⟩ := K'.isCutBy.exists_map_thirdMove
    (K'.isCutBy' hcol hrest) hd hout K.isPlanar K.isPlanar' (fun i hi => K'.tangle_eq_of_ne hi)
    (fun i s => V.shadow_mem_of_cut K.isPiece K.isFilling K.cut K.crossingPoint_cut
      K.circleSet_cut i s) hU hm hB hB' hE hE' hesc hesc' (fun x y hxy => (hruns x y hxy).2)
    (sameRunOrder γ hcol hrest) hstat V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram
  have hshift : K'.signShift = 0 := sub_eq_zero.2 hsum
  exact ⟨c, r, K', E, hcol, hwin, hrest, (by rw [hshift]; exact hE₁),
    (by rw [hshift, neg_zero]; exact hE₂),
    toKobUpToSign_map_eq (.inl (hφ.nonempty_homotopy_three hmap.1))⟩

/-- The inverse of a swept out third move has the class of an equivalence over its column. -/
theorem isWindowMap_three_inverse (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (h : T.IsLocalIsotopyPiece a b L L' (openRoundDisc c r₀)) (hb : T.IsSliceAt b L')
    {M : ReidemeisterThreeData D' D}
    (hm : (ReidemeisterMove.three M).IsDrawnOver V' V (openRoundDisc c r₀))
    {χ : _}
    (hχ : (ReidemeisterMove.three M).IsFormalInverseMoveMap ℤ V'.isPlanar_ofLinkDiagram
      V.isPlanar_ofLinkDiagram χ) :
    T.IsWindowMap a ⟨L, D, V⟩ b ⟨L', D', V'⟩ ((toKobUpToSign ℤ).map χ) := by
  obtain ⟨r, γ, hU, hcol, hwin, hrest, ⟨hB, hB'⟩, ⟨hesc, hesc'⟩, ⟨hE, hE'⟩, hruns, hstat⟩ :=
    h.exists_stepColumn (radius_ne_zero hm) hb V V' fun ρ hρ =>
      h.exists_isotopyWindow_of_unmove hab hsub hb hm hρ
  obtain ⟨K⟩ := hcol.exists_columnCut γ.isSliceAt_left hb V V'
  let K' : T.ColumnCut c r a b (DrawnDiagram.mk L D V).drawing (DrawnDiagram.mk L' D' V').drawing :=
    K
  obtain ⟨hd, hout⟩ := K'.hole_discHole
  have hcut' := K'.isCutBy' hcol hrest
  have hstat' : ∀ i z, (z 0, z 1) ∉ openRoundDisc c r₀ →
      (z ∈ range (L.curve (γ.final.symm i)) ↔ z ∈ range (L'.curve i)) := fun i z hz => by
    simpa using (hstat (γ.final.symm i) z hz).symm
  obtain ⟨hsum, E, hE₁, hE₂, hmap⟩ := hcut'.exists_map_thirdMove K'.isCutBy hd hout
    K.isPlanar' K.isPlanar (fun i hi => (K'.tangle_eq_of_ne hi).symm)
    (fun i s => V'.shadow_mem_of_cut hcut'.isPiece hcut'.isFilling K.cut' hcut'.crossingPoint_cut
      hcut'.circleSet_cut i s) hU hm hB' hB hE' hE hesc' hesc (fun x y hxy => (hruns x y hxy).1)
    (sameRunOrder γ hcol hrest).symm hstat' V'.isPlanar_ofLinkDiagram V.isPlanar_ofLinkDiagram
  have hshift : K'.signShift = 0 := sub_eq_zero.2 hsum.symm
  exact ⟨c, r, K', E.symm, hcol, hwin, hrest, (by rw [hshift]; exact hE₂),
    (by rw [hshift, neg_zero]; exact hE₁),
    toKobUpToSign_map_eq (.inl (hχ.nonempty_homotopy_three hmap.2))⟩

/-- A swept out third move in the second configuration has the class of an equivalence over its
column. -/
theorem isWindowMap_mirrorThree (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (h : T.IsLocalIsotopyPiece a b L L' (openRoundDisc c r₀)) (hb : T.IsSliceAt b L')
    {M : ReidemeisterThreeData D.mirror D'.mirror}
    (hm : (ReidemeisterMove.mirrorThree M).IsDrawnOver V V' (openRoundDisc c r₀))
    {φ : _}
    (hφ : (ReidemeisterMove.mirrorThree M).IsFormalMoveMap ℤ V.isPlanar_ofLinkDiagram
      V'.isPlanar_ofLinkDiagram φ) :
    T.IsWindowMap a ⟨L, D, V⟩ b ⟨L', D', V'⟩ ((toKobUpToSign ℤ).map φ) := by
  obtain ⟨r, γ, hU, hcol, hwin, hrest, ⟨hB, hB'⟩, ⟨hesc, hesc'⟩, ⟨hE, hE'⟩, hruns, hstat⟩ :=
    h.exists_stepColumn (radius_ne_zero hm) hb V V' fun ρ hρ =>
      h.exists_isotopyWindow_of_move hab hsub hb hm hρ
  obtain ⟨K⟩ := hcol.exists_columnCut γ.isSliceAt_left hb V V'
  let K' : T.ColumnCut c r a b (DrawnDiagram.mk L D V).drawing (DrawnDiagram.mk L' D' V').drawing :=
    K
  obtain ⟨hd, hout⟩ := K'.hole_discHole
  obtain ⟨hsum, E, hE₁, hE₂, hmap⟩ := K'.isCutBy.exists_map_mirrorThirdMove
    (K'.isCutBy' hcol hrest) hd hout K.isPlanar K.isPlanar' (fun i hi => K'.tangle_eq_of_ne hi)
    (fun i s => V.shadow_mem_of_cut K.isPiece K.isFilling K.cut K.crossingPoint_cut
      K.circleSet_cut i s) hU hm hB hB' hE hE' hesc hesc' (fun x y hxy => (hruns x y hxy).2)
    (sameRunOrder γ hcol hrest) hstat V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram
  have hshift : K'.signShift = 0 := sub_eq_zero.2 hsum
  exact ⟨c, r, K', E, hcol, hwin, hrest, (by rw [hshift]; exact hE₁),
    (by rw [hshift, neg_zero]; exact hE₂),
    toKobUpToSign_map_eq (.inl (MovieStep.IsFormalStepMap.nonempty_homotopy
      (s := .move (.mirrorThree M)) hφ hmap.1))⟩

/-- The inverse of a swept out third move in the second configuration has the class of an
equivalence over its column. -/
theorem isWindowMap_mirrorThree_inverse (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (h : T.IsLocalIsotopyPiece a b L L' (openRoundDisc c r₀)) (hb : T.IsSliceAt b L')
    {M : ReidemeisterThreeData D'.mirror D.mirror}
    (hm : (ReidemeisterMove.mirrorThree M).IsDrawnOver V' V (openRoundDisc c r₀))
    {χ : _}
    (hχ : (ReidemeisterMove.mirrorThree M).IsFormalInverseMoveMap ℤ V'.isPlanar_ofLinkDiagram
      V.isPlanar_ofLinkDiagram χ) :
    T.IsWindowMap a ⟨L, D, V⟩ b ⟨L', D', V'⟩ ((toKobUpToSign ℤ).map χ) := by
  obtain ⟨r, γ, hU, hcol, hwin, hrest, ⟨hB, hB'⟩, ⟨hesc, hesc'⟩, ⟨hE, hE'⟩, hruns, hstat⟩ :=
    h.exists_stepColumn (radius_ne_zero hm) hb V V' fun ρ hρ =>
      h.exists_isotopyWindow_of_unmove hab hsub hb hm hρ
  obtain ⟨K⟩ := hcol.exists_columnCut γ.isSliceAt_left hb V V'
  let K' : T.ColumnCut c r a b (DrawnDiagram.mk L D V).drawing (DrawnDiagram.mk L' D' V').drawing :=
    K
  obtain ⟨hd, hout⟩ := K'.hole_discHole
  have hcut' := K'.isCutBy' hcol hrest
  have hstat' : ∀ i z, (z 0, z 1) ∉ openRoundDisc c r₀ →
      (z ∈ range (L.curve (γ.final.symm i)) ↔ z ∈ range (L'.curve i)) := fun i z hz => by
    simpa using (hstat (γ.final.symm i) z hz).symm
  obtain ⟨hsum, E, hE₁, hE₂, hmap⟩ := hcut'.exists_map_mirrorThirdMove K'.isCutBy hd hout
    K.isPlanar' K.isPlanar (fun i hi => (K'.tangle_eq_of_ne hi).symm)
    (fun i s => V'.shadow_mem_of_cut hcut'.isPiece hcut'.isFilling K.cut' hcut'.crossingPoint_cut
      hcut'.circleSet_cut i s) hU hm hB' hB hE' hE hesc' hesc (fun x y hxy => (hruns x y hxy).1)
    (sameRunOrder γ hcol hrest).symm hstat' V'.isPlanar_ofLinkDiagram V.isPlanar_ofLinkDiagram
  have hshift : K'.signShift = 0 := sub_eq_zero.2 hsum.symm
  exact ⟨c, r, K', E.symm, hcol, hwin, hrest, (by rw [hshift]; exact hE₂),
    (by rw [hshift, neg_zero]; exact hE₁),
    toKobUpToSign_map_eq (.inl (MovieStep.IsFormalStepMap.nonempty_homotopy
      (s := .unmove (.mirrorThree M)) hχ hmap.2))⟩

end Canon.LinkCobordism.IsLocalIsotopyPiece

end
