import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MoveStepColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.DescendingColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InverseMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SecondMoveCut
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.SecondMove

/-!
# A swept out second move has the map of an equivalence over its column

Over the column of a second move, or of its inverse, the formal map of the step is the map of a
homotopy equivalence of degree zero.

## Main results

* `LinkCobordism.IsLocalIsotopyPiece.isWindowMap_two`,
  `LinkCobordism.IsLocalIsotopyPiece.isWindowMap_two_inverse`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism.IsLocalIsotopyPiece

open CategoryTheory BarNatan LinkHomology

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {D D' : LinkDiagram}
  {V : D.Drawing L} {V' : D'.Drawing L'} {c : ℝ × ℝ} {r₀ : ℝ}

/-- The radius of a disc over which a second move is drawn is not zero. -/
private theorem radius_ne_zero {M : ReidemeisterTwoData D D'}
    (hm : (ReidemeisterMove.two M).IsDrawnOver V V' (openRoundDisc c r₀)) : r₀ ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx⟩ := hm.nonempty
  have : (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < (0 : ℝ) ^ 2 := hx
  nlinarith [sq_nonneg (x.1 - c.1), sq_nonneg (x.2 - c.2)]

/-- A swept out second move has the class of an equivalence over its column. -/
theorem isWindowMap_two (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (h : T.IsLocalIsotopyPiece a b L L' (openRoundDisc c r₀)) (hb : T.IsSliceAt b L')
    {M : ReidemeisterTwoData D D'}
    (hm : (ReidemeisterMove.two M).IsDrawnOver V V' (openRoundDisc c r₀))
    {φ : _}
    (hφ : (ReidemeisterMove.two M).IsFormalMoveMap ℤ V.isPlanar_ofLinkDiagram
      V'.isPlanar_ofLinkDiagram φ) :
    T.IsWindowMap a ⟨L, D, V⟩ b ⟨L', D', V'⟩ ((toKobUpToSign ℤ).map φ) := by
  obtain ⟨r, γ, hU, hcol, hwin, hrest, ⟨hB, hB'⟩, ⟨hesc, hesc'⟩, ⟨-, hE'⟩, hruns, hstat⟩ :=
    h.exists_stepColumn (radius_ne_zero hm) hb V V' fun ρ hρ =>
      h.exists_isotopyWindow_of_move hab hsub hb hm hρ
  obtain ⟨K⟩ := hcol.exists_columnCut γ.isSliceAt_left hb V V'
  let K' : T.ColumnCut c r a b (DrawnDiagram.mk L D V).drawing (DrawnDiagram.mk L' D' V').drawing :=
    K
  obtain ⟨hd, hout⟩ := K'.hole_discHole
  obtain ⟨hsum, -, E, hE₁, hE₂, hmap⟩ := K'.isCutBy.exists_map_secondMove
    (K'.isCutBy' hcol hrest) hd hout K.isPlanar K.isPlanar' (fun i hi => K'.tangle_eq_of_ne hi)
    (fun i s => V.shadow_mem_of_cut K.isPiece K.isFilling K.cut K.crossingPoint_cut
      K.circleSet_cut i s) hU hm hB hB' (fun x hx hin => hm.2.2.2.2 x hx (hE' x hin)) hesc hesc'
    (fun x y hxy => (hruns x y hxy).2) hstat V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram hφ
  have hshift : K'.signShift = 0 := sub_eq_zero.2 hsum
  refine ⟨c, r, K', E, hcol, hwin, hrest, by rw [hshift]; exact hE₁,
    by rw [hshift, neg_zero]; exact hE₂, toKobUpToSign_map_eq ?_⟩
  rcases hmap with e | e
  · exact .inl ⟨Homotopy.ofEq e.symm⟩
  · exact .inr ⟨Homotopy.ofEq (neg_eq_iff_eq_neg.2 e).symm⟩

/-- The inverse of a swept out second move has the class of an equivalence over its column. -/
theorem isWindowMap_two_inverse (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (h : T.IsLocalIsotopyPiece a b L L' (openRoundDisc c r₀)) (hb : T.IsSliceAt b L')
    {M : ReidemeisterTwoData D' D}
    (hm : (ReidemeisterMove.two M).IsDrawnOver V' V (openRoundDisc c r₀))
    {χ : _}
    (hχ : (ReidemeisterMove.two M).IsFormalInverseMoveMap ℤ V'.isPlanar_ofLinkDiagram
      V.isPlanar_ofLinkDiagram χ) :
    T.IsWindowMap a ⟨L, D, V⟩ b ⟨L', D', V'⟩ ((toKobUpToSign ℤ).map χ) := by
  obtain ⟨r, γ, hU, hcol, hwin, hrest, ⟨hB, hB'⟩, ⟨hesc, hesc'⟩, ⟨hE, -⟩, hruns, hstat⟩ :=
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
  obtain ⟨⟨φ, hφ, -⟩, -⟩ :=
    M.exists_isFormalMoveMap ℤ V'.isPlanar_ofLinkDiagram V.isPlanar_ofLinkDiagram
  obtain ⟨hsum, -, E, hE₁, hE₂, hmap⟩ := hcut'.exists_map_secondMove K'.isCutBy hd hout
    K.isPlanar' K.isPlanar (fun i hi => (K'.tangle_eq_of_ne hi).symm)
    (fun i s => V'.shadow_mem_of_cut hcut'.isPiece hcut'.isFilling K.cut' hcut'.crossingPoint_cut
      hcut'.circleSet_cut i s) hU hm hB' hB (fun x hx hin => hm.2.2.2.2 x hx (hE x hin)) hesc' hesc
    (fun x y hxy => (hruns x y hxy).1) hstat' V'.isPlanar_ofLinkDiagram V.isPlanar_ofLinkDiagram hφ
  have hshift : K'.signShift = 0 := sub_eq_zero.2 hsum.symm
  refine ⟨c, r, K', E.symm, hcol, hwin, hrest, by rw [hshift]; exact hE₂,
    by rw [hshift, neg_zero]; exact hE₁, toKobUpToSign_map_eq
      (K.cut'.homotopic_map_slot_inv K.cut V'.isPlanar_ofLinkDiagram V.isPlanar_ofLinkDiagram
        (fun i hi => (K'.tangle_eq_of_ne hi).symm) E ?_ (ReidemeisterMove.comp_eq_id_two hφ hχ))⟩
  rcases hmap with e | e
  · exact .inl ⟨Homotopy.ofEq e.symm⟩
  · exact .inr ⟨Homotopy.ofEq (neg_eq_iff_eq_neg.2 e).symm⟩

end Canon.LinkCobordism.IsLocalIsotopyPiece

end
