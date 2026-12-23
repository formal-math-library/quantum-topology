import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MorseColumns
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableMorse
import Canon.Other.Proofs.Lemmas.Knot.LinkSameImage
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ReindexedPiece
import Canon.Other.Proofs.Lemmas.Knot.Site.CrossingSurgery
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Crossingless
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MorsePiece
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MoveColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.PlanarStep
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.RestingStep

/-!
# Births and deaths of a movie have stable values

A birth or a death swept out has a column over whose disc one side has nothing and the other one
circle. The circles that the formal map keeps are read outside the disc, so the formal map is the
map of the cuts by discs of degree one, and that is a stable value.

## Main results

* `LinkCobordism.IsCirclePiece.isStableValue_birth`,
  `LinkCobordism.IsCirclePiece.isStableValue_death`.
-/

noncomputable section

open Set Function Sum

namespace Canon

open CategoryTheory BarNatan UnorientedVirtualTangleDiagram VirtualTangleDiagram LinkHomology

namespace VirtualTangleDiagram

variable {n : ℕ} {P Q : VirtualTangleDiagram n}

/-- A slot of a piece read in an equal piece is the slot. -/
theorem castSpot_symm_slot (h : P = Q) (z : Fin P.numCrossings) (j : Fin 4) :
    castSpot h.symm (inl (inl (z, j))) = inl (inl (finCongr
      (congrArg (fun R : VirtualTangleDiagram n => R.numCrossings) h) z, j)) := by
  subst h
  rfl

end VirtualTangleDiagram

namespace LinkDiagram.Drawing.IsCutBy

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {R : PictureRegion d}
  {hole : ∀ i, Fin (k i) → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {T : ∀ i, VirtualTangleDiagram (k i)} {point : ∀ i, Fin (T i).numCrossings → ℝ × ℝ}
  {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {inner : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {D : LinkDiagram} {L : Link} {V : D.Drawing L}
  {c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}

/-- In a cut given by places a spot on a free circle reads that circle. -/
theorem fillCircle_eq_of_spotOn (h : V.IsCutBy R hole circle point ends inner c)
    (hT : ∀ i, (T i).IsPlanar) (f : Fin D.numFreeCircles)
    (B : ∀ i, Finset (Fin (T i).numCrossings)) {s : A.FillSpot fun i => (c.pieces i).Spot}
    (hs : A.SpotOn (range (L.curve (V.freeCircle f).1)) hole (fun o => o.elim0) circle
      (fun i => (T i).SpotOn (range (L.curve (V.freeCircle f).1)) (hole i) (inner i)) s) :
    ArcCode.fillCircle c.pieces hT A B s =
      ArcCode.fillCircle c.pieces hT A B (c.closedPoint (inr f)) := by
  refine congrArg Smoothing.Component.toCircle (h.isPiece.fillComponent_eq hT h.isFilling
    (V.shadow_mem_of_cut h.isPiece h.isFilling c h.crossingPoint_cut h.circleSet_cut _)
    (fun i x t he => ?_) B hs
    (Link.spotOn_spot (fun i => (h.isPiece.isHoleList i).exists_curve_eq) c h.circleSet_cut rfl))
  rw [← h.crossingPoint_cut i x] at he
  obtain ⟨b, hb, -⟩ := V.exists_strand_of_shadow_eq he
  exact (V.freeCircle f).2 _ hb

end LinkDiagram.Drawing.IsCutBy

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {c : ℝ × ℝ} {r : ℝ}

namespace ColumnCut

variable {X Y : DrawnDiagram} (K : T.ColumnCut c r a b X.drawing Y.drawing)

/-- Without crossings over the disc the signs give no shift. -/
theorem signShift_eq_zero [IsEmpty (Fin (K.tangle K.discHole).numCrossings)]
    [IsEmpty (Fin (K.tangle' K.discHole).numCrossings)] : K.signShift = 0 :=
  sub_eq_zero.2 (by simp [VirtualTangleDiagram.signSum, VirtualTangleDiagram.numPositive,
    VirtualTangleDiagram.numNegative, Finset.eq_empty_of_isEmpty])

/-- Where nothing is double over the disc the pieces there have no crossings. -/
theorem isEmpty_crossings_of_injOn (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link)
    (hY : T.IsSliceAt b Y.link)
    (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ X.link.image))
    (hinj : InjOn (fun p : SpaceTime => (shadowPoint p, p.2)) (T.columnPiece c r a b)) :
    IsEmpty (Fin (K.tangle K.discHole).numCrossings) ∧
      IsEmpty (Fin (K.tangle' K.discHole).numCrossings) := by
  have key : ∀ {t} {L : Link}, t ∈ Icc a b → T.IsSliceAt t L → ∀ i s j u,
      L.shadow i s ∈ roundDisc c r → L.shadow i s = L.shadow j u →
        L.curve i s = L.curve j u := fun {t L} ht hs i s j u hd e =>
    congrArg Prod.fst (hinj (x₁ := (L.curve i s, t)) (x₂ := (L.curve j u, t))
      ⟨hs.1.superset (mem_iUnion.2 ⟨i, s, rfl⟩), hd, ht⟩
      ⟨hs.1.superset (mem_iUnion.2 ⟨j, u, rfl⟩), show L.shadow j u ∈ _ from e ▸ hd, ht⟩
      (Prod.ext e rfl))
  have hfill := K.isCutBy.isFilling_disc K.hole_discHole.1
  have hfill' := (K.isCutBy' hcol hrest).isFilling_disc K.hole_discHole.1
  exact ⟨hfill.isEmpty_crossings (key (left_mem_Icc.2 hcol.lt.le) hX),
    hfill'.isEmpty_crossings (key (right_mem_Icc.2 hcol.lt.le) hY)⟩

/-- Over a disc that the first link misses no ends are numbered. -/
theorem numEnds_disc_eq_zero (hmiss : ∀ i s, X.link.shadow i s ∉ roundDisc c r) :
    K.numEnds K.discHole = 0 := by
  by_contra hne
  have h := K.isPiece.isHoleList K.discHole
  obtain ⟨i, s, hs⟩ := h.exists_curve_eq ⟨0, Nat.pos_of_ne_zero hne⟩
  have hmem := h.shadow_mem ⟨0, Nat.pos_of_ne_zero hne⟩
  simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, discHole, Fin.append_left] at hmem
  exact hmiss i s (show ((X.link.curve i s) 0, (X.link.curve i s) 1) ∈ _ by rw [hs]; exact hmem)

/-- Over a disc that the last link misses no ends are numbered. -/
theorem numEnds_disc_eq_zero' (hcol : T.IsColumn c r a b)
    (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ X.link.image))
    (hmiss : ∀ i s, Y.link.shadow i s ∉ roundDisc c r) : K.numEnds K.discHole = 0 := by
  by_contra hne
  have h := ((K.isCutBy' hcol hrest).isFilling_disc K.hole_discHole.1).isPiece.isRimList
  obtain ⟨i, s, hs, -⟩ := h.1 ⟨0, Nat.pos_of_ne_zero hne⟩
  obtain ⟨θ, -, -, hθ⟩ := h.2.2
  refine hmiss i s ?_
  show ((Y.link.curve i s) 0 - c.1) ^ 2 + ((Y.link.curve i s) 1 - c.2) ^ 2 ≤ r ^ 2
  have hc₁ := congrArg Prod.fst (hθ ⟨0, Nat.pos_of_ne_zero hne⟩)
  have hc₂ := congrArg Prod.snd (hθ ⟨0, Nat.pos_of_ne_zero hne⟩)
  dsimp only at hc₁ hc₂
  rw [hs, hc₁, hc₂]
  nlinarith [Real.cos_sq_add_sin_sq (θ ⟨0, Nat.pos_of_ne_zero hne⟩)]

section kept

variable (hcol : T.IsColumn c r a b)
  (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
    ((z, t) ∈ T.carrier ↔ z ∈ X.link.image))
  {B : ∀ i, Finset (Fin (K.tangle i).numCrossings)}
  [IsEmpty (Fin (K.tangle K.discHole).numCrossings)]

include hcol hrest

/-- A crossing kept in its place is read at its slot outside. -/
theorem readOutside_slot {e : Fin X.diagram.numCrossings → Fin Y.diagram.numCrossings}
    (he : ∀ x, X.drawing.crossingPoint x ∉ openRoundDisc c r →
      Y.drawing.crossingPoint (e x) = X.drawing.crossingPoint x)
    (x : Fin X.diagram.numCrossings) (j : Fin 4) :
    Cut.ReadOutside (fun _ => K.tangle_eq_of_ne) K.cut K.cut' (hT := K.isPlanar)
      (hT' := K.isPlanar') B (inl (x, j)) (inl (e x, j)) := by
  obtain ⟨⟨i, z⟩, rfl⟩ := K.cut.crossing.surjective x
  have hi : i ≠ K.discHole := by rintro rfl; exact IsEmpty.false z
  refine ⟨inl (inl ⟨i, inl (inl (z, j)), hi⟩), ?_, ?_⟩
  · show _ = ArcCode.fillCircle K.cut.pieces K.isPlanar K.code B
      (K.cut.spot (inl (inl (K.cut.crossing ⟨i, z⟩, j))))
    rw [Cut.spot_crossing]
    rfl
  · show ArcCode.fillCircle K.cut'.pieces K.isPlanar' K.code _
        (inl (inl ⟨i, castSpot (K.tangle_eq_of_ne hi).symm (inl (inl (z, j)))⟩)) =
      ArcCode.fillCircle K.cut'.pieces K.isPlanar' K.code _
        (K.cut'.spot (inl (inl (e (K.cut.crossing ⟨i, z⟩), j))))
    rw [K.isCutBy.crossing_eq (K.isCutBy' hcol hrest) K.hole_discHole.1 K.hole_discHole.2 he hi
      (K.tangle_eq_of_ne hi) z, Cut.spot_crossing,
      castSpot_symm_slot (K.tangle_eq_of_ne hi)]

/-- A free circle that leaves the disc and a free circle with its points are read by one spot
outside. -/
theorem readOutside_circle (k : Fin X.diagram.numFreeCircles) (k' : Fin Y.diagram.numFreeCircles)
    (hZ : range (Y.link.curve (Y.drawing.freeCircle k').1) =
      range (X.link.curve (X.drawing.freeCircle k).1))
    (hout : ∃ t, X.link.shadow (X.drawing.freeCircle k).1 t ∉ roundDisc c r) :
    Cut.ReadOutside (fun _ => K.tangle_eq_of_ne) K.cut K.cut' (hT := K.isPlanar)
      (hT' := K.isPlanar') B (inr k) (inr k') := by
  have hs := Link.spotOn_spot (L := X.link) (fun i => (K.isPiece.isHoleList i).exists_curve_eq)
    K.cut K.circleSet_cut (f := k) rfl
  obtain ⟨s, hs⟩ : ∃ s, K.code.SpotOn (range (X.link.curve (X.drawing.freeCircle k).1)) K.hole
      (fun o => o.elim0) K.circle (fun i => (K.tangle i).SpotOn
        (range (X.link.curve (X.drawing.freeCircle k).1)) (K.hole i) (K.innerCircle i))
      (K.cut.outsideSpot (i₀ := K.discHole) s) := by
    revert hs
    generalize K.cut.spot (inr k) = q
    intro hs
    rcases q with (⟨i, q⟩ | q) | q
    · by_cases hi : i = K.discHole
      · subst hi
        rcases q with (⟨x, -⟩ | o) | g
        · exact isEmptyElim x
        · exact ⟨inl (inr (inl ⟨_, o⟩)), hs⟩
        · have hfill := K.isCutBy.isFilling_disc K.hole_discHole.1
          obtain ⟨i, hi, hin⟩ := hfill.isPiece.range_circle.subset (mem_range_self g)
          obtain ⟨t, ht⟩ := hout
          obtain ⟨u, hu⟩ := (hi.symm.trans hs).superset
            (mem_range_self (f := X.link.curve (X.drawing.freeCircle k).1) t)
          refine absurd ?_ ht
          rw [Link.shadow, ← hu]
          exact PlaneDiagram.openRoundDisc_subset c r (hin u).1
      · exact ⟨inl (inl ⟨i, q, hi⟩), hs⟩
    · exact ⟨inl (inr q), hs⟩
    · exact ⟨inr q, hs⟩
  refine ⟨s, K.isCutBy.fillCircle_eq_of_spotOn K.isPlanar k B hs, ?_⟩
  refine (K.isCutBy' hcol hrest).fillCircle_eq_of_spotOn K.isPlanar' k' _ ?_
  rw [hZ]
  revert hs
  rcases s with (⟨i, ((x | o) | g), hi⟩ | (⟨i, o⟩ | o)) | c'
  · exact False.elim
  · intro hs
    show (K.tangle' i).SpotOn _ _ _ (castSpot (K.tangle_eq_of_ne hi).symm (inl (inr o)))
    rw [castSpot_rim]
    exact hs
  · obtain ⟨P, hP⟩ := K.hole_discHole.2 i hi
    exact absurd (g.isLt.trans_eq (K.isCutBy.numCrossings_crossing hP).2) (Nat.not_lt_zero _)
  · exact id
  · exact o.elim0
  · exact id

end kept

end ColumnCut

variable {L L' : Link} {D : LinkDiagram}

/-- A component of a link that misses the closed disc is one of a link with the same points off
the open disc, if they share a point. -/
theorem range_eq_of_missed (hmiss : ∀ i s, L.shadow i s ∉ roundDisc c r)
    (hsame : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ openRoundDisc c r →
      x ∈ L.image → x ∈ L'.image) {m : Fin L.numComponents} {m' : Fin L'.numComponents}
    (h : ∃ s u, L.curve m s = L'.curve m' u) :
    range (L.curve m) = range (L'.curve m') := by
  obtain ⟨j, hj⟩ := L'.exists_subset_range (isPreconnected_range (L.smooth m).continuous)
    (range_nonempty _) (range_subset_iff.2 fun s => hsame _
      (fun h => hmiss m s (PlaneDiagram.openRoundDisc_subset c r h))
      (mem_iUnion.2 ⟨m, s, rfl⟩))
  obtain ⟨s, u, hsu⟩ := h
  obtain ⟨t, ht⟩ := hj ⟨s, rfl⟩
  obtain rfl : j = m' := (L'.eq_imp _ _ _ _ (ht.trans hsu)).1
  exact Link.range_eq_of_subset hj

/-- Over a crossingless disc that the link before a birth misses, the points that a birth keeps
are read outside. -/
theorem ColumnCut.readOutside_birth {V : D.Drawing L} {V' : D.addCircle.Drawing L'}
    (K : T.ColumnCut c r a b (⟨L, D, V⟩ : DrawnDiagram).drawing
      (⟨L', D.addCircle, V'⟩ : DrawnDiagram).drawing)
    [IsEmpty (Fin (K.tangle K.discHole).numCrossings)]
    (hcol : T.IsColumn c r a b) (hL' : T.IsSliceAt b L')
    (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ L.image))
    (hmiss : ∀ i s, L.shadow i s ∉ roundDisc c r)
    (hcp : ∀ x, V'.crossingPoint x = V.crossingPoint x)
    (hkeep : ∀ k : Fin D.numFreeCircles, ∃ s u,
      L.curve (V.freeCircle k).1 s = L'.curve (V'.freeCircle k.castSucc).1 u)
    (B : ∀ i, Finset (Fin (K.tangle i).numCrossings)) (p : MarkedPoint D.toUnorientedDiagram) :
    Cut.ReadOutside (fun _ => K.tangle_eq_of_ne) K.cut K.cut' (hT := K.isPlanar)
      (hT' := K.isPlanar') B p (keptPoint D p) := by
  rcases p with ⟨x, j⟩ | k
  · exact K.readOutside_slot hcol hrest (e := id) (fun x _ => hcp x) x j
  exact K.readOutside_circle hcol hrest k (Fin.castSucc k : Fin (D.numFreeCircles + 1))
    (range_eq_of_missed hmiss (fun x hx hxL => hL'.1.subset
      ((hrest b (right_mem_Icc.2 hcol.lt.le) x hx).2 hxL)) (hkeep k)).symm ⟨0, hmiss _ 0⟩

/-- Over a crossingless disc that the link after a death misses, the points that a death keeps are
read outside. -/
theorem ColumnCut.readOutside_death {V : D.Drawing L} {V' : D.addCircle.Drawing L'}
    (K : T.ColumnCut c r a b (⟨L', D.addCircle, V'⟩ : DrawnDiagram).drawing
      (⟨L, D, V⟩ : DrawnDiagram).drawing)
    [IsEmpty (Fin (K.tangle K.discHole).numCrossings)]
    (hcol : T.IsColumn c r a b) (hL' : T.IsSliceAt a L')
    (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ L.image))
    (hmiss : ∀ i s, L.shadow i s ∉ roundDisc c r)
    (hcp : ∀ x, V'.crossingPoint x = V.crossingPoint x)
    (hkeep : ∀ k : Fin D.numFreeCircles, ∃ s u,
      L.curve (V.freeCircle k).1 s = L'.curve (V'.freeCircle k.castSucc).1 u)
    (B : ∀ i, Finset (Fin (K.tangle i).numCrossings)) (p : MarkedPoint D.toUnorientedDiagram) :
    Cut.ReadOutside (fun _ => K.tangle_eq_of_ne) K.cut K.cut' (hT := K.isPlanar)
      (hT' := K.isPlanar') B (keptPoint D p) p := by
  have hsame : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ openRoundDisc c r →
      (x ∈ L'.image ↔ x ∈ L.image) := fun x hx =>
    ⟨fun h => (hrest a (left_mem_Icc.2 hcol.lt.le) x hx).1 (hL'.1.superset h),
      fun h => hL'.1.subset ((hrest a (left_mem_Icc.2 hcol.lt.le) x hx).2 h)⟩
  have hrest' : ∀ t ∈ Icc a b, ∀ z : EuclideanSpace ℝ (Fin 3), (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ L'.image) := fun t ht z hz =>
    (hrest t ht z hz).trans (hsame z hz).symm
  rcases p with ⟨x, j⟩ | k
  · exact K.readOutside_slot hcol hrest' (e := id) (fun x _ => (hcp x).symm) x j
  have hZ := range_eq_of_missed hmiss (fun x hx h => (hsame x hx).2 h) (hkeep k)
  refine K.readOutside_circle hcol hrest' (Fin.castSucc k : Fin (D.numFreeCircles + 1)) k hZ
    ⟨0, fun ht => ?_⟩
  obtain ⟨u, hu⟩ := hZ.superset (mem_range_self 0)
  exact hmiss _ u (show ((L.curve _ u) 0, (L.curve _ u) 1) ∈ _ by rw [hu]; exact ht)

/-- A birth swept out has its formal map as a stable value. -/
theorem IsCirclePiece.isStableValue_birth {V : D.Drawing L} {V' : D.addCircle.Drawing L'}
    (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1) (h : T.IsCirclePiece a b V V')
    (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L') {φ : _}
    (hφ : (MovieStep.birth D).IsFormalStepMap ℤ V.isPlanar_ofLinkDiagram
      V'.isPlanar_ofLinkDiagram φ) :
    T.IsStableValue a ⟨L, D, V⟩ b ⟨L', D.addCircle, V'⟩ ((toKobUpToSign ℤ).map φ) := by
  obtain ⟨c, r, hcol, hinj, hwin, hext, hrest, hmiss, hlast, hcp, hkeep, hone, -⟩ :=
    h.exists_morseColumn hab hsub
  let X : DrawnDiagram := ⟨L, D, V⟩
  let Y : DrawnDiagram := ⟨L', D.addCircle, V'⟩
  obtain ⟨K⟩ := hcol.exists_columnCut hL hL' X.drawing Y.drawing
  have hfill := K.isCutBy.isFilling_disc K.hole_discHole.1
  have hfill' := (K.isCutBy' hcol hrest).isFilling_disc K.hole_discHole.1
  obtain ⟨_, _⟩ := K.isEmpty_crossings_of_injOn hcol hL hL' hrest hinj
  have hk := K.numEnds_disc_eq_zero hmiss
  have hf : (K.tangle K.discHole).numFreeCircles = 0 :=
    (isEmpty_crossings_of_missed hL (fun p hp hpt hd => by
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 (hL.1.subset (show (p.1, a) ∈ T.carrier by rwa [← hpt]))
      exact hmiss i s (show ((L.curve i s) 0, (L.curve i s) 1) ∈ _ by rw [hs]; exact hd))
      hfill).2
  -- the new circle
  have hf' : (K.tangle' K.discHole).numFreeCircles = 1 := by
    refine le_antisymm ((hone hL).numFreeCircles_le hL' hfill') ?_
    obtain ⟨g, -⟩ := hfill'.isPiece.range_circle.superset
      ⟨_, rfl, fun s => ⟨hlast s, fun hmem => isEmptyElim (mem_iUnion.1 hmem).choose⟩⟩
    exact g.pos
  obtain ⟨F, hF, hdeg⟩ := Cobordism.exists_isDiscs
    (stateSmoothing (K.isPlanar K.discHole) ∅) (stateSmoothing (K.isPlanar' K.discHole) ∅)
  have hdeg₁ : F.degree = 1 := by
    have hm : (stateSmoothing (K.isPlanar' K.discHole) ∅).matching =
        (stateSmoothing (K.isPlanar K.discHole) ∅).matching := by
      generalize stateSmoothing (K.isPlanar K.discHole) ∅ = S
      generalize stateSmoothing (K.isPlanar' K.discHole) ∅ = S'
      revert S S'
      rw [hk]
      exact Cobordism.matching_eq_of_isEmpty
    rw [hdeg, card_boundaryCurve_of_matching_eq hm]
    simp [card_circle_of_isEmpty, hf, hf']
  obtain ⟨_, _, g, hg⟩ := hasGenerator_of_isDiscs (K.isPlanar K.discHole)
    (K.isPlanar' K.discHole) F hF
  have hg' : IsDegreeGenerator (F.degree + K.signShift) g := hg
  rw [K.signShift_eq_zero, add_zero] at hg'
  have he : ∀ x, V.crossingPoint x ∉ openRoundDisc c r →
      V'.crossingPoint x = V.crossingPoint x := fun x _ => hcp x
  rw [Cut.toKobUpToSign_eq_map_slot_birth (fun _ => K.tangle_eq_of_ne) hF hg' hdeg₁ K.cut K.cut'
    (fun i hi x => K.isCutBy.crossing_eq (K.isCutBy' hcol hrest) K.hole_discHole.1
      K.hole_discHole.2 (e := id) he hi (K.tangle_eq_of_ne hi) x)
    (K.readOutside_birth hcol hL' hrest hmiss hcp hkeep) hφ]
  exact K.isStableValue_map hcol hL hL' hrest (hwin.exists_stable_column hcol
    fun p hp hpc => .inl ⟨rfl, hext p hp hpc⟩) (d := 1)
    (by rwa [K.signShift_eq_zero, add_zero, ← hdeg₁])

/-- A death swept out has its formal map as a stable value. -/
theorem IsCirclePiece.isStableValue_death {V : D.Drawing L} {V' : D.addCircle.Drawing L'}
    (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1) (h : T.IsCirclePiece a b V V')
    (hL' : T.IsSliceAt a L') (hL : T.IsSliceAt b L) {φ : _}
    (hφ : (MovieStep.death D).IsFormalStepMap ℤ V'.isPlanar_ofLinkDiagram
      V.isPlanar_ofLinkDiagram φ) :
    T.IsStableValue a ⟨L', D.addCircle, V'⟩ b ⟨L, D, V⟩ ((toKobUpToSign ℤ).map φ) := by
  obtain ⟨c, r, hcol, hinj, hwin, hext, hrestL, hmiss, hlast, hcp, hkeep, -, hone⟩ :=
    h.exists_morseColumn hab hsub
  let X : DrawnDiagram := ⟨L', D.addCircle, V'⟩
  let Y : DrawnDiagram := ⟨L, D, V⟩
  have hsame : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ openRoundDisc c r →
      (x ∈ L'.image ↔ x ∈ L.image) := fun x hx =>
    ⟨fun h => (hrestL a (left_mem_Icc.2 hab.le) x hx).1 (hL'.1.superset h),
      fun h => hL'.1.subset ((hrestL a (left_mem_Icc.2 hab.le) x hx).2 h)⟩
  have hrest : ∀ t ∈ Icc a b, ∀ z : EuclideanSpace ℝ (Fin 3), (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ X.link.image) := fun t ht z hz =>
    (hrestL t ht z hz).trans (hsame z hz).symm
  obtain ⟨K⟩ := hcol.exists_columnCut hL' hL X.drawing Y.drawing
  have hfill := K.isCutBy.isFilling_disc K.hole_discHole.1
  have hfill' := (K.isCutBy' hcol hrest).isFilling_disc K.hole_discHole.1
  obtain ⟨_, _⟩ := K.isEmpty_crossings_of_injOn hcol hL' hL hrest hinj
  have hk := K.numEnds_disc_eq_zero' hcol hrest hmiss
  have hf' : (K.tangle' K.discHole).numFreeCircles = 0 :=
    (isEmpty_crossings_of_missed hL (fun p hp hpt hd => by
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 (hL.1.subset (show (p.1, b) ∈ T.carrier by rwa [← hpt]))
      exact hmiss i s (show ((L.curve i s) 0, (L.curve i s) 1) ∈ _ by rw [hs]; exact hd))
      hfill').2
  -- the circle that dies
  have hf : (K.tangle K.discHole).numFreeCircles = 1 := by
    refine le_antisymm ((hone hL).numFreeCircles_le hL' hfill) ?_
    obtain ⟨g, -⟩ := hfill.isPiece.range_circle.superset
      ⟨_, rfl, fun s => ⟨hlast s, fun hmem => isEmptyElim (mem_iUnion.1 hmem).choose⟩⟩
    exact g.pos
  obtain ⟨F, hF, hdeg⟩ := Cobordism.exists_isDiscs
    (stateSmoothing (K.isPlanar K.discHole) ∅) (stateSmoothing (K.isPlanar' K.discHole) ∅)
  have hdeg₁ : F.degree = 1 := by
    have hm : (stateSmoothing (K.isPlanar' K.discHole) ∅).matching =
        (stateSmoothing (K.isPlanar K.discHole) ∅).matching := by
      generalize stateSmoothing (K.isPlanar K.discHole) ∅ = S
      generalize stateSmoothing (K.isPlanar' K.discHole) ∅ = S'
      revert S S'
      rw [hk]
      exact Cobordism.matching_eq_of_isEmpty
    rw [hdeg, card_boundaryCurve_of_matching_eq hm]
    simp [card_circle_of_isEmpty, hf, hf']
  obtain ⟨_, _, g, hg⟩ := hasGenerator_of_isDiscs (K.isPlanar K.discHole)
    (K.isPlanar' K.discHole) F hF
  have hg' : IsDegreeGenerator (F.degree + K.signShift) g := hg
  rw [K.signShift_eq_zero, add_zero] at hg'
  have he : ∀ x, V'.crossingPoint x ∉ openRoundDisc c r →
      V.crossingPoint x = V'.crossingPoint x := fun x _ => (hcp x).symm
  rw [Cut.toKobUpToSign_eq_map_slot_death (fun _ => K.tangle_eq_of_ne) hF hg' hdeg₁ K.cut K.cut'
    (fun i hi x => K.isCutBy.crossing_eq (K.isCutBy' hcol hrest) K.hole_discHole.1
      K.hole_discHole.2 (e := id) he hi (K.tangle_eq_of_ne hi) x)
    (K.readOutside_death hcol hL' hrestL hmiss hcp hkeep) hφ]
  exact K.isStableValue_map hcol hL' hL hrest (hwin.exists_stable_column hcol
    fun p hp hpc => .inl ⟨rfl, hext p hp hpc⟩) (d := 1)
    (by rwa [K.signShift_eq_zero, add_zero, ← hdeg₁])

end LinkCobordism

end Canon

end
