import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.EdgeSpot
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.SpotColour

/-!
# Colours of ends along a cut

Colour the ends of the strands of each link and its circles so that a strand keeps its colour
between crossings. In a cut given by places these colours give the colouring of the filling. So
if a column keeps the colours of ends and circles outside its disc, colourings of drawn diagrams
read from them are kept outside discs.

## Main definitions

* `Canon.Link.IsEndColouring`: colours of ends that strands keep between crossings;
* `Canon.LinkDiagram.Drawing.cutColour`: the colours of the points of a filling.

## Main results

* `Canon.LinkDiagram.Drawing.IsCutBy.isSpotColour_cutColour`;
* `Canon.LinkCobordism.isKeptOutside_of_isEndColouring`.
-/

noncomputable section

open Set Function Sum

namespace Canon

namespace Link

variable {L : Link}

/-- A strand keeps its colour between crossings, and so does a circle without crossings. -/
structure IsEndColouring (L : Link) (col : PictureEnd → Bool)
    (circ : Set (EuclideanSpace ℝ (Fin 3)) → Bool) : Prop where
  /-- Along a stretch without crossings. -/
  gap : ∀ i s δ, 0 < δ → (∀ u ∈ Ioo s (s + δ), ¬ L.IsDoublePoint (i, u)) →
    col (L.curve i s, true) = col (L.curve i (s + δ), false)
  /-- Through a point that is no crossing. -/
  through : ∀ i s, ¬ L.IsDoublePoint (i, s) →
    col (L.curve i s, true) = col (L.curve i s, false)
  /-- Along a component without crossings. -/
  circle : ∀ i s b, (∀ u, ¬ L.IsDoublePoint (i, u)) →
    col (L.curve i s, b) = circ (range (L.curve i))

/-- A point with no other over it is no double point. -/
theorem not_isDoublePoint_of_forall {i : Fin L.numComponents} {s : ℝ}
    (h : ∀ j t, L.shadow j t = L.shadow i s → L.curve j t = L.curve i s) :
    ¬ L.IsDoublePoint (i, s) := fun ⟨q, _, hne, hq⟩ =>
  hne (L.eq_imp _ _ _ _ (h q.1 q.2 hq))

variable {d : ℕ} {k : Fin d → ℕ} {l n : ℕ} {R : PictureRegion d}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
  {circle : Fin n → Set (EuclideanSpace ℝ (Fin 3))} {arc : ArcCode.Point k l → ArcCode.Point k l}
  {col : PictureEnd → Bool} {circ : Set (EuclideanSpace ℝ (Fin 3)) → Bool}

/-- A colour of ends is kept along the arcs of a piece. -/
theorem IsPiece.colour_arc (hA : L.IsPiece R hole rim circle arc)
    (hcol : L.IsEndColouring col circ) (z : ArcCode.Point k l) :
    col (setsOff hole rim (arc z)) = col (setsOff hole rim z) := by
  have key : ∀ z, (setsOff hole rim z).2 = true →
      col (setsOff hole rim z) = col (setsOff hole rim (arc z)) := fun z hz => by
    obtain ⟨i, s, δ, hδ, hx, hy, -, -, hin⟩ := hA.runsThrough z hz
    rw [show setsOff hole rim z = (L.curve i s, true) from Prod.ext hx.symm hz,
      show setsOff hole rim (arc z) = (L.curve i (s + δ), false) from
        Prod.ext hy.symm (by rw [hA.arc_flag, hz]; rfl)]
    exact hcol.gap i s δ hδ fun u hu => not_isDoublePoint_of_forall fun j t ht =>
      (hA.simple i j u t (hin u hu) ht.symm).symm
  cases hz : (setsOff hole rim z).2
  · have h := key (arc z) (by rw [hA.arc_flag, hz]; rfl)
    rwa [hA.arc_arc] at h
  · exact (key z hz).symm

/-- The two flags at a rim point have one colour. -/
theorem IsRimList.colour_flip {c : ℝ × ℝ} {r : ℝ} {m : ℕ} {e : Fin m → PictureEnd}
    (h : L.IsRimList c r e) (hr : 0 < r) (hcol : L.IsEndColouring col circ) (j : Fin m) :
    col ((e j).1, !(e j).2) = col (e j) := by
  obtain ⟨i, s, hs, -, -⟩ := h.1 j
  have hne : ¬ L.IsDoublePoint (i, s) := not_isDoublePoint_of_forall fun j' t ht => by
    have hsh : L.shadow i s = ((e j).1 0, (e j).1 1) := by rw [← hs]; rfl
    obtain ⟨a, ha⟩ := h.2.1 j' t (by rw [ht, hsh]; exact h.sq_add_sq j)
    obtain rfl : a = j := h.injective_shadow hr (by
      show ((e a).1 0, (e a).1 1) = _
      rw [ha]
      exact ht.trans hsh)
    rw [← ha, hs]
  have key : ∀ b, col (L.curve i s, !b) = col (L.curve i s, b) := by
    rintro (_ | _)
    exacts [hcol.through i s hne, (hcol.through i s hne).symm]
  have he : e j = (L.curve i s, (e j).2) := Prod.ext hs.symm rfl
  rw [← hs]
  conv_rhs => rw [he]
  exact key _

end Link

namespace LinkDiagram.Drawing

open BarNatan UnorientedVirtualTangleDiagram LinkHomology

variable {D : LinkDiagram} {L : Link} {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0}
  {T : ∀ i, VirtualTangleDiagram (k i)}

/-- The colours at the points of a filling, from the colours of ends and circles. -/
def cutColour (col : PictureEnd → Bool) (circ : Set (EuclideanSpace ℝ (Fin 3)) → Bool)
    (hole : ∀ i, Fin (k i) → PictureEnd)
    (circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3)))
    (ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd)
    (inner : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))) :
    (A.FillSpot fun i => (T i).toUnorientedVirtualTangleDiagram.Spot) → Bool :=
  Sum.elim
    (Sum.elim
      (fun p => Sum.elim
        (Sum.elim (fun x => col (ends p.1 x.1 x.2)) fun o => col (hole p.1 o))
        (fun g => circ (inner p.1 g)) p.2)
      fun a => col (setsOff hole (fun o => o.elim0) a))
    fun f => circ (circle f)

namespace IsCutBy

variable {V : D.Drawing L} {R : PictureRegion d} {hole : ∀ i, Fin (k i) → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {point : ∀ i, Fin (T i).numCrossings → ℝ × ℝ}
  {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {inner : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)} {col : PictureEnd → Bool}
  {circ : Set (EuclideanSpace ℝ (Fin 3)) → Bool} {κ : PointColouring D}

/-- **Colours of ends give the colouring of the filling.** -/
theorem isSpotColour_cutColour (h : V.IsCutBy R hole circle point ends inner c)
    (hcol : L.IsEndColouring col circ) (hslot : ∀ x s, κ (inl (x, s)) = col (V.slotEnd x s))
    (hcircle : ∀ q, κ (inr q) = circ (V.circleSet q)) :
    c.IsSpotColour κ (cutColour col circ hole circle ends inner) where
  point p := by
    rcases p with ⟨x, s⟩ | q
    · obtain ⟨⟨i, a⟩, rfl⟩ := c.crossing.surjective x
      refine Eq.trans ?_ (hslot (c.crossing ⟨i, a⟩) s).symm
      rw [← h.ends_eq_slotEnd i a]
      exact congrArg _ (c.spot_crossing i a s)
    · have hfree : ∀ u, ¬ L.IsDoublePoint ((V.freeCircle q).1, u) := fun u hu => by
        obtain ⟨y, hy⟩ := (V.mem_range ((V.freeCircle q).1, Int.fract u)).2
          ⟨⟨Int.fract_nonneg u, Int.fract_lt_one u⟩,
            (L.isDoublePoint_iff_of_eq_add_int (V.freeCircle q).1 (Int.fract u) ⌊u⌋).1
              (by rwa [Int.fract_add_floor])⟩
        exact (V.freeCircle q).2 y (congrArg Prod.fst hy)
      have hs := Link.spotOn_spot (fun i => (h.isPiece.isHoleList i).exists_curve_eq) c
        h.circleSet_cut (f := q) rfl
      show cutColour col circ hole circle ends inner (c.spot (inr q)) = _
      refine Eq.trans ?_ (hcircle q).symm
      revert hs
      generalize c.spot (inr q) = z
      have hon : ∀ e : PictureEnd, e.1 ∈ V.circleSet q → col e = circ (V.circleSet q) := by
        rintro ⟨_, b⟩ ⟨u, rfl⟩
        exact hcol.circle _ u b hfree
      rcases z with (⟨i, (x | o) | g⟩ | a) | f <;> intro hs
      exacts [hs.elim, hon _ hs, congrArg circ hs, hon _ hs, congrArg circ hs]
  edge i w := by
    rcases (h.isFilling i).refines with ⟨c', r', hH, hP⟩ | ⟨hk, -⟩
    · have hl := h.isPiece.isHoleList i
      rw [hH] at hl
      have hr := h.isPiece.proper.hole_radius_pos i c' r' hH
      obtain ⟨z, rfl⟩ := (ArcCode.crossingPointEquiv (T i).numCrossings (k i)).surjective w
      have key : ∀ z, col (setsOff (fun x => ends i x) (hole i) z) =
          cutColour (A := A) col circ hole circle ends inner
            (inl (inl ⟨i, inl (ArcCode.crossingPointEquiv (T i).numCrossings (k i) z)⟩)) := by
        rintro (⟨x, s⟩ | o)
        · rfl
        · exact hl.colour_flip hr hcol o
      rw [← key, show (T i).edge (ArcCode.crossingPointEquiv _ (k i) z) =
        ArcCode.crossingPointEquiv _ (k i) (tangleArc (T i) z) from
        ((ArcCode.crossingPointEquiv _ (k i)).apply_symm_apply _).symm, ← key]
      exact hP.colour_arc hcol z
    · have hedge : ∀ x s, (T i).edge (inl (x, s)) = inr (Fin.cast (hk.card_eq x) s) := fun x s =>
        (ArcCode.crossingPointEquiv _ _).symm_apply_eq.1 (hk.arc_eq x s)
      have hend : ∀ x s, col (ends i x s) = col (hole i (Fin.cast (hk.card_eq x) s)) := fun x s =>
        congrArg col (hk.end_eq x s)
      rcases w with ⟨x, s⟩ | o
      · rw [hedge]
        exact (hend x s).symm
      · obtain ⟨x, s, rfl⟩ : ∃ (x : Fin (T i).numCrossings) (s : Fin 4),
            Fin.cast (hk.card_eq x) s = o :=
          let x₀ : Fin (T i).numCrossings := ⟨0, by rw [hk.eq_one]; exact one_pos⟩
          ⟨x₀, Fin.cast (hk.card_eq x₀).symm o, Fin.ext rfl⟩
        rw [← hedge x s, (T i).edge_edge]
        exact (hedge x s).symm ▸ hend x s
  rim i o := rfl
  arc a := h.isPiece.colour_arc hcol a

end IsCutBy

end LinkDiagram.Drawing

namespace LinkCobordism

open LinkHomology BarNatan VirtualTangleDiagram

/-- **Colours read from ends are kept outside discs** where columns keep the colours of ends and
circles there. -/
theorem isKeptOutside_of_isEndColouring {κ : ∀ X : DrawnDiagram, PointColouring X.diagram}
    {S : ∀ X : DrawnDiagram, Finset (Fin X.diagram.numCrossings)}
    (hκ : ∀ X, IsColoured X.diagram (S X) (κ X)) (col : Link → PictureEnd → Bool)
    (circ : Link → Set (EuclideanSpace ℝ (Fin 3)) → Bool)
    (hcol : ∀ X : DrawnDiagram, X.link.IsEndColouring (col X.link) (circ X.link))
    (hslot : ∀ (X : DrawnDiagram) x s, κ X (inl (x, s)) = col X.link (X.drawing.slotEnd x s))
    (hcircle : ∀ (X : DrawnDiagram) q, κ X (inr q) = circ X.link (X.drawing.circleSet q))
    (hmotion : ∀ {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
      {X Y : DrawnDiagram} (K : T.ColumnCut c r a b X.drawing Y.drawing), T.IsColumn c r a b →
        T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
          (∀ i j, col Y.link (Prod.map K.motion.spaceMap id (K.hole i j)) =
            col X.link (K.hole i j)) ∧
          ∀ f, circ Y.link (K.motion.spaceMap '' K.circle f) = circ X.link (K.circle f)) :
    IsKeptOutside κ := by
  refine isKeptOutside_of_isSpotColour hκ fun {L₀ L₁ T c r a b X Y} K hcolumn hX hY => ?_
  obtain ⟨hend, hcirc⟩ := hmotion K hcolumn hX hY
  have hY' : Y.drawing.IsCutBy
      ((PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside).map K.motion.planeMap)
      (fun i j => Prod.map K.motion.spaceMap id (K.hole i j))
      (fun j => K.motion.spaceMap '' K.circle j) K.point' K.ends' K.innerCircle' K.cut' :=
    ⟨K.isPiece', K.isFilling', K.crossingPoint_cut', K.circleSet_cut'⟩
  have hsY := hY'.isSpotColour_cutColour (hcol Y) (hslot Y) (hcircle Y)
  have hsX := K.isCutBy.isSpotColour_cutColour (hcol X) (hslot X) (hcircle X)
  refine ⟨_, _, hsX, hsY, ?_⟩
  rintro ((⟨i, w, hi⟩ | (⟨i, o⟩ | o)) | f)
  · obtain ⟨P, hP⟩ := K.hole_discHole.2 i hi
    have hne : IsEmpty (Fin (K.tangle i).numFreeCircles) := by
      rw [(K.isCutBy.numCrossings_crossing hP).2]
      exact Fin.isEmpty
    rcases w with (⟨x, s⟩ | o) | g
    · -- a slot is an end of the hole
      have hcast : castSpot (K.tangle_eq_of_ne hi).symm (inl (inl (x, s))) =
          inl (inl (finCongr (congrArg (fun R : VirtualTangleDiagram (K.numEnds i) =>
            R.numCrossings) (K.tangle_eq_of_ne hi)) x, s)) := by
        generalize_proofs he hc
        revert he hc
        generalize K.tangle' i = U
        rintro rfl _
        rfl
      have hf := (K.isFilling i).refines
      have hf' := (K.isFilling' i).refines
      rw [hP] at hf hf'
      rcases hf with ⟨_, _, hH, -⟩ | ⟨hk, -⟩
      · simp at hH
      rcases hf' with ⟨_, _, hH, -⟩ | ⟨hk', -⟩
      · simp [PictureHole.map] at hH
      show col X.link (K.ends i x s) = LinkDiagram.Drawing.cutColour (col Y.link) (circ Y.link) _ _
        K.ends' K.innerCircle' (inl (inl ⟨i, castSpot _ (inl (inl (x, s)))⟩))
      rw [hcast]
      show _ = col Y.link (K.ends' i _ s)
      rw [hk.end_eq x s, hk'.end_eq _ s]
      exact (hend i _).symm
    · show col X.link (K.hole i o) = LinkDiagram.Drawing.cutColour (col Y.link) (circ Y.link) _ _
        K.ends' K.innerCircle' (inl (inl ⟨i, castSpot _ (inl (inr o))⟩))
      rw [VirtualTangleDiagram.castSpot_rim]
      exact (hend i o).symm
    · exact hne.elim g
  · exact (hend i o).symm
  · exact o.elim0
  · exact (hcirc f).symm

end LinkCobordism

end Canon

end
