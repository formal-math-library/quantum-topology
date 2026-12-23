import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.InnerRuns
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FilledEdges
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.NearbyColumnCut
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ReindexedPiece
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ThroughRuns
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.CutSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SameSlot

/-!
# Cuts of two drawings with one piece outside a disc

A drawn diagram is cut by a piece and fillings of its holes when crossings and free circles go by
places. Two drawn diagrams cut by one piece, with one hole a disc and the others crossings, have
the same crossings outside, and maps of crossings and free circles that keep the places outside
follow the cuts, with points over the disc read at the rim. The cuts at the two times of a column
that rests outside its disc are two such cuts.

## Main definitions

* `LinkDiagram.Drawing.IsCutBy`: a cut of a drawn diagram that goes by places.

## Main results

* `LinkDiagram.Drawing.IsCutBy.followsPoints`;
* `LinkCobordism.ColumnCut.isCutBy`, `LinkCobordism.ColumnCut.isCutBy'`.
-/

noncomputable section

open Set Function Sum

namespace Canon

namespace VirtualTangleDiagram

variable {n : ℕ} {P Q : VirtualTangleDiagram n}

/-- Reading a slot of an equal piece gives the slot. -/
theorem castSpot_slot (h : P = Q) (z : Fin P.numCrossings) (j : Fin 4) :
    castSpot h (inl (inl (finCongr
      (congrArg (fun R : VirtualTangleDiagram n => R.numCrossings) h) z, j))) =
      inl (inl (z, j)) := by
  subst h
  rfl

/-- Reading a rim point of an equal piece gives the rim point. -/
theorem castSpot_rim (h : P = Q) (o : Fin n) : castSpot h (inl (inr o)) = inl (inr o) := by
  subst h
  rfl

end VirtualTangleDiagram

namespace LinkDiagram.Drawing

open BarNatan UnorientedVirtualTangleDiagram LinkHomology

variable {D D' : LinkDiagram} {L L' : Link} {d : ℕ} {k : Fin d → ℕ}

/-- A cut of a drawn diagram goes by places: the arc diagram is the piece of the link in the
region, the codes in it fill the holes, and crossings and free circles are where the cut says. -/
structure IsCutBy (V : D.Drawing L) (R : PictureRegion d) {A : ArcCode k 0}
    (hole : ∀ i, Fin (k i) → PictureEnd)
    (circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3)))
    {T : ∀ i, VirtualTangleDiagram (k i)} (point : ∀ i, Fin (T i).numCrossings → ℝ × ℝ)
    (ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd)
    (inner : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3)))
    (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)) : Prop where
  isPiece : L.IsPiece R hole (fun o => o.elim0) circle A.arc
  isFilling : ∀ i, L.IsFilling (R.hole i) (hole i) (T i) (point i) (ends i) (inner i)
  crossingPoint_cut : ∀ i x, V.crossingPoint (c.crossing ⟨i, x⟩) = point i x
  circleSet_cut : ∀ z, V.circleSet (c.circle z) =
    L.filledCircle ends hole (fun o => o.elim0) circle inner (Equiv.sumAssoc _ _ _ z)

namespace IsCutBy

variable {R : PictureRegion d} {A : ArcCode k 0} {hole : ∀ i, Fin (k i) → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {V : D.Drawing L} {T : ∀ i, VirtualTangleDiagram (k i)}
  {point : ∀ i, Fin (T i).numCrossings → ℝ × ℝ}
  {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {inner : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
  (h : V.IsCutBy R hole circle point ends inner c) {i₀ : Fin d} {ctr : ℝ × ℝ} {r : ℝ}

include h

/-- A crossing cut out in a crossing hole is drawn at the place of the hole. -/
theorem crossingPoint_crossing {i : Fin d} {P : ℝ × ℝ} (hP : R.hole i = .crossing P)
    (z : Fin (T i).numCrossings) :
    V.crossingPoint (c.crossing ⟨i, z⟩) = P := by
  rw [h.crossingPoint_cut]
  have hf := h.isFilling i
  rw [hP] at hf
  rcases hf.refines with ⟨c', r', hH, -⟩ | ⟨hk, -⟩
  · simp at hH
  · simpa using hk.hole_eq z

/-- A piece in a crossing hole has one crossing and no free circles. -/
theorem numCrossings_crossing {i : Fin d} {P : ℝ × ℝ} (hP : R.hole i = .crossing P) :
    (T i).numCrossings = 1 ∧ (T i).numFreeCircles = 0 := by
  have hf := h.isFilling i
  rw [hP] at hf
  rcases hf.refines with ⟨c', r', hH, -⟩ | ⟨hk, h0⟩
  · simp at hH
  · exact ⟨hk.eq_one, h0⟩

section disc

variable (hdisc : R.hole i₀ = .disc ctr r)

include hdisc

/-- The piece over the disc. -/
theorem isFilling_disc :
    L.IsFilling (.disc ctr r) (hole i₀) (T i₀) (point i₀) (ends i₀) (inner i₀) :=
  hdisc ▸ h.isFilling i₀

/-- A crossing cut out over the disc is drawn over the open disc. -/
theorem crossingPoint_disc (x : Fin (T i₀).numCrossings) :
    V.crossingPoint (c.crossing ⟨i₀, x⟩) ∈ openRoundDisc ctr r := by
  rw [h.crossingPoint_cut]
  exact (h.isFilling_disc hdisc).isPiece.proper.subset x rfl

/-- Another hole misses the open disc. -/
theorem carrier_notMem {i : Fin d} (hi : i ≠ i₀) {P : ℝ × ℝ} (hP : P ∈ (R.hole i).carrier) :
    P ∉ openRoundDisc ctr r := fun hmem =>
  disjoint_left.1 (h.isPiece.proper.disjoint hi) hP (by
    rw [hdisc]; exact le_of_lt (α := ℝ) hmem)

/-- The ends at the holes are not over the open disc. -/
theorem hole_notMem (i : Fin d) (j : Fin (k i)) :
    ((hole i j).1 0, (hole i j).1 1) ∉ openRoundDisc ctr r := by
  have hl := h.isPiece.isHoleList i
  rcases eq_or_ne i i₀ with rfl | hi
  · rw [hdisc] at hl
    exact hl.notMem_openRoundDisc j
  · exact h.carrier_notMem hdisc hi (hl.shadow_mem j)

/-- A crossing drawn over the open disc is cut out over it. -/
theorem exists_crossing_disc (hout : ∀ i, i ≠ i₀ → ∃ P, R.hole i = .crossing P)
    {y : Fin D.numCrossings} (hy : V.crossingPoint y ∈ openRoundDisc ctr r) :
    ∃ x, c.crossing ⟨i₀, x⟩ = y := by
  obtain ⟨⟨i, x⟩, rfl⟩ := c.crossing.surjective y
  rcases eq_or_ne i i₀ with rfl | hi
  · exact ⟨x, rfl⟩
  obtain ⟨P, hP⟩ := hout i hi
  rw [(h.crossingPoint_crossing hP x)] at hy
  exact absurd hy (h.carrier_notMem hdisc hi (by rw [hP]; rfl))

end disc

variable {V' : D'.Drawing L'} {T' : ∀ i, VirtualTangleDiagram (k i)}
  {point' : ∀ i, Fin (T' i).numCrossings → ℝ × ℝ}
  {ends' : ∀ i, Fin (T' i).numCrossings → Fin 4 → PictureEnd}
  {inner' : ∀ i, Fin (T' i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D')}
  (h' : V'.IsCutBy R hole circle point' ends' inner' c')
  (hdisc : R.hole i₀ = .disc ctr r) (hout : ∀ i, i ≠ i₀ → ∃ P, R.hole i = .crossing P)
  {e : Fin D.numCrossings → Fin D'.numCrossings}
  (he : ∀ x, V.crossingPoint x ∉ openRoundDisc ctr r →
    V'.crossingPoint (e x) = V.crossingPoint x)

include h' hdisc hout he

/-- A map of crossings that keeps their places outside the disc carries a crossing cut out outside
to the one in the same hole. -/
theorem crossing_eq {i : Fin d} (hi : i ≠ i₀) (hT : T i = T' i) (x : Fin (T i).numCrossings) :
    e (c.crossing ⟨i, x⟩) = c'.crossing ⟨i,
      finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) hT) x⟩ := by
  obtain ⟨P, hP⟩ := hout i hi
  have hx := (h.crossingPoint_crossing hP x)
  exact V'.crossingPoint_injective ((he _ (hx.symm ▸ h.carrier_notMem hdisc hi
    (by rw [hP]; rfl))).trans (hx.trans (h'.crossingPoint_crossing hP _).symm))

/-- A point on the component that a free circle becomes is read in the pieces as a point of that
free circle. -/
theorem fillCircle_freeCircle (hT : ∀ i, (T i).IsPlanar)
    (hbig : ∀ i s, L.shadow i s ∈ openRoundDisc R.centre R.radius)
    (hesc' : ∀ i, ∃ u, L'.shadow i u ∉ roundDisc ctr r) (hsame : ∀ i, i ≠ i₀ → T i = T' i)
    (hsurj : ∀ y, V'.crossingPoint y ∉ openRoundDisc ctr r →
      ∃ x, V.crossingPoint x ∉ openRoundDisc ctr r ∧ e x = y)
    {g : Fin L.numComponents → Fin L'.numComponents}
    (hstat : ∀ i z, (z 0, z 1) ∉ openRoundDisc ctr r → z ∈ range (L'.curve (g i)) →
      z ∈ range (L.curve i))
    (q : Fin D.numFreeCircles) {φ : MarkedPoint D'.toUnorientedDiagram}
    {p : Fin L'.numComponents × ℝ} (hp : V'.LiesOn φ p) (hpm : p.1 = g (V.freeCircle q).1)
    (hpout : ∀ y, φ = inl y → V'.crossingPoint y.1 ∈ openRoundDisc ctr r →
      L'.shadow p.1 p.2 ∉ openRoundDisc ctr r)
    {π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot}
    (hπsame : ∀ i (hi : i ≠ i₀), π i = VirtualTangleDiagram.castSpot (hsame i hi))
    (hπrim : ∀ o, π i₀ (inl (inr o)) = inl (inr o))
    (hπedge : ∀ y z o, φ = inl y → (T' i₀).edge (inl z) = inr o →
      π i₀ (inl (inl z)) = inl (inr o))
    (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    ArcCode.fillCircle c.pieces hT A B (c.mapSpot c' π (c'.closedPoint φ)) =
      ArcCode.fillCircle c.pieces hT A B (c.closedPoint (inr q)) := by
  set m : Fin L.numComponents := (V.freeCircle q).1
  set X := range (L.curve m)
  have hfree : ∀ i x t, L.shadow m t ≠ point i x := fun i x t hsh => by
    rw [← h.crossingPoint_cut i x] at hsh
    obtain ⟨b', hb', -⟩ := V.exists_strand_of_shadow_eq hsh
    exact (V.freeCircle q).2 _ hb'
  have hspot : A.SpotOn X hole (fun o => o.elim0) circle
      (fun i => (T i).SpotOn X (hole i) (inner i)) (c.closedPoint (inr q)) :=
    Link.spotOn_spot (fun i => (h.isPiece.isHoleList i).exists_curve_eq) c h.circleSet_cut rfl
  -- the spot of the image
  suffices hspot' : A.SpotOn X hole (fun o => o.elim0) circle
      (fun i => (T i).SpotOn X (hole i) (inner i)) (c.mapSpot c' π (c'.closedPoint φ)) from
    congrArg Smoothing.Component.toCircle (h.isPiece.fillComponent_eq hT h.isFilling (hbig m)
      hfree B hspot' hspot)
  rcases φ with ⟨y, j⟩ | q'
  · obtain ⟨⟨i, z⟩, rfl⟩ := c'.crossing.surjective y
    show A.SpotOn X hole _ circle _
      (c.mapSpot c' π (c'.spot (inl (inl (c'.crossing ⟨i, z⟩, j)))))
    rw [Cut.spot_crossing]
    rcases eq_or_ne i i₀ with rfl | hi
    · obtain ⟨o, ho, u, hu⟩ := (h'.isFilling_disc hdisc).exists_rim_of_liesOn V'
        (fun z => c'.crossing ⟨i, z⟩) (h'.crossingPoint_cut i) hp
        (hpout _ rfl (h'.crossingPoint_disc hdisc z))
      show (T i).SpotOn X (hole i) _ (π i (inl (inl (z, j))))
      rw [hπedge _ (z, j) o rfl ho]
      exact hstat m _ (h'.hole_notMem hdisc i o) ⟨u, hpm ▸ hu⟩
    · -- a free circle passes through no old crossing
      obtain ⟨P, hP⟩ := hout i hi
      have hP' := (h'.crossingPoint_crossing hP z)
      have hPout : P ∉ openRoundDisc ctr r := h.carrier_notMem hdisc hi (by rw [hP]; rfl)
      obtain ⟨x, hxout, hx⟩ := hsurj (c'.crossing ⟨i, z⟩) (hP'.symm ▸ hPout)
      have hsh : L'.shadow (g m)
          (V'.strand (c'.crossing ⟨i, z⟩, decide (j = 1 ∨ j = 3))).2 = P := by
        rw [← hpm, hp.1, ← hP']
        exact V'.shadow_strand _ _
      obtain ⟨t, ht⟩ := hstat m _ (by
        show L'.shadow _ _ ∉ openRoundDisc ctr r
        rw [hsh]; exact hPout) ⟨_, rfl⟩
      have hsh' : L.shadow m t = P := by
        rw [← hsh, Link.shadow, ht]; rfl
      obtain ⟨⟨i', z'⟩, rfl⟩ := c.crossing.surjective x
      have hi' : i' ≠ i₀ := by
        rintro rfl
        exact hxout (h.crossingPoint_disc hdisc z')
      rw [h.crossing_eq h' hdisc hout he hi' (hsame _ hi') z'] at hx
      obtain rfl : i' = i := congrArg Sigma.fst (c'.crossing.injective hx)
      exact absurd (hsh'.trans ((h.crossingPoint_crossing hP z').symm.trans
        (h.crossingPoint_cut _ z'))) (hfree _ z' t)
  · have hX' : V'.circleSet q' = range (L'.curve (g m)) := by
      rw [circleSet, ← hpm, show p.1 = (V'.freeCircle q').1 from hp]
    have hs := Link.spotOn_spot (L := L')
      (fun i => (h'.isPiece.isHoleList i).exists_curve_eq) c' h'.circleSet_cut hX'
    show A.SpotOn X hole _ circle _ (c.mapSpot c' π (c'.spot (inr q')))
    revert hs
    generalize c'.spot (inr q') = s
    intro hs
    rcases s with (⟨i, (y | o) | g'⟩ | (⟨i, o⟩ | o)) | a'
    · exact hs.elim
    · show (T i).SpotOn X (hole i) _ (π i (inl (inr o)))
      have hkey : π i (inl (inr o)) = inl (inr o) := by
        rcases eq_or_ne i i₀ with rfl | hi
        · exact hπrim o
        · rw [hπsame i hi]
          exact VirtualTangleDiagram.castSpot_rim (hsame i hi) o
      rw [hkey]
      exact hstat m _ (h.hole_notMem hdisc i o) hs
    · exfalso
      rcases eq_or_ne i i₀ with rfl | hi
      · exact ((h'.isFilling_disc hdisc).isEmpty_freeCircles hesc').false g'
      · obtain ⟨P, hP⟩ := hout i hi
        exact g'.isLt.not_ge ((h'.numCrossings_crossing hP).2.le.trans (Nat.zero_le _))
    · exact hstat m _ (h.hole_notMem hdisc i o) hs
    · exact o.elim0
    · obtain ⟨i, hi, hin⟩ := (h.isPiece.range_circle ▸ mem_range_self a' : circle a' ∈ _)
      show circle a' = X
      have hmem : L.curve i 0 ∈ range (L'.curve (g m)) :=
        hs.subset (hi.symm ▸ mem_range_self _)
      obtain ⟨t, ht⟩ := hstat m _ (fun hd => (hin 0).2 (mem_iUnion.2 ⟨i₀, by
        rw [hdisc]; exact le_of_lt (α := ℝ) hd⟩)) hmem
      rw [hi, (L.eq_imp i m 0 t ht.symm).1]

/-- **Points follow the cuts.** Maps of crossings and free circles that keep the places outside
the disc and carry each free circle to a point of the component it becomes follow the cuts, if a
slot over the disc that leads to the rim is read as that rim point. -/
theorem followsPoints (hT : ∀ i, (T i).IsPlanar)
    (hbig : ∀ i s, L.shadow i s ∈ openRoundDisc R.centre R.radius)
    (hesc' : ∀ i, ∃ u, L'.shadow i u ∉ roundDisc ctr r)
    (hempty : IsEmpty (Fin (T i₀).numCrossings)) (hsame : ∀ i, i ≠ i₀ → T i = T' i)
    (hsurj : ∀ y, V'.crossingPoint y ∉ openRoundDisc ctr r → ∃ x, e x = y)
    {g : Fin L.numComponents → Fin L'.numComponents}
    (hstat : ∀ i z, (z 0, z 1) ∉ openRoundDisc ctr r → z ∈ range (L'.curve (g i)) →
      z ∈ range (L.curve i))
    {f : Fin D.numFreeCircles → MarkedPoint D'.toUnorientedDiagram}
    (hf : ∀ q, ∃ p, V'.LiesOn (f q) p ∧ p.1 = g (V.freeCircle q).1 ∧
      ∀ y, f q = inl y → V'.crossingPoint y.1 ∈ openRoundDisc ctr r →
        L'.shadow p.1 p.2 ∉ openRoundDisc ctr r)
    {π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot}
    (hπsame : ∀ i (hi : i ≠ i₀), π i = VirtualTangleDiagram.castSpot (hsame i hi))
    (hπrim : ∀ o, π i₀ (inl (inr o)) = inl (inr o))
    (hπedge : ∀ z o, (T' i₀).edge (inl z) = inr o → π i₀ (inl (inl z)) = inl (inr o))
    (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    c.FollowsPoints c' hT B π (mapPoint e f) := by
  rintro (⟨x, j⟩ | q)
  · obtain ⟨⟨i, z⟩, rfl⟩ := c.crossing.surjective x
    have hi : i ≠ i₀ := by rintro rfl; exact hempty.false z
    show ArcCode.fillCircle c.pieces hT A B (c.mapSpot c' π
      (c'.spot (inl (inl (e (c.crossing ⟨i, z⟩), j))))) =
        ArcCode.fillCircle c.pieces hT A B (c.spot (inl (inl (c.crossing ⟨i, z⟩, j))))
    rw [h.crossing_eq h' hdisc hout he hi (hsame i hi) z, Cut.spot_crossing, Cut.spot_crossing]
    congr 1
    refine congrArg (inl ∘ inl) (congrArg (Sigma.mk i) ?_)
    rw [hπsame i hi]
    exact VirtualTangleDiagram.castSpot_slot (hsame i hi) z j
  -- a free circle
  obtain ⟨p, hp, hpm, hpout⟩ := hf q
  exact h.fillCircle_freeCircle h' hdisc hout he hT hbig hesc' hsame
    (fun y hy => (hsurj y hy).imp fun x hx => ⟨fun hxd => by
      obtain ⟨z, rfl⟩ := h.exists_crossing_disc hdisc hout hxd
      exact hempty.false z, hx⟩)
    hstat q hp hpm hpout hπsame hπrim (fun _ z o _ => hπedge z o) B

end IsCutBy

end LinkDiagram.Drawing

namespace LinkCobordism

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ}

/-- Where a sweep changes over a set only, the surface and the slices have the points of the
first link elsewhere. -/
theorem Sweep.mem_iff_of_sdiff_eq (γ : T.Sweep a b L L') {U : Set (ℝ × ℝ)}
    (hγ : ∀ τ ∈ Icc a b, (γ.link τ).image \ cylinderOver U = L.image \ cylinderOver U)
    {τ : ℝ} (hτ : τ ∈ Icc a b) {z : EuclideanSpace ℝ (Fin 3)} (hz : (z 0, z 1) ∉ U) :
    ((z, τ) ∈ T.carrier ↔ z ∈ L.image) ∧ (z ∈ (γ.link τ).image ↔ z ∈ L.image) := by
  have h : z ∈ (γ.link τ).image ↔ z ∈ L.image :=
    ⟨fun h => ((hγ τ hτ).subset (show z ∈ _ \ cylinderOver U from ⟨h, hz⟩)).1,
      fun h => ((hγ τ hτ).superset (show z ∈ _ \ cylinderOver U from ⟨h, hz⟩)).1⟩
  exact ⟨(Set.ext_iff.1 (γ.isSliceAt τ hτ).1 z).trans h, h⟩

/-- A point outside the changing part stays on its component. -/
theorem Sweep.mem_range_final_of_sdiff_eq (γ : T.Sweep a b L L') {U : Set (ℝ × ℝ)}
    (hγ : ∀ τ ∈ Icc a b, (γ.link τ).image \ cylinderOver U = L.image \ cylinderOver U)
    (hb : T.IsSliceAt b L') {z : EuclideanSpace ℝ (Fin 3)} (hz : (z 0, z 1) ∉ U)
    (i : Fin L.numComponents) :
    z ∈ range (L'.curve (γ.final i)) ↔ z ∈ range (L.curve i) := by
  by_cases h : z ∈ L.image
  · exact γ.mem_range_final (fun τ hτ => (γ.mem_iff_of_sdiff_eq hγ hτ hz).2.2 h) i
  · refine iff_of_false (fun hz' => h ?_) fun hz' => h (mem_iUnion.2 ⟨i, hz'⟩)
    exact (γ.mem_iff_of_sdiff_eq hγ (right_mem_Icc.2 γ.le) hz).1.1
      (hb.1.superset (mem_iUnion.2 ⟨_, hz'⟩))

namespace ColumnCut

variable {c : ℝ × ℝ} {r : ℝ} {X Y : DrawnDiagram}
  (K : T.ColumnCut c r a b X.drawing Y.drawing)

/-- The cut at the first time goes by places. -/
theorem isCutBy : X.drawing.IsCutBy (PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside)
    K.hole K.circle K.point K.ends K.innerCircle K.cut :=
  ⟨K.isPiece, K.isFilling, K.crossingPoint_cut, K.circleSet_cut⟩

/-- The hole of the disc is the disc of the column and the others are crossings. -/
theorem hole_discHole :
    (PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside).hole K.discHole = .disc c r ∧
      ∀ i, i ≠ K.discHole →
        ∃ P, (PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside).hole i = .crossing P := by
  refine ⟨by simp [PictureRegion.ofDisc], fun i hi => ?_⟩
  induction i using Fin.addCases with
  | left z => exact absurd (congrArg _ (Subsingleton.elim z 0)) hi
  | right z => exact ⟨K.outside z, by simp [PictureRegion.ofDisc]⟩

/-- The pieces at the two times agree off the disc. -/
theorem tangle_eq_of_ne {i : Fin (1 + K.numOutside)} (hi : i ≠ K.discHole) :
    K.tangle i = K.tangle' i := by
  induction i using Fin.addCases with
  | left z => exact absurd (congrArg _ (Subsingleton.elim z 0)) hi
  | right z => exact (K.tangle_outside z).symm

/-- Over a resting column the cut at the last time goes by places along the same piece. -/
theorem isCutBy' (hcol : T.IsColumn c r a b)
    (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ X.link.image)) :
    Y.drawing.IsCutBy (PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside)
      K.hole K.circle K.point' K.ends' K.innerCircle' K.cut' := by
  obtain ⟨hp, hs, hc⟩ := K.motion_rigid hcol hrest
  have he : (fun i j => Prod.map K.motion.spaceMap id (K.hole i j)) = K.hole :=
    funext₂ fun i j => Prod.ext (hs i j) rfl
  have hC : (fun j => K.motion.spaceMap '' K.circle j) = K.circle := funext hc
  have hR : (PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside).map K.motion.planeMap =
      PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside := by
    simp only [PictureRegion.map, PictureRegion.ofDisc, Prod.mk.injEq, true_and]
    funext i
    induction i using Fin.addCases with
    | left x => simp [PictureHole.map]
    | right x => simp [PictureHole.map, hp]
  have hP := K.isPiece'
  rw [hR, he, hC] at hP
  refine ⟨hP, fun i => ?_, K.crossingPoint_cut', fun z => ?_⟩
  · have h := K.isFilling' i
    rw [show ((PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside).hole i).map
      K.motion.planeMap = (PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside).hole i from
      congrFun (congrArg PictureRegion.hole hR) i, congrFun he i] at h
    exact h
  · have h := K.circleSet_cut' z
    rwa [he, hC] at h

end ColumnCut

end LinkCobordism

end Canon

end
