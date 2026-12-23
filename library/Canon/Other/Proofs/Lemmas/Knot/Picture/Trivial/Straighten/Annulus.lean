import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Discs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FillPiece
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.StripCode

/-!
# The picture over an annulus with one crossing

Two concentric rims between which the link has one crossing, all strands but the two of the
crossing running across: the code over the larger disc is that over the smaller with a block
strip attached, and the strip is read off the annulus alone.

## Main definitions

* `Canon.Link.Joins`: a strand runs between two ends through a set of places;
* `Canon.Link.IsCrossingAnnulus`: the annulus with one crossing.

## Main results

* `Canon.Link.IsCrossingAnnulus.exists_isStripStep`;
* `Canon.Link.isIso_of_straight_annulus`: an annulus without crossing.
-/

noncomputable section

open Set

namespace Canon

open ArcCode

/-- The region between two concentric rims less one crossing. -/
def annulusRegion (c : ℝ × ℝ) (ρ ρ' : ℝ) (P : ℝ × ℝ) : PictureRegion 2 :=
  ⟨c, ρ', ![.disc c ρ, .crossing P]⟩

/-- The numbered ends at the holes of an annulus with one crossing. -/
def annulusEnds {m : ℕ} (e : Fin m → PictureEnd) (eP : Fin 4 → PictureEnd) :
    ∀ i, Fin (annulusHoles m i) → PictureEnd
  | 0 => e
  | 1 => eP

/-- The strand between the ends `x` and `y`, seen as strands that set off into the region `U`,
runs through it from the one that sets off to the other. -/
def Link.Joins (L : Link) (U : Set (ℝ × ℝ)) (x y : PictureEnd) : Prop :=
  y.2 = !x.2 ∧ (x.2 = true → L.RunsThrough U x.1 y.1) ∧ (y.2 = true → L.RunsThrough U y.1 x.1)

/-- Between the rims of radii `ρ < ρ'` round `c`, numbered by `e` and `e'`, the picture has the one
crossing `P`, met by the strands with numbers `a` and `a + 1` at both rims in the slots from `r`
on; every other strand runs across with its number. -/
structure Link.IsCrossingAnnulus (L : Link) (c : ℝ × ℝ) (ρ ρ' : ℝ) {m a : ℕ}
    (e e' : Fin m → PictureEnd) (P : ℝ × ℝ) (eP : Fin 4 → PictureEnd) (h : a + 2 ≤ m)
    (r : Fin 4) : Prop where
  pos : 0 < ρ
  lt : ρ < ρ'
  inner_rim : L.IsRimList c ρ e
  outer_rim : L.IsRimList c ρ' e'
  slotList : L.IsSlotList P eP
  mem : P ∈ openRoundDisc c ρ' \ roundDisc c ρ
  simple : ∀ i j s t, L.shadow i s ∈ (annulusRegion c ρ ρ' P).interior →
    L.shadow i s = L.shadow j t → L.curve i s = L.curve j t
  no_circle : ∀ i, ∃ s, L.shadow i s ∉ (annulusRegion c ρ ρ' P).interior
  outer : ∀ b : Fin 2, L.Joins (annulusRegion c ρ ρ' P).interior
    ((e' (blockIndex h b)).1, !(e' (blockIndex h b)).2) (eP (stripSlot r (outerEnd b)))
  inner : ∀ b : Fin 2, L.Joins (annulusRegion c ρ ρ' P).interior
    (e (blockIndex h b)) (eP (stripSlot r (innerEnd b)))
  straight : ∀ j, (∀ b, j ≠ blockIndex h b) →
    L.Joins (annulusRegion c ρ ρ' P).interior ((e' j).1, !(e' j).2) (e j)

namespace Link

variable {L : Link}

/-- Joined ends are paired in a piece. -/
theorem IsPiece.arc_eq_of_joins {d l n : ℕ} {k : Fin d → ℕ} {R : PictureRegion d}
    {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
    {circle : Fin n → Set (EuclideanSpace ℝ (Fin 3))}
    {arc : ArcCode.Point k l → ArcCode.Point k l} (h : L.IsPiece R hole rim circle arc)
    {x y : ArcCode.Point k l}
    (hj : L.Joins R.interior (setsOff hole rim x) (setsOff hole rim y)) : arc x = y := by
  obtain ⟨hflag, hf, hb⟩ := hj
  refine h.setsOff_injective (Prod.ext ?_ ((h.arc_flag x).trans hflag.symm))
  cases hx : (setsOff hole rim x).2
  · have hy : (setsOff hole rim y).2 = true := by rw [hflag, hx]; rfl
    have hax : (setsOff hole rim (arc x)).2 = true := by rw [h.arc_flag, hx]; rfl
    have := h.runsThrough (arc x) hax
    rw [h.arc_arc] at this
    exact this.unique_left (hb hy)
  · exact (h.runsThrough x hx).unique (hf hx)

namespace IsCrossingAnnulus

variable {c : ℝ × ℝ} {ρ ρ' : ℝ} {m a : ℕ} {e e' : Fin m → PictureEnd} {P : ℝ × ℝ}
  {eP : Fin 4 → PictureEnd} {h : a + 2 ≤ m} {r : Fin 4}

/-- The annulus is a region with holes the inner disc and the crossing. -/
theorem isProper (H : L.IsCrossingAnnulus c ρ ρ' e e' P eP h r) :
    (annulusRegion c ρ ρ' P).IsProper := by
  refine ⟨H.pos.trans H.lt, fun i c' r' hi => ?_, fun i => ?_, fun i j hij => ?_⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · obtain ⟨-, rfl⟩ : c = c' ∧ ρ = r' := by simpa [annulusRegion] using hi
      exact H.pos
    · simp [annulusRegion] at hi
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · intro Q hQ
      exact lt_of_le_of_lt (hQ : _ ≤ ρ ^ 2) (pow_lt_pow_left₀ H.lt H.pos.le two_ne_zero)
    · rintro Q rfl
      exact H.mem.1
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact absurd rfl hij
    · exact Set.disjoint_singleton_right.2 H.mem.2
    · exact Set.disjoint_singleton_left.2 H.mem.2
    · exact absurd rfl hij

/-- The code over the larger disc is that over the smaller with a strip of one crossing attached,
which the annulus alone determines. -/
theorem exists_isStripStep (H : L.IsCrossingAnnulus c ρ ρ' e e' P eP h r) (hL : L.IsGeneric) :
    ∃ hb : (block h).IsDirected
        (fun _ => (VirtualTangleDiagram.stripCrossing r (eP 1).2).isInward)
        (stripDirs (fun j => !(e j).2) fun j => !(e' j).2),
      ∀ {D D' : VirtualTangleDiagram m} {point : Fin D.numCrossings → ℝ × ℝ}
        {ends : Fin D.numCrossings → Fin 4 → PictureEnd}
        {circle : Fin D.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
        {point' : Fin D'.numCrossings → ℝ × ℝ}
        {ends' : Fin D'.numCrossings → Fin 4 → PictureEnd}
        {circle' : Fin D'.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))},
        D.IsPlanar → L.IsTangleIn c ρ D point ends e circle →
        L.IsTangleIn c ρ' D' point' ends' e' circle' →
          D'.IsStripStep D ((block h).orientedFill hb
            (fun _ => VirtualTangleDiagram.stripCrossing r (eP 1).2) fun _ => rfl) := by
  have hlists : ∀ i, L.IsHoleList ((annulusRegion c ρ ρ' P).hole i) (annulusEnds e eP i)
    | 0 => H.inner_rim
    | 1 => H.slotList
  obtain ⟨A, circle₀, hA⟩ := exists_isPiece (k := annulusHoles m) H.isProper hlists H.outer_rim
    hL H.simple
  have hfree : A.numFreeCircles = 0 := Nat.eq_zero_of_not_pos fun hpos => by
    obtain ⟨i, -, hi⟩ : circle₀ ⟨0, hpos⟩ ∈ {X | ∃ i, X = range (L.curve i) ∧
        ∀ s, L.shadow i s ∈ (annulusRegion c ρ ρ' P).interior} :=
      hA.range_circle ▸ mem_range_self _
    obtain ⟨s, hs⟩ := H.no_circle i
    exact hs (hi s)
  have hann : A.IsAnnulus h r :=
    ⟨hfree, fun b => hA.arc_eq_of_joins (x := .inr _) (y := .inl ⟨1, _⟩) (H.outer b),
      fun b => hA.arc_eq_of_joins (x := .inl ⟨0, _⟩) (y := .inl ⟨1, _⟩) (H.inner b),
      fun j hj => hA.arc_eq_of_joins (x := .inr _) (y := .inl ⟨0, _⟩) (H.straight j hj)⟩
  obtain ⟨T₀, point₀, ends₀, circle₀', hT₀, hin₀⟩ := exists_isTangleIn hL H.pos H.inner_rim
  have hX := H.slotList.exists_isFilling
  have hdir : ∀ T : VirtualTangleDiagram m, T.isInward = (fun j => !(e j).2) →
      A.IsDirected (fun i => (annulusFamily T (eP 1).2 i).isInward) fun j => !(e' j).2 := by
    intro T hT
    have hs : (fun i => (annulusFamily T (eP 1).2 i).isInward) =
        fun i j => !(annulusEnds e eP i j).2 := funext fun
      | 0 => hT
      | 1 => funext hX.isInward_eq
    exact hs ▸ hA.isDirected
  have hb := hann.isDirected_block (hdir T₀ (funext hin₀.isInward_eq))
  rw [funext hin₀.isInward_eq] at hb
  refine ⟨hb, fun {D D' point ends circle point' ends' circle'} hD hin hin' => ?_⟩
  have hTin : D.isInward = fun j => !(e j).2 := funext hin.isInward_eq
  let pointA : ∀ i, Fin (annulusFamily D (eP 1).2 i).numCrossings → ℝ × ℝ := fun
    | 0 => point
    | 1 => fun _ => P
  let endsA : ∀ i, Fin (annulusFamily D (eP 1).2 i).numCrossings → Fin 4 → PictureEnd := fun
    | 0 => ends
    | 1 => fun _ => eP
  let circleA : ∀ i, Fin (annulusFamily D (eP 1).2 i).numFreeCircles →
      Set (EuclideanSpace ℝ (Fin 3)) := fun
    | 0 => circle
    | 1 => fun z => (Fin.cast rfl z : Fin 0).elim0
  have hfill : ∀ i, L.IsFilling ((annulusRegion c ρ ρ' P).hole i) (annulusEnds e eP i)
      (annulusFamily D (eP 1).2 i) (pointA i) (endsA i) (circleA i) := fun
    | 0 => hin.isFilling
    | 1 => hX
  have hplanar : ∀ i, (annulusFamily D (eP 1).2 i).IsPlanar := fun
    | 0 => hD
    | 1 => isPlanar_crossingTangle _
  obtain ⟨σ, -, hsign, hedge, τ, -⟩ := IsTangleIn.exists_fill_iso hA hplanar hfill hin'
  have hiso : (A.orientedFill (hdir D hTin) (annulusFamily D (eP 1).2) fun _ => rfl).IsIso D' := by
    refine ⟨?_, (funext hin'.isInward_eq).symm, σ, hsign, hedge⟩
    have := Fintype.card_congr τ
    simpa [ArcCode.orientedFill, ArcCode.fill, add_assoc] using this
  exact (hann.isStripStep (hdir D hTin) hb (by rw [hTin])).of_isIso hiso.symm

end IsCrossingAnnulus

/-- If every strand runs straight across an annulus and none meets another there, the codes over
the two discs are the same. -/
theorem isIso_of_straight_annulus (hL : L.IsGeneric) {c : ℝ × ℝ} {ρ ρ' : ℝ} {m : ℕ}
    {e e' : Fin m → PictureEnd} (hρ : 0 < ρ) (hρρ' : ρ < ρ') (he : L.IsRimList c ρ e)
    (he' : L.IsRimList c ρ' e')
    (hsimple : ∀ i j s t, L.shadow i s ∈ openRoundDisc c ρ' \ roundDisc c ρ →
      L.shadow i s = L.shadow j t → L.curve i s = L.curve j t)
    (hcircle : ∀ i, ∃ s, L.shadow i s ∉ openRoundDisc c ρ' \ roundDisc c ρ)
    (hjoin : ∀ j, L.Joins (openRoundDisc c ρ' \ roundDisc c ρ) ((e' j).1, !(e' j).2) (e j))
    {D D' : VirtualTangleDiagram m} {point : Fin D.numCrossings → ℝ × ℝ}
    {ends : Fin D.numCrossings → Fin 4 → PictureEnd}
    {circle : Fin D.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    {point' : Fin D'.numCrossings → ℝ × ℝ}
    {ends' : Fin D'.numCrossings → Fin 4 → PictureEnd}
    {circle' : Fin D'.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))} (hD : D.IsPlanar)
    (hin : L.IsTangleIn c ρ D point ends e circle)
    (hin' : L.IsTangleIn c ρ' D' point' ends' e' circle') : D'.IsIso D := by
  let R : PictureRegion 1 := ⟨c, ρ', fun _ => .disc c ρ⟩
  have hint : R.interior = openRoundDisc c ρ' \ roundDisc c ρ := by
    simp [R, PictureRegion.interior, PictureHole.carrier, iUnion_const]
  have hR : R.IsProper := by
    refine ⟨hρ.trans hρρ', fun i c' r' hi => ?_, fun i Q hQ => ?_, fun i j hij => ?_⟩
    · obtain ⟨-, rfl⟩ : c = c' ∧ ρ = r' := by simpa [R] using hi
      exact hρ
    · exact lt_of_le_of_lt (hQ : _ ≤ ρ ^ 2) (pow_lt_pow_left₀ hρρ' hρ.le two_ne_zero)
    · exact absurd (Subsingleton.elim i j) hij
  obtain ⟨A, circle₀, hA⟩ := exists_isPiece (k := fun _ : Fin 1 => m) hR (hole := fun _ => e)
    (fun _ => he) (rim := e') he' hL fun i j s t hs hst => hsimple i j s t (hint ▸ hs) hst
  have hfree : A.numFreeCircles = 0 := Nat.eq_zero_of_not_pos fun hpos => by
    obtain ⟨i, -, hi⟩ : circle₀ ⟨0, hpos⟩ ∈ {X | ∃ i, X = range (L.curve i) ∧
        ∀ s, L.shadow i s ∈ R.interior} := hA.range_circle ▸ mem_range_self _
    obtain ⟨s, hs⟩ := hcircle i
    exact hs (hint ▸ hi s)
  have hflag : (fun j => !(e' j).2) = fun j => !(e j).2 := funext fun j => by
    rw [(hjoin j).1, Bool.not_not]
  have hdir : A.IsDirected (fun _ => D.isInward) D.isInward := by
    have h := hA.isDirected
    rw [hflag] at h
    rwa [funext hin.isInward_eq]
  obtain ⟨σ, -, hsign, hedge, τ, -⟩ := IsTangleIn.exists_fill_iso (T := fun _ : Fin 1 => D)
    (point := fun _ => point) (ends := fun _ => ends) (circle' := fun _ => circle) hA
    (fun _ => hD) (fun _ => hin.isFilling) hin'
  have hiso : (A.orientedFill hdir (fun _ => D) fun _ => rfl).IsIso D' := by
    refine ⟨?_, ?_, σ, hsign, hedge⟩
    · have := Fintype.card_congr τ
      simpa [ArcCode.orientedFill, ArcCode.fill, add_assoc] using this
    · show D.isInward = D'.isInward
      rw [funext hin'.isInward_eq, funext hin.isInward_eq, hflag]
  exact hiso.symm.trans (isIso_fill_of_straight hfree
    (fun j => hA.arc_eq_of_joins (x := .inr j) (y := .inl ⟨0, j⟩) (hint.symm ▸ hjoin j)) hdir)

end Link

end Canon

end
