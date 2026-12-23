import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.GenericSlices
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Constancy
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Discs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.TangleCut

/-!
# The cuts at the two ends of a column

The diagrams drawn at the two ends of a column are one arc diagram filled with pieces: the
tangles over the disc in one hole, and in the others the crossings outside, the same at both ends
and moved by the motion of the column.

## Main definitions

* `LinkCobordism.ColumnCut`: such a pair of cuts.

## Main results

* `LinkDiagram.Drawing.exists_cut`: a drawn diagram with a piece and fillings is cut;
* `LinkCobordism.IsColumn.exists_columnCut`.
-/

noncomputable section

open Set Function

namespace Canon

/-- A region given by a disc hole and crossing holes. -/
def PictureRegion.ofDisc (c₀ : ℝ × ℝ) (ρ : ℝ) (c : ℝ × ℝ) (r : ℝ) {N : ℕ} (P : Fin N → ℝ × ℝ) :
    PictureRegion (1 + N) :=
  ⟨c₀, ρ, Fin.append (fun _ : Fin 1 => .disc c r) fun x => .crossing (P x)⟩

namespace Link

variable {L L' : Link} {k : ℕ} {H : PictureHole} {e : Fin k → PictureEnd}
  {T : VirtualTangleDiagram k} {point : Fin T.numCrossings → ℝ × ℝ}
  {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
  {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- The filling of a crossing hole goes along with the crossing. -/
theorem IsFilling.map_crossing {P : ℝ × ℝ} (h : L.IsFilling (.crossing P) e T point ends circle)
    (φ : ℝ × ℝ → ℝ × ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    L'.IsFilling ((PictureHole.crossing P).map φ) (fun j => Prod.map ψ id (e j)) T
      (fun x => φ (point x)) (fun x j => Prod.map ψ id (ends x j)) fun a => ψ '' circle a where
  refines := by
    rcases h.refines with ⟨c, r, hH, -⟩ | ⟨hk, h0⟩
    · simp at hH
    · exact .inr ⟨⟨hk.eq_one, fun j => congrArg (PictureHole.map φ) (hk.hole_eq j), hk.card_eq,
        fun j x => congrArg (Prod.map ψ id) (hk.end_eq j x), hk.arc_eq⟩, h0⟩
  isPositive_eq x := h.isPositive_eq x
  isInward_eq o := h.isInward_eq o

end Link

namespace LinkDiagram.Drawing

variable {D : LinkDiagram} {L : Link} (V : D.Drawing L) {d : ℕ} {k : Fin d → ℕ}
  {R : PictureRegion d} {A : ArcCode k 0} {hole : ∀ i, Fin (k i) → PictureEnd}
  {rim : Fin 0 → PictureEnd} {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {T : ∀ i, VirtualTangleDiagram (k i)} {point : ∀ i, Fin (T i).numCrossings → ℝ × ℝ}
  {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {circle' : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- A drawn diagram is cut by a piece that holds the picture and planar fillings of its holes:
crossings correspond by places and closed curves by components. -/
theorem exists_cut (hdisc : ∀ i s, L.shadow i s ∈ openRoundDisc R.centre R.radius)
    (hA : L.IsPiece R hole rim circle A.arc) (hT : ∀ i, (T i).IsPlanar)
    (hfill : ∀ i, L.IsFilling (R.hole i) (hole i) (T i) (point i) (ends i) (circle' i)) :
    ∃ K : BarNatan.Cut A T (VirtualTangleDiagram.ofLinkDiagram D),
      (∀ i x, V.crossingPoint (K.crossing ⟨i, x⟩) = point i x) ∧
        ∀ z, V.circleSet (K.circle z) =
          L.filledCircle ends hole rim circle circle' (Equiv.sumAssoc _ _ _ z) := by
  have hQ := V.isTangleIn_ofLinkDiagram hA.proper.radius_pos hdisc
  obtain rfl : rim = fun o => o.elim0 := funext fun o => o.elim0
  exact hQ.exists_cut hA hT hfill

end LinkDiagram.Drawing

namespace LinkCobordism

variable {L₀ L₁ L L' : Link} (T : LinkCobordism L₀ L₁) (centre : ℝ × ℝ) (radius : ℝ)
  {D D' : LinkDiagram}

/-- A pair of cuts of the diagrams drawn at the two ends of a column: one arc diagram, with the
same fillings at the crossings outside the disc, which move by a motion of the column. -/
structure ColumnCut (a b : ℝ) (V : D.Drawing L) (V' : D'.Drawing L') where
  /-- The radius of a disc about the origin that holds the pictures. -/
  largeRadius : ℝ
  /-- The motion of the column. -/
  motion : T.ColumnMotion centre radius (0, 0) largeRadius a b
  /-- The number of crossings outside the disc. -/
  numOutside : ℕ
  /-- The crossings outside the disc at the first time. -/
  outside : Fin numOutside → ℝ × ℝ
  /-- The numbers of ends at the holes. -/
  numEnds : Fin (1 + numOutside) → ℕ
  /-- The arc diagram. -/
  code : ArcCode numEnds 0
  /-- The ends at the holes at the first time. -/
  hole : ∀ i, Fin (numEnds i) → PictureEnd
  /-- The circles outside at the first time. -/
  circle : Fin code.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))
  isPiece : L.IsPiece (PictureRegion.ofDisc (0, 0) largeRadius centre radius outside) hole
    (fun o => o.elim0) circle code.arc
  isPiece' : L'.IsPiece
    ((PictureRegion.ofDisc (0, 0) largeRadius centre radius outside).map motion.planeMap)
    (fun i j => Prod.map motion.spaceMap id (hole i j)) (fun o => o.elim0)
    (fun j => motion.spaceMap '' circle j) code.arc
  /-- The pieces at the first time. -/
  tangle : ∀ i, VirtualTangleDiagram (numEnds i)
  /-- Their crossings. -/
  point : ∀ i, Fin (tangle i).numCrossings → ℝ × ℝ
  /-- The ends at their crossings. -/
  ends : ∀ i, Fin (tangle i).numCrossings → Fin 4 → PictureEnd
  /-- Their circles. -/
  innerCircle : ∀ i, Fin (tangle i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))
  /-- The pieces at the last time. -/
  tangle' : ∀ i, VirtualTangleDiagram (numEnds i)
  /-- Their crossings. -/
  point' : ∀ i, Fin (tangle' i).numCrossings → ℝ × ℝ
  /-- The ends at their crossings. -/
  ends' : ∀ i, Fin (tangle' i).numCrossings → Fin 4 → PictureEnd
  /-- Their circles. -/
  innerCircle' : ∀ i, Fin (tangle' i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))
  isPlanar : ∀ i, (tangle i).IsPlanar
  isPlanar' : ∀ i, (tangle' i).IsPlanar
  tangle_outside : ∀ x, tangle' (Fin.natAdd 1 x) = tangle (Fin.natAdd 1 x)
  isFilling : ∀ i,
    L.IsFilling ((PictureRegion.ofDisc (0, 0) largeRadius centre radius outside).hole i) (hole i)
      (tangle i) (point i) (ends i) (innerCircle i)
  isFilling' : ∀ i, L'.IsFilling
    (((PictureRegion.ofDisc (0, 0) largeRadius centre radius outside).hole i).map motion.planeMap)
    (fun j => Prod.map motion.spaceMap id (hole i j)) (tangle' i) (point' i) (ends' i)
      (innerCircle' i)
  /-- The cut at the first time. -/
  cut : BarNatan.Cut code tangle (VirtualTangleDiagram.ofLinkDiagram D)
  /-- The cut at the last time. -/
  cut' : BarNatan.Cut code tangle' (VirtualTangleDiagram.ofLinkDiagram D')
  crossingPoint_cut : ∀ i x, V.crossingPoint (cut.crossing ⟨i, x⟩) = point i x
  crossingPoint_cut' : ∀ i x, V'.crossingPoint (cut'.crossing ⟨i, x⟩) = point' i x
  circleSet_cut : ∀ z, V.circleSet (cut.circle z) =
    L.filledCircle ends hole (fun o => o.elim0) circle innerCircle (Equiv.sumAssoc _ _ _ z)
  circleSet_cut' : ∀ z, V'.circleSet (cut'.circle z) =
    L'.filledCircle ends' (fun i j => Prod.map motion.spaceMap id (hole i j)) (fun o => o.elim0)
      (fun j => motion.spaceMap '' circle j) innerCircle' (Equiv.sumAssoc _ _ _ z)

variable {T centre radius} {a b : ℝ}

/-- The diagrams drawn at the ends of a column have pairs of cuts in arbitrarily large discs with
any numbering of the rim at the first time. -/
theorem IsColumn.exists_columnCut_of_rim (hcol : T.IsColumn centre radius a b)
    (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L') (V : D.Drawing L) (V' : D'.Drawing L')
    (ρ₀ : ℝ) {m : ℕ} {e : Fin m → PictureEnd} (he : L.IsRimList centre radius e) :
    ∃ K : T.ColumnCut centre radius a b V V', ρ₀ ≤ K.largeRadius ∧
      ∃ h : m = K.numEnds (Fin.castAdd K.numOutside 0),
        ∀ j, K.hole (Fin.castAdd K.numOutside 0) (Fin.cast h j) = e j := by
  have hgen := hL.isGeneric hcol.generic_start
  have hgen' := hL'.isGeneric hcol.generic_end
  -- a disc that holds everything
  obtain ⟨B, hB⟩ := ((T.isCompact.image (f := shadowPoint)
    (by unfold shadowPoint; fun_prop)).isBounded).subset_closedBall (0 : ℝ × ℝ)
  set ρ : ℝ := 2 * (|B| + |centre.1| + |centre.2| + radius) + 1 + |ρ₀|
  have hρ : 0 < ρ := by
    have := hcol.radius_pos
    positivity
  have hbig : ∀ p ∈ T.carrier, shadowPoint p ∈ openRoundDisc (0, 0) ρ := fun p hp => by
    have h := mem_closedBall_zero_iff.1 (hB ⟨p, hp, rfl⟩)
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h
    show ((shadowPoint p).1 - 0) ^ 2 + ((shadowPoint p).2 - 0) ^ 2 < ρ ^ 2
    nlinarith [sq_abs (shadowPoint p).1, sq_abs (shadowPoint p).2, abs_nonneg (shadowPoint p).1,
      abs_nonneg (shadowPoint p).2, le_abs_self B, abs_nonneg centre.1, abs_nonneg centre.2,
      hcol.radius_pos, abs_nonneg ρ₀]
  have hsub : roundDisc centre radius ⊆ openRoundDisc (0, 0) ρ := fun Q hQ => by
    have hQ' : (Q.1 - centre.1) ^ 2 + (Q.2 - centre.2) ^ 2 ≤ radius ^ 2 := hQ
    have h₁ : |Q.1 - centre.1| ≤ radius :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (Q.2 - centre.2)]) hcol.radius_pos.le
    have h₂ : |Q.2 - centre.2| ≤ radius :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (Q.1 - centre.1)]) hcol.radius_pos.le
    have hlt : |Q.1| + |Q.2| < ρ := by
      linarith [abs_sub_abs_le_abs_sub Q.1 centre.1, abs_sub_abs_le_abs_sub Q.2 centre.2,
        abs_nonneg B, abs_nonneg centre.1, abs_nonneg centre.2, abs_nonneg ρ₀]
    show (Q.1 - 0) ^ 2 + (Q.2 - 0) ^ 2 < ρ ^ 2
    nlinarith [sq_abs Q.1, sq_abs Q.2, abs_nonneg Q.1, abs_nonneg Q.2]
  have hmem : ∀ i s, ((L.curve i s, a) : SpaceTime) ∈ T.carrier := fun i s =>
    hL.1.symm.subset (mem_iUnion.2 ⟨i, s, rfl⟩)
  have hdisc : ∀ i s, L.shadow i s ∈ openRoundDisc (0, 0) ρ := fun i s => hbig _ (hmem i s)
  have hdisc' : ∀ i s, L'.shadow i s ∈ openRoundDisc (0, 0) ρ := fun i s =>
    hbig _ (hL'.1.symm.subset (mem_iUnion.2 ⟨i, s, rfl⟩) : ((L'.curve i s, b) : SpaceTime) ∈ _)
  have ha : a ∈ Icc a b := left_mem_Icc.2 hcol.lt.le
  -- the piece outside at the first time
  obtain ⟨N, P, k, A, hole, circle, hA, -, hdiscHole⟩ :=
    Link.exists_piece_of_rimLists hgen hρ
      (rim := fun o : Fin 0 => o.elim0)
      ⟨fun o => o.elim0, fun i s hs => absurd hs (hdisc i s).ne, fun o => o.elim0,
        fun o => o.elim0, fun o => o.elim0, fun o => o.elim0⟩
      (fun _ : Fin 1 => centre) (fun _ => radius) (fun _ => hcol.radius_pos) (fun _ => hsub)
      (fun x y hxy => absurd (Subsingleton.elim x y) hxy) (fun _ => e) fun _ => he
  obtain ⟨M, hA'⟩ := hcol.exists_piece_transport hL hL'
    (R := PictureRegion.ofDisc (0, 0) ρ centre radius P) hA (fun p hp _ => hbig p hp)
    (i₀ := Fin.castAdd N 0) (by simp [PictureRegion.ofDisc]) (fun i c' r' => by
      refine Fin.addCases (fun x _ => by rw [Subsingleton.elim x 0]) (fun x h => ?_) i
      simp [PictureRegion.ofDisc] at h)
  -- the fillings
  obtain ⟨T₀, point, ends, inner, hT₀, hfill⟩ := hA.exists_isFilling hgen
  have hfill' : ∀ i, ∃ (U : VirtualTangleDiagram (k i)) (point' : Fin U.numCrossings → ℝ × ℝ)
      (ends' : Fin U.numCrossings → Fin 4 → PictureEnd)
      (inner' : Fin U.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))),
      U.IsPlanar ∧ L'.IsFilling
          (((PictureRegion.ofDisc (0, 0) ρ centre radius P).hole i).map M.planeMap)
        (fun j => Prod.map M.spaceMap id (hole i j)) U point' ends' inner' ∧
        ∀ x, i = Fin.natAdd 1 x → U = T₀ i := by
    intro i
    induction i using Fin.addCases with
    | left z =>
      obtain ⟨U, point', ends', inner', hU, hf⟩ :=
        Link.IsHoleList.exists_isFilling hgen' (hA'.proper.hole_radius_pos _)
          (hA'.isHoleList (Fin.castAdd N z))
      exact ⟨U, point', ends', inner', hU, hf, fun x hx => absurd (congrArg Fin.val hx)
        (by simp; omega)⟩
    | right x =>
      have hf := hfill (Fin.natAdd 1 x)
      simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, Fin.append_right] at hf ⊢
      exact ⟨_, _, _, _, hT₀ _, hf.map_crossing M.planeMap M.spaceMap, fun _ _ => rfl⟩
  choose U point' ends' inner' hU hfillU hsame using hfill'
  obtain ⟨K, hK, hKc⟩ := V.exists_cut (R := PictureRegion.ofDisc (0, 0) ρ centre radius P)
    hdisc hA hT₀ hfill
  have hA'' : L'.IsPiece ((PictureRegion.ofDisc (0, 0) ρ centre radius P).map M.planeMap)
      (fun i j => Prod.map M.spaceMap id (hole i j)) (fun o => o.elim0)
      (fun j => M.spaceMap '' circle j) A.arc := by
    convert hA' using 2
  obtain ⟨K', hK', hKc'⟩ := V'.exists_cut (R := (PictureRegion.ofDisc (0, 0) ρ centre radius P).map
      M.planeMap)
    hdisc' hA'' hU hfillU
  refine ⟨{
    largeRadius := ρ
    numOutside := N
    outside := P
    motion := M
    numEnds := k
    code := A
    hole := hole
    circle := circle
    isPiece := hA
    isPiece' := hA''
    tangle := T₀
    point := point
    ends := ends
    innerCircle := inner
    tangle' := U
    point' := point'
    ends' := ends'
    innerCircle' := inner'
    isPlanar := hT₀
    isPlanar' := hU
    tangle_outside := fun x => hsame _ x rfl
    isFilling := hfill
    isFilling' := hfillU
    cut := K
    cut' := K'
    crossingPoint_cut := hK
    crossingPoint_cut' := hK'
    circleSet_cut := hKc
    circleSet_cut' := hKc' }, ?_, hdiscHole 0⟩
  show ρ₀ ≤ ρ
  linarith [le_abs_self ρ₀, abs_nonneg B, abs_nonneg centre.1, abs_nonneg centre.2,
    hcol.radius_pos]

/-- The diagrams drawn at the ends of a column have pairs of cuts in arbitrarily large discs. -/
theorem IsColumn.exists_columnCut_of_le (hcol : T.IsColumn centre radius a b)
    (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L') (V : D.Drawing L) (V' : D'.Drawing L')
    (ρ₀ : ℝ) : ∃ K : T.ColumnCut centre radius a b V V', ρ₀ ≤ K.largeRadius := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hcol.lt.le
  have hmem : ∀ i s, ((L.curve i s, a) : SpaceTime) ∈ T.carrier := fun i s =>
    hL.1.symm.subset (mem_iUnion.2 ⟨i, s, rfl⟩)
  have hne : ∀ i s, ((L.shadow i s).1 - centre.1) ^ 2 + ((L.shadow i s).2 - centre.2) ^ 2 =
      radius ^ 2 → L.radialSpeed centre i s ≠ 0 := fun i s hs h0 => by
    obtain ⟨w, -, hw⟩ := hL.2 i s
    have hd := ((L.smooth i).differentiable (by simp) s).hasDerivAt
    have hds : deriv (L.shadow i) s = (deriv (L.curve i) s 0, deriv (L.curve i) s 1) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd)).deriv
    rw [Link.radialSpeed, hds] at h0
    exact L.deriv_ne_zero i s (congrArg Prod.fst
      (hcol.rim_transverse _ (hmem i s) ha hs ((deriv (L.curve i) s, 0) : SpaceTime)
        (mem_tangentSpan_of_isPositiveFrame T hw).2 rfl h0))
  have hinj : ∀ i j s t, ((L.shadow i s).1 - centre.1) ^ 2 + ((L.shadow i s).2 - centre.2) ^ 2 =
      radius ^ 2 → L.shadow i s = L.shadow j t → L.curve i s = L.curve j t := fun i j s t hs hst =>
    congrArg Prod.fst (hcol.rim_injective _ (hmem i s) _ (hmem j t) ha hs rfl hst)
  obtain ⟨m, e, he⟩ := Link.exists_isRimList hcol.radius_pos hne hinj
  exact (hcol.exists_columnCut_of_rim hL hL' V V' ρ₀ he).imp fun _ h => h.1

/-- The diagrams drawn at the ends of a column have a pair of cuts. -/
theorem IsColumn.exists_columnCut (hcol : T.IsColumn centre radius a b) (hL : T.IsSliceAt a L)
    (hL' : T.IsSliceAt b L') (V : D.Drawing L) (V' : D'.Drawing L') :
    Nonempty (T.ColumnCut centre radius a b V V') :=
  let ⟨K, _⟩ := hcol.exists_columnCut_of_le hL hL' V V' 0
  ⟨K⟩

namespace ColumnCut

variable {V : D.Drawing L} {V' : D'.Drawing L'} (K : T.ColumnCut centre radius a b V V')

/-- The crossings outside lie off the closed disc. -/
theorem outside_notMem (x : Fin K.numOutside) :
    K.outside x ∉ roundDisc centre radius := fun hx => by
  refine Set.disjoint_left.1 (K.isPiece.proper.disjoint (i := Fin.castAdd K.numOutside 0)
    (j := Fin.natAdd 1 x) fun e => by
      have := congrArg Fin.val e
      simp at this
      omega) ?_ (show K.outside x ∈ ((PictureRegion.ofDisc (0, 0) K.largeRadius centre radius
        K.outside).hole (Fin.natAdd 1 x)).carrier by
        simp [PictureRegion.ofDisc, PictureHole.carrier])
  simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, Fin.append_left]
  exact hx

/-- The ends at the holes are not over the open disc. -/
theorem hole_notMem (i : Fin (1 + K.numOutside)) (j : Fin (K.numEnds i)) :
    ((K.hole i j).1 0, (K.hole i j).1 1) ∉ openRoundDisc centre radius := by
  have h := K.isPiece.isHoleList i
  induction i using Fin.addCases with
  | left z =>
    obtain rfl : z = 0 := Subsingleton.elim _ _
    simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, Fin.append_left] at h
    exact h.notMem_openRoundDisc j
  | right x =>
    simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, Fin.append_right] at h
    rw [h.shadow_eq j]
    exact fun hlt => K.outside_notMem x (le_of_lt (α := ℝ) hlt)

end ColumnCut

end LinkCobordism

end Canon
