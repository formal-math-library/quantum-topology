import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Grouping
import Canon.Other.Proofs.Lemmas.Knot.Tangle.DrawnOver

/-!
# Drawn tangles over discs and their insertions

Over every disc whose rim a picture in general position crosses transversally there is a drawn
tangle. Two links that agree outside a disc leave one piece between it and any bigger disc, so
drawn tangles over the two discs form an insertion. An insertion goes over to links that agree
with the given ones over the bigger disc.

## Main definitions

* `DrawnTangle.holeFilling`, `DrawnTangle.fillings`: drawn tangles and crossings as fillings;
* `DrawnTangle.Insertion.holeCut`, `DrawnTangle.Insertion.holeCut'`: the two cuts of an insertion;
* `DrawnTangle.Insertion.congr`: an insertion for agreeing links.

## Main results

* `DrawnTangle.exists_isOver`, `DrawnTangle.exists_insertion`,
  `DrawnTangle.exists_insertion_asTangle`.
-/

noncomputable section

open Set Function

namespace Canon

/-- A link that agrees outside a disc with one whose picture lies in a bigger disc has its picture
there. -/
theorem Link.AgreesOn.shadow_mem {L L' : Link} {c c' : ℝ × ℝ} {r r' : ℝ}
    (hag : L.AgreesOn L' (openRoundDisc c r)ᶜ) (hsub : roundDisc c r ⊆ openRoundDisc c' r')
    (hL : ∀ i s, L.shadow i s ∈ openRoundDisc c' r') (i : Fin L'.numComponents) (s : ℝ) :
    L'.shadow i s ∈ openRoundDisc c' r' := by
  by_cases h : L'.shadow i s ∈ openRoundDisc c r
  · exact hsub (le_of_lt (α := ℝ) h)
  · obtain ⟨j, t, ht⟩ := mem_iUnion.1
      ((hag.mem_iff (L'.curve i s) h).1 (mem_iUnion.2 ⟨i, s, rfl⟩))
    rw [show L'.shadow i s = L.shadow j t from congrArg (fun x => (x 0, x 1)) ht.symm]
    exact hL j t

namespace DrawnTangle

variable {b l : ℕ} {L : Link} {c c' : ℝ × ℝ} {r r' : ℝ}

/-- A picture in general position has a drawn tangle over a disc with numbered rim. -/
theorem exists_isOver_of_isRimList (hL : L.IsGeneric) (hr : 0 < r) {e : Fin b → PictureEnd}
    (he : L.IsRimList c r e) : ∃ W : DrawnTangle b, W.IsOver L c r ∧ W.rim = e :=
  let ⟨T, point, ends, circle, hT, h⟩ := Link.exists_isTangleIn hL hr he
  ⟨⟨T, hT, point, ends, e, circle, _, _, _, _, hL, h, rfl⟩, ⟨h, rfl⟩, rfl⟩

/-- A picture in general position has a drawn tangle over every disc whose rim it crosses
transversally, at no crossing. -/
theorem exists_isOver (hL : L.IsGeneric) (hr : 0 < r)
    (hne : ∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L.radialSpeed c i s ≠ 0)
    (hinj : ∀ i j s t, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L.shadow i s = L.shadow j t → L.curve i s = L.curve j t) :
    ∃ b, ∃ W : DrawnTangle b, W.IsOver L c r :=
  let ⟨m, _, he⟩ := Link.exists_isRimList hr hne hinj
  let ⟨W, hW, _⟩ := exists_isOver_of_isRimList hL hr he
  ⟨m, W, hW⟩

/-- A drawn tangle fills its disc. -/
@[reducible] def holeFilling (W : DrawnTangle b) (hW : W.IsOver L c r) :
    L.HoleFilling (.disc c r) W.rim :=
  ⟨W.code, W.point, W.ends, W.circle, W.isPlanar, hW.isTangleIn.isFilling⟩

/-- A drawn tangle in the first hole and crossings in the others, as fillings. -/
@[reducible] def fillings (W : DrawnTangle b) (hW : W.IsOver L c r) {e₀ : Fin b → PictureEnd}
    (hrim : W.rim = e₀) {N : ℕ} {P : Fin N → ℝ × ℝ} {e : Fin N → Fin 4 → PictureEnd}
    (he : ∀ x, L.IsSlotList (P x) (e x)) (i : Fin (N + 1)) :
    L.HoleFilling ((Fin.cons (.disc c r) fun x => .crossing (P x) : Fin (N + 1) → PictureHole) i)
      (Fin.cases (motive := fun i => Fin ((Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) i) → PictureEnd)
        e₀ e i) where
  code := W.pieces (fun x => (e x 1).2) i
  point := Fin.cases (motive := fun i => Fin (W.pieces (fun x => (e x 1).2) i).numCrossings → ℝ × ℝ)
    W.point (fun x _ => P x) i
  ends := Fin.cases (motive := fun i =>
    Fin (W.pieces (fun x => (e x 1).2) i).numCrossings → Fin 4 → PictureEnd)
    W.ends (fun x _ => e x) i
  circle := Fin.cases (motive := fun i => Fin (W.pieces (fun x => (e x 1).2) i).numFreeCircles →
    Set (EuclideanSpace ℝ (Fin 3))) W.circle (fun _ a => Fin.elim0 a) i
  isPlanar := W.isPlanar_pieces _ i
  isFilling := by
    subst hrim
    induction i using Fin.cases with
    | zero => exact hW.isTangleIn.isFilling
    | succ x => exact (he x).exists_isFilling

variable {X Y : DrawnDiagram} {W W' : DrawnTangle b} {Z Z' : DrawnTangle l}

/-- Two drawn tangles over a disc of links that agree outside it form an insertion into drawn
tangles over a bigger disc. -/
theorem exists_insertion (hag : X.link.AgreesOn Y.link (openRoundDisc c r)ᶜ)
    (hW : W.IsOver X.link c r) (hW' : W'.IsOver Y.link c r) (hrim : W'.rim = W.rim)
    (hZ : Z.IsOver X.link c' r') (hZ' : Z'.IsOver Y.link c' r') (hrim' : Z'.rim = Z.rim)
    (hsub : roundDisc c r ⊆ openRoundDisc c' r') :
    Nonempty (Insertion X Y c c' r r' W W' Z Z') := by
  obtain ⟨N, P, e, A, circle, hA⟩ := Link.exists_piece_of_disc X.drawing.generic
    hZ.isPiece.proper.radius_pos hW.isPiece.proper.radius_pos hZ.isPiece.isRimList
    hW.isPiece.isRimList hsub
  have hA' := hag.isPiece hA fun Q _ hout => hout 0 c r rfl
  let F := W.fillings hW rfl fun x => hA.isHoleList (Fin.succ x)
  let F' := W'.fillings hW' hrim fun x => hA'.isHoleList (Fin.succ x)
  obtain ⟨K, hK, hKc⟩ := Link.IsTangleIn.exists_cut
    (R := ⟨c', r', Fin.cons (.disc c r) fun x => .crossing (P x)⟩) hZ.isTangleIn hA
    (fun i => (F i).isPlanar) fun i => (F i).isFilling
  obtain ⟨K', hK', hKc'⟩ := Link.IsTangleIn.exists_cut
    (R := ⟨c', r', Fin.cons (.disc c r) fun x => .crossing (P x)⟩)
    (rim := Z.rim) (hrim' ▸ hZ'.isTangleIn) hA' (fun i => (F' i).isPlanar) fun i => (F' i).isFilling
  exact ⟨{
    numOutside := N
    outside := P
    outsideEnds := e
    arcs := A
    arcCircle := circle
    isOver := hW
    isOver' := hW'
    rim_eq := hrim
    isOver_big := hZ
    isOver_big' := hZ'
    rim_eq' := hrim'
    agrees := fun x hx => hag.mem_iff x hx.2
    isPiece := hA
    isPiece' := by rw [hrim, hrim']; exact hA'
    cut := K
    cut' := K'
    point_crossing := fun x => hK 0 x
    point_crossing' := fun x => hK' 0 x
    point_outside := fun i x => hK i.succ x
    point_outside' := fun i x => hK' i.succ x
    circle_eq := hKc
    circle_eq' := fun z => by rw [hrim, hrim']; exact hKc' z }⟩

/-- Two drawn tangles over a disc of links that agree outside it form an insertion into the two
diagrams, over any bigger disc that holds the picture. -/
theorem exists_insertion_asTangle (hag : X.link.AgreesOn Y.link (openRoundDisc c r)ᶜ)
    (hW : W.IsOver X.link c r) (hW' : W'.IsOver Y.link c r) (hrim : W'.rim = W.rim)
    (hsub : roundDisc c r ⊆ openRoundDisc c' r') (hr' : 0 < r')
    (hX : ∀ i s, X.link.shadow i s ∈ openRoundDisc c' r') :
    Nonempty (Insertion X Y c c' r r' W W' X.asTangle Y.asTangle) := by
  have hY := hag.shadow_mem hsub hX
  exact exists_insertion hag hW hW' hrim (X.isOver_asTangle hr' hX) (Y.isOver_asTangle hr' hY) rfl
    hsub

namespace Insertion

variable (I : Insertion X Y c c' r r' W W' Z Z')

theorem isSlotList (x : Fin I.numOutside) :
    X.link.IsSlotList (I.outside x) (I.outsideEnds x) :=
  I.isPiece.isHoleList x.succ

theorem isSlotList' (x : Fin I.numOutside) :
    Y.link.IsSlotList (I.outside x) (I.outsideEnds x) :=
  I.isPiece'.isHoleList x.succ

theorem isPiece'_rim : Y.link.IsPiece
    ⟨c', r', Fin.cons (.disc c r) fun x => .crossing (I.outside x)⟩
    (Fin.cases W.rim I.outsideEnds) Z.rim I.arcCircle I.arcs.arc := by
  have h := I.isPiece'
  rwa [I.rim_eq, I.rim_eq'] at h

/-- The first diagram of the bigger disc cut along the piece between the discs. -/
def holeCut : X.link.HoleCut (Z.holeFilling I.isOver_big) I.arcs
    (Fin.cons (.disc c r) fun x => .crossing (I.outside x)) (Fin.cases W.rim I.outsideEnds)
    (W.fillings I.isOver rfl I.isSlotList) where
  circle := I.arcCircle
  refines := .inl ⟨c', r', rfl, I.isPiece⟩
  cut := I.cut
  crossingPoint_cut i := by
    induction i using Fin.cases with
    | zero => exact I.point_crossing
    | succ i => exact I.point_outside i
  circle_cut := I.circle_eq

/-- The diagram `Z'` as a filling with the rim of `Z`. -/
@[reducible] def bigFilling' : Y.link.HoleFilling (.disc c' r') Z.rim :=
  ⟨Z'.code, Z'.point, Z'.ends, Z'.circle, Z'.isPlanar, I.rim_eq' ▸
      I.isOver_big'.isTangleIn.isFilling⟩

/-- The second diagram of the bigger disc cut along the piece between the discs. -/
def holeCut' : Y.link.HoleCut I.bigFilling' I.arcs
    (Fin.cons (.disc c r) fun x => .crossing (I.outside x)) (Fin.cases W.rim I.outsideEnds)
    (W'.fillings I.isOver' I.rim_eq I.isSlotList') where
  circle := I.arcCircle
  refines := .inl ⟨c', r', rfl, I.isPiece'_rim⟩
  cut := I.cut'
  crossingPoint_cut i := by
    induction i using Fin.cases with
    | zero => exact I.point_crossing'
    | succ i => exact I.point_outside' i
  circle_cut z := by
    have h := I.circle_eq' z
    rw [I.rim_eq, I.rim_eq'] at h
    exact h

end Insertion

end DrawnTangle

namespace Link.AgreesOn

variable {L L' : Link} {c : ℝ × ℝ} {r : ℝ}

/-- Cuts by places of a tangle over a disc are cuts in a link that agrees over the disc. -/
theorem filledCircle_eq (h : L.AgreesOn L' (roundDisc c r)) {d : ℕ} {k : Fin d → ℕ} {l : ℕ}
    {A : ArcCode k l} {T : ∀ i, VirtualTangleDiagram (k i)}
    {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
    {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
    {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    {circle' : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hhole : ∀ i j, ∃ a s, L.curve a s = (hole i j).1)
    (hends : ∀ i x s, ∃ a t, L.curve a t = (ends i x s).1)
    (hrim : ∀ o, ∃ a s, L.curve a s = (rim o).1)
    {z : Fin A.numFreeCircles ⊕ (Σ i, Fin (T i).numFreeCircles) ⊕
      {S // S ∈ A.loops fun i => (T i).edge}} {m : Fin L.numComponents}
    (hm : ∀ s, L.shadow m s ∈ openRoundDisc c r)
    (heq : L.filledCircle ends hole rim circle circle' z = range (L.curve m)) :
    L'.filledCircle ends hole rim circle circle' z =
      L.filledCircle ends hole rim circle circle' z := by
  rcases z with a | p | S
  · rfl
  · rfl
  refine (h.loopCircle_eq (U := openRoundDisc c r) (isOpen_lt (by fun_prop) continuous_const)
    (fun Q hQ => le_of_lt (α := ℝ) hQ) hm heq fun q _ => ?_).trans heq.symm
  rcases q with ⟨i, ⟨x, s⟩ | o⟩ | ⟨i, o⟩ | o
  · obtain ⟨a, t, ht⟩ := hends i x s; exact ⟨a, t, ht⟩
  · obtain ⟨a, t, ht⟩ := hhole i o; exact ⟨a, t, ht⟩
  · obtain ⟨a, t, ht⟩ := hhole i o; exact ⟨a, t, ht⟩
  · obtain ⟨a, t, ht⟩ := hrim o; exact ⟨a, t, ht⟩

end Link.AgreesOn

/-- A drawn tangle is the picture of every link that agrees with one of which it is the picture
over the disc. -/
theorem DrawnTangle.IsOver.of_agreesOn {b : ℕ} {W : DrawnTangle b} {L L' : Link} {c : ℝ × ℝ} {r : ℝ}
    (h : W.IsOver L c r) (hL : L.AgreesOn L' (roundDisc c r)) : W.IsOver L' c r :=
  ⟨⟨hL.isPiece h.isPiece fun _ hQ _ => hQ, h.isPositive_eq, h.isInward_eq⟩,
    h.image_eq.trans (Set.ext fun x => and_congr_left fun hx => (hL.mem_iff x hx).symm)⟩

namespace DrawnTangle.Insertion

variable {b l : ℕ} {X₀ Y₀ X Y : DrawnDiagram} {c c' : ℝ × ℝ} {r r' : ℝ} {W W' : DrawnTangle b}
  {Z Z' : DrawnTangle l}

/-- An insertion is one for links that agree with the given ones over the bigger disc. -/
def congr (I : Insertion X₀ Y₀ c c' r r' W W' Z Z')
    (hX : X₀.link.AgreesOn X.link (roundDisc c' r'))
    (hY : Y₀.link.AgreesOn Y.link (roundDisc c' r')) : Insertion X Y c c' r r' W W' Z Z' :=
  have hin : roundDisc c r ⊆ roundDisc c' r' := fun _ hQ =>
    le_of_lt (α := ℝ) (I.isPiece.proper.subset 0 hQ)
  { I with
    isOver := I.isOver.of_agreesOn (hX.mono hin)
    isOver' := I.isOver'.of_agreesOn (hY.mono hin)
    isOver_big := I.isOver_big.of_agreesOn hX
    isOver_big' := I.isOver_big'.of_agreesOn hY
    agrees := fun x hx =>
      (hY.mem_iff x hx.1).trans ((I.agrees x hx).trans (hX.mem_iff x hx.1).symm)
    isPiece := hX.isPiece I.isPiece fun _ hQ _ => hQ
    isPiece' := hY.isPiece I.isPiece' fun _ hQ _ => hQ
    circle_eq := fun z => by
      obtain ⟨m, hm, hint⟩ :=
        (Set.ext_iff.1 I.isOver_big.isPiece.range_circle _).1 ⟨I.cut.circle z, rfl⟩
      refine (I.circle_eq z).trans (hX.filledCircle_eq
        (fun i => (I.isPiece.isHoleList i).exists_curve_eq) (fun i => ?_)
        (fun o => let ⟨a, s, hs, _⟩ := I.isPiece.isRimList.1 o; ⟨a, s, hs⟩)
        (fun s => (hint s).1) ((I.circle_eq z).symm.trans hm)).symm
      induction i using Fin.cases with
      | zero => exact fun x => (I.isOver.isPiece.isHoleList x).exists_curve_eq
      | succ y => exact fun _ => (I.isPiece.isHoleList y.succ).exists_curve_eq
    circle_eq' := fun z => by
      obtain ⟨m, hm, hint⟩ :=
        (Set.ext_iff.1 I.isOver_big'.isPiece.range_circle _).1 ⟨I.cut'.circle z, rfl⟩
      refine (I.circle_eq' z).trans (hY.filledCircle_eq
        (fun i => (I.isPiece'.isHoleList i).exists_curve_eq) (fun i => ?_)
        (fun o => let ⟨a, s, hs, _⟩ := I.isPiece'.isRimList.1 o; ⟨a, s, hs⟩)
        (fun s => (hint s).1) ((I.circle_eq' z).symm.trans hm)).symm
      induction i using Fin.cases with
      | zero => exact fun x => (I.isOver'.isPiece.isHoleList x).exists_curve_eq
      | succ y => exact fun _ => (I.isPiece'.isHoleList y.succ).exists_curve_eq }

end DrawnTangle.Insertion

end Canon

end
