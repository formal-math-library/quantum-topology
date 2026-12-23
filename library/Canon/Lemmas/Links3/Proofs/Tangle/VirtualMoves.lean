/-
Reidemeister moves on raw codes of tangle diagrams are moves in a planar part.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.CodeMoves
import Canon.Lemmas.Links3.Tangle.SmallFaces

/-!
# Reidemeister moves on raw codes

A raw code is the code of a virtual tangle diagram.  Such a diagram arises from a diagram without
virtual crossings by joining end points in pairs outside the strip
(`Published3.Links.TangleMoves.JoinsEnds`).  The moves between raw codes,
`TangleB.RawPD.IsCodeMove`, take place in such a planar part: they are the Reidemeister moves of
`Canon.Published3.Tangle.CodeMoves`, with end points joined afterwards.  So the moves between planar
codes determine those between all raw codes.

## Main definition

* `Published3.Links.TangleMoves.InPlanarPart`: two diagrams differ in a planar part in a given way.

## Main results

* `Published3.Links.TangleMoves.addsOrientedCurl_iff_inPlanarPart`,
  `addsOrientedBigon_iff_inPlanarPart`, `flipsOrientedTriangle_iff_inPlanarPart`: the three moves.
* `Published3.Links.TangleMoves.isCodeMove_iff_inPlanarPart`: a renumbering or one move.
-/

open TangleB RawPD Diagram Published3.TangleCode

namespace Published3.Links.TangleMoves

variable {a b k : ℕ}

/-- **Two diagrams that differ in a planar part.**  The oriented raw codes `X` and `Y` arise from
two planar diagrams with the relation `R` by joining the same end points in pairs outside the
strip. -/
def InPlanarPart (R : ∀ {c d : ℕ}, OrientedCode c d → OrientedCode c d → Prop)
    (X Y : Σ D : RawPD a b, D.Orientation) : Prop :=
  ∃ (c d : ℕ) (P Q : OrientedCode c d) (L : List ((Fin c ⊕ Fin d) × (Fin c ⊕ Fin d)))
    (g : Fin a ⊕ Fin b → Fin c ⊕ Fin d), R P Q ∧
      JoinsEnds (raw P).1 L g X.1 (raw P).2.out X.2.out ∧
      JoinsEnds (raw Q).1 L g Y.1 (raw Q).2.out Y.2.out

variable {X Y : Σ D : RawPD a b, D.Orientation}

/-! ### Curls and faces with two sides -/

/-- If two diagrams have equally many closed components without crossings, all of the same
direction, then they have the same ones. -/
theorem loopsAmong_of_loopDir {P Q : OrientedCode a b} (hl : Q.1.loops = P.1.loops)
    (hP : ∀ i, P.2.loopDir i = true) (hQ : ∀ i, Q.2.loopDir i = true) : LoopsAmong Q P := by
  intro s
  refine (Finset.card_equiv (finCongr hl) fun i => ?_).le
  simp only [Finset.mem_filter_univ, hP, hQ]

/-- **Crossings at the corners of a face erased.**  Let the ends `x i` be the corners of a face of
the diagram `Y`, with the code `S`, and let `X` be `Y` with crossings at the corners erased.  Then
`X` and `Y` differ by the erasing of crossings at the corners of such a face in a planar part. -/
theorem IsFaceCode.inPlanarPart {S S₀ : RawPD k 0} {s : S.Crossing → S.Crossing}
    (hS : IsFaceCode S s) (hP : S.IsPlanar) (hP₀ : S₀.IsPlanar) (hl : S.loops = 0)
    (hl₀ : S₀.loops = 0) {cs : List S.Crossing} (hcs : cs.Nodup) {f₀ : S₀.Crossing → S.Crossing}
    {s₀ : S₀.Crossing → ZMod 4} (h₀ : S.ErasesVia cs S₀ f₀ s₀)
    {x : S.Crossing → Y.1.Crossing × ZMod 4} (hx : Function.Injective fun i => (x i).1)
    (h : ∀ i, Y.1.edge (Sum.inl (Y.1.rot (x i))) = Sum.inl (x (s i)))
    (ho : ∀ i, S.isOver (i, 0) = Y.1.isOver (x i))
    (he : Y.1.ErasesCarrying (cs.map fun i => (x i).1) X.1 Y.2.out X.2.out) :
    InPlanarPart (fun P Q => LoopsAmong Q P ∧ ∃ y : S.Crossing → (raw Q).1.Crossing × ZMod 4,
      Function.Injective (fun i => (y i).1) ∧
      (∀ i, (raw Q).1.edge (Sum.inl ((raw Q).1.rot (y i))) = Sum.inl (y (s i))) ∧
      (∀ i, (raw Q).1.isOver (y i) = Y.1.isOver (x i)) ∧
      (raw Q).1.ErasesCarrying (cs.map fun i => (y i).1) (raw P).1 (raw Q).2.out (raw P).2.out)
      X Y := by
  obtain ⟨F, hF⟩ := hS.exists_isPiece hx h ho
  obtain ⟨m, T, o, o₀, L, g, hT, hE, ho₀, ho', hXY⟩ :=
    hF.exists_joinsEnds_of_erases hS.1 hl hcs h₀ he
  exact ⟨k + m, 0, ⟨(beside S₀ T).toPD (isPlanar_beside hP₀ hT), PD.Orientation.ofRaw o₀⟩,
    ⟨(beside S T).toPD (isPlanar_beside hP hT), PD.Orientation.ofRaw o⟩, L, g,
    ⟨loopsAmong_of_loopDir (congrArg (· + T.loops) (hl.trans hl₀.symm)) ho₀ ho',
      fun i => (Fin.castAdd T.numCrossings i, 0), Fin.castAdd_injective _ _, hS.edge_beside T,
      fun i => (isOver_beside_left S T i 0).trans (ho i), hE⟩, hXY⟩

/-- **The first move between raw codes** is the first Reidemeister move in a planar part, performed
so that it adds a crossing. -/
theorem addsOrientedCurl_iff_inPlanarPart :
    AddsOrientedCurl X Y ↔ InPlanarPart (fun P Q => P.1.numCrossings ≤ Q.1.numCrossings ∧
      ∃ t, IsOrientedReidemeisterMove (.inl t) P Q) X Y := by
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨c, d, P, Q, L, g, ⟨hl, y, -, hy, -, hE⟩, hXY⟩ :=
      (isFaceCode_curlCode (!Y.1.isOver x)).inPlanarPart (isPlanar_curlCode _) isPlanar_capCode rfl
        rfl (List.nodup_singleton (0 : Fin 1)) (erasesVia_curlCode _) (x := fun _ => x)
        (fun i j _ => Subsingleton.elim (α := Fin 1) i j) (fun _ => by rw [← hx, Y.1.edge_edge])
        (fun _ => by cases Y.1.isOver x <;> rfl) he
    have hy' : (raw Q).1.edge (Sum.inl (y (0 : Fin 1))) = Sum.inl ((raw Q).1.rot (y (0 : Fin 1))) :=
      (congrArg (raw Q).1.edge (hy (0 : Fin 1))).symm.trans ((raw Q).1.edge_edge _)
    obtain ⟨t, ht⟩ := addsOrientedCurl_iff.1 ⟨_, hy', hE⟩
    exact ⟨c, d, P, Q, L, g, ⟨(numCrossings_lt_of_erasesCarrying hE).le, t, Or.inl ⟨ht, hl⟩⟩, hXY⟩
  · rintro ⟨c, d, P, Q, L, g, ⟨hn, t, h⟩, hX, ⟨hL, hg, hLg, e, r, hj, ho⟩⟩
    have h : AddsOrientedCurl (raw P) (raw Q) := by
      rcases h with h | h
      · exact addsOrientedCurl_iff.2 ⟨t, h.1⟩
      · obtain ⟨x, -, hx⟩ := addsOrientedCurl_iff.2 ⟨t, h.1⟩
        exact absurd (numCrossings_lt_of_erasesCarrying hx) hn.not_gt
    obtain ⟨x, hx, he⟩ := h
    obtain ⟨x, rfl⟩ := exists_turn_eq e r x
    have hx' : Y.1.edge (Sum.inl (Y.1.rot x)) = Sum.inl x :=
      hj.edge_rot hg (by rw [← hx, (raw Q).1.edge_edge])
    exact ⟨x, by rw [← hx', Y.1.edge_edge], hj.erasesCarrying ho (List.nodup_singleton x.1) he hX⟩

/-- **The second move between raw codes** is the second Reidemeister move in a planar part,
performed so that it adds two crossings. -/
theorem addsOrientedBigon_iff_inPlanarPart :
    AddsOrientedBigon X Y ↔ InPlanarPart (fun P Q => P.1.numCrossings ≤ Q.1.numCrossings ∧
      ∃ t, IsOrientedReidemeisterMove (.inr (.inl t)) P Q) X Y := by
  constructor
  · rintro ⟨p, q, hpq, h₁, h₂, h₃, h₄, he⟩
    let x : Fin 2 → Y.1.Crossing × ZMod 4 := ![p, q]
    obtain ⟨c, d, P, Q, L, g, ⟨hl, y, hn, hy, hyo, hE⟩, hXY⟩ :=
      isFaceCode_bigonCode.inPlanarPart isPlanar_bigonCode isPlanar_twoCapsCode rfl rfl
        (cs := [(0 : Fin 2), (1 : Fin 2)]) (by decide) erasesVia_bigonCode (x := x)
        (by
          intro i j h
          fin_cases i <;> fin_cases j
          exacts [rfl, absurd h hpq, absurd h.symm hpq, rfl])
        (by
          intro i
          fin_cases i
          exacts [h₁, h₂])
        (by
          intro i
          fin_cases i
          exacts [h₃.symm, h₄.symm]) he
    obtain ⟨t, ht⟩ := addsOrientedBigon_iff.1 ⟨y (0 : Fin 2), y (1 : Fin 2),
      fun h => Fin.zero_ne_one (hn h), hy (0 : Fin 2), hy (1 : Fin 2),
      (hyo (0 : Fin 2)).trans h₃, (hyo (1 : Fin 2)).trans h₄, hE⟩
    exact ⟨c, d, P, Q, L, g, ⟨(numCrossings_lt_of_erasesCarrying hE).le, t, Or.inl ⟨ht, hl⟩⟩, hXY⟩
  · rintro ⟨c, d, P, Q, L, g, ⟨hn, t, h⟩, hX, ⟨hL, hg, hLg, e, r, hj, ho⟩⟩
    have h : AddsOrientedBigon (raw P) (raw Q) := by
      rcases h with h | h
      · exact addsOrientedBigon_iff.2 ⟨t, h.1⟩
      · obtain ⟨p, q, -, -, -, -, -, hx⟩ := addsOrientedBigon_iff.2 ⟨t, h.1⟩
        exact absurd (numCrossings_lt_of_erasesCarrying hx) hn.not_gt
    obtain ⟨p, q, hpq, h₁, h₂, h₃, h₄, he⟩ := h
    obtain ⟨p, rfl⟩ := exists_turn_eq e r p
    obtain ⟨q, rfl⟩ := exists_turn_eq e r q
    have hpq' : p.1 ≠ q.1 := fun h => hpq (congrArg e h)
    exact ⟨p, q, hpq', hj.edge_rot hg h₁, hj.edge_rot hg h₂, (hj.2.2 p).symm.trans h₃,
      (hj.2.2 q).symm.trans h₄, hj.erasesCarrying ho (cs := [p.1, q.1]) (by simpa using hpq') he hX⟩

/-! ### Triangles -/

/-- A third move between raw codes is a third move between planar diagrams, with end points joined
afterwards. -/
theorem inPlanarPart_of_flipsOrientedTriangle (h : FlipsOrientedTriangle X Y) :
    InPlanarPart (fun P Q => ∃ t, IsOrientedReidemeisterMove (.inr (.inr t)) P Q) X Y := by
  obtain ⟨p, q, s, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hi⟩ := h
  let x : Fin 3 → X.1.Crossing × ZMod 4 := ![p, q, s]
  have hx : Function.Injective fun i => (x i).1 := by
    intro i j h
    fin_cases i <;> fin_cases j
    exacts [rfl, absurd h h₁, absurd h h₃, absurd h.symm h₁, rfl, absurd h h₂, absurd h.symm h₃,
      absurd h.symm h₂, rfl]
  let S : RawPD 6 0 := triangleCode fun i => !X.1.isOver (x i)
  have hS : IsFaceCode S fun i : Fin 3 => (i + 1 : Fin 3) := isFaceCode_triangleCode _
  have hSo (i : S.Crossing) : S.isOver (i, 0) = X.1.isOver (x i) := by
    change (false == !X.1.isOver (x i)) = _
    cases X.1.isOver (x i) <;> rfl
  obtain ⟨F, hF⟩ := hS.exists_isPiece hx
    (by
      intro i
      fin_cases i
      exacts [h₄, h₅, h₆]) hSo
  obtain ⟨m, T, o', L, g, e, r, hT, hL, hg, hLg, hj, ho, he⟩ :=
    hF.exists_joinsVia_beside hS.1 rfl X.2
  let y (i : Fin 3) : (beside S T).Crossing × ZMod 4 := (Fin.castAdd T.numCrossings i, 0)
  have hy (i : Fin 3) : (e (x i).1, (x i).2 + r (x i).1) = y i :=
    (congrArg (fun j => (e (x i).1, j + r (x i).1)) (zero_add (x i).2).symm).trans (he (i, 0))
  have hside (i : Fin 3) : (beside S T).edge (Sum.inl ((beside S T).rot (y i))) =
      Sum.inl (y (i + 1)) := hS.edge_beside T i
  have hover (i : Fin 3) : (beside S T).isOver (y i) = X.1.isOver (x i) :=
    (isOver_beside_left S T i 0).trans (hSo i)
  have hne {i j : Fin 3} (h : i ≠ j) : (y i).1 ≠ (y j).1 := fun h' =>
    h (Fin.castAdd_injective 3 _ h')
  have hP : (beside S T).IsPlanar := isPlanar_beside (isPlanar_triangleCode _) hT
  have hQ : ((beside S T).flipTriangle (y 0) (y 1) (y 2)).IsPlanar := by
    have h := (isPlanar_iff _).1 (isPlanar_beside
      (isPlanar_flipTriangle_triangleCode fun i => !X.1.isOver (x i)) hT)
    rw [isPlanar_iff]
    exact (flipTriangle_beside_edge (S := S) (T := T) fun i => ((i : Fin 3), 0)) ▸ h
  have hj' := hj.flipTriangle hg (x 0) (x 1) (x 2)
  rw [hy, hy, hy] at hj'
  refine ⟨6 + m, 0, ⟨(beside S T).toPD hP, PD.Orientation.ofRaw o'⟩,
    ⟨((beside S T).flipTriangle (y 0) (y 1) (y 2)).toPD hQ,
      PD.Orientation.ofRaw (o'.flipTriangle (hside 0) (hside 1) (hside 2))⟩, L, g,
    exists_thirdMove_iff.2 ⟨⟨y 0, y 1, y 2, hne (by decide), hne (by decide), hne (by decide),
      hside 0, hside 1, hside 2, (hover 0).trans h₇, (hover 2).trans h₈, isoCarrying_refl _ _⟩,
      fun _ => le_rfl⟩, ⟨hL, hg, hLg, e, r, hj, ho⟩, ?_⟩
  exact JoinsEnds.of_isoCarrying_right (E := X.1.flipTriangle p q s) (dir' := X.2.out)
    ⟨hL, hg, hLg, e, r, hj', ho⟩ hi

/-- **The third move between raw codes** is the third Reidemeister move in a planar part. -/
theorem flipsOrientedTriangle_iff_inPlanarPart :
    FlipsOrientedTriangle X Y ↔
      InPlanarPart (fun P Q => ∃ t, IsOrientedReidemeisterMove (.inr (.inr t)) P Q) X Y := by
  refine ⟨inPlanarPart_of_flipsOrientedTriangle, ?_⟩
  rintro ⟨c, d, P, Q, L, g, h, ⟨hL, hg, hLg, e, r, hj, ho⟩, hY⟩
  obtain ⟨⟨p, q, s, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hi⟩, -⟩ := exists_thirdMove_iff.1 h
  obtain ⟨p, rfl⟩ := exists_turn_eq e r p
  obtain ⟨q, rfl⟩ := exists_turn_eq e r q
  obtain ⟨s, rfl⟩ := exists_turn_eq e r s
  have hX : JoinsEnds ((raw P).1.flipTriangle (e p.1, p.2 + r p.1) (e q.1, q.2 + r q.1)
      (e s.1, s.2 + r s.1)) L g (X.1.flipTriangle p q s) (raw P).2.out X.2.out :=
    ⟨hL, hg, hLg, e, r, hj.flipTriangle hg p q s, ho⟩
  exact ⟨p, q, s, fun h => h₁ (congrArg e h), fun h => h₂ (congrArg e h),
    fun h => h₃ (congrArg e h), hj.edge_rot hg h₄, hj.edge_rot hg h₅, hj.edge_rot hg h₆,
    (hj.2.2 p).symm.trans h₇, (hj.2.2 s).symm.trans h₈,
    hX.isoCarrying (JoinsEnds.of_isoCarrying_left hY (isoCarrying_symm hi))⟩

/-! ### All moves -/

/-- Every oriented raw code arises from a planar diagram by joining end points. -/
theorem exists_joinsEnds (X : Σ D : RawPD a b, D.Orientation) : ∃ (c d : ℕ) (P : OrientedCode c d)
    (L : List ((Fin c ⊕ Fin d) × (Fin c ⊕ Fin d))) (g : Fin a ⊕ Fin b → Fin c ⊕ Fin d),
      JoinsEnds (raw P).1 L g X.1 (raw P).2.out X.2.out := by
  obtain ⟨m, T, o, L, g, e, r, hT, hL, hg, hLg, hj, ho, -⟩ :=
    (isPiece_emptyCode X.1 0).exists_joinsVia_beside (fun q => q.elim Fin.elim0 Fin.elim0) rfl X.2
  exact ⟨_, _, ⟨(beside (emptyCode 0) T).toPD (isPlanar_beside (isPlanar_emptyCode 0) hT),
    PD.Orientation.ofRaw o⟩, L, g, hL, hg, hLg, e, r, hj, ho⟩

/-- **The moves between raw codes are determined by the Reidemeister moves.**  Two oriented raw
codes differ by a renumbering or by one of the three moves exactly when they differ in a planar part
by one step in a chain of Reidemeister moves that removes no crossings. -/
theorem isCodeMove_iff_inPlanarPart : IsCodeMove X Y ↔
    InPlanarPart (fun P Q => P.1.numCrossings ≤ Q.1.numCrossings ∧ IsStep P Q) X Y := by
  constructor
  · rintro (h | h | h | h)
    · obtain ⟨c, d, P, L, g, hX⟩ := exists_joinsEnds X
      exact ⟨c, d, P, P, L, g, ⟨le_rfl, Or.inl ⟨isoCarrying_iff.1 (isoCarrying_refl _ _),
        fun _ => le_rfl⟩⟩, hX, hX.of_isoCarrying_right h⟩
    · obtain ⟨c, d, P, Q, L, g, ⟨hn, t, h⟩, hXY⟩ := addsOrientedCurl_iff_inPlanarPart.1 h
      exact ⟨c, d, P, Q, L, g, ⟨hn, Or.inr ⟨_, h⟩⟩, hXY⟩
    · obtain ⟨c, d, P, Q, L, g, ⟨hn, t, h⟩, hXY⟩ := addsOrientedBigon_iff_inPlanarPart.1 h
      exact ⟨c, d, P, Q, L, g, ⟨hn, Or.inr ⟨_, h⟩⟩, hXY⟩
    · obtain ⟨c, d, P, Q, L, g, ⟨t, h⟩, hXY⟩ := flipsOrientedTriangle_iff_inPlanarPart.1 h
      refine ⟨c, d, P, Q, L, g, ⟨?_, Or.inr ⟨_, h⟩⟩, hXY⟩
      obtain ⟨⟨p, q, s, -, -, -, -, -, -, -, -, -, e, -⟩, -⟩ := exists_thirdMove_iff.1 ⟨t, h⟩
      exact (Fin.equiv_iff_eq.1 ⟨e⟩).le
  · rintro ⟨c, d, P, Q, L, g, ⟨hn, h | ⟨t | t | t, h⟩⟩, hXY⟩
    · exact Or.inl ((hXY.1.of_isoCarrying_left
        (isoCarrying_symm (isoCarrying_iff.2 h.1))).isoCarrying hXY.2)
    · exact Or.inr (Or.inl
        (addsOrientedCurl_iff_inPlanarPart.2 ⟨c, d, P, Q, L, g, ⟨hn, t, h⟩, hXY⟩))
    · exact Or.inr (Or.inr (Or.inl
        (addsOrientedBigon_iff_inPlanarPart.2 ⟨c, d, P, Q, L, g, ⟨hn, t, h⟩, hXY⟩)))
    · exact Or.inr (Or.inr (Or.inr
        (flipsOrientedTriangle_iff_inPlanarPart.2 ⟨c, d, P, Q, L, g, ⟨t, h⟩, hXY⟩)))

end Published3.Links.TangleMoves
