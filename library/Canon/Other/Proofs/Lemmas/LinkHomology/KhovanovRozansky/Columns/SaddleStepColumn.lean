import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.SweptStep
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SaddleStep
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.HoleMarks
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.MoveStepColumn

/-!
# The replacement of the column of a saddle

Over the column of a saddle both pieces are arcs, and they differ at the ends of two arcs of
each. The others pass the disc. So with the passing arcs matched the replacement of the column is
made by the saddle.

## Main results

* `LinkCobordism.ColumnCut.isMadeBy_saddle`.
-/

noncomputable section

open Set Sum

namespace Canon

open LinkHomology LinkHomology.KhovanovRozansky BarNatan UnorientedVirtualTangleDiagram CutMarking

namespace LinkHomology.KhovanovRozansky

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {R : PictureRegion d}
  {hole : ∀ i, Fin (k i) → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {T : ∀ i, VirtualTangleDiagram (k i)} {point : ∀ i, Fin (T i).numCrossings → ℝ × ℝ}
  {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {inner : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {D : LinkDiagram} {L : Link} {V : D.Drawing L}
  {c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
  {hdir : A.IsDirected (fun i => (T i).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {ν : ∀ i, Marking (T i)}

/-- An arc over a crossingless disc has the marks of its ends on each place it is drawn on. -/
theorem FilledMarking.markLiesOn_hole_of_liesOn (F : FilledMarking c hdir ν)
    (h : V.IsCutBy R hole circle point ends inner c) (hT : ∀ i, (T i).IsPlanar)
    (hdisc : ∀ i s, L.shadow i s ∈ openRoundDisc R.centre R.radius)
    {i₂ : Fin d} {centre : ℝ × ℝ} {radius : ℝ} (hH : R.hole i₂ = .disc centre radius)
    [IsEmpty (Fin (T i₂).numCrossings)] [IsEmpty (Fin (T i₂).numFreeCircles)]
    (hne : ∀ i s, ((L.shadow i s).1 - centre.1) ^ 2 + ((L.shadow i s).2 - centre.2) ^ 2 =
      radius ^ 2 → L.radialSpeed centre i s ≠ 0)
    (hclear : ∀ x, V.crossingPoint x ∉ roundDisc centre radius)
    {z : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles} {p : Fin L.numComponents × ℝ}
    (hz : V.LiesOn z p) (hp : L.shadow p.1 p.2 ∈ roundDisc centre radius) {o : Fin (k i₂)}
    (ho : (hole i₂ o).1 ∈
      connectedComponentIn (L.overDisc centre radius) (L.curve p.1 p.2)) :
    LinkMarking.MarkLiesOn F.marking (F.mark (.inl ⟨i₂, o⟩)) z := by
  rcases z with x | f
  · obtain ⟨i₁, w, s, hxs, hglue⟩ :=
      h.exists_glueSetoid_of_liesOn hT hdisc hH hne hclear hz hp ho
    have := F.markLiesOn_hole_of_joined (y := (w, s)) (Setoid.symm' _ hglue)
    rcases hxs with e | e
    · rwa [← e]
    · rcases hm : F.mark (.inl ⟨i₂, o⟩) with ⟨X, j⟩ | q <;> rw [hm] at this
      swap
      · exact this.elim
      rcases this with h' | h'
      exacts [.inr (h'.trans (congrArg inl e)),
        .inl (h'.trans (congrArg inl ((congrArg D.edge e).trans (D.edge_edge _))))]
  · have hmem : (hole i₂ o).1 ∈ V.circleSet f := by
      obtain ⟨j, hj⟩ := L.exists_subset_range isPreconnected_connectedComponentIn ⟨_, ho⟩
        fun x hx => (connectedComponentIn_subset _ _ hx).1
      obtain ⟨u, hu⟩ := hj (mem_connectedComponentIn
        (connectedComponentIn_nonempty_iff.1 ⟨_, ho⟩))
      obtain rfl : j = (V.freeCircle f).1 := (L.eq_imp _ _ _ _ hu).1.trans hz
      exact hj ho
    obtain ⟨q, hq, hqf⟩ := (F.mem_circleSet_iff h hT ⟨i₂, o⟩ f).1 hmem
    exact (markLiesOn_circle_iff F.marking _ f).2 ⟨q, hq, hqf⟩

/-- An arc of the least marking from an end that the other code joins otherwise is unmatched. -/
theorem MarkingMatching.sameArcs_arcs_eq_none_of_edge_ne {b : ℕ}
    {D D' : VirtualTangleDiagram b} (hf' : D'.numFreeCircles = 0)
    {j : Fin (Marking.minimal D).arcs.length} {o q : Fin b}
    (hj : (Marking.minimal D).arcs.get j =
      (MvPolynomial.C (MvPolynomial.X q), MvPolynomial.C (MvPolynomial.X o)))
    (hne : D'.edge (.inr o) ≠ .inr q) :
    (MarkingMatching.sameArcs (Marking.minimal D) (Marking.minimal D')).arcs j = none := by
  refine (MarkingMatching.sameArcs_arcs_eq_none_iff j).2 fun j' ⟨p, p', hp, hp'⟩ => hne ?_
  obtain ⟨e, he⟩ := Marking.exists_minimal_endArcs D' hf'
  obtain ⟨o', rfl⟩ := e.surjective j'
  obtain ⟨q', hq', hget⟩ := he o'
  have inj : ∀ {D : VirtualTangleDiagram b} {ν : Marking D} {x y : Fin b},
      (MvPolynomial.C (MvPolynomial.X x) : ν.Ring) = MvPolynomial.C (MvPolynomial.X y) → x = y :=
    fun h => MvPolynomial.X_injective (MvPolynomial.C_injective _ _ h)
  rw [inj (congrArg Prod.snd (hj.symm.trans hp)), inj (congrArg Prod.fst (hj.symm.trans hp)),
    ← inj (congrArg Prod.snd (hget.symm.trans hp')),
    ← inj (congrArg Prod.fst (hget.symm.trans hp'))]
  exact hq'

/-- Where two codes without circles differ at the ends of two arcs of each, the least markings
leave two arcs of each unmatched, one at each pair of these ends. -/
theorem MarkingMatching.exists_unmatched_sameArcs {n : ℕ} {U U' : VirtualTangleDiagram n}
    (N N' : Equiv.Perm (Fin n)) {a₁ a₂ : Fin n} (hU : U.numFreeCircles = 0)
    (hU' : U'.numFreeCircles = 0) (hinw : U'.isInward = U.isInward)
    (hN : ∀ o, U.edge (.inr o) = .inr (N o)) (hN' : ∀ o, U'.edge (.inr o) = .inr (N' o))
    (h₁ : a₂ ≠ a₁) (h₂ : a₂ ≠ N a₁)
    (hch : ∀ o, N' o ≠ N o ↔ o = a₁ ∨ o = N a₁ ∨ o = a₂ ∨ o = N a₂) :
    Nat.card {j // (MarkingMatching.sameArcs (Marking.minimal U) (Marking.minimal U')).arcs j =
        none} = 2 ∧
      ∃ p₁ p₂ j₁ j₂, j₁ ≠ j₂ ∧ (p₁ = a₁ ∨ p₁ = N a₁) ∧ (p₂ = a₂ ∨ p₂ = N a₂) ∧
        (MarkingMatching.sameArcs (Marking.minimal U) (Marking.minimal U')).arcs j₁ = none ∧
        (MarkingMatching.sameArcs (Marking.minimal U) (Marking.minimal U')).arcs j₂ = none ∧
        ((Marking.minimal U).arcs.get j₁).1 = MvPolynomial.C (MvPolynomial.X p₁) ∧
        ((Marking.minimal U).arcs.get j₂).1 = MvPolynomial.C (MvPolynomial.X p₂) := by
  have hsrc : ∀ o, isSource U (.inr (N o)) = !isSource U (.inr o) := fun o => by
    rw [← hN o]; exact isSource_edge U _
  have hNN : ∀ o, N (N o) = o := fun o => by
    have := U.edge_edge (.inr o)
    rw [hN, hN] at this
    exact inr_injective this
  have hpick : ∀ o, ∃ s, isSource U (.inr s) = true ∧ (s = o ∨ s = N o) := fun o => by
    cases ho : isSource U (.inr o)
    · exact ⟨N o, by rw [hsrc, ho]; rfl, .inr rfl⟩
    · exact ⟨o, ho, .inl rfl⟩
  obtain ⟨s₁, hs₁, hs₁'⟩ := hpick a₁
  obtain ⟨s₂, hs₂, hs₂'⟩ := hpick a₂
  have hdiff : s₂ ≠ s₁ := by
    rintro rfl
    rcases hs₁' with e | e <;> rcases hs₂' with e' | e' <;> have e := e'.symm.trans e
    exacts [h₁ e, h₂ ((hNN a₂).symm.trans (congrArg N e)), h₂ e, h₁ (N.injective e)]
  have huniq : ∀ o, isSource U (.inr o) = true → ∀ a s, isSource U (.inr s) = true →
      (o = a ∨ o = N a) → (s = a ∨ s = N a) → o = s := by
    rintro o ho a s hs (rfl | rfl) (rfl | rfl)
    · rfl
    · rw [hsrc, ho] at hs; exact absurd hs Bool.false_ne_true
    · rw [hsrc, hs] at ho; exact absurd ho Bool.false_ne_true
    · rfl
  have hset : ∀ o, (isSource U (.inr o) = true ∧ (U.edge (.inr o)).isRight ∧
      Sum.map (fun _ => ()) id (U'.edge (.inr o)) ≠ Sum.map (fun _ => ()) id (U.edge (.inr o))) ↔
        o ∈ ({s₁, s₂} : Finset _) := fun o => by
    rw [hN, hN']
    refine ⟨fun ⟨ho, _, hc⟩ => ?_, fun ho => ?_⟩
    · have := (hch o).1 fun e => hc (congrArg (fun a => Sum.map (fun _ => ()) id (inr a)) e)
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases this with e | e | e | e
      · exact .inl (huniq o ho a₁ s₁ hs₁ (.inl e) hs₁')
      · exact .inl (huniq o ho a₁ s₁ hs₁ (.inr e) hs₁')
      · exact .inr (huniq o ho a₂ s₂ hs₂ (.inl e) hs₂')
      · exact .inr (huniq o ho a₂ s₂ hs₂ (.inr e) hs₂')
    · rw [Finset.mem_insert, Finset.mem_singleton] at ho
      rcases ho with rfl | rfl
      · exact ⟨hs₁, rfl, fun e => (hch o).2 (hs₁'.imp id .inl) (inr_injective e)⟩
      · exact ⟨hs₂, rfl, fun e => (hch o).2 (.inr (.inr hs₂')) (inr_injective e)⟩
  refine ⟨?_, ?_⟩
  · rw [MarkingMatching.natCard_unmatched_sameArcs hU hU' hinw,
      Nat.card_congr (Equiv.subtypeEquivRight hset), Nat.card_eq_fintype_card,
      Fintype.card_coe, Finset.card_pair hdiff.symm]
  · obtain ⟨e, he⟩ := Marking.exists_minimal_endArcs U hU
    have harc : ∀ s, isSource U (.inr s) = true → N' s ≠ N s → ∃ j,
        (MarkingMatching.sameArcs (Marking.minimal U) (Marking.minimal U')).arcs j = none ∧
        (Marking.minimal U).arcs.get j =
          (MvPolynomial.C (MvPolynomial.X (N s)), MvPolynomial.C (MvPolynomial.X s)) := by
      intro s hs hc
      obtain ⟨q, hq, hget⟩ := he ⟨s, hs, by rw [hN]; rfl⟩
      obtain rfl : N s = q := inr_injective ((hN s).symm.trans hq)
      exact ⟨_, MarkingMatching.sameArcs_arcs_eq_none_of_edge_ne hU' hget
        (by rw [hN']; exact fun e => hc (inr_injective e)), hget⟩
    obtain ⟨j₁, hj₁, hget₁⟩ := harc s₁ hs₁ ((hch _).2 (hs₁'.imp id .inl))
    obtain ⟨j₂, hj₂, hget₂⟩ := harc s₂ hs₂ ((hch _).2 (.inr (.inr hs₂')))
    refine ⟨N s₁, N s₂, j₁, j₂, fun e => hdiff ?_, ?_, ?_, hj₁, hj₂,
      congrArg Prod.fst hget₁, congrArg Prod.fst hget₂⟩
    · have := congrArg Prod.snd (hget₁.symm.trans ((congrArg _ e).trans hget₂))
      exact (MvPolynomial.X_injective (MvPolynomial.C_injective _ _ this)).symm
    · rcases hs₁' with e | e <;> rw [e]
      exacts [.inr rfl, .inl (hNN a₁)]
    · rcases hs₂' with e | e <;> rw [e]
      exacts [.inr rfl, .inl (hNN a₂)]

/-- Without crossings and circles the least marking has no mark inside. -/
lemma isEmpty_minimal_internalMark {n : ℕ} (U : VirtualTangleDiagram n)
    [IsEmpty (Fin U.numCrossings)] [IsEmpty (Fin U.numFreeCircles)] :
    IsEmpty (Marking.minimal U).InternalMark := ⟨by
  rintro (⟨x, j⟩ | ⟨f, -⟩)
  · rcases hx : x.1 with y | o
    · exact isEmptyElim y.1
    · exact absurd j.pos (by simp [Marking.minimal, Marking.onInnerEdges, hx])
  · exact isEmptyElim f⟩

variable {T' : ∀ i, VirtualTangleDiagram (k i)} {D' : LinkDiagram}
  {c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D')}
  {hdir' : A.IsDirected (fun i => (T' i).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D').isInward}
  {ν' : ∀ i, Marking (T' i)}

/-- The name of an arc that a piece leaves unmatched is unmatched. -/
theorem FilledMarking.arcs_lift_eq_none (F : FilledMarking c hdir ν)
    (F' : FilledMarking c' hdir' ν') (hin : ∀ i, (T' i).isInward = (T i).isInward)
    (hl : (VirtualTangleDiagram.ofLinkDiagram D').isInward =
      (VirtualTangleDiagram.ofLinkDiagram D).isInward)
    {M : ∀ i, MarkingMatching (ν i) (ν' i)} {i : Fin d} {r : Fin (ν i).arcs.length}
    (h : (M i).arcs r = none) :
    (F.lift F' hin hl M).arcs (F.arcEquiv (.inl ⟨i, r⟩)) = none := by
  show congrPEquiv F.arcEquiv F'.arcEquiv _ _ = none
  rw [congrPEquiv_apply, Option.map_eq_none_iff]
  show (((M i).arcs r).map _).map _ = none
  rw [h]
  rfl

end LinkHomology.KhovanovRozansky

/-- The sides of a band are places that the point condition of a saddle allows at a free circle
at an end of it. -/
theorem LinkDiagram.SaddleBand.point_allowed {D : LinkDiagram} (b : D.SaddleBand)
    {i : Fin D.numFreeCircles} (hi : .inr i = b.ends.1 ∨ .inr i = b.ends.2)
    {z : (Fin D.numCrossings × Fin 4) ⊕ Fin b.numFreeCircles}
    (hz : z = b.newEnds.1 ∨ z = b.newEnds.2) :
    z = b.point (.inr i) ∨ (b.ends.1 = .inr i ∧ z = b.newEnds.2) := by
  cases b with
  | betweenEdges => rcases hi with e | e <;> exact absurd e.symm inl_ne_inr
  | edgeCircle x j =>
    rcases hi with e | e
    · exact absurd e.symm inl_ne_inr
    obtain rfl := inr_injective e
    refine .inl (Eq.trans ?_ (dif_pos rfl).symm)
    rcases hz with rfl | rfl <;> rfl
  | onEdge => rcases hi with e | e <;> exact absurd e.symm inl_ne_inr
  | betweenCircles j l hjl =>
    refine .inl ?_
    have hz' : z = .inr (skipEquiv l ⟨j, hjl⟩) := hz.elim id id
    rw [hz']
    rcases hi with e | e <;> obtain rfl := inr_injective e
    · simp [point, hjl]
    · simp [point]
  | onCircle j =>
    obtain rfl : i = j := hi.elim (fun e => inr_injective e) fun e => inr_injective e
    rcases hz with rfl | rfl
    exacts [.inl rfl, .inr ⟨rfl, rfl⟩]

namespace LinkCobordism.ColumnCut

section

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}

/-- A mark on a circle with a changed end passes to a mark at a changed end. -/
theorem exists_changed_of_mark_circle (K : T.ColumnCut c r a b X.drawing Y.drawing)
    [IsEmpty (Fin (K.tangle K.discHole).numCrossings)]
    [IsEmpty (Fin (K.tangle K.discHole).numFreeCircles)]
    (M M' : Equiv.Perm (Fin (K.numEnds K.discHole)))
    (hedge : ∀ o, (K.tangle K.discHole).edge (.inr o) = .inr (M o))
    (hedge' : ∀ o, (K.tangle' K.discHole).edge (.inr o) = .inr (M' o))
    {i : Fin X.diagram.numFreeCircles} {e : Fin (K.numEnds K.discHole)}
    (hlie : LinkMarking.MarkLiesOn (K.filling (Marking.minimal _) fun _ => Nat.one_pos).marking
      ((K.filling (Marking.minimal _) fun _ => Nat.one_pos).mark (.inl ⟨K.discHole, e⟩)) (.inr i))
    (he : M' e ≠ M e)
    {m : (K.filling (Marking.minimal _) fun _ => Nat.one_pos).marking.InternalMark}
    (hm : LinkMarking.MarkLiesOn (K.filling (Marking.minimal _) fun _ => Nat.one_pos).marking m
      (.inr i)) {m' : (K.filling' (Marking.minimal _) fun _ => Nat.one_pos).marking.InternalMark}
    (hm' : m' ∈ K.replacement.marks m) :
    ∃ o, M' o ≠ M o ∧ ∀ z, LinkMarking.MarkLiesOn
        (K.filling' (Marking.minimal _) fun _ => Nat.one_pos).marking
        ((K.filling' (Marking.minimal _) fun _ => Nat.one_pos).mark (.inl ⟨K.discHole, o⟩)) z →
      LinkMarking.MarkLiesOn
        (K.filling' (Marking.minimal _) fun _ => Nat.one_pos).marking m' z := by
  classical
  have hcut := K.isCutBy
  have hnoMark := isEmpty_minimal_internalMark (K.tangle K.discHole)
  let F := K.filling (Marking.minimal _) fun _ => Nat.one_pos
  let F' := K.filling' (Marking.minimal _) fun _ => Nat.one_pos
  have hother : ∀ i, i ≠ K.discHole → ∀ o o', (K.tangle i).edge (.inr o) = .inr o' →
      (K.tangle' i).edge (.inr o) = .inr o' := by
    intro i hi o o' he
    induction i using Fin.addCases with
    | left z => exact absurd (congrArg _ (Subsingleton.elim z 0)) hi
    | right z => rw [K.tangle_outside z]; exact he
  have hm'' := hm'
  obtain ⟨p, hp, hpi⟩ := (markLiesOn_circle_iff F.marking _ i).1 hlie
  obtain ⟨q, hq, hqi⟩ := (markLiesOn_circle_iff F.marking _ i).1 hm
  obtain ⟨n, rfl⟩ := F.mark.surjective m
  have h' : congrPEquiv F.mark F'.mark (FilledMarking.namesPEquiv
      (K.pieceMatchings (Marking.minimal _) (Marking.minimal _) ⊥)) (F.mark n) = some m' := hm''
  rw [congrPEquiv_apply] at h'
  obtain ⟨n', hnn, rfl⟩ := Option.map_eq_some_iff.1 h'
  obtain ⟨U, hU, hUmem⟩ := F.mem_loop_of_circle hp
  rcases n with y | z | ⟨i', w⟩
  · obtain rfl : Sum.inl y = n' := Option.some.inj hnn
    obtain ⟨U', hU', hUmem'⟩ := F.mem_loop_of_circle hq
    have he' : ∀ i x, (K.tangle i).edge ((K.tangle i).edge x) = x :=
      fun i => (K.tangle i).edge_edge
    obtain rfl : U = U' := Sum.inr_injective (K.cut.circle.injective
      (hU.trans ((hpi.trans hqi.symm).trans hU'.symm)))
    obtain ⟨o, ho, hjoined⟩ := exists_changed_of_joined (A := K.code) (x := y)
      (i₀ := K.discHole) (fun o => M' o ≠ M o) (F.not_joined_slot_of_circle hq) hother
      (fun o o' ho he => by
        rw [hedge'] at *
        rw [hedge, inr_injective.eq_iff] at he
        rw [← he, not_ne_iff.1 ho])
      ((K.code.mem_loop_iff he' U.2 hUmem').1 hUmem) he
    exact ⟨o, ho, fun z hz => F'.markLiesOn_hole_congr (Setoid.symm' _ hjoined) hz⟩
  · exact absurd (K.cut.circle.injective
      ((F.circle_of_closedArc hq).trans ((hqi.trans hpi.symm).trans hU.symm))) inl_ne_inr
  · exfalso
    induction i' using Fin.addCases with
    | left v =>
      obtain rfl : v = 0 := Subsingleton.elim _ _
      exact hnoMark.false w
    | right v =>
      obtain ⟨R, hR⟩ := K.hole_discHole.2 (Fin.natAdd 1 v) (Fin.ne_of_val_ne (by simp))
      rcases w with ⟨x, j⟩ | ⟨g, j⟩
      · refine F.piece_edge_ne_circle ?_ _ hq
        rcases hx : x.1 with y | o
        · rfl
        · exact absurd j.pos (by simp [Marking.minimal, Marking.onInnerEdges, hx])
      · exact absurd (g.isLt.trans_eq (hcut.numCrossings_crossing hR).2) (Nat.not_lt_zero _)

end

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r₀ r a b : ℝ}
  {D : LinkDiagram} {band : D.SaddleBand} {V : D.Drawing L} {V' : (D.saddle band).Drawing L'}

/-- With the passing arcs matched the replacement of the column of a saddle is made by it. -/
theorem isMadeBy_saddle (K : T.ColumnCut c r a b V V') (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a L) (hY : T.IsSliceAt b L')
    (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ L.image))
    (h : T.IsSaddleColumn c r₀ r a b band V V') :
    (ColumnCut.passingReplacement (X := ⟨L, D, V⟩) (Y := ⟨L', D.saddle band, V'⟩) K).IsMadeBy
      (.saddle D band) := by
  classical
  unfold passingReplacement
  -- as a variable the matching stays folded
  generalize hS : MarkingMatching.sameArcs (Marking.minimal _) (Marking.minimal _) = S
  let X : DrawnDiagram := ⟨L, D, V⟩
  let Y : DrawnDiagram := ⟨L', D.saddle band, V'⟩
  let K₀ : T.ColumnCut c r a b X.drawing Y.drawing := K
  obtain ⟨_, _⟩ := K₀.isEmpty_crossings_of_injOn hcol hX hY hrest h.injOn
  have hcut := K₀.isCutBy
  have hcut' := K₀.isCutBy' hcol hrest
  have hdisc := K₀.hole_discHole.1
  have hfill := hcut.isFilling_disc hdisc
  have hfill' := hcut'.isFilling_disc hdisc
  have hf : (K₀.tangle K₀.discHole).numFreeCircles = 0 :=
    Nat.le_zero.1 (h.descending.numFreeCircles_le hX hfill)
  have hf' : (K₀.tangle' K₀.discHole).numFreeCircles = 0 :=
    Nat.le_zero.1 (h.descending'.numFreeCircles_le hY hfill')
  have : IsEmpty (Fin (K₀.tangle K₀.discHole).numFreeCircles) := by rw [hf]; infer_instance
  have : IsEmpty (Fin (K₀.tangle' K₀.discHole).numFreeCircles) := by rw [hf']; infer_instance
  have hne : ∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L.radialSpeed c i s ≠ 0 :=
    fun i s => hcol.radialSpeed_ne_zero (left_mem_Icc.2 hcol.lt.le) hX i s
  have hne' : ∀ i s, ((L'.shadow i s).1 - c.1) ^ 2 + ((L'.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L'.radialSpeed c i s ≠ 0 :=
    fun i s => hcol.radialSpeed_ne_zero (right_mem_Icc.2 hcol.lt.le) hY i s
  obtain ⟨hcross, -, -, -, himage⟩ := id h.agrees
  have hmid : openRoundDisc c r₀ ⊆ roundDisc c r := fun _ hx =>
    le_trans (α := ℝ) (le_of_lt (α := ℝ) hx) (pow_le_pow_left₀ h.pos.le h.lt.le 2)
  have ho₀ : openRoundDisc c r₀ ⊆ roundDisc c r₀ := PlaneDiagram.openRoundDisc_subset c r₀
  obtain ⟨P, Q, hPz, hQz, hPd, hQd, -, -, -, hcover⟩ := id h.arcs
  obtain ⟨P', Q', hPz', hQz', hPd', hQd', -, -, -, hcover'⟩ := h.arcs'
  let M := (stateSmoothing (K₀.isPlanar K₀.discHole) ∅).arc
  let M' := (stateSmoothing (K₀.isPlanar' K₀.discHole) ∅).arc
  have hex : ∃ o, M' o ≠ M o := K₀.exists_arc_ne_of_saddle
  obtain ⟨e₁, e₂, hne₁, hne₂, he₁, he₂, hiff⟩ := hfill.exists_changed_ends hfill' hne hne'
    (K₀.isPlanar _) (K₀.isPlanar' _) h.pos.le h.lt.le
    (fun x hx hxL => (himage.subset (show x ∈ L.image \ _ from ⟨hxL, hx⟩)).1)
    (ho₀ hPd) (ho₀ hQd) hcover hex
  obtain ⟨u₁, u₂, hune₁, hune₂, hu₁, hu₂, hiff'⟩ := hfill'.exists_changed_ends hfill hne' hne
    (K₀.isPlanar' _) (K₀.isPlanar _) h.pos.le h.lt.le
    (fun x hx hxL => (himage.superset (show x ∈ L'.image \ _ from ⟨hxL, hx⟩)).1)
    (ho₀ hPd') (ho₀ hQd') hcover' (hex.imp fun _ => Ne.symm)
  let F := K₀.filling (Marking.minimal _) fun _ => Nat.one_pos
  let F' := K₀.filling' (Marking.minimal _) fun _ => Nat.one_pos
  -- the marks at the changed ends are at the band ends and at its sides
  have hin : ∀ i s, L.shadow i s ∈ openRoundDisc (0, 0) K₀.largeRadius :=
    V.shadow_mem_of_cut hcut.isPiece hcut.isFilling K₀.cut hcut.crossingPoint_cut hcut.circleSet_cut
  have hin' : ∀ i s, L'.shadow i s ∈ openRoundDisc (0, 0) K₀.largeRadius :=
    V'.shadow_mem_of_cut hcut'.isPiece hcut'.isFilling K₀.cut' hcut'.crossingPoint_cut
      hcut'.circleSet_cut
  have hclear := hcut.crossingPoint_notMem_of_isEmpty hdisc K₀.hole_discHole.2
  have hclear' := hcut'.crossingPoint_notMem_of_isEmpty hdisc K₀.hole_discHole.2
  have hlie₁ : ∀ o, o = e₁ ∨ o = M e₁ →
      LinkMarking.MarkLiesOn F.marking (F.mark (.inl ⟨K₀.discHole, o⟩)) band.ends.1 := fun o ho =>
    F.markLiesOn_hole_of_liesOn hcut K₀.isPlanar hin hdisc hne hclear hPz (hmid hPd) (he₁ o ho)
  have hlie₂ : ∀ o, o = e₂ ∨ o = M e₂ →
      LinkMarking.MarkLiesOn F.marking (F.mark (.inl ⟨K₀.discHole, o⟩)) band.ends.2 := fun o ho =>
    F.markLiesOn_hole_of_liesOn hcut K₀.isPlanar hin hdisc hne hclear hQz (hmid hQd) (he₂ o ho)
  have hlie₁' : ∀ o, o = u₁ ∨ o = M' u₁ →
      LinkMarking.MarkLiesOn F'.marking (F'.mark (.inl ⟨K₀.discHole, o⟩)) band.newEnds.1 :=
    fun o ho => F'.markLiesOn_hole_of_liesOn hcut' K₀.isPlanar' hin' hdisc hne' hclear' hPz'
      (hmid hPd') (hu₁ o ho)
  have hlie₂' : ∀ o, o = u₂ ∨ o = M' u₂ →
      LinkMarking.MarkLiesOn F'.marking (F'.mark (.inl ⟨K₀.discHole, o⟩)) band.newEnds.2 :=
    fun o ho => F'.markLiesOn_hole_of_liesOn hcut' K₀.isPlanar' hin' hdisc hne' hclear' hQz'
      (hmid hQd') (hu₂ o ho)
  have hedge : ∀ o, (K₀.tangle K₀.discHole).edge (.inr o) = .inr (M o) := fun o =>
    edge_inr_eq_arc (K₀.isPlanar _) o
  have hedge' : ∀ o, (K₀.tangle' K₀.discHole).edge (.inr o) = .inr (M' o) := fun o =>
    edge_inr_eq_arc (K₀.isPlanar' _) o
  let W := K.replacementWith (Marking.minimal _) (Marking.minimal _) (fun _ => Nat.one_pos)
    (fun _ => Nat.one_pos) S
  -- no crossing and no mark is inside
  have hWc : ∀ x, W.crossings x = K₀.replacement.crossings x := fun x => by
    subst hS
    exact DFunLike.congr_fun K₀.crossings_passingReplacement x
  have hnoMark := isEmpty_minimal_internalMark (K₀.tangle K₀.discHole)
  have hnoMark' := isEmpty_minimal_internalMark (K₀.tangle' K₀.discHole)
  have hWm : ∀ m, W.marks m = K₀.replacement.marks m := fun m => by
    subst hS
    exact DFunLike.congr_fun K₀.marks_passingReplacement m
  have hno : ∀ m, W.marks m ≠ none := fun m hm => by
    obtain ⟨w, -⟩ := (K₀.innerTangle.marks_eq_none_iff _).1 ((hWm m).symm.trans hm)
    exact hnoMark.false w
  have hno' : ∀ m, W.marks.symm m ≠ none := fun m hm => by
    obtain ⟨m₀, hm₀⟩ : ∃ m₀, K₀.replacement.marks.symm m = some m₀ := by
      refine Option.ne_none_iff_exists'.1 fun hm' => ?_
      obtain ⟨w, -⟩ := (K₀.innerTangle.marks_symm_eq_none_iff _).1 hm'
      exact hnoMark'.false w
    have hmem : m ∈ W.marks m₀ := (hWm m₀).trans ((PEquiv.mem_iff_mem _).1 hm₀)
    exact absurd (hm.symm.trans ((PEquiv.mem_iff_mem _).2 hmem)) (by simp)
  have hWa : ∀ j, S.arcs j = none → W.arcs (F.arcEquiv (.inl ⟨K₀.discHole, j⟩)) = none :=
    fun j hj => F.arcs_lift_eq_none F' _ _
      (M := K₀.pieceMatchings _ _ S) (i := K₀.discHole)
      (by rw [pieceMatchings, atDisc_disc]; exact hj)
  have hWa' : ∀ j, S.arcs.symm j = none →
      W.arcs.symm (F'.arcEquiv (.inl ⟨K₀.discHole, j⟩)) = none := fun j hj => by
    show (F.lift F' _ _ _).symm.arcs _ = none
    rw [FilledMarking.symm_lift]
    exact F'.arcs_lift_eq_none F _ _ (i := K₀.discHole)
      (by rw [pieceMatchings, atDisc_disc]; exact hj)
  -- one unmatched arc at each changed pair
  have hSd : S.HasDistinctBoundary ∧ S.symm.HasDistinctBoundary :=
    hS ▸ MarkingMatching.hasDistinctBoundary_sameArcs
  have hSs : ∀ j, S.arcs.symm j = none ↔ (MarkingMatching.sameArcs (Marking.minimal _)
      (Marking.minimal _)).arcs j = none := fun j =>
    hS ▸ MarkingMatching.sameArcs_arcs_symm_eq_none_iff j
  obtain ⟨hcard, p₁, p₂, j₁, j₂, hj, hp₁, hp₂, hn₁, hn₂, hg₁, hg₂⟩ :=
    MarkingMatching.exists_unmatched_sameArcs M M' hf hf'
      (K₀.isInward_tangle_eq _) hedge hedge' hne₁ hne₂ hiff
  rw [hS] at hcard hn₁ hn₂
  obtain ⟨hcard', q₁, q₂, l₁, l₂, hl, hq₁, hq₂, hm₁, hm₂, hk₁, hk₂⟩ :=
    MarkingMatching.exists_unmatched_sameArcs M' M hf' hf
      (K₀.isInward_tangle_eq _).symm hedge' hedge hune₁ hune₂ hiff'
  refine ⟨⟨fun x x' => ?_, fun i m m' hm hm' => ?_,
    K₀.hasDistinctBoundary_replacementWith _ _ _ _ hSd.1,
    K₀.hasDistinctBoundary_symm_replacementWith _ _ _ _ hSd.2,
    fun m => iff_of_false (hno m) fun ⟨z, hz, _⟩ => List.not_mem_nil hz,
    fun m => iff_of_false (hno' m) fun ⟨z, hz, _⟩ => List.not_mem_nil hz,
    fun z hz => absurd hz List.not_mem_nil, fun z hz => absurd hz List.not_mem_nil, ?_, ?_⟩,
    ?_, ?_⟩
  · refine Iff.trans (Iff.of_eq (congrArg (fun o => o = some x') (hWc x))) ?_
    refine (K₀.mem_crossings_replacement_iff hcol hrest (e := fun x => x)
      (fun y _ => (hcross y (Finset.notMem_empty _)).2.2) x x').trans (and_congr_left' ?_)
    exact iff_of_true (fun hx => hclear x (PlaneDiagram.openRoundDisc_subset c r hx))
      (Finset.notMem_empty x)
  · have hm'' : m' ∈ K₀.replacement.marks m := (hWm m).symm.trans hm'
    have hmF : LinkMarking.MarkLiesOn F.marking m (.inr i) := hm
    suffices ∃ z, (z = band.point (.inr i) ∨ (band.ends.1 = .inr i ∧ z = band.newEnds.2)) ∧
        LinkMarking.MarkLiesOn F'.marking m' z from this
    by_cases hend : (.inr i : (Fin D.numCrossings × Fin 4) ⊕ _) = band.ends.1 ∨
        .inr i = band.ends.2
    swap
    · push Not at hend
      obtain ⟨k', hk', hset⟩ := band.exists_circleSet_eq h.agrees h.arcs i hend.1 hend.2
      refine ⟨.inr k', .inl hk'.symm, ?_⟩
      rcases K₀.exists_point_of_mem_marks hcol hrest hm'' with
        ⟨hno, -⟩ | ⟨R, -, hiff₁, hiff₂, -⟩
      · exact absurd hmF (hno i)
      · have hR : R ∈ V.circleSet i := (hiff₁ i).2 hmF
        rw [hset] at hR
        exact (hiff₂ k').1 hR
    -- the band end on the circle is changed
    obtain ⟨e, hlie, he⟩ : ∃ e, LinkMarking.MarkLiesOn F.marking
        (F.mark (.inl ⟨K₀.discHole, e⟩)) (.inr i) ∧ M' e ≠ M e := by
      rcases hend with hi | hi
      · refine ⟨e₁, ?_, (hiff e₁).2 (.inl rfl)⟩
        rw [hi]
        exact hlie₁ e₁ (.inl rfl)
      · refine ⟨e₂, ?_, (hiff e₂).2 (.inr (.inr (.inl rfl)))⟩
        rw [hi]
        exact hlie₂ e₂ (.inl rfl)
    obtain ⟨o, ho, hoz⟩ :=
      K₀.exists_changed_of_mark_circle M M' hedge hedge' hlie he hmF hm''
    rcases (hiff' o).1 (Ne.symm ho) with e' | e' | e' | e'
    · exact ⟨_, band.point_allowed hend (.inl rfl), hoz _ (hlie₁' o (.inl e'))⟩
    · exact ⟨_, band.point_allowed hend (.inl rfl), hoz _ (hlie₁' o (.inr e'))⟩
    · exact ⟨_, band.point_allowed hend (.inr rfl), hoz _ (hlie₂' o (.inl e'))⟩
    · exact ⟨_, band.point_allowed hend (.inr rfl), hoz _ (hlie₂' o (.inr e'))⟩
  · exact (K₀.natCard_unmatched_replacementWith _ _ _ _ S).1.trans hcard
  · exact (K₀.natCard_unmatched_replacementWith _ _ _ _ S).2.trans
      ((Nat.card_congr (Equiv.subtypeEquivRight hSs)).trans hcard')
  · refine ⟨F.arcEquiv (.inl ⟨K₀.discHole, j₁⟩), F.arcEquiv (.inl ⟨K₀.discHole, j₂⟩),
      F.mark (.inl ⟨K₀.discHole, p₁⟩), F.mark (.inl ⟨K₀.discHole, p₂⟩),
      fun e => hj (eq_of_heq (Sigma.mk.inj_iff.1 (inl_injective (F.arcEquiv.injective e))).2),
      hWa _ hn₁, hWa _ hn₂, ?_, hlie₁ _ hp₁, ?_, hlie₂ _ hp₂⟩
    · exact (congrArg Prod.fst (F.get_arcEquiv _)).trans
        ((congrArg (F.piecePoint K₀.discHole) hg₁).trans (F.piecePoint_C_X _ _))
    · exact (congrArg Prod.fst (F.get_arcEquiv _)).trans
        ((congrArg (F.piecePoint K₀.discHole) hg₂).trans (F.piecePoint_C_X _ _))
  · refine ⟨F'.arcEquiv (.inl ⟨K₀.discHole, l₁⟩), F'.arcEquiv (.inl ⟨K₀.discHole, l₂⟩),
      F'.mark (.inl ⟨K₀.discHole, q₁⟩), F'.mark (.inl ⟨K₀.discHole, q₂⟩),
      fun e => hl (eq_of_heq (Sigma.mk.inj_iff.1 (inl_injective (F'.arcEquiv.injective e))).2),
      hWa' _ ((hSs _).2 hm₁), hWa' _ ((hSs _).2 hm₂), ?_, hlie₁' _ hq₁, ?_, hlie₂' _ hq₂⟩
    · exact (congrArg Prod.fst (F'.get_arcEquiv _)).trans
        ((congrArg (F'.piecePoint K₀.discHole) hk₁).trans (F'.piecePoint_C_X _ _))
    · exact (congrArg Prod.fst (F'.get_arcEquiv _)).trans
        ((congrArg (F'.piecePoint K₀.discHole) hk₂).trans (F'.piecePoint_C_X _ _))

end LinkCobordism.ColumnCut

end Canon

end
