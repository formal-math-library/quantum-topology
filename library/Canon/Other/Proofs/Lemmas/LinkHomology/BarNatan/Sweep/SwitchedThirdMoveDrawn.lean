import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SwitchedSecondMoveDrawn
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SwitchedThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.ThirdMoveTwinLinks
import Canon.Other.Proofs.LinkHomology.Khovanov.Movie

/-!
# Switched third moves in drawings

A third move is made over a set if the drawings agree outside and the edges there are the sides of
the two triangles. So if a third move is made over a set, its twin between the switched diagrams
with `a` and `b` in the other order is made there between the switched drawings, on links with the
same shadows and the order of the heights reversed at the switched crossings.

## Main results

* `LinkHomology.ReidemeisterThreeData.isDrawnOver_three_iff`,
  `LinkHomology.ReidemeisterThreeData.isDrawnOver_mirrorThree_iff`;
* `LinkHomology.Twin.IsThreeStep.isDrawnOver_exchanged`,
  `LinkHomology.Twin.IsThreeStep.isDrawnOver_exchanged_mirror`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram
open Sum (inl inr)

/-- A condition on edges holds on a list of them if it holds at both ends of each. -/
private theorem forall_edge_iff {D : LinkDiagram} (l : List (Fin D.numCrossings × Fin 4))
    {P I : Fin D.numCrossings × Fin 4 → Prop} (hP : ∀ x, P x ↔ x ∈ l ∨ D.edge x ∈ l)
    (hI : ∀ x, I (D.edge x) ↔ I x) : (∀ x ∈ l, I x) ↔ ∀ x, P x → I x :=
  ⟨fun h x hx => ((hP x).1 hx).elim (h x) fun h' => (hI x).1 (h _ h'),
    fun h x hx => h x ((hP x).2 (Or.inl hx))⟩

/-- An injective map carries a triple onto that of the images, two of them exchanged. -/
private theorem apply_mem_triple_iff {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {a b c : α} {a' b' c' : β} (ha : f a = b') (hb : f b = a')
    (hc : f c = c') (x : α) :
    f x ∈ ({a', b', c'} : Finset β) ↔ x ∈ ({a, b, c} : Finset α) := by
  subst ha hb hc
  simp only [Finset.mem_insert, Finset.mem_singleton, hf.eq_iff]
  tauto

namespace ReidemeisterThreeData

variable {D D' : LinkDiagram}

/-- The side points are the ends of the sides of the triangle. -/
theorem isSidePoint_iff_mem_oldSides (M : ReidemeisterThreeData D D')
    (x : Fin D.numCrossings × Fin 4) :
    M.IsSidePoint (inl x) ↔ x ∈ (ReidemeisterMove.three M).oldSides ∨
      D.edge x ∈ (ReidemeisterMove.three M).oldSides := by
  obtain ⟨-, e01, -, -, -, -, e12, -, -, e21, -, -⟩ := M.localSlot_eq
  simp only [ReidemeisterMove.oldSides, List.mem_cons, List.not_mem_nil, or_false]
  rw [← e01, ← e12, ← e21]
  constructor
  · rintro ⟨l, hl, e⟩
    obtain rfl := Sum.inl.inj e
    rw [M.side_localSlot l hl]
    simp only [M.localSlot_injective.eq_iff]
    clear e
    revert l
    decide
  · intro h
    have back : ∀ l : Fin 3 × Fin 4, Triangle.side l ≠ l →
        (x = M.localSlot l ∨ D.edge x = M.localSlot l) → M.IsSidePoint (inl x) := by
      rintro l hl (rfl | e)
      · exact ⟨l, hl, rfl⟩
      · refine ⟨Triangle.side l, ?_, ?_⟩
        · exact (by decide : ∀ l : Fin 3 × Fin 4, Triangle.side l ≠ l →
            Triangle.side (Triangle.side l) ≠ Triangle.side l) l hl
        · exact congrArg inl ((D.edge_edge x).symm.trans
            ((congrArg D.edge e).trans (M.side_localSlot l hl)))
    rcases h with (h | h | h) | (h | h | h)
    exacts [back _ (by decide) (Or.inl h), back _ (by decide) (Or.inl h),
      back _ (by decide) (Or.inl h), back _ (by decide) (Or.inr h), back _ (by decide) (Or.inr h),
      back _ (by decide) (Or.inr h)]

/-- The side points after the slide are the ends of the sides of the new triangle. -/
theorem isSlidSidePoint_iff_mem_newSides (M : ReidemeisterThreeData D D')
    (y : Fin D'.numCrossings × Fin 4) :
    M.IsSlidSidePoint (inl y) ↔ y ∈ (ReidemeisterMove.three M).newSides ∨
      D'.edge y ∈ (ReidemeisterMove.three M).newSides := by
  obtain ⟨x, rfl⟩ := M.slideEquiv.surjective y
  have hmap : (ReidemeisterMove.three M).newSides =
      (ReidemeisterMove.three M).oldSides.map M.slideEquiv :=
    List.map_congr_left fun z _ => M.slidSlot_eq z
  rw [hmap, M.edge_slideEquiv, List.mem_map_of_injective M.slideEquiv.injective,
    List.mem_map_of_injective M.slideEquiv.injective, ← M.isSidePoint_iff_mem_oldSides]
  refine exists_congr fun l => and_congr_right fun _ => ?_
  rw [M.slidPoint_inl]
  exact ⟨fun e => congrArg inl (M.slideEquiv.injective (Sum.inl.inj e)),
    fun e => congrArg (fun z => inl (M.slideEquiv z)) (Sum.inl.inj e)⟩

/-- A slot of a mirror image, read in the diagram, has the edge read in the diagram. -/
theorem edge_rotateSlots_mirrorShift (D : LinkDiagram) (x : Fin D.numCrossings × Fin 4) :
    D.edge (D.rotateSlots (mirrorShift D) x) = D.rotateSlots (mirrorShift D) (D.mirror.edge x) :=
  ((D.rotateSlots (mirrorShift D)).apply_symm_apply _).symm

variable {L L' : Link} {V : D.Drawing L} {V' : D'.Drawing L'} {O : Set (ℝ × ℝ)}

/-- A third move is made over a set if the drawings agree outside and the edges there are the
sides of the triangles. -/
theorem isDrawnOver_three_iff (M : ReidemeisterThreeData D D') :
    (ReidemeisterMove.three M).IsDrawnOver V V' O ↔
      V.AgreesOutside V' O {M.crossingA, M.crossingB, M.crossingC}
          {M.samePlace M.crossingA, M.samePlace M.crossingB, M.samePlace M.crossingC} M.samePlace
          (fun k => inr (Fin.cast M.numFreeCircles_eq k)) ∧
        (∀ x, M.IsSidePoint (inl x) → V.EdgeInside x O) ∧
        (∀ y, M.IsSlidSidePoint (inl y) → V'.EdgeInside y O) ∧
        (∀ x, V.crossingPoint x.1 ∈ O → V.EdgeInside x (closure O) → M.IsSidePoint (inl x)) ∧
        ∀ y, V'.crossingPoint y.1 ∈ O → V'.EdgeInside y (closure O) →
          M.IsSlidSidePoint (inl y) := by
  refine and_congr Iff.rfl (and_congr (forall_edge_iff _ M.isSidePoint_iff_mem_oldSides
    fun x => V.edgeInside_edge x O) (and_congr (forall_edge_iff _
      M.isSlidSidePoint_iff_mem_newSides fun y => V'.edgeInside_edge y O) (and_congr ?_ ?_)))
  · exact forall_congr' fun x => imp_congr_right fun _ => imp_congr_right fun _ =>
      (M.isSidePoint_iff_mem_oldSides x).symm
  · exact forall_congr' fun y => imp_congr_right fun _ => imp_congr_right fun _ =>
      (M.isSlidSidePoint_iff_mem_newSides y).symm

/-- The same in the second configuration, with the slots of the mirror images read in the
diagrams. -/
theorem isDrawnOver_mirrorThree_iff (M : ReidemeisterThreeData D.mirror D'.mirror) :
    (ReidemeisterMove.mirrorThree M).IsDrawnOver V V' O ↔
      (let a : Fin D.numCrossings := M.crossingA
       let b : Fin D.numCrossings := M.crossingB
       let c : Fin D.numCrossings := M.crossingC
       V.AgreesOutside V' O {a, b, c} {M.samePlace a, M.samePlace b, M.samePlace c} M.samePlace
          (fun k => inr (Fin.cast M.numFreeCircles_eq k))) ∧
        (∀ x : Fin D.numCrossings × Fin 4, M.IsSidePoint (inl x) →
          V.EdgeInside (D.rotateSlots (mirrorShift D) x) O) ∧
        (∀ y : Fin D'.numCrossings × Fin 4, M.IsSlidSidePoint (inl y) →
          V'.EdgeInside (D'.rotateSlots (mirrorShift D') y) O) ∧
        (∀ x : Fin D.numCrossings × Fin 4, V.crossingPoint x.1 ∈ O →
          V.EdgeInside (D.rotateSlots (mirrorShift D) x) (closure O) → M.IsSidePoint (inl x)) ∧
        ∀ y : Fin D'.numCrossings × Fin 4, V'.crossingPoint y.1 ∈ O →
          V'.EdgeInside (D'.rotateSlots (mirrorShift D') y) (closure O) →
            M.IsSlidSidePoint (inl y) := by
  have hmem : ∀ (E : LinkDiagram) (l : List (Fin E.numCrossings × Fin 4))
      (z : Fin E.numCrossings × Fin 4),
      (E.rotateSlots (mirrorShift E) z ∈ l.map (E.rotateSlots (mirrorShift E)) ∨
        E.edge (E.rotateSlots (mirrorShift E) z) ∈ l.map (E.rotateSlots (mirrorShift E))) ↔
      (z ∈ l ∨ E.mirror.edge z ∈ l) := fun E l z => by
    rw [edge_rotateSlots_mirrorShift,
      List.mem_map_of_injective (E.rotateSlots (mirrorShift E)).injective]
    exact or_congr Iff.rfl
      (List.mem_map_of_injective (E.rotateSlots (mirrorShift E)).injective)
  have hold : ∀ x : Fin D.numCrossings × Fin 4, M.IsSidePoint (inl x) ↔
      (D.rotateSlots (mirrorShift D) x ∈ (ReidemeisterMove.mirrorThree M).oldSides ∨
        D.edge (D.rotateSlots (mirrorShift D) x) ∈
          (ReidemeisterMove.mirrorThree M).oldSides) := fun x =>
    (M.isSidePoint_iff_mem_oldSides x).trans (hmem D (ReidemeisterMove.three M).oldSides x).symm
  have hnew : ∀ y : Fin D'.numCrossings × Fin 4, M.IsSlidSidePoint (inl y) ↔
      (D'.rotateSlots (mirrorShift D') y ∈ (ReidemeisterMove.mirrorThree M).newSides ∨
        D'.edge (D'.rotateSlots (mirrorShift D') y) ∈
          (ReidemeisterMove.mirrorThree M).newSides) := fun y =>
    (M.isSlidSidePoint_iff_mem_newSides y).trans
      (hmem D' (ReidemeisterMove.three M).newSides y).symm
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · refine (forall_edge_iff _ (fun _ => Iff.rfl) fun x => V.edgeInside_edge x O).trans
      ((D.rotateSlots (mirrorShift D)).surjective.forall.trans (forall_congr' fun x => ?_))
    exact imp_congr (hold x).symm Iff.rfl
  · refine (forall_edge_iff _ (fun _ => Iff.rfl) fun y => V'.edgeInside_edge y O).trans
      ((D'.rotateSlots (mirrorShift D')).surjective.forall.trans (forall_congr' fun y => ?_))
    exact imp_congr (hnew y).symm Iff.rfl
  · refine (D.rotateSlots (mirrorShift D)).surjective.forall.trans (forall_congr' fun x => ?_)
    exact imp_congr Iff.rfl (imp_congr Iff.rfl (hold x).symm)
  · refine (D'.rotateSlots (mirrorShift D')).surjective.forall.trans (forall_congr' fun y => ?_)
    exact imp_congr Iff.rfl (imp_congr Iff.rfl (hnew y).symm)

end ReidemeisterThreeData

namespace Twin

variable {D D' : LinkDiagram} {T : Finset (Fin D.numCrossings)}
  {T' : Finset (Fin D'.numCrossings)} {odd : Fin D.numCrossings → Bool}
  {odd' : Fin D'.numCrossings → Bool} {L L' N N' : Link} {V : D.Drawing L} {V' : D'.Drawing L'}
  {O : Set (ℝ × ℝ)} (S : V.Switching T N) (S' : V'.Switching T' N')

/-- Every slot of an exchanged twin is at the place of a slot. -/
theorem exists_point_exchanged {a b : Fin D.numCrossings}
    (y : Fin ((D.switchSet T).renumber (m := D.numCrossings) (Equiv.swap a b)).numCrossings ×
      Fin 4) :
    ∃ x, (exchanged D T odd a b).point (inl x) = inl y ∧
      (exchanged D T odd a b).crossing x.1 = y.1 := by
  obtain ⟨x | k, hx⟩ := (exchanged D T odd a b).point.surjective (inl y)
  · rw [(isTurning_exchanged T odd a b).point_inl] at hx
    exact ⟨x, ((isTurning_exchanged T odd a b).point_inl x).trans hx,
      congrArg Prod.fst (Sum.inl.inj hx)⟩
  · rw [(isTurning_exchanged T odd a b).point_inr] at hx
    exact absurd hx Sum.inr_ne_inl

/-- Every slot of the mirror image of an exchanged twin is at the place of a slot. -/
theorem exists_mirror_point_exchanged {a b : Fin D.numCrossings}
    (y : Fin ((D.switchSet T).renumber (m := D.numCrossings) (Equiv.swap a b)).numCrossings ×
      Fin 4) :
    ∃ x : Fin D.numCrossings × Fin 4, (exchanged D T odd a b).mirror.point (inl x) = inl y ∧
      (exchanged D T odd a b).crossing x.1 = y.1 ∧
        (exchanged D T odd a b).point (inl (D.rotateSlots (mirrorShift D) x)) =
          inl (((D.switchSet T).renumber (m := D.numCrossings) (Equiv.swap a b)).rotateSlots
            (mirrorShift _) y) := by
  obtain ⟨x | k, hx⟩ := (exchanged D T odd a b).mirror.point.surjective (inl y)
  · exact ⟨x, hx, congrArg Prod.fst (Sum.inl.inj
      (((isTurning_exchanged T odd a b).mirror.point_inl x).symm.trans hx)),
      (mirrorPoint_mirror_point (τ := exchanged D T odd a b) _).symm.trans
        (congrArg (mirrorPoint _) hx)⟩
  · exact absurd (((isTurning_exchanged T odd a b).mirror.point_inr k).symm.trans hx)
      Sum.inr_ne_inl

/-- Exchanged twins of drawings that agree outside a set agree there. -/
theorem agreesOutside_exchanged {a b : Fin D.numCrossings} {a' b' : Fin D'.numCrossings}
    {s : Finset (Fin D.numCrossings)} {s' : Finset (Fin D'.numCrossings)}
    {e : Fin D.numCrossings → Fin D'.numCrossings} {hf : D.numFreeCircles = D'.numFreeCircles}
    (h : V.AgreesOutside V' O s s' e fun k => inr (Fin.cast hf k))
    (himage : N.image \ cylinderOver O = N'.image \ cylinderOver O)
    (hpoint : ∀ (p : Fin L.numComponents × ℝ) (q : Fin L'.numComponents × ℝ),
      L.shadow p.1 p.2 ∉ O → L.curve p.1 p.2 = L'.curve q.1 q.2 →
        N.curve (S.component p.1) p.2 = N'.curve (S'.component q.1) q.2)
    {s₂ : Finset (Fin ((D.switchSet T).renumber (m := D.numCrossings)
      (Equiv.swap a b)).numCrossings)}
    {s₂' : Finset (Fin ((D'.switchSet T').renumber (m := D'.numCrossings)
      (Equiv.swap a' b')).numCrossings)}
    {e₂ : Fin ((D.switchSet T).renumber (m := D.numCrossings) (Equiv.swap a b)).numCrossings →
      Fin ((D'.switchSet T').renumber (m := D'.numCrossings) (Equiv.swap a' b')).numCrossings}
    (hs : ∀ c, (exchanged D T odd a b).crossing c ∈ s₂ ↔ c ∈ s)
    (hs' : ∀ c, (exchanged D' T' odd' a' b').crossing c ∈ s₂' ↔ c ∈ s')
    (he : ∀ c, e₂ ((exchanged D T odd a b).crossing c) =
      (exchanged D' T' odd' a' b').crossing (e c)) :
    (S.drawing.renumber (m := D.numCrossings) (Equiv.swap a b)).AgreesOutside
      (S'.drawing.renumber (m := D'.numCrossings) (Equiv.swap a' b')) O s₂ s₂' e₂
      fun k => inr (Fin.cast hf k) := by
  obtain ⟨hcross, hin, hin', hcircle, himage'⟩ := S.agreesOutside_drawing S' h himage hpoint
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun k => ?_, himage'⟩
  · obtain ⟨c, rfl⟩ := (exchanged D T odd a b).crossing.surjective y
    obtain ⟨h₁, h₂, h₃⟩ := hcross c (mt (hs c).2 hy)
    rw [S.crossingPoint_drawing, S'.crossingPoint_drawing] at h₃
    rw [S.crossingPoint_drawing] at h₂
    rw [he, crossingPoint_exchanged, crossingPoint_exchanged]
    exact ⟨mt (hs' _).1 h₁, h₂, h₃⟩
  · obtain ⟨c, rfl⟩ := (exchanged D T odd a b).crossing.surjective y
    rw [crossingPoint_exchanged, ← S.crossingPoint_drawing]
    exact hin c ((hs c).1 hy)
  · obtain ⟨c, rfl⟩ := (exchanged D' T' odd' a' b').crossing.surjective y
    rw [crossingPoint_exchanged, ← S'.crossingPoint_drawing]
    exact hin' c ((hs' c).1 hy)
  · obtain ⟨p, q, hp, hq, hout, heq⟩ := hcircle k
    exact ⟨p, q, (S.drawing.liesOn_pullback _ _ p).2 hp, (S'.drawing.liesOn_pullback _ _ q).2 hq,
      hout, heq⟩

namespace IsThreeStep

/-- **The twin of a third move over a set is made there between the switched drawings.** -/
theorem isDrawnOver_exchanged {M : ReidemeisterThreeData D D'}
    {M₂ : ReidemeisterThreeData
      ((D.switchSet T).renumber (m := D.numCrossings) (Equiv.swap M.crossingA M.crossingB))
      ((D'.switchSet T').renumber (m := D'.numCrossings)
        (Equiv.swap (M.samePlace M.crossingA) (M.samePlace M.crossingB)))}
    (h : IsThreeStep (exchanged D T odd M.crossingA M.crossingB)
      (exchanged D' T' odd' (M.samePlace M.crossingA) (M.samePlace M.crossingB)) M M₂)
    (hV : (ReidemeisterMove.three M).IsDrawnOver V V' O)
    (himage : N.image \ cylinderOver O = N'.image \ cylinderOver O)
    (hpoint : ∀ (p : Fin L.numComponents × ℝ) (q : Fin L'.numComponents × ℝ),
      L.shadow p.1 p.2 ∉ O → L.curve p.1 p.2 = L'.curve q.1 q.2 →
        N.curve (S.component p.1) p.2 = N'.curve (S'.component q.1) q.2) :
    (ReidemeisterMove.three M₂).IsDrawnOver
      (S.drawing.renumber (m := D.numCrossings) (Equiv.swap M.crossingA M.crossingB))
      (S'.drawing.renumber (m := D'.numCrossings)
        (Equiv.swap (M.samePlace M.crossingA) (M.samePlace M.crossingB))) O := by
  rw [M.isDrawnOver_three_iff] at hV
  obtain ⟨hagree, hold, hnew, hold', hnew'⟩ := hV
  refine M₂.isDrawnOver_three_iff.2 ⟨agreesOutside_exchanged S S' hagree himage hpoint ?_ ?_
    (fun c => (h.crossing_samePlace c).symm), fun y hy => ?_, fun y hy => ?_, fun y h₁ h₂ => ?_,
    fun y h₁ h₂ => ?_⟩
  · exact apply_mem_triple_iff
      (exchanged D T odd M.crossingA M.crossingB).crossing.injective h.crossing_crossingA
      h.crossing_crossingB h.crossing_crossingC
  · exact apply_mem_triple_iff (exchanged D' T' odd' _ _).crossing.injective
      ((h.crossing_samePlace _).trans (congrArg _ h.crossing_crossingA))
      ((h.crossing_samePlace _).trans (congrArg _ h.crossing_crossingB))
      ((h.crossing_samePlace _).trans (congrArg _ h.crossing_crossingC))
  · obtain ⟨x, hx, -⟩ := exists_point_exchanged (odd := odd) (T := T) y
    exact (edgeInside_exchanged S hx O).2 (hold x ((h.isSidePoint_iff _).1 (hx ▸ hy)))
  · obtain ⟨x, hx, -⟩ := exists_point_exchanged (odd := odd') (T := T') y
    exact (edgeInside_exchanged S' hx O).2 (hnew x ((h.isSlidSidePoint_iff _).1 (hx ▸ hy)))
  · obtain ⟨x, hx, hc⟩ := exists_point_exchanged (odd := odd) (T := T) y
    rw [← hc, crossingPoint_exchanged] at h₁
    exact hx ▸ (h.isSidePoint_iff _).2 (hold' x h₁ ((edgeInside_exchanged S hx _).1 h₂))
  · obtain ⟨x, hx, hc⟩ := exists_point_exchanged (odd := odd') (T := T') y
    rw [← hc, crossingPoint_exchanged] at h₁
    exact hx ▸ (h.isSlidSidePoint_iff _).2 (hnew' x h₁ ((edgeInside_exchanged S' hx _).1 h₂))

/-- The same in the second configuration. -/
theorem isDrawnOver_exchanged_mirror {M : ReidemeisterThreeData D.mirror D'.mirror}
    {M₂ : ReidemeisterThreeData
      ((D.switchSet T).renumber (m := D.numCrossings)
        (Equiv.swap M.crossingA M.crossingB)).mirror
      ((D'.switchSet T').renumber (m := D'.numCrossings)
        (Equiv.swap (M.samePlace M.crossingA) (M.samePlace M.crossingB))).mirror}
    (h : IsThreeStep (exchanged D T odd M.crossingA M.crossingB).mirror
      (exchanged D' T' odd' (M.samePlace M.crossingA) (M.samePlace M.crossingB)).mirror M M₂)
    (hV : (ReidemeisterMove.mirrorThree M).IsDrawnOver V V' O)
    (himage : N.image \ cylinderOver O = N'.image \ cylinderOver O)
    (hpoint : ∀ (p : Fin L.numComponents × ℝ) (q : Fin L'.numComponents × ℝ),
      L.shadow p.1 p.2 ∉ O → L.curve p.1 p.2 = L'.curve q.1 q.2 →
        N.curve (S.component p.1) p.2 = N'.curve (S'.component q.1) q.2) :
    (ReidemeisterMove.mirrorThree M₂).IsDrawnOver
      (S.drawing.renumber (m := D.numCrossings) (Equiv.swap M.crossingA M.crossingB))
      (S'.drawing.renumber (m := D'.numCrossings)
        (Equiv.swap (M.samePlace M.crossingA) (M.samePlace M.crossingB))) O := by
  rw [M.isDrawnOver_mirrorThree_iff] at hV
  obtain ⟨hagree, hold, hnew, hold', hnew'⟩ := hV
  refine M₂.isDrawnOver_mirrorThree_iff.2 ⟨agreesOutside_exchanged S S' hagree himage hpoint ?_ ?_
    (fun c => (h.crossing_samePlace c).symm), fun y hy => ?_, fun y hy => ?_, fun y h₁ h₂ => ?_,
    fun y h₁ h₂ => ?_⟩
  · exact apply_mem_triple_iff
      (exchanged D T odd M.crossingA M.crossingB).crossing.injective h.crossing_crossingA
      h.crossing_crossingB h.crossing_crossingC
  · exact apply_mem_triple_iff (exchanged D' T' odd' _ _).crossing.injective
      ((h.crossing_samePlace _).trans (congrArg _ h.crossing_crossingA))
      ((h.crossing_samePlace _).trans (congrArg _ h.crossing_crossingB))
      ((h.crossing_samePlace _).trans (congrArg _ h.crossing_crossingC))
  · obtain ⟨x, hx, -, hrot⟩ := exists_mirror_point_exchanged (odd := odd) (T := T) y
    exact (edgeInside_exchanged S hrot O).2 (hold x ((h.isSidePoint_iff _).1 (hx ▸ hy)))
  · obtain ⟨x, hx, -, hrot⟩ := exists_mirror_point_exchanged (odd := odd') (T := T') y
    exact (edgeInside_exchanged S' hrot O).2 (hnew x ((h.isSlidSidePoint_iff _).1 (hx ▸ hy)))
  · obtain ⟨x, hx, hc, hrot⟩ := exists_mirror_point_exchanged (odd := odd) (T := T) y
    replace h₁ : V.crossingPoint x.1 ∈ O := (congrArg (· ∈ O) ((congrArg _ hc.symm).trans
      (crossingPoint_exchanged (odd := odd) S M.crossingA M.crossingB x.1))).mp h₁
    exact hx ▸ (h.isSidePoint_iff _).2 (hold' x h₁ ((edgeInside_exchanged S hrot _).1 h₂))
  · obtain ⟨x, hx, hc, hrot⟩ := exists_mirror_point_exchanged (odd := odd') (T := T') y
    replace h₁ : V'.crossingPoint x.1 ∈ O := (congrArg (· ∈ O) ((congrArg _ hc.symm).trans
      (crossingPoint_exchanged (odd := odd') S' (M.samePlace M.crossingA)
        (M.samePlace M.crossingB) x.1))).mp h₁
    exact hx ▸ (h.isSlidSidePoint_iff _).2 (hnew' x h₁ ((edgeInside_exchanged S' hrot _).1 h₂))

end IsThreeStep

end Twin

end Canon.LinkHomology
