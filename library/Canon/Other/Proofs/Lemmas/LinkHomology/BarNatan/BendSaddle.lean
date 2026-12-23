import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Bend
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Flip

/-!
# A saddle slid over the cap of a mirror

A saddle between two states of a tangle code, inserted beside the cap of the first, agrees with
the cap of the second followed by the mirror saddle outside: both have one component for each piece
of the union of the two states, of the same degree.

## Main definitions

* `Canon.BarNatan.IsMirrorSaddle`: cobordisms outside that mirror the edge at a crossing.

## Main results

* `Canon.BarNatan.bendCobordism_stateSaddle`: the saddle slides over the cap.
-/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Canon.BarNatan

open ComponentData Sum Cobordism UnorientedVirtualTangleDiagram ArcCode

variable {b N : ℕ} {W : VirtualTangleDiagram b} {e : Fin W.numCrossings ≃ Fin N}

/-- Cobordisms outside that mirror the edge at a crossing: a saddle at its mirror, of degree
`-1`, and curtains elsewhere, without dots. -/
structure IsMirrorSaddle {E' E : Fin N → Smoothing 4} (y₀ : Fin N)
    (F : ∀ y, Cobordism (E' y) (E y)) : Prop where
  isUndotted : ∀ y, (F y).IsUndotted
  nonempty : ∀ y, ∀ p ∈ (F y).components, (walls p).Nonempty
  sum_degree : ((F y₀).components.map (·.degree)).sum = -1
  degree_eq_zero : ∀ y ≠ y₀, ∀ p ∈ (F y).components, p.degree = 0
  walls_eq : ∀ y ≠ y₀, ∀ p ∈ (F y).components, ∀ i ∈ walls p, ∀ j ∈ walls p,
    j = i ∨ j = (E y).arc i

variable (hW : W.IsPlanar) {A : ArcCode (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0}
  {B B' : Finset (Fin W.numCrossings)} {E E' : Fin N → Smoothing 4}

/-- An atom of the identity of the larger state as one of the edge. -/
def liftTarget {n : ℕ} {S U : Smoothing n} : Atom U U → Atom S U :=
  Sum.elim (inr ∘ inl) inr

/-- The values on atoms of the pieces of the union of two states. -/
abbrev UnionPiece (B B' : Finset (Fin W.numCrossings)) : Type :=
  {P // P ∈ Finset.univ.image (atomPiece hW B B')}

/-- The piece of an atom. -/
def pieceOf (a : Atom (stateSmoothing hW B) (stateSmoothing hW B')) : UnionPiece hW B B' :=
  ⟨atomPiece hW B B' a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩

theorem pieceOf_eq_of_curveOf (h : B ⋖ B')
    {a a' : Atom (stateSmoothing hW B) (stateSmoothing hW B')}
    (hc : curveOf a = curveOf a') : pieceOf hW a = pieceOf hW a' := by
  obtain ⟨p, hp, ha, -⟩ := exists_component_of_piece_eq hW (rfl : atomPiece hW B B' a = _)
  have hs := (stateSaddle hW h).isSurface p hp
  exact Subtype.ext ((atomPiece_eq_of_mem hW hp
    (hs.mem_of_curveLabel_eq (congrArg inl hc) ha)).1 ha)

theorem pieceOf_liftTarget {a a' : Atom (stateSmoothing hW B') (stateSmoothing hW B')}
    (hc : curveOf a = curveOf a') :
    pieceOf hW (liftTarget a : Atom (stateSmoothing hW B) _) = pieceOf hW (liftTarget a') := by
  rcases a with c | c | i <;> rcases a' with c' | c' | j
  case inr.inr.inr.inr =>
    refine Subtype.ext (congrArg inl (sweepClass_singleton_eq_iff.2 ?_))
    have h' : closureUnder (stateSmoothing hW B').arc (stateSmoothing hW B').arc i =
        closureUnder (stateSmoothing hW B').arc (stateSmoothing hW B').arc j :=
      congrArg Subtype.val (inr_injective (inr_injective hc))
    have hij : generatedSetoid (stateSmoothing hW B').arc (stateSmoothing hW B').arc i j := by
      rw [← mem_closureUnder_iff (Equiv.injective _) (Equiv.injective _), h',
        mem_closureUnder_iff (Equiv.injective _) (Equiv.injective _)]
    clear h' hc
    induction hij with
    | rel u v huv =>
      obtain rfl := huv.elim id id
      exact (le_sup_right : W.stateSetoid B' ≤ _) ((W.stateSetoid_inr_iff B').2 (.inr rfl))
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
  all_goals first | (cases hc; rfl) | nomatch hc

variable (hA : W.IsMirrorAlong e A) (hE : IsMirrorState W e B E)
  (hE' : IsMirrorState W e B' E')

/-- The piece at a label of the cap of the larger state with the mirror edge inserted beside it. -/
def saddleNode : A.FillLabel (mirrorFamily (stateSmoothing hW B') E')
    (mirrorFamily (stateSmoothing hW B') E) → UnionPiece hW B B' :=
  Sum.elim
    (Sum.elim
      (fun z => pieceOf hW (liftTarget (circleAtom hW A (stateSmoothing hW B') hA hE' z)))
      (Sum.elim (fun z => pieceOf hW (circleAtom hW A (stateSmoothing hW B') hA hE z))
        fun o => o.elim0))
    fun x => pieceOf hW (pointAtom hW e B (stateSmoothing hW B') (inl x))

theorem saddleNode_pointLabel (x : Point (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0) :
    (saddleNode hW hA hE hE' (A.pointLabel _ _ x) : UnionPiece hW B B').1 =
      inl (W.sweepClass B B' {placeAt W e x}) := by
  rcases x with x | o
  exacts [atomPiece_stateAtom_source hW (placeAt W e (inl x)), o.elim0]

theorem saddleNode_loop_left {C : A.HoleLoop (mirrorFamily (stateSmoothing hW B') E')}
    {x : Point (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0} (hx : x ∈ A.loopPoints _ C) :
    (saddleNode hW hA hE hE' (inl (inl (inr (inl C)))) : UnionPiece hW B B') =
        saddleNode hW hA hE hE' (A.pointLabel _ _ x) := by
  refine (pieceOf_liftTarget hW (curveOf_loop hW hA hE' hx)).trans (Subtype.ext ?_)
  rw [saddleNode_pointLabel, ← atomPiece_stateAtom_target hW (placeAt W e x)]
  show atomPiece hW B B' (liftTarget (pointAtom hW e B' (stateSmoothing hW B') x)) = _
  unfold pointAtom
  rcases stateAtom hW B' (placeAt W e x) with y | y <;> rfl

theorem saddleNode_loop_right (h : B ⋖ B') {C : A.HoleLoop (mirrorFamily (stateSmoothing hW B') E)}
    {x : Point (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0} (hx : x ∈ A.loopPoints _ C) :
    (saddleNode hW hA hE hE' (inl (inr (inl (inr (inl C))))) : UnionPiece hW B B') =
        saddleNode hW hA hE hE' (A.pointLabel _ _ x) := by
  refine (pieceOf_eq_of_curveOf hW h (curveOf_loop hW hA hE hx)).trans ?_
  rcases x with x | o
  exacts [rfl, o.elim0]

variable {F : ∀ y, Cobordism (E' y) (E y)}

/-- The pieces glued. -/
abbrev saddlePieces (F : ∀ y, Cobordism (E' y) (E y)) :
    Multiset (ComponentData (A.FillLabel (mirrorFamily (stateSmoothing hW B') E')
        (mirrorFamily (stateSmoothing hW B') E))) :=
  (bendCobordism hW A (stateSmoothing hW B') hA hE' (Cobordism.id _)).components.map
      (ComponentData.map (A.cupLabel (T := mirrorFamily (stateSmoothing hW B') E))) +
    A.gluingPieces (mirrorCobordisms (Cobordism.id (stateSmoothing hW B')) F)

theorem mem_saddlePieces_of_tangle {q : ComponentData (Atom (stateSmoothing hW B')
    (stateSmoothing hW B'))}
    (hq : q ∈ idComponents (stateSmoothing hW B')) :
    q.map (tangleLabel A (E := E') (E' := E)) ∈ saddlePieces hW hA hE' F := by
  refine Multiset.mem_add.2 (.inr (Multiset.mem_add.2 (.inl ?_)))
  rw [holePieces_mirrorCobordisms]
  exact Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hq))

theorem mem_saddlePieces_of_outer {y : Fin N} {q : ComponentData (Atom (E' y) (E y))}
    (hq : q ∈ (F y).components) :
    q.map (outerLabel A (S := stateSmoothing hW B') (U := stateSmoothing hW B') y) ∈
        saddlePieces hW hA hE' F := by
  refine Multiset.mem_add.2 (.inr (Multiset.mem_add.2 (.inl ?_)))
  rw [holePieces_mirrorCobordisms]
  exact Multiset.mem_add.2 (.inr (Multiset.mem_bind.2
    ⟨y, Finset.mem_univ y, Multiset.mem_map_of_mem _ hq⟩))

theorem joiningPieces_le_saddlePieces :
    A.joiningPieces (mirrorFamily (stateSmoothing hW B') E')
        (mirrorFamily (stateSmoothing hW B') E) ≤ saddlePieces hW hA hE' F :=
  (Multiset.le_add_left _ _).trans (Multiset.le_add_left _ _)

include hE in
/-- Points of one piece of the union are glued. -/
theorem gluedTogether_points {u v : W.Place} (h : W.sweepSetoid B B' u v) :
    GluedTogether (saddlePieces hW hA hE' F) (A.pointLabel _ _ (mirrorPoint W e u))
      (A.pointLabel _ _ (mirrorPoint W e v)) := by
  let R : Setoid W.Place :=
    { r := fun u v => GluedTogether (saddlePieces hW hA hE' F)
        (A.pointLabel _ _ (mirrorPoint W e u)) (A.pointLabel _ _ (mirrorPoint W e v))
      iseqv := ⟨fun _ _ _ => Iff.rfl, fun h Q hQ => (h Q hQ).symm,
        fun h h' Q hQ => (h Q hQ).trans (h' Q hQ)⟩ }
  suffices W.sweepSetoid B B' ≤ R from this h
  have hedge : ∀ u, R u (W.edge u) := fun u => by
    have := A.gluedTogether_arc (joiningPieces_le_saddlePieces hW hA hE' (F := F))
      (mirrorPoint W e u)
    rw [arc_mirrorPoint hA] at this
    exact this
  have hstep : ∀ (x : Fin W.numCrossings) (j : Fin 4) (Q : Finset (Fin W.numCrossings))
      (G : Fin N → Smoothing 4), (Q = B ∧ G = E ∨ Q = B' ∧ G = E') →
      R (inl (x, j)) (W.smoothPartner Q (inl (x, j))) := by
    intro x j Q G hQG
    obtain ⟨q, hq, hb⟩ := Multiset.countP_pos.1 (by
      rw [(F (e x)).countP_eq_one (inr (inr (Equiv.swap (0 : Fin 4) 2 j)))]; exact Nat.one_pos :
        0 < (F (e x)).components.countP fun p => inr (inr (Equiv.swap (0 : Fin 4) 2 j)) ∈
            p.boundary)
    have hw := ((F (e x)).isSurface q hq).1 _ (mem_walls.2 hb)
    have harc : (G (e x)).arc (Equiv.swap (0 : Fin 4) 2 j) ∈ walls q := by
      rcases hQG with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [hw.2, hw.1]
    have hG : IsMirrorState W e Q G := by
      rcases hQG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hE, hE']
    have := GluedTogether.of_mem (mem_saddlePieces_of_outer hW hA hE' hq)
      (Finset.mem_image_of_mem _ hb) (Finset.mem_image_of_mem _ (mem_walls.1 harc))
    have hp := hG.holePartner_mirrorPoint (T := stateSmoothing hW B') x j
    show GluedTogether _ _ (A.pointLabel _ _ (mirrorPoint W e (W.smoothPartner Q (inl (x, j)))))
    rw [← hp]
    exact this
  refine sup_le (Setoid.eqvGen_le ?_) (Setoid.eqvGen_le ?_)
  all_goals
    rintro u v (rfl | rfl)
    · exact hedge u
    · rcases u with ⟨x, j⟩ | i
      · first | exact hstep x j B E (.inl ⟨rfl, rfl⟩) | exact hstep x j B' E' (.inr ⟨rfl, rfl⟩)
      · exact Setoid.refl' R _

theorem exists_gluedTogether_point (h : B ⋖ B')
    (a : A.FillLabel (mirrorFamily (stateSmoothing hW B') E')
        (mirrorFamily (stateSmoothing hW B') E)) :
    (∃ u, (saddleNode hW hA hE hE' a : UnionPiece hW B B') =
        saddleNode hW hA hE hE' (A.pointLabel _ _ (mirrorPoint W e u)) ∧
      GluedTogether (saddlePieces hW hA hE' F) a (A.pointLabel _ _ (mirrorPoint W e u))) ∨
    ∃ c, (saddleNode hW hA hE hE' a : UnionPiece hW B B') =
        saddleNode hW hA hE hE' (inl (inr (inl (inr (inr c))))) ∧
      GluedTogether (saddlePieces hW hA hE' F) a (inl (inr (inl (inr (inr c))))) := by
  have hJ := joiningPieces_le_saddlePieces hW hA hE' (F := F)
  have outer : ∀ w, (∃ u, (saddleNode hW hA hE hE' (inl (inl (inr w))) : UnionPiece hW B B') =
        saddleNode hW hA hE hE' (A.pointLabel _ _ (mirrorPoint W e u)) ∧
        GluedTogether (saddlePieces hW hA hE' F)
          (inl (inl (inr w))) (A.pointLabel _ _ (mirrorPoint W e u))) ∨
      ∃ c, (saddleNode hW hA hE hE' (inl (inl (inr w))) : UnionPiece hW B B') =
          saddleNode hW hA hE hE' (inl (inr (inl (inr (inr c))))) ∧
        GluedTogether (saddlePieces hW hA hE' F) (inl (inl (inr w)))
          (inl (inr (inl (inr (inr c))))) := by
    rintro (C | c)
    · obtain ⟨x, hx⟩ := A.loopPoints_nonempty C
      obtain ⟨u, rfl⟩ := (mirrorPoint_bijective (W := W) (e := e)).2 x
      exact .inl ⟨u, saddleNode_loop_left hW hA hE hE' hx, A.gluedTogether_loop_left hJ hx⟩
    · exact .inr ⟨c, rfl, A.gluedTogether_free hJ c⟩
  have source : ∀ c : (stateSmoothing hW B').Circle, ∃ w,
      (saddleNode hW hA hE hE' (inl (inl (inl ⟨0, c⟩))) : UnionPiece hW B B') =
          saddleNode hW hA hE hE' (inl (inl (inr w))) ∧
      GluedTogether (saddlePieces hW hA hE' F) (inl (inl (inl ⟨0, c⟩))) (inl (inl (inr w))) := by
    intro c
    obtain ⟨p, hp, w, hw, hc, hw'⟩ := exists_cap_piece hW A hA hE' c
    exact ⟨w,
      (pieceOf_liftTarget hW (a := circleAtom hW A (stateSmoothing hW B') hA hE' (inr w))
        (a' := inl c) hw).symm,
      .of_mem (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hp)))
        (Finset.mem_image_of_mem _ hc) (Finset.mem_image_of_mem _ hw')⟩
  have trans' : ∀ {a a'}, (saddleNode hW hA hE hE' a : UnionPiece hW B B') =
      saddleNode hW hA hE hE' a' →
      GluedTogether (saddlePieces hW hA hE' F) a a' →
      ((∃ u, (saddleNode hW hA hE hE' a' : UnionPiece hW B B') =
          saddleNode hW hA hE hE' (A.pointLabel _ _ (mirrorPoint W e u)) ∧
        GluedTogether (saddlePieces hW hA hE' F) a' (A.pointLabel _ _ (mirrorPoint W e u))) ∨
      ∃ c, (saddleNode hW hA hE hE' a' : UnionPiece hW B B') =
          saddleNode hW hA hE hE' (inl (inr (inl (inr (inr c))))) ∧
        GluedTogether (saddlePieces hW hA hE' F) a' (inl (inr (inl (inr (inr c)))))) →
      ((∃ u, (saddleNode hW hA hE hE' a : UnionPiece hW B B') =
          saddleNode hW hA hE hE' (A.pointLabel _ _ (mirrorPoint W e u)) ∧
        GluedTogether (saddlePieces hW hA hE' F) a (A.pointLabel _ _ (mirrorPoint W e u))) ∨
      ∃ c, (saddleNode hW hA hE hE' a : UnionPiece hW B B') =
          saddleNode hW hA hE hE' (inl (inr (inl (inr (inr c))))) ∧
        GluedTogether (saddlePieces hW hA hE' F) a (inl (inr (inl (inr (inr c)))))) := by
    intro a a' hnode hg
    exact Or.imp (Exists.imp fun _ h => ⟨hnode.trans h.1, fun Q hQ => (hg Q hQ).trans (h.2 Q hQ)⟩)
      (Exists.imp fun _ h => ⟨hnode.trans h.1, fun Q hQ => (hg Q hQ).trans (h.2 Q hQ)⟩)
  rcases a with (w | z | o) | x
  · rcases w with ⟨i, c⟩ | w
    swap
    · exact outer w
    induction i using Fin.cases with
    | zero =>
      obtain ⟨w, hw, hg⟩ := source c
      exact trans' hw hg (outer w)
    | succ y => exact ((hE'.isEmpty y).false c).elim
  · rcases z with ⟨i, c⟩ | C | c
    · induction i using Fin.cases with
      | zero =>
        obtain ⟨w, hw, hg⟩ := source c
        have hcyl := GluedTogether.of_mem (mem_saddlePieces_of_tangle hW hA hE' (F := F)
            (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem cylinder (Finset.mem_univ c))) :
              cylinder c ∈ idComponents (stateSmoothing hW B')))
          (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
        exact trans' (a' := inl (inl (inl ⟨0, c⟩))) rfl hcyl (trans' hw hg (outer w))
      | succ y => exact ((hE.isEmpty y).false c).elim
    · obtain ⟨x, hx⟩ := A.loopPoints_nonempty C
      obtain ⟨u, rfl⟩ := (mirrorPoint_bijective (W := W) (e := e)).2 x
      exact .inl ⟨u, saddleNode_loop_right hW hA hE hE' h hx, A.gluedTogether_loop_right hJ hx⟩
    · exact .inr ⟨c, rfl, fun _ _ => Iff.rfl⟩
  · exact o.elim0
  · obtain ⟨u, hu⟩ := (mirrorPoint_bijective (W := W) (e := e)).2 (inl x)
    refine .inl ⟨u, ?_, ?_⟩ <;> rw [hu]
    · rfl
    · exact fun _ _ => Iff.rfl

theorem gluedTogether_of_saddleNode_eq (h : B ⋖ B')
    {a a' : A.FillLabel (mirrorFamily (stateSmoothing hW B') E')
        (mirrorFamily (stateSmoothing hW B') E)}
    (hnode : (saddleNode hW hA hE hE' a : UnionPiece hW B B') = saddleNode hW hA hE hE' a') :
    GluedTogether (saddlePieces hW hA hE' F) a a' := by
  have hfree : ∀ c, (saddleNode hW hA hE hE' (inl (inr (inl (inr (inr c))))) :
      UnionPiece hW B B').1 =
      inr (Fin.cast hA.numFreeCircles_eq c) := fun _ => rfl
  rcases exists_gluedTogether_point hW hA hE hE' h a (F := F) with ⟨u, hu, hg⟩ | ⟨c, hc, hg⟩ <;>
    rcases exists_gluedTogether_point hW hA hE hE' h a' (F := F) with
      ⟨u', hu', hg'⟩ | ⟨c', hc', hg'⟩
  · have he := congrArg Subtype.val (hu.symm.trans (hnode.trans hu'))
    rw [saddleNode_pointLabel, saddleNode_pointLabel, placeAt_mirrorPoint,
      placeAt_mirrorPoint] at he
    exact fun Q hQ => ((hg Q hQ).trans (gluedTogether_points hW hA hE hE'
      (sweepClass_singleton_eq_iff.1 (inl_injective he)) Q hQ)).trans (hg' Q hQ).symm
  · have he := congrArg Subtype.val (hu.symm.trans (hnode.trans hc'))
    rw [saddleNode_pointLabel, hfree] at he
    nomatch he
  · have he := congrArg Subtype.val (hc.symm.trans (hnode.trans hu'))
    rw [saddleNode_pointLabel, hfree] at he
    nomatch he
  · have he := congrArg Subtype.val (hc.symm.trans (hnode.trans hc'))
    rw [hfree, hfree] at he
    obtain rfl := Fin.cast_injective _ (inr_injective he)
    exact fun Q hQ => (hg Q hQ).trans (hg' Q hQ).symm

/-- The value on an outer point. -/
theorem saddleNode_outer (x : Fin W.numCrossings) (j : Fin 4) :
    (saddleNode hW hA hE hE' (outerLabel A (S := stateSmoothing hW B') (U :=
        stateSmoothing hW B') (e x) (inr (inr (Equiv.swap (0 : Fin 4) 2 j)))) :
      UnionPiece hW B B').1 = inl (W.sweepClass B B' {inl (x, j)}) := by
  rw [← placeAt_mirrorPoint (W := W) (e := e)  (inl (x, j)),
    ← saddleNode_pointLabel hW hA hE hE' (mirrorPoint W e (inl (x, j)))]
  rfl

/-- The four slots of a changed crossing lie on one piece. -/
theorem sweepSetoid_slots {c : Fin W.numCrossings} (hc : c ∈ B' \ B) (i j : Fin 4) :
    W.sweepSetoid B B' (inl (c, i)) (inl (c, j)) := by
  obtain ⟨hcB', hcB⟩ := Finset.mem_sdiff.1 hc
  have h₀ : ∀ j : Fin 4, W.sweepSetoid B B' (inl (c, j)) (inl (c, ![1, 0, 3, 2] j)) := fun j =>
    (le_sup_left : W.stateSetoid B ≤ _) (.rel _ _ (.inr (by simp [smoothPartner, hcB])))
  have h₁ : ∀ j : Fin 4, W.sweepSetoid B B' (inl (c, j)) (inl (c, ![3, 2, 1, 0] j)) := fun j =>
    (le_sup_right : W.stateSetoid B' ≤ _) (.rel _ _ (.inr (by simp [smoothPartner, hcB'])))
  have h : ∀ j : Fin 4, W.sweepSetoid B B' (inl (c, 0)) (inl (c, j)) := by
    intro j
    fin_cases j
    · exact Setoid.refl' _ _
    · exact h₀ 0
    · exact Setoid.trans' _ (h₀ 0) (h₁ 1)
    · exact h₁ 0
  exact Setoid.trans' _ (Setoid.symm' _ (h i)) (h j)

/-- An outer piece lies on one piece of the union, at the changed crossing on its piece. -/
theorem image_saddleNode_outer {c : Fin W.numCrossings} (hc : c ∈ B' \ B)
    (hF : IsMirrorSaddle (e c) F) {x : Fin W.numCrossings}
    {q : ComponentData (Atom (E' (e x)) (E (e x)))} (hq : q ∈ (F (e x)).components) :
    ∃ v : UnionPiece hW B B',
      (q.map (outerLabel A (S := stateSmoothing hW B') (U := stateSmoothing hW B')
          (e x))).boundary.image (saddleNode hW hA hE hE') = {v} ∧
      (x = c → v.1 = inl (W.sweepClass B B' {inl (c, 0)})) := by
  have := hE.isEmpty (e x)
  have := hE'.isEmpty (e x)
  obtain ⟨i, hi⟩ := hF.nonempty _ q hq
  have hwall : ∀ a ∈ q.boundary, ∃ j, a = inr (inr (Equiv.swap (0 : Fin 4) 2 j)) ∧
      Equiv.swap (0 : Fin 4) 2 j ∈ walls q := by
    rintro (a | a | a) ha
    · exact isEmptyElim a
    · exact isEmptyElim a
    · exact ⟨Equiv.swap (0 : Fin 4) 2 a, by rw [Equiv.swap_apply_self],
        by rw [Equiv.swap_apply_self]; exact mem_walls.2 ha⟩
  have hsame : ∀ j ∈ walls q, ∀ j' ∈ walls q,
      W.sweepSetoid B B' (inl (x, Equiv.swap (0 : Fin 4) 2 j))
        (inl (x, Equiv.swap (0 : Fin 4) 2 j')) := by
    intro j hj j' hj'
    rcases eq_or_ne x c with rfl | hx
    · exact sweepSetoid_slots hc _ _
    rcases hF.walls_eq _ (e.injective.ne hx) q hq j hj j' hj' with rfl | hjj
    · exact Setoid.refl' _ _
    refine (le_sup_left : W.stateSetoid B ≤ _) (.rel _ _ (.inr ?_))
    have := hE.arc x (Equiv.swap (0 : Fin 4) 2 j)
    rw [Equiv.swap_apply_self, ← hjj] at this
    replace this := congrArg (Equiv.swap (0 : Fin 4) 2) this.symm
    simp only [Equiv.swap_apply_self] at this
    exact congrArg (fun t : Fin 4 => (inl (x, t) : W.Place)) this
  refine ⟨saddleNode hW hA hE hE' (outerLabel A (e x) (inr (inr i))),
      Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩, ?_⟩
  · exact Finset.mem_image.2 ⟨_, Finset.mem_image_of_mem _ (mem_walls.1 hi), rfl⟩
  · intro v hv
    obtain ⟨_, ha', rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    obtain ⟨j, rfl, hj⟩ := hwall a ha
    refine Subtype.ext ?_
    conv_rhs => rw [← Equiv.swap_apply_self (0 : Fin 4) 2 i]
    rw [saddleNode_outer, saddleNode_outer, inl.injEq, sweepClass_singleton_eq_iff]
    simpa using hsame _ hj i hi
  · rintro rfl
    conv_lhs => rw [← Equiv.swap_apply_self (0 : Fin 4) 2 i]
    rw [saddleNode_outer, inl.injEq, sweepClass_singleton_eq_iff]
    exact sweepSetoid_slots hc _ _

/-- The saddle slides over the cap: inserted beside the cap of the smaller state it is the cap of
the larger one followed by the mirror saddle outside. -/
theorem bendCobordism_stateSaddle (h : B ⋖ B') {c : Fin W.numCrossings} (hc : B' \ B = {c})
    (hF : IsMirrorSaddle (e c) F) :
    bendCobordism hW A (stateSmoothing hW B') hA hE (stateSaddle hW h) =
      (bendCobordism hW A (stateSmoothing hW B') hA hE' (Cobordism.id _)).comp
        (A.fillCobordism (mirrorCobordisms (Cobordism.id (stateSmoothing hW B')) F)) := by
  classical
  have hcmem : c ∈ B' \ B := hc ▸ Finset.mem_singleton_self c
  set X := saddlePieces hW hA hE' F with hX
  let g := bendCobordism hW A (stateSmoothing hW B') hA hE' (Cobordism.id _)
  let G := g.components.map (ComponentData.map (A.cupLabel (T :=
      mirrorFamily (stateSmoothing hW B') E)))
  let H := (idComponents (stateSmoothing hW B')).map (ComponentData.map (tangleLabel A (E :=
      E') (E' := E)))
  let O := (Finset.univ : Finset (Fin N)).val.bind fun y => (F y).components.map
    (ComponentData.map (outerLabel A (S := stateSmoothing hW B') (U := stateSmoothing hW B') y))
  have hsplit : X = G + (H + O + A.joiningPieces _ _) := by
    show _ + (_ + _) = _
    rw [holePieces_mirrorCobordisms]
    rfl
  have hG : G.map (ComponentData.map (saddleNode hW hA hE hE')) =
      (idComponents (stateSmoothing hW B')).map fun q =>
      ⟨q.boundary.image fun a => pieceOf hW (liftTarget a), q.degree + q.numArcs, q.dots⟩ := by
    rw [Multiset.map_map, ← map_bendCobordism_id hW A hA hE'
      (fun a => pieceOf hW (liftTarget a)) fun _ _ => pieceOf_liftTarget hW]
    refine Multiset.map_congr rfl fun p _ => ?_
    rw [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext a
    rcases a with u | u | u
    exacts [u.elim0, rfl, u.elim0]
  have hdots : ∀ z ∈ X, z.dots = 0 := by
    intro z hz
    rw [hsplit] at hz
    simp only [Multiset.mem_add] at hz
    rcases hz with hz | (hz | hz) | hz
    · have h' := Multiset.mem_map_of_mem (ComponentData.map (saddleNode hW hA hE hE')) hz
      rw [hG] at h'
      obtain ⟨q, hq, e'⟩ := Multiset.mem_map.1 h'
      exact (congrArg ComponentData.dots e').symm.trans (isUndotted_id (stateSmoothing hW B') q hq)
    · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hz
      exact isUndotted_id (stateSmoothing hW B') q hq
    · obtain ⟨y, -, hz⟩ := Multiset.mem_bind.1 hz
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hz
      exact hF.isUndotted y q hq
    · rcases A.mem_joiningPieces.1 hz with ⟨x, rfl⟩ | ⟨f, rfl⟩ | ⟨C, rfl⟩ | ⟨C, rfl⟩ <;> rfl
  have hJconst : ∀ z ∈ A.joiningPieces (mirrorFamily (stateSmoothing hW B') E')
      (mirrorFamily (stateSmoothing hW B') E),
      z.degree = 0 ∧ z.dots = 0 ∧ ∃ v : UnionPiece hW B B',
          z.boundary.image (saddleNode hW hA hE hE') = {v} := fun z hz =>
    A.joiningPieces_constant (saddleNode hW hA hE hE') (fun x =>
        (saddleNode hW hA hE hE') (A.pointLabel _ _ x)) (fun _ => rfl)
      (fun x => Subtype.ext (by
        rw [saddleNode_pointLabel, saddleNode_pointLabel, inl.injEq, sweepClass_singleton_eq_iff]
        obtain ⟨u, rfl⟩ := (mirrorPoint_bijective (W := W) (e := e)).2 x
        rw [arc_mirrorPoint hA, placeAt_mirrorPoint, placeAt_mirrorPoint]
        exact Setoid.symm' _ ((le_sup_left : W.stateSetoid B ≤ _) (.rel _ _ (.inl rfl)))))
      (fun _ => rfl) (fun _ _ => saddleNode_loop_left hW hA hE hE')
      (fun _ _ => saddleNode_loop_right hW hA hE hE' h) hz
  have hcurve : ∀ i : Fin b, pieceOf hW (B := B) (B' :=
      B') (inr (inr ((stateSmoothing hW B').arc i))) =
      pieceOf hW (inr (inr i)) := fun i =>
    Subtype.ext (congrArg inl (sweepClass_singleton_eq_iff.2 (Setoid.symm' _
      ((le_sup_right : W.stateSetoid B' ≤ _) ((W.stateSetoid_inr_iff B').2 (.inr rfl))))))
  have hwallNode : ∀ i : Fin b, (saddleNode hW hA hE hE') (tangleLabel A (E := E') (E' :=
      E) (inr (inr i) : Atom (stateSmoothing hW B') (stateSmoothing hW B'))) =
      pieceOf hW (inr (inr i)) := fun i => Subtype.ext <| by
    refine (saddleNode_pointLabel hW hA hE hE' (inl ⟨0, i⟩)).trans ?_
    rw [show (inl ⟨0, i⟩ : Point (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0) =
        mirrorPoint W e (inr i) from rfl,
      placeAt_mirrorPoint]
    rfl
  have hH : ∀ z ∈ H, z.degree = 0 ∧ ∃ v : UnionPiece hW B B',
      z.boundary.image (saddleNode hW hA hE hE') = {v} := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hz
    rw [map_boundary, Finset.image_image]
    rcases Multiset.mem_add.1 hq with hq | hq <;> obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hq <;>
      simp only [cylinder, curtain, Finset.image_insert, Finset.image_singleton, map_degree,
        Function.comp_apply, true_and]
    · exact ⟨_, Finset.insert_eq_of_mem (Finset.mem_singleton.2
        (rfl : (saddleNode hW hA hE hE') (tangleLabel A (E := E') (E' := E) (inl i :
            Atom (stateSmoothing hW B') (stateSmoothing hW B'))) =
          (saddleNode hW hA hE hE') (tangleLabel A (E := E') (E' := E) (inr (inl i) :
              Atom (stateSmoothing hW B') (stateSmoothing hW B')))))⟩
    · refine ⟨_, Finset.insert_eq_of_mem (Finset.mem_singleton.2 ?_)⟩
      rw [hwallNode, hwallNode, hcurve]
  have hconst : ∀ z ∈ X, ∃ v : UnionPiece hW B B', z.boundary.image (saddleNode hW hA hE hE') =
      {v} := by
    intro z hz
    rw [hsplit] at hz
    simp only [Multiset.mem_add] at hz
    rcases hz with hz | (hz | hz) | hz
    · have h' := Multiset.mem_map_of_mem (ComponentData.map (saddleNode hW hA hE hE')) hz
      rw [hG] at h'
      obtain ⟨q, hq, e'⟩ := Multiset.mem_map.1 h'
      rw [show z.boundary.image (saddleNode hW hA hE hE') =
          (z.map (saddleNode hW hA hE hE')).boundary from rfl, ← e']
      rcases Multiset.mem_add.1 hq with hq | hq <;> obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hq <;>
        simp only [cylinder, curtain, Finset.image_insert, Finset.image_singleton]
      · exact ⟨_, Finset.insert_eq_of_mem (Finset.mem_singleton.2 rfl)⟩
      · exact ⟨_, Finset.insert_eq_of_mem (Finset.mem_singleton.2 (hcurve i).symm)⟩
    · exact (hH z hz).2
    · obtain ⟨y, -, hz⟩ := Multiset.mem_bind.1 hz
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hz
      obtain ⟨x, rfl⟩ := e.surjective y
      exact (image_saddleNode_outer hW hA hE hE' hcmem hF hq).imp fun _ h => h.1
    · exact (hJconst z hz).2.2
  have hcap : ∀ a, (saddleNode hW hA hE hE' (A.capLabel a) : UnionPiece hW B B') =
      pieceOf hW (mirrorAtom hW A (stateSmoothing hW B') hA hE a) := by
    rintro (u | u | u)
    exacts [u.elim0, rfl, u.elim0]
  have hcover : ∀ v : UnionPiece hW B B', ∃ q ∈ X.map (ComponentData.map
      (saddleNode hW hA hE hE')), v ∈ q.boundary := by
    rintro ⟨v, hv⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨z, hz⟩ := exists_curveLabel_mirrorAtom hW A (stateSmoothing hW B') hA hE a
    obtain ⟨q, hq, hzq⟩ := Multiset.countP_pos.1 (by
      rw [((bendCobordism hW A (stateSmoothing hW B') hA hE' (Cobordism.id _)).comp
        (A.fillCobordism (mirrorCobordisms (Cobordism.id (stateSmoothing hW B'))
            F))).countP_eq_one z]
      exact Nat.one_pos :
        0 < ((bendCobordism hW A (stateSmoothing hW B') hA hE' (Cobordism.id _)).comp
          (A.fillCobordism (mirrorCobordisms (Cobordism.id (stateSmoothing hW B'))
              F))).components.countP
            fun q => z ∈ q.boundary)
    rw [comp_fillCobordism_components] at hq
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨r, hr, hzr⟩ := exists_mem_amalgamate_iff.1 ⟨Q, hQ, (mem_comap_boundary _).1 hzq⟩
    refine ⟨_, Multiset.mem_map_of_mem _ hr, Finset.mem_image.2 ⟨_, hzr, (hcap z).trans ?_⟩⟩
    exact pieceOf_eq_of_curveOf hW h (inl_injective hz)
  have hsum : ∀ {a₀ : Atom (stateSmoothing hW B) (stateSmoothing hW B')},
      (⟨{a | atomPiece hW B B' a =
        atomPiece hW B B' a₀}, Sum.elim (fun C => -(({x ∈ B' \ B | inl (x, 0) ∈ C}).card : ℤ))
          (fun _ => 0) (atomPiece hW B B' a₀), 0⟩ :
        ComponentData (Atom (stateSmoothing hW B) (stateSmoothing hW B'))).IsSurface →
      (⟨{a | atomPiece hW B B' a = atomPiece hW B B' a₀},
        Sum.elim (fun C => -(({x ∈ B' \ B | inl (x, 0) ∈ C}).card : ℤ))
          (fun _ => 0) (atomPiece hW B B' a₀), 0⟩ :
        ComponentData (Atom (stateSmoothing hW B) (stateSmoothing hW B'))).closeUp.degree =
        (((X.map (ComponentData.map (saddleNode hW hA hE hE'))).filter fun z =>
          z.boundary ⊆ ({pieceOf hW a₀} : Finset (UnionPiece hW B B'))).map (·.degree)).sum := by
    intro a₀
    generalize hp : (⟨{a | atomPiece hW B B' a = atomPiece hW B B' a₀},
      Sum.elim (fun C => -(({x ∈ B' \ B | inl (x, 0) ∈ C}).card : ℤ))
        (fun _ => 0) (atomPiece hW B B' a₀), 0⟩ :
      ComponentData (Atom (stateSmoothing hW B) (stateSmoothing hW B'))) = p
    intro hsurf
    let P : ComponentData (A.FillLabel (mirrorFamily (stateSmoothing hW B') E')
        (mirrorFamily (stateSmoothing hW B') E)) → Prop := fun z =>
      z.boundary.image (saddleNode hW hA hE hE') ⊆ ({pieceOf hW a₀} : Finset (UnionPiece hW B B'))
    have hcard : (Finset.univ.filter fun i => i < (stateSmoothing hW B').arc i ∧
        pieceOf hW (B := B) (B' := B') (inr (inr i)) = pieceOf hW a₀).card = p.numArcs := by
      have h₁ := hsurf.two_mul_numArcs
      have h₂ := hsurf.map_flipAtom.two_mul_numArcs
      have hw : walls (p.map flipAtom) = walls p := by ext; simp [walls, flipAtom]
      rw [hw] at h₂
      have h₃ : (p.map flipAtom).numArcs = (Finset.univ.filter fun i =>
          i < (stateSmoothing hW B').arc i ∧
          pieceOf hW (B := B) (B' := B') (inr (inr i)) = pieceOf hW a₀).card := by
        rw [ComponentData.numArcs, hw]
        refine congrArg Finset.card (Finset.ext fun i => ?_)
        simp only [← hp, Finset.mem_filter, mem_walls, Finset.mem_univ, true_and, pieceOf,
          Subtype.ext_iff, and_comm]
      omega
    have hGsum : ((G.filter P).map (·.degree)).sum = (p.numArcs : ℤ) := by
      have key : ((G.filter P).map (·.degree)).sum = (((idComponents
          (stateSmoothing hW B')).filter fun q =>
          q.boundary.image (fun a => pieceOf hW (B := B) (liftTarget a)) ⊆
            {pieceOf hW a₀}).map fun q => q.degree + (q.numArcs : ℤ)).sum := by
        have h' := congrArg (fun s => (((s.filter fun z => z.boundary ⊆ ({pieceOf hW a₀} :
          Finset (UnionPiece hW B B'))).map (·.degree)).sum)) hG
        simp only [Multiset.filter_map, Multiset.map_map, Function.comp_def, map_boundary,
          map_degree] at h' ⊢
        convert h' using 4
        congr!
      rw [key, idComponents, Multiset.filter_add, Multiset.map_add, Multiset.sum_add,
        Multiset.filter_map, Multiset.map_map, Multiset.filter_map, Multiset.map_map,
        ← Finset.filter_val, ← Finset.filter_val, Finset.filter_filter]
      show ∑ u ∈ _, ((cylinder u).degree + ((cylinder u).numArcs : ℤ)) +
        ∑ i ∈ _, ((curtain (S := stateSmoothing hW B') i).degree +
            ((curtain (S := stateSmoothing hW B') i).numArcs : ℤ)) = _
      rw [Finset.sum_eq_zero fun u _ => by rw [numArcs_cylinder]; rfl, zero_add,
        Finset.sum_congr rfl fun i hi => show _ = (1 : ℤ) by
          rw [numArcs_curtain (Finset.mem_filter.1 hi).2.1]
          rfl, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj, ← hcard]
      refine congrArg Finset.card (Finset.ext fun i => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, curtain,
        Finset.image_insert, Finset.image_singleton, Finset.insert_subset_iff,
        Finset.singleton_subset_iff, Finset.mem_singleton]
      exact and_congr Iff.rfl ⟨fun h' => h'.1, fun h' => ⟨h', (hcurve i).trans h'⟩⟩
    have hOsum : ((O.filter P).map (·.degree)).sum =
        Sum.elim (fun C => -(({x ∈ B' \ B | inl (x, 0) ∈ C}).card : ℤ)) (fun _ => 0)
          (atomPiece hW B B' a₀) := by
      have hone : -(((({c} : Finset (Fin W.numCrossings)).filter fun x =>
          inl (W.sweepClass B B' {inl (x, 0)}) = atomPiece hW B B' a₀).card : ℤ)) =
          ((((F (e c)).components.map (ComponentData.map (outerLabel A (S :=
              stateSmoothing hW B') (U := stateSmoothing hW B')
            (e c)))).filter P).map (·.degree)).sum := by
        have hval : ∀ q ∈ (F (e c)).components,
            (P (q.map (outerLabel A (e c))) ↔
              inl (W.sweepClass B B' {inl (c, 0)}) = atomPiece hW B B' a₀) := fun q hq => by
          obtain ⟨v, hv, hvc⟩ := image_saddleNode_outer hW hA hE hE' hcmem hF hq
          simp only [P, hv, Finset.singleton_subset_iff, Finset.mem_singleton, pieceOf,
            Subtype.ext_iff, hvc rfl]
        rw [Finset.filter_singleton, Multiset.filter_map, Multiset.map_map]
        by_cases hP : inl (W.sweepClass B B' {inl (c, 0)}) = atomPiece hW B B' a₀
        · rw [if_pos hP, (Multiset.filter_eq_self (p := P ∘ _)).2 fun q hq => (hval q hq).2 hP]
          exact hF.sum_degree.symm
        · rw [if_neg hP, (Multiset.filter_eq_nil (p := P ∘ _)).2 fun q hq => mt (hval q hq).1 hP]
          rfl
      rw [card_changed_on_piece hW (B' \ B) ⟨a₀, rfl⟩, hc, hone]
      simp only [O, Multiset.filter_bind, Multiset.map_bind, Multiset.sum_bind]
      show ∑ y : Fin N, _ = _
      refine Finset.sum_eq_single (e c) (fun y _ hy => Multiset.sum_eq_zero fun d hd => ?_)
        (fun h' => absurd (Finset.mem_univ _) h')
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hd
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_filter.1 hz).1
      exact hF.degree_eq_zero y hy q hq
    have hzero : ∀ Z : Multiset _, (∀ z ∈ Z, z.degree = 0) →
        ((Z.filter P).map (·.degree)).sum = 0 := fun Z hZ => Multiset.sum_eq_zero fun d hd => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hd
      exact hZ z (Multiset.mem_filter.1 hz).1
    rw [Multiset.filter_map, Multiset.map_map]
    show _ = ((X.filter P).map (·.degree)).sum
    rw [hsplit, Multiset.filter_add, Multiset.filter_add, Multiset.filter_add, Multiset.map_add,
      Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add, Multiset.sum_add,
      hGsum, hzero H fun z hz => (hH z hz).1, hOsum, hzero _ fun z hz => (hJconst z hz).1]
    show p.degree + (p.numArcs : ℤ) = _
    rw [← hp]
    ring
  refine Cobordism.ext ?_
  rw [comp_fillCobordism_components]
  show _ = (amalgamate X).map _
  rw [amalgamate_eq_comap_map (saddleNode hW hA hE hE') fun a a' e' =>
      gluedTogether_of_saddleNode_eq hW hA hE hE' h e',
    ← amalgamate_pointPieces_add hcover, add_comm (pointPieces (UnionPiece hW B B')),
    amalgamate_singletons_add (fun v => ?_) fun z hz => ?_, bendCobordism_components,
    Multiset.map_map, pointPieces, Multiset.map_map, Multiset.map_map]
  · show (sweepComponents hW B B').map _ = _
    rw [sweepComponents, Multiset.map_map]
    conv_rhs => rw [show (Finset.univ : Finset (UnionPiece hW B B')) =
      (Finset.univ.image (atomPiece hW B B')).attach from rfl, Finset.attach_val]
    refine (Multiset.attach_map_val' _ _).symm.trans (Multiset.map_congr rfl ?_)
    rintro ⟨v, hv⟩ -
    obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.1 hv
    have hp := (mem_sweepComponents hW (B := B) (B' := B')).2 ⟨a₀, rfl⟩
    have hs := (stateSaddle hW h).isSurface _ hp
    refine ComponentData.ext (Finset.ext fun z => ?_) ?_ ?_
    · simp only [Function.comp_apply, mem_comap_boundary, Finset.mem_singleton, hcap,
        hs.mem_closeUp, Finset.mem_filter, Finset.mem_univ, true_and, pieceOf, Subtype.ext_iff]
    · simp only [Function.comp_apply, comap_degree, zero_add]
      rw [hsum hs]
      congr!
    · simp only [Function.comp_apply, comap_dots, zero_add]
      refine (Multiset.sum_eq_zero fun d hd => ?_).symm
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hd
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_filter.1 hz).1
      exact hdots w hw
  · rw [pointPieces, Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def]
    simp [Finset.filter_eq]
  · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    exact hconst w hw

end Canon.BarNatan
