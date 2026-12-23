/-
The outer chain of an end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.QuadMates
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.SideWalk

/-!
# The outer chain of an end ball

From each side of a quad at the frontier of an end ball the mate across the boundary is the side
of another such quad, with no mark between, or an old lake, with a mark. The boundary of the ball
is one circle and meets the lakes in three flags at most, so the quads make one chain.

## Main results

* `PatternedComplex.Pattern.IsEndBall.exists_endChain`: the quads are an outer chain, open exactly
  when the ball has two ends in lakes at least.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}

namespace IsEndBall

variable (h : P.IsEndBall s K b U) (hG : C.IsGoodStage) (hs : P.IsCoorientation s)
include h hG hs

/-- The dart of a rising side of a quad, at the tail or at the head of its edge. -/
private noncomputable def sideDart (z : {e // P.IsExit K U e} × Bool) :
    Fin ((C.cut P).unglue h.isUngluable_frontierRegions).size :=
  cutEquiv P (.seg (if z.2 then ⟨C.flip (C.rot (C.next z.1.1)), Fin.last _⟩ else ⟨C.rot z.1.1, 0⟩))

/-- The flag of the frontier at a rising side of a quad. -/
private def sideFlag (z : {e // P.IsExit K U e} × Bool) : Point P.count :=
  if z.2 then P.arc ⟨C.rot z.1.1, ⟨0, h.count_rot_pos z.1.2.1⟩⟩
  else ⟨C.rot z.1.1, ⟨0, h.count_rot_pos z.1.2.1⟩⟩

omit hG hs in
/-- A side is named by its dart. -/
private theorem sideDart_injective : Function.Injective h.sideDart := by
  rintro ⟨⟨e, he⟩, c⟩ ⟨⟨e', he'⟩, c'⟩ hee
  have e₁ := CutDart.seg.inj ((cutEquiv P).injective hee)
  have n₁ := h.count_rot_pos (h.isEndLakes.next_mem e he.1)
  have n₂ := h.count_rot_pos (h.isEndLakes.next_mem e' he'.1)
  cases c <;> cases c' <;> simp only [Bool.false_eq_true, ↓reduceIte] at e₁
  · obtain rfl : e = e' := C.rot.injective (congrArg Sigma.fst e₁)
    rfl
  · have := congrArg (fun x : Place P.count => (x.2 : ℕ)) e₁
    simp only [Fin.val_last, Fin.val_zero, P.count_flip] at this
    omega
  · have := congrArg (fun x : Place P.count => (x.2 : ℕ)) e₁
    simp only [Fin.val_last, Fin.val_zero, P.count_flip] at this
    omega
  · obtain rfl : e = e' := C.next.injective (C.rot.injective (C.flip.injective
      (congrArg Sigma.fst e₁)))
    rfl

omit hG in
/-- A side is named by its flag. -/
private theorem sideFlag_injective : Function.Injective h.sideFlag := by
  rintro ⟨⟨e, he⟩, c⟩ ⟨⟨e', he'⟩, c'⟩ hee
  have hsg := congrArg s hee
  obtain rfl : c = c' := by
    cases c <;> cases c' <;> simp [sideFlag, hs.arc,
      h.isEndLakes.sign_eq e he.1, h.isEndLakes.sign_eq e' he'.1] at hsg ⊢
  obtain rfl : e = e' := by
    cases c
    · exact C.rot.injective (congrArg Sigma.fst hee)
    · exact C.rot.injective (congrArg Sigma.fst (P.arc.injective hee))
  rfl

omit hG hs in
/-- The flags of the sides are on the frontier. -/
private theorem isFrontier_sideFlag (z : {e // P.IsExit K U e} × Bool) :
    P.IsFrontier U (h.sideFlag z) := by
  obtain ⟨⟨e, he⟩, _ | _⟩ := z
  · exact he.2.2.2
  · refine ⟨(h.arc _).2 he.2.2.2.1, fun hU => he.2.2.2.2 ?_⟩
    simp only [sideFlag, ↓reduceIte] at hU
    rwa [← P.arc_gluePoint, h.arc] at hU

/-- **Across a side is another one, or a lake at a mark.** -/
private theorem mate_side (z : {e // P.IsExit K U e} × Bool) :
    (∃ z', z'.2 = !z.2 ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate (h.sideDart z) =
        h.sideDart z' ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).mark (h.sideDart z) = false ∧
      Relation.EqvGen (fun x y => U x ∧ U y ∧ (y = P.flipPoint x ∨ y = P.gluePoint x))
        (h.sideFlag z) (h.sideFlag z')) ∨
    ∃ q : Point P.count, C.kind q.1 = .lake ∧ U q ∧ P.IsRim U q ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate (h.sideDart z) =
        cutEquiv P (.seg (if s q = b then ⟨q.1, 0⟩ else q.place)) ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).mark (h.sideDart z) = true := by
  obtain ⟨⟨e, he⟩, _ | _⟩ := z
  · rcases h.exists_mate_tail hG hs he (h.count_rot_pos he.1) with ⟨e', he', a, h₁, h₂, h₃⟩ | hq
    exacts [Or.inl ⟨(⟨e', he'⟩, true), rfl, h₁, h₂, h₃⟩, Or.inr hq]
  · rcases h.exists_mate_head hG hs he (h.count_rot_pos he.1) with ⟨e', he', a, h₁, h₂, h₃⟩ | hq
    exacts [Or.inl ⟨(⟨e', he'⟩, false), rfl, h₁, h₂, h₃⟩, Or.inr hq]

omit hG hs in
/-- In the cut complex the sides are glued. -/
private theorem cutKind_sideDart (z : {e // P.IsExit K U e} × Bool) :
    (C.cut P).kind (h.sideDart z) = .glued := by
  obtain ⟨⟨e, he⟩, _ | _⟩ := z <;> refine (cut_kind P _).trans ?_
  · show C.kind (C.rot e) = _
    rw [kind_rot]
    exact he.2.1
  · show C.kind (C.flip (C.rot (C.next e))) = _
    rw [← (h.arc_endPoint_spec he.1 (h.count_rot_pos he.1)).1, P.kind_arc]
    show C.kind (C.rot e) = _
    rw [kind_rot]
    exact he.2.1

omit hG hs in
/-- The rim of a quad from the edge at the lake, by its sides. -/
private theorem next_quad (e : {e // P.IsExit K U e}) :
    ((C.cut P).unglue h.isUngluable_frontierRegions).next (cutEquiv P (.seg ⟨C.flip e.1, 0⟩)) =
        h.sideDart (e, false) ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).next (h.sideDart (e, false)) =
        cutEquiv P (.along ⟨C.rot e.1, ⟨0, h.count_rot_pos e.2.1⟩⟩) ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).next
          (cutEquiv P (.along ⟨C.rot e.1, ⟨0, h.count_rot_pos e.2.1⟩⟩)) = h.sideDart (e, true) ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).next (h.sideDart (e, true)) =
        cutEquiv P (.seg ⟨C.flip e.1, 0⟩) := by
  obtain ⟨e, he⟩ := e
  obtain ⟨q₁, q₂, q₃, q₄⟩ := h.cutNext_quad he.1 (h.count_rot_pos he.1)
  have hn : ∀ u, ((C.cut P).unglue h.isUngluable_frontierRegions).next (cutEquiv P u) =
      cutEquiv P (P.cutNext u) := fun u => cut_next P u
  have hd : h.sideDart (⟨e, he⟩, true) =
      cutEquiv P (.seg (P.arc ⟨C.rot e, ⟨0, h.count_rot_pos he.1⟩⟩).place) := by
    obtain ⟨h₁, h₂⟩ := h.arc_endPoint_spec he.1 (h.count_rot_pos he.1)
    exact congrArg _ (congrArg CutDart.seg (Place.ext_val h₁.symm
      (by simpa [Point.place, -next_apply] using h₂.symm)))
  exact ⟨(hn _).trans (congrArg _ q₁), (hn _).trans (congrArg _ q₂),
    ((hn _).trans (congrArg _ q₃)).trans hd.symm,
    (congrArg _ hd).trans ((hn _).trans (congrArg _ q₄))⟩

/-- The complex with the quads at the frontier unglued. -/
private noncomputable abbrev quadComplex : PatternedComplex :=
  (C.cut P).unglue h.isUngluable_frontierRegions

/-- The dart of a quad at its end lake. -/
private noncomputable def quadDart (e : {e // P.IsExit K U e}) :
    Fin h.quadComplex.size :=
  cutEquiv P (.seg ⟨C.flip e.1, 0⟩)

omit hG hs in
/-- The four darts round a quad from the one at its end lake. -/
private theorem next_quadDart (e : {e // P.IsExit K U e}) :
    h.quadComplex.next (h.quadDart e) = h.sideDart (e, false) ∧
      h.quadComplex.next (h.quadComplex.next (h.quadDart e)) =
        cutEquiv P (.along ⟨C.rot e.1, ⟨0, h.count_rot_pos e.2.1⟩⟩) ∧
      h.quadComplex.next (h.quadComplex.next (h.quadComplex.next (h.quadDart e))) =
        h.sideDart (e, true) ∧
      h.quadComplex.next (h.quadComplex.next (h.quadComplex.next
        (h.quadComplex.next (h.quadDart e)))) = h.quadDart e := by
  obtain ⟨n₁, n₂, n₃, n₄⟩ := h.next_quad e
  have e₂ := (congrArg h.quadComplex.next n₁).trans n₂
  have e₃ := (congrArg h.quadComplex.next e₂).trans n₃
  exact ⟨n₁, e₂, e₃, (congrArg h.quadComplex.next e₃).trans n₄⟩

omit hG hs in
/-- No dart is on two quads. -/
private theorem nodup_quads {l : List {e // P.IsExit K U e}} (hnd : l.Nodup) :
    ((l.map h.quadDart).flatMap fun o =>
      [o, h.quadComplex.next o, h.quadComplex.next (h.quadComplex.next o),
        h.quadComplex.next (h.quadComplex.next (h.quadComplex.next o))]).Nodup := by
  let o := h.quadDart
  have hrim := h.next_quadDart
  rw [List.flatMap_map, List.nodup_flatMap]
  have ho : ∀ e z, o e ≠ h.sideDart z := fun e z e' => by
    obtain ⟨e'', c⟩ := z
    cases c <;>
      have := congrArg (fun x : Place P.count => P.count x.1)
        (CutDart.seg.inj ((cutEquiv P).injective e'))
    · simp [P.count_flip, h.count_eq_zero e.2.1] at this
      have := h.count_rot_pos e''.2.1
      omega
    · simp [P.count_flip, h.count_eq_zero e.2.1] at this
      have := h.count_rot_pos (h.isEndLakes.next_mem _ e''.2.1)
      simp only [next_apply] at this
      omega
  have hoa : ∀ e p, o e ≠ cutEquiv P (.along p) := fun e p e' => by
    cases (cutEquiv P).injective e'
  have hda : ∀ z p, h.sideDart z ≠ cutEquiv P (.along p) := fun z p e' => by
    cases (cutEquiv P).injective e'
  have hdd := h.sideDart_injective
  refine ⟨fun e _ => ?_, ?_⟩
  · obtain ⟨n₁, n₂, n₃, -⟩ := hrim e
    rw [n₃, n₂, n₁]
    refine List.nodup_cons.2 ⟨fun hm => ?_, List.nodup_cons.2 ⟨fun hm => ?_,
      List.nodup_cons.2 ⟨fun hm => ?_, List.nodup_singleton _⟩⟩⟩
    · rcases List.mem_cons.1 hm with e' | hm
      · exact ho _ _ e'
      rcases List.mem_cons.1 hm with e' | hm
      exacts [hoa _ _ e', ho _ _ (List.mem_singleton.1 hm)]
    · rcases List.mem_cons.1 hm with e' | hm
      exacts [hda _ _ e',
        Bool.false_ne_true (congrArg Prod.snd (hdd (List.mem_singleton.1 hm)))]
    · exact hda _ _ (List.mem_singleton.1 hm).symm
  · refine List.pairwise_iff_forall_sublist.2 fun {v w} hvw => ?_
    have hne : v ≠ w := by simpa using hnd.sublist hvw
    have key : ∀ u d, d ∈ [o u, h.quadComplex.next (o u),
        h.quadComplex.next (h.quadComplex.next (o u)),
        h.quadComplex.next (h.quadComplex.next (h.quadComplex.next (o u)))] →
          d = o u ∨ d = h.sideDart (u, false) ∨
          d = cutEquiv P (.along ⟨C.rot u.1, ⟨0, h.count_rot_pos u.2.1⟩⟩) ∨
          d = h.sideDart (u, true) := fun u d hd => by
      obtain ⟨n₁, n₂, n₃, -⟩ := hrim u
      rw [n₃, n₂, n₁] at hd
      rcases List.mem_cons.1 hd with e | hd
      · exact Or.inl e
      rcases List.mem_cons.1 hd with e | hd
      · exact Or.inr (Or.inl e)
      rcases List.mem_cons.1 hd with e | hd
      exacts [Or.inr (Or.inr (Or.inl e)), Or.inr (Or.inr (Or.inr (List.mem_singleton.1 hd)))]
    intro d hd hd'
    replace hd := key v d hd
    replace hd' := key w d hd'
    rcases hd with hd | hd | hd | hd <;> rcases hd' with hd' | hd' | hd' | hd' <;>
      have e := hd.symm.trans hd'
    · exact hne (Subtype.ext (C.flip.injective (congrArg Sigma.fst
        (CutDart.seg.inj ((cutEquiv P).injective e)))))
    · exact ho _ _ e
    · exact hoa _ _ e
    · exact ho _ _ e
    · exact ho _ _ e.symm
    · exact hne (congrArg Prod.fst (hdd e))
    · exact hda _ _ e
    · exact hne (congrArg Prod.fst (hdd e))
    · exact hoa _ _ e.symm
    · exact hda _ _ e.symm
    · exact hne (Subtype.ext (C.rot.injective (congrArg Sigma.fst
        (CutDart.along.inj ((cutEquiv P).injective e)))))
    · exact hda _ _ e.symm
    · exact ho _ _ e.symm
    · exact hne (congrArg Prod.fst (hdd e))
    · exact hda _ _ e
    · exact hne (congrArg Prod.fst (hdd e))

omit hG hs in
/-- The edges of a quad at the end lake and at the lower copy are marked. -/
private theorem mark_quadDart (e : {e // P.IsExit K U e}) :
    h.quadComplex.mark (h.quadDart e) = true ∧
      h.quadComplex.mark (h.quadComplex.next (h.quadComplex.next (h.quadDart e))) = true := by
  rw [(h.next_quadDart e).2.1]
  obtain ⟨e, he⟩ := e
  have hm : ∀ u, P.IsEndQuadDart K U u → P.cutKind (P.cutFlip u) = .lake →
      h.quadComplex.mark (cutEquiv P u) = true := fun u hu hk => by
    refine (mark_unglue _ _).2 (Or.inr ⟨_, (C.cut P).flip (cutEquiv P u), Setoid.refl' _ _,
      circleSetoid_left _ _ _, mem_frontierRegions.2 (Or.inl hu), fun hW => ?_,
      by rw [cut_flip, cut_kind]; exact hk⟩)
    have := h.isUngluable_frontierRegions.kind _ hW
    rw [cut_flip, cut_kind, hk] at this
    simp at this
  refine ⟨hm _ ⟨e, he, h.count_rot_pos he.1, Or.inl rfl⟩ ?_,
    hm _ ⟨e, he, h.count_rot_pos he.1, Or.inr (Or.inr (Or.inl rfl))⟩ rfl⟩
  show C.kind (C.flip (C.flip e)) = _
  rw [C.flip_flip]
  exact (h.isEndLakes.isEndLake e he.1).kind_eq

open scoped Classical in
/-- The sides of the quads are joined in pairs across, save those at a lake. -/
private theorem exists_sideMate :
    ∃ β : Perm ({e : Fin C.size // P.IsExit K U e} × Bool), (∀ z, β (β z) = z) ∧
      (∀ z, β z ≠ z → (β z).2 = !z.2 ∧
        ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate (h.sideDart z) =
          h.sideDart (β z) ∧
        ((C.cut P).unglue h.isUngluable_frontierRegions).mark (h.sideDart z) = false ∧
        Relation.EqvGen (fun x y => U x ∧ U y ∧ (y = P.flipPoint x ∨ y = P.gluePoint x))
          (h.sideFlag z) (h.sideFlag (β z))) ∧
      ∀ z, β z = z → ∃ r, C.kind r.1 = .lake ∧ U r ∧ P.IsRim U r ∧
        ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate (h.sideDart z) =
          cutEquiv P (.seg (if s r = b then ⟨r.1, 0⟩ else r.place)) ∧
        ((C.cut P).unglue h.isUngluable_frontierRegions).mark (h.sideDart z) = true := by
  set X := (C.cut P).unglue h.isUngluable_frontierRegions
  set Sd := {e : Fin C.size // P.IsExit K U e} × Bool
  let f : Sd → Sd := fun z =>
    if hz : ∃ z', X.boundaryMate (h.sideDart z) = h.sideDart z' then hz.choose else z
  have hfs : ∀ z z', X.boundaryMate (h.sideDart z) = h.sideDart z' → f z = z' := fun z z' e => by
    have hz : ∃ z', X.boundaryMate (h.sideDart z) = h.sideDart z' := ⟨z', e⟩
    exact (dif_pos hz).trans (h.sideDart_injective (hz.choose_spec.symm.trans e))
  have hff : Function.Involutive f := fun z => by
    by_cases hz : ∃ z', X.boundaryMate (h.sideDart z) = h.sideDart z'
    · obtain ⟨z', e⟩ := hz
      rw [hfs z z' e]
      exact hfs z' z (by rw [← e, boundaryMate_boundaryMate])
    · have e : f z = z := dif_neg hz
      rw [e, e]
  set β : Perm Sd := hff.toPerm f
  have hnext : ∀ z, β z ≠ z → (β z).2 = !z.2 ∧
      X.boundaryMate (h.sideDart z) = h.sideDart (β z) ∧ X.mark (h.sideDart z) = false ∧
      Relation.EqvGen (fun x y => U x ∧ U y ∧ (y = P.flipPoint x ∨ y = P.gluePoint x))
        (h.sideFlag z) (h.sideFlag (β z)) := fun z hz => by
    rcases h.mate_side hG hs z with ⟨z', h₁, h₂, h₃, h₄⟩ | ⟨r, hk, -, -, hm, hmark⟩
    · rw [show β z = z' from hfs z z' h₂]
      exact ⟨h₁, h₂, h₃, h₄⟩
    · by_cases hz' : ∃ z', X.boundaryMate (h.sideDart z) = h.sideDart z'
      · obtain ⟨z', hzz⟩ := hz'
        rw [hzz] at hm
        have hg := h.cutKind_sideDart z'
        rw [show (h.sideDart z' : Fin (C.cut P).size) = _ from hm, cut_kind] at hg
        by_cases hr : s r = b <;> simp [cutKind, hr, hk, Point.place] at hg
      · exact absurd (dif_neg hz' : β z = z) hz
  have hend : ∀ z, β z = z → ∃ r, C.kind r.1 = .lake ∧ U r ∧ P.IsRim U r ∧
      X.boundaryMate (h.sideDart z) = cutEquiv P (.seg (if s r = b then ⟨r.1, 0⟩ else r.place)) ∧
      X.mark (h.sideDart z) = true := fun z hz => by
    rcases h.mate_side hG hs z with ⟨z', h₁, h₂, -, -⟩ | hr
    · rw [show β z = z' from hfs z z' h₂] at hz
      rw [hz] at h₁
      revert h₁
      cases z.2 <;> simp
    · exact hr
  exact ⟨β, hff, hnext, hend⟩

omit hG in
/-- A class of sides without a free one has the whole boundary of the ball. -/
private theorem exists_side_of_boundary {β : Perm ({e : Fin C.size // P.IsExit K U e} × Bool)}
    (hjoin : ∀ z, β z ≠ z →
      Relation.EqvGen (fun x y => U x ∧ U y ∧ (y = P.flipPoint x ∨ y = P.gluePoint x))
        (h.sideFlag z) (h.sideFlag (β z)))
    {z : {e : Fin C.size // P.IsExit K U e} × Bool}
    (hz : ∀ w, circleSetoid (otherSide _) β z w → β w ≠ w) {p : Point P.count} (hp : U p)
    (hp' : ¬ U (P.gluePoint p) ∨ P.gluePoint p = p) :
    ∃ w, circleSetoid (otherSide _) β z w ∧ p = h.sideFlag w :=
  boundary_subset_of_closed h.arc h.flip h.connected h.openEuler_eq
    (S := fun p => ∃ w, circleSetoid (otherSide _) β z w ∧ p = h.sideFlag w)
    (fun p ⟨w, _, e⟩ =>
      e ▸ ⟨(h.isFrontier_sideFlag w).1, Or.inl (h.isFrontier_sideFlag w).2⟩)
    (fun p ⟨w, hw, e⟩ => ⟨otherSide _ w, Setoid.trans' _ hw (circleSetoid_left _ _ _), by
      subst e
      obtain ⟨e', _ | _⟩ := w
      exacts [rfl, P.arc_arc _]⟩)
    (fun p ⟨w, hw, e⟩ => ⟨h.sideFlag (β w), ⟨β w,
      Setoid.trans' _ hw (circleSetoid_right _ _ _), rfl⟩, fun e' => hz w hw
      (h.sideFlag_injective hs (e'.trans e)), e ▸ hjoin w (hz w hw)⟩)
    (p := h.sideFlag z) ⟨z, Setoid.refl' _ _, rfl⟩ hp hp'

omit hG hs in
/-- The quads in the order of a run of their sides are an outer chain. -/
private theorem isOuterChain_quads {β : Perm ({e : Fin C.size // P.IsExit K U e} × Bool)}
    (hnext : ∀ z, β z ≠ z →
      ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate (h.sideDart z) =
        h.sideDart (β z) ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).mark (h.sideDart z) = false)
    (hend : ∀ z, β z = z →
      ((C.cut P).unglue h.isUngluable_frontierRegions).mark (h.sideDart z) = true)
    {l : List {e : Fin C.size // P.IsExit K U e}} {closed : Bool} (hne : l ≠ []) (hnd : l.Nodup)
    (hsteps : ∀ p ∈ l.zip l.tail, β (p.1, true) = (p.2, false))
    (hends : ∀ v ∈ l.head?, ∀ w ∈ l.getLast?, if closed then β (w, true) = (v, false)
      else β (v, false) = (v, false) ∧ β (w, true) = (w, true)) :
    ((C.cut P).unglue h.isUngluable_frontierRegions).IsOuterChain (l.map h.quadDart) closed := by
  set X := (C.cut P).unglue h.isUngluable_frontierRegions
  let o := h.quadDart
  have hrim := h.next_quadDart
  have hkind : ∀ e, X.kind (o e) = .lake := fun e => kind_unglue_of_mem _
    (mem_frontierRegions.2 (Or.inl ⟨_, e.2, h.count_rot_pos e.2.1, Or.inl rfl⟩))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun hnil => hne (List.map_eq_nil_iff.1 hnil)
  · exact h.nodup_quads hnd
  · intro o' ho'
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 ho'
    exact hkind e
  · intro o' ho'
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 ho'
    exact (hrim e).2.2.2
  · intro o' ho'
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 ho'
    exact h.mark_quadDart e
  · intro p hp
    rw [← List.map_tail, List.zip_map] at hp
    obtain ⟨⟨v, w⟩, hvw, rfl⟩ := List.mem_map.1 hp
    simp only [Prod.map_fst, Prod.map_snd]
    rw [(hrim v).2.2.1, (hrim w).1]
    have he := hsteps _ hvw
    obtain ⟨h₂, h₃⟩ := hnext (v, true)
      (he ▸ fun e => Bool.false_ne_true (congrArg Prod.snd e))
    rw [he] at h₂
    exact ⟨by rw [← h₂, mark_boundaryMate]; exact h₃, h₂⟩
  · intro a ha z hz
    rw [List.head?_map] at ha
    rw [List.getLast?_map] at hz
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hz
    rw [(hrim w).2.2.1, (hrim v).1]
    have := hends v hv w hw
    cases closed
    · exact ⟨hend _ this.1, hend _ this.2⟩
    · obtain ⟨h₂, h₃⟩ := hnext (w, true)
        (this ▸ fun e => Bool.false_ne_true (congrArg Prod.snd e))
      rw [this] at h₂
      exact ⟨by rw [← h₂, mark_boundaryMate]; exact h₃, h₂⟩

open scoped Classical in
/-- **The quads at the frontier of an end ball make one outer chain**, closed unless the ball has
ends in lakes. -/
theorem exists_endChain :
    ∃ (out : List (Fin (C.cut P).size)) (closed : Bool),
      ((C.cut P).unglue h.isUngluable_frontierRegions).IsOuterChain out closed ∧
      (∀ o, o ∈ out ↔ ∃ e, P.IsExit K U e ∧ o = cutEquiv P (.seg ⟨C.flip e, 0⟩)) ∧
      (closed = false ↔ 2 ≤ P.lakeEnds U) := by
  obtain ⟨q, hq⟩ := h.exists_frontier
  have : Nonempty {e : Fin C.size // P.IsExit K U e} := by
    rcases Bool.eq_false_or_eq_true (s q == b) with hb | hb
    · obtain ⟨e, he, -⟩ := h.isExit_of_isFrontier hs hq (by simpa using hb)
      exact ⟨⟨e, he⟩⟩
    · obtain ⟨e, he, -⟩ := h.isExit_of_isFrontier hs (p := P.arc q)
        ⟨(h.arc _).2 hq.1, fun hU => hq.2 (by rwa [← P.arc_gluePoint, h.arc] at hU)⟩ (by
          rw [hs.arc]
          revert hb
          cases s q <;> cases b <;> simp)
      exact ⟨⟨e, he⟩⟩
  obtain ⟨β, hff, hnext, hend⟩ := h.exists_sideMate hG hs
  choose r hr₁ hr₂ hr₃ hr₄ hr₅ using hend
  let F : {z // β z = z} → {p // U p ∧ C.kind p.1 = .lake ∧ P.IsRim U p} := fun z =>
    ⟨r z.1 z.2, hr₂ _ _, hr₁ _ _, hr₃ _ _⟩
  have hF : Function.Injective F := fun z z' e => by
    refine Subtype.ext (h.sideDart_injective (Equiv.injective
      ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate ?_))
    rw [hr₄ _ z.2, hr₄ _ z'.2, show r z.1 z.2 = r z'.1 z'.2 from congrArg Subtype.val e]
  have hle : Nat.card {z // β z = z} ≤ P.lakeEnds U := Nat.card_le_card_of_injective F hF
  have hjoin := fun z hz => (hnext z hz).2.2.2
  obtain ⟨l, closed, hnd, hmem, hsteps, hends, hclosed⟩ := exists_sideRun β hff
    (fun z hz => (hnext z hz).1)
    (hle.trans ((Nat.le_add_right _ _).trans h.crossings_le))
    fun z hz w => by
      obtain ⟨w', hw', e⟩ := h.exists_side_of_boundary hs hjoin hz
        (h.isFrontier_sideFlag w).1 (Or.inl (h.isFrontier_sideFlag w).2)
      exact h.sideFlag_injective hs e ▸ hw'
  have hne : l ≠ [] := fun e => List.not_mem_nil (e ▸ hmem (Classical.arbitrary _))
  have hchain := h.isOuterChain_quads (fun z hz => ⟨(hnext z hz).2.1, (hnext z hz).2.2.1⟩)
    hr₅ hne hnd hsteps hends
  refine ⟨l.map h.quadDart, closed, hchain, fun o' => ?_,
    hclosed.trans ⟨fun h₂ => h₂.trans hle, ?_⟩⟩
  · constructor
    · intro ho'
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 ho'
      exact ⟨e.1, e.2, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact List.mem_map.2 ⟨⟨e, he⟩, hmem _, rfl⟩
  · intro h₂
    by_contra hn
    have hfree : ∀ z, β z ≠ z := by
      intro z hz
      exact hn (two_le_card_freeSides β hff hz)
    have : IsEmpty {p // U p ∧ C.kind p.1 = .lake ∧ P.IsRim U p} := ⟨fun ⟨p, hp, hk, _⟩ => by
      obtain ⟨w, -, rfl⟩ := h.exists_side_of_boundary hs hjoin (z := Classical.arbitrary _)
        (fun w _ => hfree w) hp (Or.inr (P.gluePoint_eq_self (by rw [hk]; decide)))
      rw [(h.isFrontier_sideFlag w).kind_eq] at hk
      simp at hk⟩
    have hzero : P.lakeEnds U = 0 := Nat.card_of_isEmpty
    omega

end IsEndBall

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

