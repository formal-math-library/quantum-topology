/-
The directions of the circles of a generator of the Khovanov complex of an annular diagram.
-/
import Canon.Lemmas.StandardForms.AnnularFiltration.Turning
import Canon.StandardForms.AnnularFiltration

/-!
# Directed circles of a generator

The labels of a generator direct all circles of its state, once the region of the point `O` is known
in every connected piece of the diagram.

* `StandardForms.AnnularFiltration.existsUnique_directions`: for given regions of `O` the directions
  exist and are unique.
* `StandardForms.AnnularFiltration.IsLabelOrientation.apply_otherSide`, `apply_smooth` and
  `apply_gamma`: the directions at the arcs, at the crossings and at the last meeting with the arc.
* `StandardForms.AnnularFiltration.eq_of_isLabelOrientation`: they are unique when the arc meets
  every piece.
* `StandardForms.AnnularFiltration.intersectionNumber_eq_kDegree`: their intersection number with
  the arc is the annular grading.
-/

namespace StandardForms.AnnularFiltration

open Diagram KhovanovB

variable {A : AnnularPD}

/-- A property that passes to the sides of the same region and to the other side of an arc passes to
the whole piece. -/
theorem of_samePiece {D : PD} {P : D.Side → Prop} (hface : ∀ a b, D.SameFace a b → P a → P b)
    (hother : ∀ a, P a → P (D.otherSide a)) {a b : D.Side} (h : D.SamePiece a b) (ha : P a) :
    P b := by
  have hrot : ∀ d : D.Dart, P (.inl d) → P (.inl (D.rot d)) := fun d hd =>
    hface _ _ (D.sameFace_edge_rot d) (hother _ hd)
  have hcross : ∀ (c : D.Crossing) (i j : ZMod 4), P (.inl (c, i)) → P (.inl (c, j)) := by
    intro c i j hi
    have key : ∀ n : ℕ, P (.inl (c, i + n)) := fun n => by
      induction n with
      | zero => simpa using hi
      | succ n ih =>
        rw [Nat.cast_succ, ← add_assoc]
        exact hrot _ ih
    have h := key (j - i).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h
  rcases a with ⟨c, i⟩ | ⟨l, v⟩ <;> rcases b with ⟨c', j⟩ | ⟨l', v'⟩
  · have h' : Relation.ReflTransGen D.Adj c c' := (D.mem_ball_iff _ _).1 h
    clear h
    suffices h : ∀ k, P (.inl (c', k)) from h j
    induction h' with
    | refl => exact fun k => hcross c i k ha
    | tail _ hs ih =>
      obtain ⟨m, rfl⟩ := hs
      exact fun k => hcross _ _ k (hother _ (ih m))
  · exact h.elim
  · exact h.elim
  · obtain rfl : l = l' := h
    rcases eq_or_ne v v' with rfl | hv
    · exact ha
    · rw [Bool.eq_not_of_ne hv.symm]
      exact hother _ ha

/-- The sides that face the point `O` can be chosen: in a piece that the arc meets they face the
region into which it passes at its last meeting with the piece. -/
theorem exists_facesInfinity (A : AnnularPD) : ∃ E, FacesInfinity A E := by
  have hpick : ∀ p, (∃ a, A.sidePiece a = p) → ∃ b, A.sidePiece b = p ∧
      ∀ i : Fin A.gamma.length, A.sidePiece (A.gamma.get i) = p →
        (∀ j, i < j → ¬ A.toPD.SamePiece (A.gamma.get i) (A.gamma.get j)) →
          A.toPD.otherSide (A.gamma.get i) = b := by
    rintro _ ⟨a, rfl⟩
    by_cases h : ∃ i, A.sidePiece (A.gamma.get i) = A.sidePiece a
    · obtain ⟨l, hl, hmax⟩ := (Finset.univ.filter fun i : Fin A.gamma.length =>
        A.sidePiece (A.gamma.get i) = A.sidePiece a).exists_max_image id
          (h.imp fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
      have hla := (Finset.mem_filter.1 hl).2
      refine ⟨_, (A.sidePiece_otherSide _).trans hla, fun i hi hlast => ?_⟩
      have hil : i = l := le_antisymm (hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩))
        (not_lt.1 fun hil => hlast l hil ((A.samePiece_iff _ _).2 (hi.trans hla.symm)))
      rw [hil]
    · exact ⟨a, rfl, fun i hi => absurd ⟨i, hi⟩ h⟩
  choose f hf hlast using hpick
  have hcongr : ∀ {a b}, A.sidePiece a = A.sidePiece b → f _ ⟨a, rfl⟩ = f _ ⟨b, rfl⟩ := by
    intro a b h
    simp only [h]
  have hS := A.toPD.equivalence_sameFace
  refine ⟨fun a => decide (A.toPD.SameFace (f _ ⟨a, rfl⟩) a), fun a => ⟨f _ ⟨a, rfl⟩, ?_, ?_⟩,
    fun a ha b hab => ?_, fun i hi => ?_⟩
  · rw [decide_eq_true_iff]
    rw [hcongr (hf _ ⟨a, rfl⟩)]
    exact hS.refl _
  · exact (A.samePiece_iff _ _).2 (hf _ ⟨a, rfl⟩).symm
  · rw [decide_eq_true_iff] at ha ⊢
    rw [← hcongr ((A.samePiece_iff _ _).1 hab)]
    exact ⟨hS.trans (hS.symm ha), hS.trans ha⟩
  · rw [decide_eq_true_iff]
    rw [hcongr (A.sidePiece_otherSide _), ← hlast _ ⟨_, rfl⟩ i rfl hi]
    exact hS.refl _

/-- **The labels direct the circles**: once the sides that face the point `O` are known, the label
of every circle of a generator, trivial or not, directs it, and in one way only. -/
theorem existsUnique_directions {E : A.toPD.Side → Bool} (hE : FacesInfinity A E)
    (x : EnhancedState A.toPD) : ∃! r : A.toPD.Side → Bool, ∀ C : A.toPD.Circle x.state,
      ∃ χ : A.toPD.Side → Bool, (∀ a b, A.toPD.SameFace a b → χ a = χ b) ∧
        (∀ a, χ (A.toPD.otherSide a) =
          if A.toPD.circleOf x.state (A.toPD.sideEdge a) = C then !χ a else χ a) ∧
        ∀ a, A.toPD.circleOf x.state (A.toPD.sideEdge a) = C →
          (∀ b, E b → A.toPD.SamePiece a b → χ b = true) ∧
            r a = if x.label C then !χ a else χ a := by
  have hχ : ∀ C : A.toPD.Circle x.state, ∃ χ : A.toPD.Side → Bool,
      (∀ a b, A.toPD.SameFace a b → χ a = χ b) ∧
      (∀ a, χ (A.toPD.otherSide a) =
        if A.toPD.circleOf x.state (A.toPD.sideEdge a) = C then !χ a else χ a) ∧
      ∀ a, A.toPD.circleOf x.state (A.toPD.sideEdge a) = C →
        ∀ b, E b = true → A.toPD.SamePiece a b → χ b = true := by
    intro C
    obtain ⟨g, hsame, hother, -⟩ := A.exists_side x.state C
    obtain ⟨c, hc⟩ : ∃ c, ∀ a, A.toPD.circleOf x.state (A.toPD.sideEdge a) = C →
        ∀ b, E b = true → A.toPD.SamePiece a b → g b = c := by
      by_cases h : ∃ a, A.toPD.circleOf x.state (A.toPD.sideEdge a) = C
      · obtain ⟨a₀, ha₀⟩ := h
        obtain ⟨b₀, hb₀, hp₀⟩ := hE.1 a₀
        refine ⟨g b₀, fun a ha b hb hp => (hsame _ _ ((hE.2.1 b₀ hb₀ b ?_).1 hb)).symm⟩
        rw [A.samePiece_iff] at hp₀ hp ⊢
        exact hp₀.symm.trans (((A.faceWalk x.state a).piece_of_circ a₀ a
          (ha₀.trans ha.symm)).trans hp)
      · exact ⟨0, fun a ha => absurd ⟨a, ha⟩ h⟩
    refine ⟨fun a => decide (g a = c), fun a b h => congrArg (decide <| · = c) (hsame a b h),
      fun a => ?_, fun a ha b hb hp => decide_eq_true (hc a ha b hb hp)⟩
    have key : ∀ x y : ZMod 2, decide (x + 1 = y) = !decide (x = y) := by decide
    simp only [hother]
    split_ifs
    · exact key _ _
    · rw [add_zero]
  choose χ hsame hother hout using hχ
  refine ⟨fun a => if x.label (A.toPD.circleOf x.state (A.toPD.sideEdge a)) then
      !χ (A.toPD.circleOf x.state (A.toPD.sideEdge a)) a
    else χ (A.toPD.circleOf x.state (A.toPD.sideEdge a)) a, fun C =>
      ⟨χ C, hsame C, hother C, fun a ha => ⟨hout C a ha, by subst ha; rfl⟩⟩, fun r hr => ?_⟩
  funext a
  obtain ⟨χ', hsame', hother', hout'⟩ := hr (A.toPD.circleOf x.state (A.toPD.sideEdge a))
  obtain ⟨b, hb, hab⟩ := hE.1 a
  rw [(hout' a rfl).2, of_samePiece
    (P := fun c => χ' c = χ (A.toPD.circleOf x.state (A.toPD.sideEdge a)) c)
    (fun c d h hc => (hsame' c d h).symm.trans (hc.trans (hsame _ c d h)))
    (fun c hc => by rw [hother', hother, hc])
    ((A.samePiece_iff _ _).2 ((A.samePiece_iff _ _).1 hab).symm)
    (((hout' a rfl).1 b hb hab).trans (hout _ a rfl b hb hab).symm)]

/-- The circles of every generator can be directed as its labels say. -/
theorem exists_isLabelOrientation (x : EnhancedState A.toPD) :
    ∃ r, IsLabelOrientation A x r := by
  obtain ⟨E, hE⟩ := exists_facesInfinity A
  obtain ⟨r, hr, -⟩ := existsUnique_directions hE x
  exact ⟨r, E, hE, hr⟩

/-- **The directions are unique when the arc meets every piece** of the diagram. -/
theorem eq_of_isLabelOrientation (hA : ∀ a, ∃ i, A.toPD.SamePiece a (A.gamma.get i))
    {x : EnhancedState A.toPD} {r r' : A.toPD.Side → Bool} (h : IsLabelOrientation A x r)
    (h' : IsLabelOrientation A x r') : r = r' := by
  obtain ⟨E, hE, hr⟩ := h
  obtain ⟨E', hE', hr'⟩ := h'
  suffices hEE : E = E' by
    subst hEE
    exact (existsUnique_directions hE x).unique hr hr'
  funext a
  obtain ⟨i, hi⟩ := hA a
  obtain ⟨l, hl, hmax⟩ := (Finset.univ.filter fun j : Fin A.gamma.length =>
    A.toPD.SamePiece a (A.gamma.get j)).exists_max_image id
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  have hla := (A.samePiece_iff _ _).1 (Finset.mem_filter.1 hl).2
  have hlast : ∀ j, l < j → ¬ A.toPD.SamePiece (A.gamma.get l) (A.gamma.get j) := fun j hj h =>
    absurd (hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ j,
      (A.samePiece_iff _ _).2 (hla.trans ((A.samePiece_iff _ _).1 h))⟩)) (not_le.2 hj)
  have hp : A.toPD.SamePiece (A.toPD.otherSide (A.gamma.get l)) a :=
    (A.samePiece_iff _ _).2 ((A.sidePiece_otherSide _).trans hla.symm)
  exact Bool.eq_iff_iff.2 ((hE.2.1 _ (hE.2.2 l hlast) a hp).trans
    (hE'.2.1 _ (hE'.2.2 l hlast) a hp).symm)

section

variable {x : EnhancedState A.toPD} {r : A.toPD.Side → Bool} (h : IsLabelOrientation A x r)
include h

/-- Of the two sides of an arc exactly one is on the right. -/
theorem IsLabelOrientation.apply_otherSide (a : A.toPD.Side) : r (A.toPD.otherSide a) = !r a := by
  obtain ⟨E, -, hr⟩ := h
  obtain ⟨χ, -, hother, hχ⟩ := hr (A.toPD.circleOf x.state (A.toPD.sideEdge a))
  have hc : A.toPD.circleOf x.state (A.toPD.sideEdge (A.toPD.otherSide a)) =
      A.toPD.circleOf x.state (A.toPD.sideEdge a) := by
    rcases a with d | p
    · exact A.toPD.dartCircle_edge x.state d
    · rfl
  rw [(hχ _ hc).2, (hχ a rfl).2, hother, if_pos rfl]
  split_ifs <;> rfl

/-- The direction continues through every smoothed crossing. -/
theorem IsLabelOrientation.apply_smooth (d : A.toPD.Dart) :
    r (.inl (A.toPD.smooth x.state d)) = !r (.inl d) := by
  obtain ⟨E, -, hr⟩ := h
  obtain ⟨χ, hsame, hother, hχ⟩ := hr (A.toPD.dartCircle x.state d)
  have hrot : ∀ e, A.toPD.dartCircle x.state e = A.toPD.dartCircle x.state d →
      χ (.inl (A.toPD.rot e)) = !χ (.inl e) := fun e he =>
    (hsame _ _ (A.toPD.sameFace_edge_rot e)).symm.trans ((hother (.inl e)).trans (if_pos he))
  have hs : χ (.inl (A.toPD.smooth x.state d)) = !χ (.inl d) := by
    rcases A.toPD.smooth_eq_rot_or x.state d with h | h
    · rw [h, hrot d rfl]
    · rw [← h, hrot _ (A.toPD.dartCircle_smooth x.state d), h, Bool.not_not]
  rw [(hχ (.inl _) (A.toPD.dartCircle_smooth x.state d)).2, (hχ (.inl d) rfl).2, hs]
  split_ifs <;> rfl

/-- At its last meeting with a circle the arc comes from the left if the label is `v₊` and from the
right if it is `v₋`. -/
theorem IsLabelOrientation.apply_gamma {i : Fin A.gamma.length}
    (hi : ∀ j, i < j → A.meetingCircle x.state j ≠ A.meetingCircle x.state i) :
    r (A.gamma.get i) = x.label (A.meetingCircle x.state i) := by
  obtain ⟨E, hE, hr⟩ := h
  obtain ⟨χ, hsame, hother, hχ⟩ := hr (A.meetingCircle x.state i)
  have h := outside_eq_odd A x.state _ hsame hother (fun j l hj hjl hl =>
    (hχ _ hj).1 _ (hE.2.2 l hl) ((A.samePiece_iff _ _).2
      (((A.samePiece_iff _ _).1 hjl).trans (A.sidePiece_otherSide _).symm))) (i := i) rfl
  rw [Finset.filter_false_of_mem, Finset.card_empty] at h
  · rw [(hχ _ rfl).2, h]
    cases x.label (A.meetingCircle x.state i) <;> rfl
  · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro _ ⟨j, hj, rfl⟩ hij
    exact hi j hij hj

end

/-- **The annular grading is the intersection number** of the arc with the directed circles, with
no shift: the signs at the meetings with one circle alternate and the last is fixed by the
label. -/
theorem intersectionNumber_eq_kDegree {x : EnhancedState A.toPD} {r : A.toPD.Side → Bool}
    (hr : IsLabelOrientation A x r) : intersectionNumber A r = kDegree A x := by
  obtain ⟨E, ⟨-, -, hE⟩, hr⟩ := hr
  have hsum : ∀ D : A.toPD.Circle x.state,
      (∑ i : Fin A.gamma.length, if A.meetingCircle x.state i = D then
          (if r (A.gamma.get i) then (-1 : ℤ) else 1) else 0) =
        if A.IsEssential x.state D then (if x.label D then -1 else 1) else 0 := by
    intro D
    obtain ⟨χ, hsame, hother, hχ⟩ := hr D
    have h := sum_meeting_signs A x.state D hsame hother fun i l hi hil hl =>
      (hχ _ hi).1 _ (hE l hl) ((A.samePiece_iff _ _).2
        (((A.samePiece_iff _ _).1 hil).trans (A.sidePiece_otherSide _).symm))
    have hval : ∀ i, A.meetingCircle x.state i = D → r (A.gamma.get i) =
        if x.label D then !χ (A.gamma.get i) else χ (A.gamma.get i) := fun i hi => (hχ _ hi).2
    rw [show (if A.IsEssential x.state D then (if x.label D then (-1 : ℤ) else 1) else 0) =
      (if x.label D then (-1 : ℤ) else 1) * if A.IsEssential x.state D then 1 else 0 by simp, ← h,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : A.meetingCircle x.state i = D
    · rw [if_pos hi, if_pos hi, hval i hi]
      cases x.label D <;> cases χ (A.gamma.get i) <;> rfl
    · rw [if_neg hi, if_neg hi, mul_zero]
  unfold intersectionNumber kDegree
  calc _ = ∑ D, if A.IsEssential x.state D then (if x.label D then (-1 : ℤ) else 1) else 0 := by
        rw [← Finset.sum_congr rfl fun D _ => hsum D, Finset.sum_comm]
        simp
    _ = _ := by
        rw [Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun D _ => ?_
        cases x.label D <;> by_cases hE : A.IsEssential x.state D <;> simp [hE]

end StandardForms.AnnularFiltration
