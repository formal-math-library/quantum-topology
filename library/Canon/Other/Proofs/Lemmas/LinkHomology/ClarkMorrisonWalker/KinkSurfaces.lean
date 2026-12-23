import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.CurlStrands
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StateLinks
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.MoveMaps

/-!
# The surfaces of a first move

The surface from a state to the oriented resolution of the kink over it, read on the points of
the new diagram: a product on the old strands, beside a disc on the loop for a negative kink,
and with the loop split off the strand beside it for a positive one.

## Main results

* `ClarkMorrisonWalker.KinkPoints.isPointSurface_kinkSurface`;
* `ClarkMorrisonWalker.KinkPoints.isKinkEntry_kinkState`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker.KinkPoints

open BarNatan Function LinkHomology Sum Relation DisorientedSurface

variable {D D' : LinkDiagram} (M : ReidemeisterOneData D D') (B : Finset (Fin D.numCrossings))

/-- The oriented resolution of the kink over a state. -/
def kinkState : Finset (Fin D'.numCrossings) :=
  if D'.isPositive M.crossing = true then B.image M.old else insert M.crossing (B.image M.old)

theorem old_mem_kinkState_iff (c : Fin D.numCrossings) : M.old c ∈ kinkState M B ↔ c ∈ B := by
  unfold kinkState
  split <;> simp [(old_injective M).eq_iff, old_ne M c]

theorem crossing_mem_kinkState_iff :
    M.crossing ∈ kinkState M B ↔ D'.isPositive M.crossing = false := by
  unfold kinkState
  split <;> rename_i h <;> simp [h, old_ne M]

theorem isDisorientedAt_old_iff (c : Fin D.numCrossings) :
    IsDisorientedAt D' (kinkState M B) (M.old c) ↔ IsDisorientedAt D B c := by
  simp only [IsDisorientedAt, old_mem_kinkState_iff, show D'.isPositive (M.old c) =
    D.isPositive c from (M.isPositive_eq c).symm]

theorem not_isDisorientedAt_crossing :
    ¬IsDisorientedAt D' (kinkState M B) M.crossing := by
  simp only [IsDisorientedAt, crossing_mem_kinkState_iff]
  cases D'.isPositive M.crossing <;> simp

/-- The marks of the old state, as marks over it. -/
def markEquiv : StateMark D B ≃ StateMark D' (kinkState M B) :=
  Equiv.ofBijective (fun m => (⟨M.old m.1.1, (isDisorientedAt_old_iff M B _).2 m.1.2⟩, m.2))
    ⟨fun m m' h => by
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      exact Prod.ext (Subtype.ext (old_injective M h.1)) h.2,
    fun ⟨⟨c, hc⟩, t⟩ => by
      have hne : c ≠ M.crossing := fun h => not_isDisorientedAt_crossing M B (h ▸ hc)
      obtain ⟨d, rfl⟩ := exists_old_eq M hne
      exact ⟨(⟨d, (isDisorientedAt_old_iff M B d).1 hc⟩, t), rfl⟩⟩

theorem markSlot_markEquiv (m : StateMark D B) (b : Bool) :
    markSlot D' (kinkState M B) (markEquiv M B m) b = Prod.map M.old id (markSlot D B m b) := by
  show (M.old m.1.1, if D'.isPositive (M.old m.1.1) then _ else _) = _
  rw [show D'.isPositive (M.old m.1.1) = D.isPositive m.1.1 from (M.isPositive_eq m.1.1).symm]
  rfl

/-- The vertical seams. -/
def kinkMate : StateMark D B ⊕ StateMark D' (kinkState M B) →
    StateMark D B ⊕ StateMark D' (kinkState M B) :=
  Sum.elim (inr ∘ markEquiv M B) (inl ∘ (markEquiv M B).symm)

theorem isSeamPairing_kinkMate :
    IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' (kinkState M B))
      (kinkMate M B) := by
  refine ⟨?_, ?_⟩
  · rintro (m | m)
    · exact congrArg inl ((markEquiv M B).symm_apply_apply m)
    · exact congrArg inr ((markEquiv M B).apply_symm_apply m)
  · rintro (m | m)
    · show (!(markEquiv M B m).2) = !m.2
      rfl
    · obtain ⟨m, rfl⟩ := (markEquiv M B).surjective m
      show ((markEquiv M B).symm (markEquiv M B m)).2 = !!(markEquiv M B m).2
      rw [Equiv.symm_apply_apply, Bool.not_not]
      rfl

/-- The points joined by the surfaces of a first move. -/
def kinkJoin : EndPoint D D' → EndPoint D D' → Prop := fun p q =>
  alongMap (mapPoint M.old (kinkPoint M.crossing M.s)) p q ∨
    (D'.isPositive M.crossing = true ∧ p = inr (.inl (M.crossing, M.s)) ∧
      q = inr (.inl (D'.opposite (M.crossing, M.s))))

/-- The surface of a first move from a state. -/
def kinkSurface : DisorientedSurface (disorientedSmoothing D B)
    (disorientedSmoothing D' (kinkState M B)) :=
  stateSurface (isSeamPairing_kinkMate M B) (kinkJoin M)

/-- The old point at a point of the new diagram, if it has one. -/
def oldAt : MarkedPoint D'.toUnorientedDiagram → Option (MarkedPoint D.toUnorientedDiagram) :=
  Function.partialInv (M.curlPoint)

theorem oldAt_eq_some_iff {x : MarkedPoint D.toUnorientedDiagram}
    {e : MarkedPoint D'.toUnorientedDiagram} : oldAt M e = some x ↔ M.curlPoint x = e :=
  (curlPoint_injective M).isPartialInv x e

/-- The loop joined to the strand beside it. -/
def loopJoin : Setoid (MarkedPoint D'.toUnorientedDiagram) :=
  EqvGen.setoid fun x y =>
    D'.isPositive M.crossing = true ∧ x = M.loopPoint ∧ y = besidePoint M

/-- The regions of the surface, as classes of points. -/
def kinkSetoid : Setoid (MarkedPoint D'.toUnorientedDiagram) :=
  cutSetoid D' (IsDisorientedAt D' (kinkState M B)) ⊔ loopJoin M

/-- The weights: a disc or a split at the loop. -/
def kinkWeight (e : MarkedPoint D'.toUnorientedDiagram) : ℤ :=
  if e = M.loopPoint then (if D'.isPositive M.crossing = true then -4 else 4) else 0

theorem linkedPoints_kinkJoin :
    linkedPoints B (kinkState M B) (oldAt M) some (kinkJoin M) = kinkSetoid M B := by
  refine le_antisymm (Setoid.eqvGen_le fun e e' h => ?_) (sup_le ?_ ?_)
  · rcases h with ⟨P, P', he, he', h⟩ | ⟨P, P', he, he', h⟩ | ⟨z, z', he, he', h⟩
    · rw [← (oldAt_eq_some_iff M).1 he, ← (oldAt_eq_some_iff M).1 he']
      exact le_sup_left (b := loopJoin M)
        (cutSetoid_oldPoint M (isDisorientedAt_old_iff M B) (not_isDisorientedAt_crossing M B) h)
    · obtain rfl := Option.some.inj he
      obtain rfl := Option.some.inj he'
      exact le_sup_left (b := loopJoin M) h
    · rcases h with ⟨x, rfl, rfl⟩ | ⟨hp, rfl, rfl⟩
      · rw [← (oldAt_eq_some_iff M).1 he, ← Option.some.inj he'.symm]
      · obtain rfl := Option.some.inj he
        obtain rfl := Option.some.inj he'
        exact le_sup_right (a := cutSetoid D' _) (EqvGen.rel _ _ ⟨hp, rfl, rfl⟩)
  · refine cutSetoid_le_iff.2 ⟨fun x => ?_, fun x hx => ?_⟩
    · exact .rel _ _ (.inr (.inl ⟨_, _, rfl, rfl, cutSetoid_edge x⟩))
    · exact .rel _ _ (.inr (.inl ⟨_, _, rfl, rfl, cutSetoid_orientedPartner hx⟩))
  · exact Setoid.eqvGen_le fun e e' ⟨hp, he, he'⟩ =>
      .rel _ _ (.inr (.inr ⟨inr e, inr e', rfl, rfl, .inr ⟨hp, congrArg inr he, congrArg inr he'⟩⟩))

/-- The interval from the side of a mark below. -/
theorem boundaryInterval_inl {S T : DisorientedSmoothing} (x : S.Mark × Bool) :
    boundaryInterval S T (inl x.1, x.2) = (inl (S.interval x).1, (S.interval x).2) :=
  rfl

/-- Membership in a set of four. -/
theorem mem_four_iff {α : Type*} [DecidableEq α] (a b c d x : α) :
    x ∈ ({a, b, c, d} : Finset α) ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
  simp

/-- A set of four different elements has four elements. -/
theorem card_four {α : Type*} [DecidableEq α] {a b c d : α} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 :=
  by rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd] <;>
    simp [hab, hac, had, hbc, hbd]

section counting

variable {M B}

/-- The strand of an atom. -/
def strandOf : SurfaceAtom (disorientedSmoothing D B) (disorientedSmoothing D' (kinkState M B))
      (PairingSeam (disorientedSmoothing D B) (disorientedSmoothing D' (kinkState M B))) →
    Quotient (cutSetoid D' (IsDisorientedAt D' (kinkState M B))) :=
  Sum.elim (fun s => Quotient.mk _ (M.curlPoint (exists_point (inl s)).choose))
    (Sum.elim (fun t => Quotient.mk _ (exists_point (inl t)).choose)
      fun x => Quotient.mk _ (.inl (markSlot D' (kinkState M B)
        (Sum.elim (markEquiv M B) id x.1.1) x.2)))

theorem seamTop (m : StateMark D B ⊕ StateMark D' (kinkState M B)) :
    Sum.elim (markEquiv M B) id ((isSeamPairing_kinkMate M B).seamOf m).1 =
      Sum.elim (markEquiv M B) id m := by
  rcases ((isSeamPairing_kinkMate M B).seamOf_eq_iff m _).1 rfl with h | h
  · exact congrArg (Sum.elim (markEquiv M B) id) h.symm
  · have hv : ∀ m, Sum.elim (markEquiv M B) id (kinkMate M B m) =
        Sum.elim (markEquiv M B) id m := by
      rintro (m | m)
      · rfl
      · exact (markEquiv M B).apply_symm_apply m
    conv_rhs => rw [h]
    exact (hv _).symm

/-- The strand at a side of a mark is that of the slot over it. -/
theorem strandOf_sideAtom
    (x : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' (kinkState M B))) :
    strandOf (sideAtom (isSeamPairing_kinkMate M B).seamOf x) = Quotient.mk _
      (.inl (markSlot D' (kinkState M B) (Sum.elim (markEquiv M B) id x.1) x.2)) :=
  congrArg (fun m => Quotient.mk _ (Sum.inl (markSlot D' (kinkState M B) m x.2))) (seamTop x.1)

/-- The strand of an atom is that of its points. -/
theorem strandOf_eq {e : MarkedPoint D'.toUnorientedDiagram}
    {a : SurfaceAtom (disorientedSmoothing D B) (disorientedSmoothing D' (kinkState M B))
      (PairingSeam (disorientedSmoothing D B) (disorientedSmoothing D' (kinkState M B)))}
    (h : IsAtomAt (kinkSurface M B) (oldAt M) some e a) :
    strandOf a = Quotient.mk _ e := by
  obtain ⟨z, c, hz, hc, rfl⟩ := h
  have hold : ∀ {x y}, cutSetoid D (IsDisorientedAt D B) x y →
      cutSetoid D' (IsDisorientedAt D' (kinkState M B)) (M.curlPoint x) (M.curlPoint y) :=
    cutSetoid_oldPoint M (isDisorientedAt_old_iff M B) (not_isDisorientedAt_crossing M B)
  rcases z with P | P <;> rcases c with (c | ⟨m, b⟩) | (c | ⟨m, b⟩) <;>
    first | exact hc.elim | skip
  · rw [← (oldAt_eq_some_iff M).1 hz]
    exact Quotient.sound (hold (cutSetoid_of_liesOn (exists_point (inl c)).choose_spec hc))
  · rw [← (oldAt_eq_some_iff M).1 hz]
    refine (strandOf_sideAtom (inl m, b)).trans (Quotient.sound ?_)
    show cutSetoid D' _ (.inl (markSlot D' (kinkState M B) (markEquiv M B m) b)) _
    rw [markSlot_markEquiv]
    exact hold (x := .inl _) (cutSetoid_markSlot_of_liesOn hc)
  · obtain rfl := Option.some.inj hz
    exact Quotient.sound (cutSetoid_of_liesOn (exists_point (inl c)).choose_spec hc)
  · obtain rfl := Option.some.inj hz
    exact (strandOf_sideAtom (inr m, b)).trans (Quotient.sound (cutSetoid_markSlot_of_liesOn hc))

/-- A circle is a boundary curve of its own. -/
theorem boundaryCurve_eq_singleton
    {a : SurfaceAtom (disorientedSmoothing D B) (disorientedSmoothing D' (kinkState M B))
      (PairingSeam (disorientedSmoothing D B) (disorientedSmoothing D' (kinkState M B)))}
    (ha : ∀ x, sideAtom (isSeamPairing_kinkMate M B).seamOf x ≠ a) :
    boundaryCurve (isSeamPairing_kinkMate M B).seamOf a = {a} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun b hb => ?_⟩
  · simp [boundaryCurve, EqvGen.refl]
  · simp only [boundaryCurve, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have key : ∀ u v, EqvGen (IntervalStep (isSeamPairing_kinkMate M B).seamOf) u v →
        (u = a ↔ v = a) := by
      intro u v h
      induction h with
      | rel u v h => obtain ⟨x, rfl, rfl⟩ := h; simp [ha]
      | refl u => rfl
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih ih' => exact ih.trans ih'
    exact (key _ _ hb).1 rfl

/-- Marks over each other lie on one seam. -/
theorem seamOf_eq_of_top {m n : StateMark D B ⊕ StateMark D' (kinkState M B)}
    (h : Sum.elim (markEquiv M B) id m = Sum.elim (markEquiv M B) id n) :
    (isSeamPairing_kinkMate M B).seamOf m = (isSeamPairing_kinkMate M B).seamOf n := by
  have hnorm : ∀ m : StateMark D B ⊕ StateMark D' (kinkState M B),
      (isSeamPairing_kinkMate M B).seamOf m =
        (isSeamPairing_kinkMate M B).seamOf (inr (Sum.elim (markEquiv M B) id m)) := by
    rintro (m | m)
    · refine ((isSeamPairing_kinkMate M B).seamOf_eq_iff (inl m) _).2 ?_
      rcases ((isSeamPairing_kinkMate M B).seamOf_eq_iff (inr (markEquiv M B m)) _).1 rfl with e | e
      · refine .inr (Eq.trans ?_ (congrArg (kinkMate M B) e))
        exact congrArg inl ((markEquiv M B).symm_apply_apply m).symm
      · refine .inl ?_
        have := congrArg (kinkMate M B) e
        rw [(isSeamPairing_kinkMate M B).1] at this
        exact Eq.trans (congrArg inl ((markEquiv M B).symm_apply_apply m).symm) this
    · rfl
  exact (hnorm m).trans ((congrArg _ (congrArg inr h)).trans (hnorm n).symm)

variable (M B)

/-- The strand of a circle below is that of each of its points. -/
theorem strandOf_lower {s : (disorientedSmoothing D B).Circle}
    {P : MarkedPoint D.toUnorientedDiagram} (h : LiesOn D B P (inl s)) :
    strandOf (M := M) (B := B) (inl s) = Quotient.mk _ (M.curlPoint P) :=
  Quotient.sound (cutSetoid_oldPoint M (isDisorientedAt_old_iff M B)
    (not_isDisorientedAt_crossing M B) (cutSetoid_of_liesOn (exists_point _).choose_spec h))

/-- The strand of a circle above is that of each of its points. -/
theorem strandOf_upper {t : (disorientedSmoothing D' (kinkState M B)).Circle}
    {Q : MarkedPoint D'.toUnorientedDiagram} (h : LiesOn D' (kinkState M B) Q (inl t)) :
    strandOf (M := M) (B := B) (inr (inl t)) = Quotient.mk _ Q :=
  Quotient.sound (cutSetoid_of_liesOn (exists_point _).choose_spec h)

/-- Four times the boundary curves and the sides over a strand, added. -/
def strandCount
    (C : Quotient (cutSetoid D' (IsDisorientedAt D' (kinkState M B)))) : ℤ :=
  (4 * ((Finset.univ.filter fun a => strandOf a = C).image
      (boundaryCurve (isSeamPairing_kinkMate M B).seamOf)).card : ℤ) +
    (Finset.univ.filter fun x =>
      strandOf (sideAtom (isSeamPairing_kinkMate M B).seamOf x) = C).card

/-- Over an old circle: two curves. -/
theorem strandCount_circle {P : MarkedPoint D.toUnorientedDiagram}
    {s : (disorientedSmoothing D B).Circle} (hc : LiesOn D B P (inl s)) :
    strandCount M B (Quotient.mk _ (M.curlPoint P)) = 8 := by
  have hP := isDisorientedAt_old_iff M B
  have ha := not_isDisorientedAt_crossing M B
  set hm := isSeamPairing_kinkMate M B
  unfold strandCount
  obtain ⟨c', hc'⟩ := exists_liesOn (kinkState M B) (M.curlPoint P)
  have noSide : ∀ x : BoundarySide (disorientedSmoothing D B)
      (disorientedSmoothing D' (kinkState M B)),
      strandOf (sideAtom hm.seamOf x) ≠ Quotient.mk _ (M.curlPoint P) := by
    intro x hx
    rw [strandOf_sideAtom] at hx
    obtain ⟨m, hm'⟩ := (markEquiv M B).surjective (Sum.elim (markEquiv M B) id x.1)
    rw [← hm', markSlot_markEquiv] at hx
    have := (cutSetoid_oldPoint_iff M hP ha (p := .inl (markSlot D B m x.2))).1
      (Quotient.exact hx)
    rcases eq_or_interval_of_cutSetoid this (liesOn_markSlot (m, x.2)) hc with h | ⟨y, -, h⟩ <;>
      simp at h
  rcases c' with t | ⟨m, b⟩
  swap
  · refine absurd ?_ (noSide (inr m, b))
    exact (strandOf_sideAtom _).trans (Quotient.sound (cutSetoid_markSlot_of_liesOn hc'))
  have hset : (Finset.univ.filter fun a => strandOf (M := M) (B := B) a =
      Quotient.mk _ (M.curlPoint P)) = {inl s, inr (inl t)} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun h => ?_, ?_⟩
    · rcases a with s' | t' | ⟨z, b⟩
      · obtain ⟨Q, hQ⟩ := exists_point (D := D) (B := B) (inl s')
        have := (cutSetoid_oldPoint_iff M hP ha).1
          (Quotient.exact ((strandOf_lower M B hQ).symm.trans h))
        rcases eq_or_interval_of_cutSetoid this hQ hc with h' | ⟨y, h', -⟩
        · exact .inl (congrArg inl (inl_injective h'))
        · exact absurd h' inl_ne_inr
      · obtain ⟨Q, hQ⟩ := exists_point (D := D') (B := kinkState M B) (inl t')
        rcases eq_or_interval_of_cutSetoid
          (Quotient.exact ((strandOf_upper M B hQ).symm.trans h)) hQ hc' with h' | ⟨y, h', -⟩
        · exact .inr (congrArg (inr ∘ inl) (inl_injective h'))
        · exact absurd h' inl_ne_inr
      · refine absurd ?_ (noSide (z.1, b))
        rwa [show sideAtom hm.seamOf (z.1, b) = inr (inr (z, b)) by
          rw [sideAtom, (hm.seamOf_eq_iff z.1 z).2 (.inl rfl)]]
    · rintro (rfl | rfl)
      exacts [strandOf_lower M B hc, strandOf_upper M B hc']
  rw [hset, Finset.filter_false_of_mem fun x _ => noSide x, Finset.image_insert,
    Finset.image_singleton, boundaryCurve_eq_singleton (by simp [sideAtom]),
    boundaryCurve_eq_singleton (by simp [sideAtom])]
  rw [Finset.card_pair (by simp)]
  rfl

/-- Over an old strand between marks: one curve and four sides. -/
theorem strandCount_marked {P : MarkedPoint D.toUnorientedDiagram}
    {x₀ : StateMark D B × Bool} (hc : LiesOn D B P (inr x₀)) :
    strandCount M B (Quotient.mk _ (M.curlPoint P)) = 8 := by
  have hP := isDisorientedAt_old_iff M B
  have ha := not_isDisorientedAt_crossing M B
  set hm := isSeamPairing_kinkMate M B
  unfold strandCount
  set x₁ := stateInterval x₀
  have hne : x₁ ≠ x₀ := fun h => (stateInterval_spec x₀).1
    (congrArg (fun y : StateMark D B × Bool => markSlot D B y.1 y.2) h)
  have hside : ∀ x : BoundarySide (disorientedSmoothing D B)
      (disorientedSmoothing D' (kinkState M B)),
      strandOf (sideAtom hm.seamOf x) = Quotient.mk _ (M.curlPoint P) ↔
        (Sum.elim (markEquiv M B) id x.1, x.2) = (markEquiv M B x₀.1, x₀.2) ∨
          (Sum.elim (markEquiv M B) id x.1, x.2) = (markEquiv M B x₁.1, x₁.2) := by
    intro x
    obtain ⟨m, hm'⟩ := (markEquiv M B).surjective (Sum.elim (markEquiv M B) id x.1)
    rw [strandOf_sideAtom, ← hm', markSlot_markEquiv]
    refine Iff.trans ⟨Quotient.exact, Quotient.sound⟩ ?_
    refine Iff.trans (cutSetoid_oldPoint_iff M hP ha (p := .inl (markSlot D B m x.2))) ?_
    simp only [Prod.mk.injEq, (markEquiv M B).injective.eq_iff]
    have h₀ : cutSetoid D (IsDisorientedAt D B) (.inl (markSlot D B x₀.1 x₀.2)) P :=
      cutSetoid_markSlot_of_liesOn hc
    refine ⟨fun h => ?_, ?_⟩
    · rcases eq_or_interval_of_cutSetoid h (liesOn_markSlot (m, x.2)) hc with h' | ⟨y, h', h''⟩
      · exact .inl (Prod.ext_iff.1 (inr_injective h'))
      · have h₂ := congrArg stateInterval (inr_injective h'')
        rw [stateInterval_involutive] at h₂
        exact .inr (Prod.ext_iff.1 ((inr_injective h').trans h₂.symm))
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> rw [h]
      · exact h₀
      · exact Setoid.trans' _ (Setoid.symm' _ (cutSetoid_interval x₀)) h₀
  have hcirc : ∀ a, strandOf (M := M) (B := B) a = Quotient.mk _ (M.curlPoint P) →
      ∃ x, sideAtom hm.seamOf x = a := by
    intro a h
    rcases a with s' | t' | ⟨z, b⟩
    · obtain ⟨Q, hQ⟩ := exists_point (D := D) (B := B) (inl s')
      have := (cutSetoid_oldPoint_iff M hP ha).1
        (Quotient.exact ((strandOf_lower M B hQ).symm.trans h))
      rcases eq_or_interval_of_cutSetoid this hQ hc with h' | ⟨y, h', -⟩ <;>
        exact absurd h' inl_ne_inr
    · obtain ⟨Q, hQ⟩ := exists_point (D := D') (B := kinkState M B) (inl t')
      have h₀ := cutSetoid_oldPoint M hP ha (cutSetoid_markSlot_of_liesOn hc)
      have e₀ : M.curlPoint (.inl (markSlot D B x₀.1 x₀.2)) =
          .inl (markSlot D' (kinkState M B) (markEquiv M B x₀.1) x₀.2) :=
        congrArg inl (markSlot_markEquiv M B _ _).symm
      rw [e₀] at h₀
      have := Setoid.trans' _ (Quotient.exact ((strandOf_upper M B hQ).symm.trans h))
        (Setoid.symm' _ h₀)
      rcases eq_or_interval_of_cutSetoid this hQ
        (liesOn_markSlot (markEquiv M B x₀.1, x₀.2)) with h' | ⟨y, h', -⟩ <;>
        exact absurd h' inl_ne_inr
    · exact ⟨(z.1, b), by rw [sideAtom, (hm.seamOf_eq_iff z.1 z).2 (.inl rfl)]⟩
  -- the two atoms lie on one curve
  have hatom : ∀ x, strandOf (sideAtom hm.seamOf x) = Quotient.mk _ (M.curlPoint P) →
      boundaryCurve hm.seamOf (sideAtom hm.seamOf x) =
        boundaryCurve hm.seamOf (sideAtom hm.seamOf (inl x₀.1, x₀.2)) := by
    intro x hx
    rcases (hside x).1 hx with h | h <;> obtain ⟨h, hb⟩ := Prod.mk.inj h
    · refine congrArg _ ?_
      show (inr (inr (hm.seamOf x.1, x.2)) : SurfaceAtom _ _ _) = _
      rw [seamOf_eq_of_top (n := inl x₀.1) h, hb]
      rfl
    · refine (congrArg _ (show sideAtom hm.seamOf x = sideAtom hm.seamOf (inl x₁.1, x₁.2)
        from ?_)).trans ?_
      · show (inr (inr (hm.seamOf x.1, x.2)) : SurfaceAtom _ _ _) = _
        rw [seamOf_eq_of_top (n := inl x₁.1) h, hb]
        rfl
      refine ((boundaryCurve_eq_iff (o := hm.seamOf) (a := sideAtom hm.seamOf (inl x₀.1, x₀.2))
        (b := sideAtom hm.seamOf (inl x₁.1, x₁.2))).2 (.rel _ _ ⟨(inl x₀.1, x₀.2), rfl, ?_⟩)).symm
      exact congrArg (sideAtom hm.seamOf) (boundaryInterval_inl (S := disorientedSmoothing D B)
        (T := disorientedSmoothing D' (kinkState M B)) x₀)
  have hcurves : ((Finset.univ.filter fun a => strandOf (M := M) (B := B) a =
      Quotient.mk _ (M.curlPoint P)).image (boundaryCurve hm.seamOf)) =
      {boundaryCurve hm.seamOf (sideAtom hm.seamOf (inl x₀.1, x₀.2))} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hside _).2 (.inl rfl)⟩), fun k hk => ?_⟩
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨x, rfl⟩ := hcirc a (Finset.mem_filter.1 ha').2
    exact hatom x (Finset.mem_filter.1 ha').2
  have hsides : (Finset.univ.filter fun x =>
      strandOf (sideAtom hm.seamOf x) = Quotient.mk _ (M.curlPoint P)) =
      {(inl x₀.1, x₀.2), (inl x₁.1, x₁.2), (inr (markEquiv M B x₀.1), x₀.2),
        (inr (markEquiv M B x₁.1), x₁.2)} := by
    refine Finset.ext fun x => (Finset.mem_filter.trans
      (and_iff_right (Finset.mem_univ _))).trans ((hside x).trans ?_)
    refine Iff.trans ?_ (mem_four_iff _ _ _ _ x).symm
    rcases x with ⟨m | m, b⟩
    · show (markEquiv M B m, b) = _ ∨ (markEquiv M B m, b) = _ ↔ _
      refine ⟨?_, ?_⟩
      · rintro (h | h)
        · exact .inl (Prod.ext (congrArg inl ((markEquiv M B).injective (congrArg Prod.fst h)))
            (congrArg Prod.snd h :))
        · exact .inr (.inl (Prod.ext (congrArg inl ((markEquiv M B).injective
            (congrArg Prod.fst h))) (congrArg Prod.snd h :)))
      · rintro (h | h | h | h)
        · exact .inl (Prod.ext (congrArg (markEquiv M B) (inl_injective (congrArg Prod.fst h :)))
            (congrArg Prod.snd h :))
        · exact .inr (Prod.ext (congrArg (markEquiv M B) (inl_injective (congrArg Prod.fst h :)))
            (congrArg Prod.snd h :))
        all_goals exact absurd (congrArg Prod.fst h :) inl_ne_inr
    · show (m, b) = _ ∨ (m, b) = _ ↔ _
      refine ⟨?_, ?_⟩
      · rintro (h | h)
        · exact .inr (.inr (.inl (Prod.ext (congrArg inr (congrArg Prod.fst h :))
            (congrArg Prod.snd h :))))
        · exact .inr (.inr (.inr (Prod.ext (congrArg inr (congrArg Prod.fst h :))
            (congrArg Prod.snd h :))))
      · rintro (h | h | h | h)
        iterate 2 exact absurd (congrArg Prod.fst h :) inr_ne_inl
        · exact .inl (Prod.ext (inr_injective (congrArg Prod.fst h :)) (congrArg Prod.snd h :))
        · exact .inr (Prod.ext (inr_injective (congrArg Prod.fst h :)) (congrArg Prod.snd h :))
  have hne' : ¬(x₀.1 = x₁.1 ∧ x₀.2 = x₁.2) := fun h => hne (Prod.ext h.1.symm h.2.symm)
  have hne'' : ¬(markEquiv M B x₀.1 = markEquiv M B x₁.1 ∧ x₀.2 = x₁.2) := fun h =>
    hne' ⟨(markEquiv M B).injective h.1, h.2⟩
  rw [hcurves, hsides, Finset.card_singleton]
  refine (congrArg (fun n : ℕ => 4 * ((1 : ℕ) : ℤ) + n) (card_four
    (fun h => hne' ⟨inl_injective (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩) ?_ ?_ ?_ ?_
    fun h => hne'' ⟨inr_injective (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩)).trans (by norm_num)
  all_goals exact fun h => inl_ne_inr (Prod.mk.inj h).1

/-- Over the loop: one curve. -/
theorem strandCount_loop : strandCount M B (Quotient.mk _ (M.loopPoint)) = 4 := by
  have hP := isDisorientedAt_old_iff M B
  have ha := not_isDisorientedAt_crossing M B
  set hm := isSeamPairing_kinkMate M B
  unfold strandCount
  obtain ⟨c, hc⟩ := exists_liesOn (kinkState M B) (M.loopPoint)
  have noOld : ∀ P, Quotient.mk (cutSetoid D' (IsDisorientedAt D' (kinkState M B)))
      (M.curlPoint P) ≠ Quotient.mk _ (M.loopPoint) := fun P h =>
    not_cutSetoid_loop M hP ha P (Quotient.exact h)
  have noSide : ∀ x : BoundarySide (disorientedSmoothing D B)
      (disorientedSmoothing D' (kinkState M B)),
      strandOf (sideAtom hm.seamOf x) ≠ Quotient.mk _ (M.loopPoint) := by
    intro x hx
    rw [strandOf_sideAtom] at hx
    obtain ⟨m, hm'⟩ := (markEquiv M B).surjective (Sum.elim (markEquiv M B) id x.1)
    rw [← hm', markSlot_markEquiv] at hx
    exact noOld (.inl (markSlot D B m x.2)) hx
  rcases c with t | ⟨m, b⟩
  swap
  · refine absurd ?_ (noSide (inr m, b))
    exact (strandOf_sideAtom _).trans (Quotient.sound (cutSetoid_markSlot_of_liesOn hc))
  have hset : (Finset.univ.filter fun a => strandOf (M := M) (B := B) a =
      Quotient.mk _ (M.loopPoint)) = {inr (inl t)} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h => ?_, fun h => h ▸ strandOf_upper M B hc⟩
    rcases a with s' | t' | ⟨z, b⟩
    · obtain ⟨Q, hQ⟩ := exists_point (D := D) (B := B) (inl s')
      exact absurd ((strandOf_lower M B hQ).symm.trans h) (noOld Q)
    · obtain ⟨Q, hQ⟩ := exists_point (D := D') (B := kinkState M B) (inl t')
      rcases eq_or_interval_of_cutSetoid
        (Quotient.exact ((strandOf_upper M B hQ).symm.trans h)) hQ hc with h' | ⟨y, h', -⟩
      · exact congrArg (inr ∘ inl) (inl_injective h')
      · exact absurd h' inl_ne_inr
    · refine absurd ?_ (noSide (z.1, b))
      rwa [show sideAtom hm.seamOf (z.1, b) = inr (inr (z, b)) by
        rw [sideAtom, (hm.seamOf_eq_iff z.1 z).2 (.inl rfl)]]
  rw [hset, Finset.filter_false_of_mem fun x _ => noSide x, Finset.image_singleton]
  rfl

/-- The counts: eight over an old strand and four over the loop. -/
theorem strandCount_eq (C : Quotient (cutSetoid D' (IsDisorientedAt D' (kinkState M B)))) :
    strandCount M B C = if C = Quotient.mk _ (M.loopPoint) then 4 else 8 := by
  induction C using Quotient.ind with | _ e => ?_
  rcases point_cases M (isDisorientedAt_old_iff M B) (not_isDisorientedAt_crossing M B) e with
    ⟨P, hPe⟩ | hle
  · rw [← Quotient.sound hPe, if_neg fun h => not_cutSetoid_loop M (isDisorientedAt_old_iff M B)
      (not_isDisorientedAt_crossing M B) P (Quotient.exact h)]
    rcases exists_liesOn B P with ⟨s | x₀, hc⟩
    exacts [strandCount_circle M B hc, strandCount_marked M B hc]
  · rw [← Quotient.sound hle, if_pos rfl, strandCount_loop]

variable {M B}

/-- One boundary curve keeps to one strand. -/
theorem strandOf_eq_of_boundaryCurve_eq
    {a b : SurfaceAtom (disorientedSmoothing D B) (disorientedSmoothing D' (kinkState M B))
      (PairingSeam (disorientedSmoothing D B) (disorientedSmoothing D' (kinkState M B)))}
    (h : boundaryCurve (isSeamPairing_kinkMate M B).seamOf a =
      boundaryCurve (isSeamPairing_kinkMate M B).seamOf b) : strandOf a = strandOf b := by
  replace h := boundaryCurve_eq_iff.1 h
  induction h with
  | rel u v h =>
    obtain ⟨⟨m | m, t⟩, rfl, rfl⟩ := h
    · refine (strandOf_sideAtom (inl m, t)).trans (Eq.trans ?_
        (strandOf_sideAtom (inl (stateInterval (m, t)).1, (stateInterval (m, t)).2)).symm)
      refine Quotient.sound ?_
      show cutSetoid D' _ (.inl (markSlot D' (kinkState M B) (markEquiv M B m) t))
        (.inl (markSlot D' (kinkState M B) (markEquiv M B (stateInterval (m, t)).1)
          (stateInterval (m, t)).2))
      exact (congrArg₂ (fun u v => cutSetoid D' (IsDisorientedAt D' (kinkState M B)) (.inl u)
        (.inl v)) (markSlot_markEquiv M B m t) (markSlot_markEquiv M B _ _)).mpr
        (cutSetoid_oldPoint M (isDisorientedAt_old_iff M B)
          (not_isDisorientedAt_crossing M B) (cutSetoid_interval (m, t)))
    · exact (strandOf_sideAtom (inr m, t)).trans (Eq.trans (Quotient.sound (cutSetoid_interval
        (m, t))) (strandOf_sideAtom
          (inr (stateInterval (m, t)).1, (stateInterval (m, t)).2)).symm)
  | refl u => rfl
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih ih' => exact ih.trans ih'

end counting

/-- The strand beside the loop is not the loop. -/
theorem besidePoint_ne_loopPoint :
    Quotient.mk (cutSetoid D' (IsDisorientedAt D' (kinkState M B))) (besidePoint M) ≠
      Quotient.mk _ (M.loopPoint) := fun h => by
  have hP := isDisorientedAt_old_iff M B
  have ha := not_isDisorientedAt_crossing M B
  obtain ⟨p, hp⟩ := exists_oldPoint_beside M (P' := IsDisorientedAt D' (kinkState M B))
  exact not_cutSetoid_loop M hP ha p (Setoid.trans' _ hp (Quotient.exact h))

/-- A strand, the one beside the loop of a positive kink counted with the loop. -/
def mergedStrand (C : Quotient (cutSetoid D' (IsDisorientedAt D' (kinkState M B)))) :
    Quotient (cutSetoid D' (IsDisorientedAt D' (kinkState M B))) :=
  if D'.isPositive M.crossing = true ∧ C = Quotient.mk _ (besidePoint M) then
    Quotient.mk _ (M.loopPoint) else C

theorem kinkSetoid_iff {x y : MarkedPoint D'.toUnorientedDiagram} :
    kinkSetoid M B x y ↔
      mergedStrand M B (Quotient.mk _ x) = mergedStrand M B (Quotient.mk _ y) := by
  constructor
  · intro h
    have hle : kinkSetoid M B ≤ Setoid.ker fun z => mergedStrand M B (Quotient.mk _ z) := by
      refine sup_le (fun a b h => congrArg (mergedStrand M B) (Quotient.sound h))
        (Setoid.eqvGen_le ?_)
      rintro a b ⟨hp, rfl, rfl⟩
      show mergedStrand M B _ = mergedStrand M B _
      rw [mergedStrand, if_neg fun h => besidePoint_ne_loopPoint M B h.2.symm, mergedStrand,
        if_pos ⟨hp, rfl⟩]
    exact hle h
  · intro h
    have hrep : ∀ z, ∃ w, kinkSetoid M B z w ∧ mergedStrand M B (Quotient.mk _ z) =
        Quotient.mk _ w := fun z => by
      by_cases hz : D'.isPositive M.crossing = true ∧
          Quotient.mk (cutSetoid D' (IsDisorientedAt D' (kinkState M B))) z =
            Quotient.mk _ (besidePoint M)
      · refine ⟨M.loopPoint, ?_, if_pos hz⟩
        exact Setoid.trans' _ ((le_sup_left : _ ≤ kinkSetoid M B) (Quotient.exact hz.2))
          ((le_sup_right : _ ≤ kinkSetoid M B)
            (EqvGen.symm _ _ (EqvGen.rel _ _ ⟨hz.1, rfl, rfl⟩)))
      · exact ⟨z, Setoid.refl' _ _, if_neg hz⟩
    obtain ⟨u, hu, hu'⟩ := hrep x
    obtain ⟨v, hv, hv'⟩ := hrep y
    exact Setoid.trans' _ hu (Setoid.trans' _
      ((le_sup_left : _ ≤ kinkSetoid M B) (Quotient.exact (hu'.symm.trans (h.trans hv'))))
      (Setoid.symm' _ hv))

/-- The counts of the strands in a class leave its weight. -/
theorem eight_sub_sum_strandCount (e : MarkedPoint D'.toUnorientedDiagram) :
    8 - ∑ C ∈ Finset.univ.filter (fun C => mergedStrand M B C =
        mergedStrand M B (Quotient.mk _ e)), strandCount M B C =
      classWeight (kinkSetoid M B) (kinkWeight M) (Quotient.mk _ e) := by
  set l := Quotient.mk (cutSetoid D' (IsDisorientedAt D' (kinkState M B))) (M.loopPoint) with hl
  set s := Quotient.mk (cutSetoid D' (IsDisorientedAt D' (kinkState M B))) (besidePoint M) with hs
  have hsl : s ≠ l := besidePoint_ne_loopPoint M B
  have hgl : mergedStrand M B l = l := if_neg fun h => hsl h.2.symm
  have hw : classWeight (kinkSetoid M B) (kinkWeight M) (Quotient.mk _ e) =
      if mergedStrand M B (Quotient.mk _ e) = l then
        (if D'.isPositive M.crossing = true then -4 else 4) else 0 := by
    rw [classWeight, Finset.sum_filter]
    refine (Finset.sum_eq_single (M.loopPoint) (fun x _ hx => ?_)
      fun h => absurd (Finset.mem_univ _) h).trans ?_
    · simp [kinkWeight, hx]
    · have hiff : Quotient.mk (kinkSetoid M B) (M.loopPoint) = Quotient.mk _ e ↔
          mergedStrand M B (Quotient.mk _ e) = l :=
        ⟨fun h => ((kinkSetoid_iff M B).1 (Quotient.exact h)).symm.trans hgl,
          fun h => Quotient.sound ((kinkSetoid_iff M B).2 (hgl.trans h.symm))⟩
      simp only [hiff, kinkWeight, if_true]
  rw [hw]
  set K := mergedStrand M B (Quotient.mk _ e) with hK
  by_cases hKl : K = l
  · rw [if_pos hKl]
    by_cases hp : D'.isPositive M.crossing = true
    · have hS : Finset.univ.filter (fun C => mergedStrand M B C = K) = {l, s} := by
        ext C
        simp only [hKl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        unfold mergedStrand
        split <;> rename_i h
        · exact iff_of_true rfl (.inr h.2)
        · exact ⟨Or.inl, fun hC => hC.resolve_right fun hC => h ⟨hp, hC⟩⟩
      rw [hS, Finset.sum_pair hsl.symm, strandCount_eq, strandCount_eq, if_pos rfl,
        if_neg hsl, if_pos hp]
      norm_num
    · have hS : Finset.univ.filter (fun C => mergedStrand M B C = K) = {l} := by
        ext C
        simp [hKl, mergedStrand, hp]
      rw [hS, Finset.sum_singleton, strandCount_eq, if_pos rfl, if_neg hp]
      norm_num
  · rw [if_neg hKl]
    have hS : Finset.univ.filter (fun C => mergedStrand M B C = K) = {K} := by
      have hKs : ¬(D'.isPositive M.crossing = true ∧ K = s) := fun h => by
        by_cases he : D'.isPositive M.crossing = true ∧
            Quotient.mk (cutSetoid D' (IsDisorientedAt D' (kinkState M B))) e = s
        · exact hKl (hK.trans (if_pos he))
        · exact he ⟨h.1, (hK.trans (if_neg he)).symm.trans h.2⟩
      ext C
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun h => ?_, fun h => by rw [h]; exact if_neg hKs⟩
      by_cases hC : D'.isPositive M.crossing = true ∧ C = s
      · exact absurd (h.symm.trans (if_pos hC)) hKl
      · exact ((if_neg hC).symm.trans h : C = K)
    rw [hS, Finset.sum_singleton, strandCount_eq, if_neg hKl]
    norm_num

/-- The surface of a first move has a region for each strand of the oriented resolution of the
kink, a product over an old one and a disc at the loop; for a positive kink the loop and the
strand beside it are on one region. -/
theorem isPointSurface_kinkSurface :
    IsPointSurface (kinkSurface M B) (oldAt M) some (kinkSetoid M B) (kinkWeight M) := by
  refine isPointSurface_stateSurface (isSeamPairing_kinkMate M B) (kinkJoin M)
    (fun P => ⟨M.curlPoint P, (oldAt_eq_some_iff M).2 rfl⟩) (fun Q => ⟨Q, rfl⟩)
    (linkedPoints_kinkJoin M B).symm ?_ ?_ (fun e _ h => absurd h (Option.some_ne_none e))
    fun L hL a => ?_
  · intro e P Q hP hQ
    obtain rfl := Option.some.inj hQ
    exact .inl ⟨P, rfl, congrArg inr ((oldAt_eq_some_iff M).1 hP).symm⟩
  · rintro ⟨m | m, b⟩ e e' he he'
    · obtain rfl := (oldAt_eq_some_iff M).1 he
      obtain rfl := Option.some.inj he'
      exact (congrArg (kinkSetoid M B (M.curlPoint (.inl (markSlot D B m b))))
        (congrArg inl (markSlot_markEquiv M B m b))).mpr (Setoid.refl' _ _)
    · obtain rfl := Option.some.inj he
      obtain ⟨n, rfl⟩ := (markEquiv M B).surjective m
      have hm : kinkMate M B (inr (markEquiv M B n)) = inl n :=
        congrArg inl ((markEquiv M B).symm_apply_apply n)
      have he'' : oldAt M e' = some (.inl (markSlot D B n b)) :=
        (congrArg (fun z => IsEndAt (oldAt M) some e' (sidePoint (z, b))) hm).mp he'
      obtain rfl := (oldAt_eq_some_iff M).1 he''
      exact (congrArg (fun z => kinkSetoid M B z (M.curlPoint (.inl (markSlot D B n b))))
        (congrArg inl (markSlot_markEquiv M B n b))).mpr (Setoid.refl' _ _)
  have hat : ∀ a, ∃ e, IsAtomAt (kinkSurface M B) (oldAt M) some e a := by
    rintro (s | t | ⟨z, b⟩)
    · obtain ⟨P, hP⟩ := exists_point (inl s)
      exact ⟨M.curlPoint P, inl P, inl (inl s), (oldAt_eq_some_iff M).2 rfl, hP, rfl⟩
    · obtain ⟨Q, hQ⟩ := exists_point (inl t)
      exact ⟨Q, inr Q, inr (inl t), rfl, hQ, rfl⟩
    · refine ⟨.inl (markSlot D' (kinkState M B) (Sum.elim (markEquiv M B) id z.1) b), inr _,
        inr (inr (Sum.elim (markEquiv M B) id z.1, b)), rfl, liesOn_markSlot _, ?_⟩
      refine congrArg (fun w => inr (inr (w, b))) ?_
      refine (seamOf_eq_of_top (m := inr (Sum.elim (markEquiv M B) id z.1)) (n := z.1) rfl).trans ?_
      exact ((isSeamPairing_kinkMate M B).seamOf_eq_iff z.1 z).2 (.inl rfl)
  obtain ⟨e, he⟩ := hat a
  have hLa : ∀ c, L c = L a ↔
      mergedStrand M B (strandOf c) = mergedStrand M B (Quotient.mk _ e) := fun c => by
    obtain ⟨x, hx⟩ := hat c
    rw [hL x c hx, hL e a he, strandOf_eq hx]
    exact ⟨fun h => (kinkSetoid_iff M B).1 (Quotient.exact h),
      fun h => Quotient.sound ((kinkSetoid_iff M B).2 h)⟩
  rw [hL e a he, ← eight_sub_sum_strandCount]
  set S := Finset.univ.filter fun C => mergedStrand M B C = mergedStrand M B (Quotient.mk _ e)
  set hm := isSeamPairing_kinkMate M B
  have hcurves : ((Finset.univ.filter fun c => L c = Quotient.mk _ e).image
      (boundaryCurve hm.seamOf)).card = ∑ C ∈ S,
        ((Finset.univ.filter fun c => strandOf c = C).image (boundaryCurve hm.seamOf)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext k
      simp only [← hL e a he, hLa, S, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨c, hc, h⟩ => ⟨_, hc, c, rfl, h⟩, fun ⟨C, hC, c, hc, h⟩ => ⟨c, hc ▸ hC, h⟩⟩
    · intro C _ C' _ hne
      refine Finset.disjoint_left.2 fun k hk hk' => hne ?_
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨c', hc', h⟩ := Finset.mem_image.1 hk'
      exact (Finset.mem_filter.1 hc).2.symm.trans
        ((strandOf_eq_of_boundaryCurve_eq h.symm).trans (Finset.mem_filter.1 hc').2)
  have hsides : (Finset.univ.filter fun x => L (sideAtom hm.seamOf x) = Quotient.mk _ e).card =
      ∑ C ∈ S, (Finset.univ.filter fun x => strandOf (sideAtom hm.seamOf x) = C).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => strandOf (sideAtom hm.seamOf x)) (t := S)
      fun x hx => by simpa [S, ← hLa, hL e a he] using hx]
    refine Finset.sum_congr rfl fun C hC => congrArg Finset.card ?_
    ext x
    simp only [← hL e a he, hLa, S, Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hC, h⟩⟩
  rw [hcurves, hsides]
  simp only [strandCount, Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_sum]
  ring

/-- The seams stand vertically over the old crossings. -/
theorem isVerticalOn_kinkMate : IsVerticalOn M.old Set.univ (kinkMate M B) :=
  fun m _ => ⟨markEquiv M B m, rfl, rfl, rfl⟩

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The morphism of the surface of a first move from a state. -/
def kinkHom : StateHom R ω B (kinkState M B) :=
  stateHom R ω (isSeamPairing_kinkMate M B) (kinkJoin M)

/-- It is the entry of the map of the move at the oriented resolution of the kink. -/
theorem isKinkEntry_kinkState : IsKinkEntry R ω M B (kinkState M B) (kinkHom M B R ω) := by
  rw [IsKinkEntry]
  exact if_pos rfl ▸ ⟨kinkMate M B, isSeamPairing_kinkMate M B, isVerticalOn_kinkMate M B, rfl⟩

/-- The Euler characteristic: one for a negative kink and minus one for a positive one. -/
theorem eulerChar_kinkSurface :
    (kinkSurface M B).eulerChar = if D'.isPositive M.crossing = true then -1 else 1 := by
  have h := (isPointSurface_kinkSurface M B).four_mul_eulerChar
  simp only [kinkWeight, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  split_ifs at h ⊢ <;> omega

end Canon.ClarkMorrisonWalker.KinkPoints
