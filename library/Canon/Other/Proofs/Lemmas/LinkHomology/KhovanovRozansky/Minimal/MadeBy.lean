import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Coarsen

/-!
# What a step makes stays so with other marks outside

Two replacements have the same inside when their marks correspond, up to marks added outside,
keeping edges, circles, slots and the arcs inside. Then one is made by a step if the other is: so
it is along refinements and renamings.

## Main definitions

* `DiagramMatching.InsideComparison`.

## Main results

* `DiagramMatching.InsideComparison.isMadeBy`;
* `DiagramMatching.Refinement.isMadeBy`, `DiagramMatching.Renamed.isMadeBy`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {D D' : LinkDiagram}

/-- A mark lies on a point when its edge or circle is that of the point. -/
lemma LinkMarking.markLiesOn_iff (μ : LinkMarking D) (m : μ.InternalMark)
    (p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    μ.MarkLiesOn m p ↔ μ.toMark m = pointMark D p := by
  rcases m with ⟨⟨y | i, hy⟩, k⟩ | ⟨f, k⟩
  · rcases p with z | g
    · show (Sum.inl y : (Fin D.numCrossings × Fin 4) ⊕ Fin 0) = .inl z ∨
        (Sum.inl y : (Fin D.numCrossings × Fin 4) ⊕ Fin 0) = .inl (D.edge z) ↔ _
      exact ((or_congr ⟨Sum.inl.inj, fun h => congrArg _ h⟩
          ⟨Sum.inl.inj, fun h => congrArg _ h⟩
        ).trans (markAt_eq_inl_iff z ⟨y, hy⟩).symm).trans eq_comm
    · simp [LinkMarking.MarkLiesOn, LinkMarking.toMark, pointMark]
  · exact i.elim0
  · rcases p with z | g
    · simp only [LinkMarking.MarkLiesOn, LinkMarking.toMark, pointMark, Sum.elim_inl, false_iff,
        markAt]
      split <;> exact Sum.inr_ne_inl
    · exact ⟨fun h => congrArg Sum.inr h, Sum.inr.inj⟩

namespace LinkMarking

/-- The marks of `ν` go onto those of `μ`, keeping edges, circles and slots. -/
structure MarkProjection (μ ν : LinkMarking D) where
  /-- A mark of `μ` among those of `ν`. -/
  mark : μ.InternalMark → ν.InternalMark
  /-- The mark of `μ` for a mark of `ν`. -/
  retract : ν.InternalMark → μ.InternalMark
  retract_mark : ∀ m, retract (mark m) = m
  toMark_retract : ∀ x, μ.toMark (retract x) = ν.toMark x
  slotVariable_retract : ∀ y, rename retract (ν.slotVariable y) = μ.slotVariable y

namespace MarkProjection

variable {μ ν : LinkMarking D} (P : MarkProjection μ ν)

lemma mark_injective : Function.Injective P.mark := fun a b h => by
  rw [← P.retract_mark a, h, P.retract_mark]

lemma toMark_mark (m : μ.InternalMark) : ν.toMark (P.mark m) = μ.toMark m := by
  rw [← P.toMark_retract, P.retract_mark]

end MarkProjection

/-- A refinement projects marks. -/
def Refinement.markProjection {μ ν : LinkMarking D} (R : μ.Refinement ν) :
    MarkProjection μ ν :=
  ⟨R.mark, R.retract, R.retract_mark, R.toMark_retract, R.slotVariable_retract⟩

end LinkMarking

namespace DiagramMatching

open LinkMarking (MarkProjection)

/-- The replacement `M` has the inside of `L` and the same or more marks outside. -/
structure InsideComparison (L M : DiagramMatching D D') where
  /-- The marks of the first diagram. -/
  left : MarkProjection L.marking M.marking
  /-- The marks of the second diagram. -/
  right : MarkProjection L.marking' M.marking'
  crossings_eq : M.crossings = L.crossings
  mark_mem : ∀ m m', m' ∈ L.marks m → right.mark m' ∈ M.marks (left.mark m)
  retract_mem : ∀ x x', x' ∈ M.marks x → right.retract x' ∈ L.marks (left.retract x)
  mem_range_mark : ∀ x, M.marks x = none → x ∈ Set.range left.mark
  mem_range_mark' : ∀ x', M.marks.symm x' = none → x' ∈ Set.range right.mark
  /-- The arcs inside the first diagram. -/
  innerArc : {j // L.arcs j = none} ≃ {j // M.arcs j = none}
  get_innerArc : ∀ j, M.marking.arcs.get (innerArc j).1 =
    Prod.map (rename left.mark) (rename left.mark) (L.marking.arcs.get j.1)
  /-- The arcs inside the second diagram. -/
  innerArc' : {j // L.arcs.symm j = none} ≃ {j // M.arcs.symm j = none}
  get_innerArc' : ∀ j, M.marking'.arcs.get (innerArc' j).1 =
    Prod.map (rename right.mark) (rename right.mark) (L.marking'.arcs.get j.1)
  slotVariable_mark : ∀ c k, L.crossings c = none →
    M.marking.slotVariable (c, k) = rename left.mark (L.marking.slotVariable (c, k))
  slotVariable_mark' : ∀ c k, L.crossings.symm c = none →
    M.marking'.slotVariable (c, k) = rename right.mark (L.marking'.slotVariable (c, k))

namespace InsideComparison

variable {L M : DiagramMatching D D'} (C : L.InsideComparison M)

/-- The comparison read from the second diagram to the first. -/
def symm : L.symm.InsideComparison M.symm where
  left := C.right
  right := C.left
  crossings_eq := congrArg PEquiv.symm C.crossings_eq
  mark_mem m m' h := (PEquiv.mem_iff_mem _).2 (C.mark_mem m' m ((PEquiv.mem_iff_mem _).1 h))
  retract_mem x x' h := (PEquiv.mem_iff_mem _).2 (C.retract_mem x' x ((PEquiv.mem_iff_mem _).1 h))
  mem_range_mark := C.mem_range_mark'
  mem_range_mark' := C.mem_range_mark
  innerArc := C.innerArc'
  get_innerArc := C.get_innerArc'
  innerArc' := C.innerArc
  get_innerArc' := C.get_innerArc
  slotVariable_mark := C.slotVariable_mark'
  slotVariable_mark' := C.slotVariable_mark

include C

lemma marks_eq_none {m : L.marking.InternalMark} : M.marks (C.left.mark m) = none ↔
    L.marks m = none := by
  constructor <;> intro h <;> rw [Option.eq_none_iff_forall_ne_some] at h ⊢ <;> intro x hx
  · exact h _ (C.mark_mem m x hx)
  · refine h (C.right.retract x) ?_
    have := C.retract_mem _ x hx
    rwa [C.left.retract_mark] at this

lemma hasDistinctBoundary (h : M.HasDistinctBoundary) : L.HasDistinctBoundary := by
  let F : ({y : Fin D.numCrossings × Fin 4 // L.crossings y.1 = none} ⊕
      {j : Fin L.marking.arcs.length // L.arcs j = none} × Bool) →
      {y : Fin D.numCrossings × Fin 4 // M.crossings y.1 = none} ⊕
        {j : Fin M.marking.arcs.length // M.arcs j = none} × Bool :=
    Sum.map (fun y => ⟨y.1, by rw [C.crossings_eq]; exact y.2⟩) (Prod.map C.innerArc id)
  have hF : Function.Injective F := Sum.map_injective.2
    ⟨fun a b h => Subtype.ext (congrArg Subtype.val h :),
      C.innerArc.injective.prodMap Function.injective_id⟩
  have hvar : ∀ e, M.innerEnd (F e) = rename C.left.mark (L.innerEnd e) := by
    rintro (y | ⟨j, q⟩)
    · exact C.slotVariable_mark y.1.1 y.1.2 y.2
    · show (if q then (M.marking.arcs.get (C.innerArc j).1).1
        else (M.marking.arcs.get (C.innerArc j).1).2) = _
      rw [C.get_innerArc]
      cases q <;> rfl
  intro e e' m m' hm he he'
  exact hF (h (F e) (F e') _ _ (C.mark_mem m m' hm) (by rw [hvar, he, rename_X])
    (by rw [hvar, he', rename_X]))

lemma markLiesOn_mark {m : L.marking.InternalMark}
    {z : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles} :
    M.marking.MarkLiesOn (C.left.mark m) z ↔ L.marking.MarkLiesOn m z := by
  rw [LinkMarking.markLiesOn_iff, LinkMarking.markLiesOn_iff, C.left.toMark_mark]

theorem isPrescribed {S : Finset (Fin D.numCrossings)}
    {old : Fin D.numCrossings → Fin D'.numCrossings}
    {point : Fin D.numFreeCircles →
      (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles → Prop}
    {sides : List ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles)}
    {sides' : List ((Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles)} {k k' : ℕ}
    (h : M.IsPrescribed S old point sides sides' k k') :
    L.IsPrescribed S old point sides sides' k k' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := h
  refine ⟨fun c c' => by rw [← h₁, C.crossings_eq], fun i m m' hm hmm => ?_,
    C.hasDistinctBoundary h₃, C.symm.hasDistinctBoundary h₄, fun m => ?_, fun m => ?_,
    fun z hz m l hm hl => ?_, fun z hz m l hm hl => ?_, ?_, ?_⟩
  · obtain ⟨z, hz, hz'⟩ := h₂ i _ _ (C.markLiesOn_mark.2 hm) (C.mark_mem m m' hmm)
    exact ⟨z, hz, C.symm.markLiesOn_mark.1 hz'⟩
  · exact C.marks_eq_none.symm.trans ((h₅ _).trans
      (exists_congr fun z => and_congr_right fun _ => C.markLiesOn_mark))
  · exact C.symm.marks_eq_none.symm.trans ((h₆ _).trans
      (exists_congr fun z => and_congr_right fun _ => C.symm.markLiesOn_mark))
  · exact C.left.mark_injective
      (h₇ z hz _ _ (C.markLiesOn_mark.2 hm) (C.markLiesOn_mark.2 hl))
  · exact C.right.mark_injective
      (h₈ z hz _ _ (C.symm.markLiesOn_mark.2 hm) (C.symm.markLiesOn_mark.2 hl))
  · rw [← h₉]
    exact Nat.card_congr C.innerArc
  · rw [← h₁₀]
    exact Nat.card_congr C.innerArc'

lemma hasInnerArcsAt {z z' : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    (h : M.HasInnerArcsAt z z') : L.HasInnerArcsAt z z' := by
  obtain ⟨j, j', m, m', hne, hj, hj', hm, hz, hm', hz'⟩ := h
  obtain ⟨i, hi⟩ := C.innerArc.surjective ⟨j, hj⟩
  obtain ⟨i', hi'⟩ := C.innerArc.surjective ⟨j', hj'⟩
  have key : ∀ (i : {j // L.arcs j = none}) j m, (C.innerArc i).1 = j →
      (M.marking.arcs.get j).1 = X m → ∀ z, M.marking.MarkLiesOn m z →
        ∃ l, (L.marking.arcs.get i.1).1 = X l ∧ L.marking.MarkLiesOn l z := by
    rintro i _ m rfl hm z hz
    obtain ⟨a, b, e, -⟩ := L.marking.exists_arc_eq i.1
    rw [C.get_innerArc, e, Prod.map_apply, rename_X] at hm
    obtain rfl := X_injective hm
    exact ⟨a, congrArg Prod.fst e, C.markLiesOn_mark.1 hz⟩
  obtain ⟨l, hl, hlz⟩ := key i j m (congrArg Subtype.val hi) hm z hz
  obtain ⟨l', hl', hlz'⟩ := key i' j' m' (congrArg Subtype.val hi') hm' z' hz'
  refine ⟨i.1, i'.1, l, l', fun h => hne ?_, i.2, i'.2, hl, hlz, hl', hlz'⟩
  rw [Subtype.ext h] at hi
  exact congrArg Subtype.val (hi.symm.trans hi')

/-- A slot of a matched mark, and what corresponds to a condition on it. -/
lemma follows {σ : Fin D.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4}
    {τ : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4}
    (h : ∀ x m m' l, m' ∈ M.marks m → M.marking.slotVariable (τ x) = X m →
      M.marking'.slotVariable (σ x) = X l → m' = l) (x : Fin D.numCrossings × Fin 4)
    (m : L.marking.InternalMark) (m' l : L.marking'.InternalMark) (hm : m' ∈ L.marks m)
    (hx : L.marking.slotVariable (τ x) = X m) (hl : L.marking'.slotVariable (σ x) = X l) :
    m' = l := by
  obtain ⟨x₀, hx₀⟩ := M.marking.exists_endVariable_eq (.inl (τ x))
  obtain ⟨l₀, hl₀⟩ := M.marking'.exists_endVariable_eq (.inl (σ x))
  have hr : C.left.retract x₀ = m := X_injective (((rename_X C.left.retract x₀).symm.trans
    (congrArg (rename C.left.retract) hx₀.symm)).trans
      ((C.left.slotVariable_retract (τ x)).trans hx))
  have hr' : C.right.retract l₀ = l := X_injective (((rename_X C.right.retract l₀).symm.trans
    (congrArg (rename C.right.retract) hl₀.symm)).trans
      ((C.right.slotVariable_retract (σ x)).trans hl))
  cases h₀ : M.marks x₀ with
  | none =>
    obtain ⟨m₀, rfl⟩ := C.mem_range_mark x₀ h₀
    rw [C.left.retract_mark] at hr
    rw [C.marks_eq_none, hr] at h₀
    rw [h₀] at hm
    cases hm
  | some x₁ =>
    obtain rfl := h x x₀ x₁ l₀ h₀ hx₀ hl₀
    have := C.retract_mem x₀ x₁ h₀
    rw [hr, hr'] at this
    exact Option.some.inj (hm.symm.trans this)

theorem isMove {m : ReidemeisterMove D D'} (h : M.IsMove m) : L.IsMove m := by
  cases m with
  | one m => exact C.isPrescribed h
  | two m => exact C.isPrescribed h
  | three m => exact ⟨C.isPrescribed h.1, fun x => C.follows (τ := id) h.2 x⟩
  | mirrorThree m => exact ⟨C.isPrescribed h.1, fun x => C.follows h.2 x⟩

/-- The inside decides whether a step makes a replacement. -/
theorem isMadeBy {step : MovieStep D D'} (h : M.IsMadeBy step) : L.IsMadeBy step := by
  cases step with
  | relabel e => exact C.isPrescribed h
  | move m => exact C.isMove h
  | unmove m => exact C.symm.isMove h
  | birth => exact C.isPrescribed h
  | death => exact C.symm.isPrescribed h
  | saddle => exact ⟨C.isPrescribed h.1, C.hasInnerArcsAt h.2.1, C.symm.hasInnerArcsAt h.2.2⟩

end InsideComparison

/-- The arcs inside of a refinement are those of the coarser replacement. -/
def Refinement.innerArcEquiv {L M : DiagramMatching D D'} (R : L.Refinement M) :
    {j // L.arcs j = none} ≃ {j // M.arcs j = none} :=
  Equiv.ofBijective (fun j => ⟨R.left.arc j.1, R.arc_eq_none j.1 j.2⟩)
    ⟨fun a b h => Subtype.ext (R.left.strictMono_arc.injective (congrArg Subtype.val h)),
      fun ⟨j, hj⟩ => by
        obtain ⟨i, rfl⟩ : j ∈ Set.range R.left.arc := by
          by_contra h
          obtain ⟨j', -, hj'⟩ := R.exists_arc_mem j h
          rw [hj] at hj'
          cases hj'
        refine ⟨⟨i, Option.eq_none_iff_forall_ne_some.2 fun i' hi => ?_⟩, rfl⟩
        have := R.arc_mem i i' hi
        rw [hj] at this
        cases this⟩

/-- A refinement keeps the inside. -/
def Refinement.insideComparison {L M : DiagramMatching D D'} (R : L.Refinement M) :
    L.InsideComparison M where
  left := R.left.markProjection
  right := R.right.markProjection
  crossings_eq := R.crossings_eq
  mark_mem := R.mark_mem
  retract_mem := R.retract_mem
  mem_range_mark := R.mem_range_mark
  mem_range_mark' := R.mem_range_mark'
  innerArc := R.innerArcEquiv
  get_innerArc j := R.arcs_get_mark j.1 j.2
  innerArc' := R.symm.innerArcEquiv
  get_innerArc' j := R.arcs_get_mark' j.1 j.2
  slotVariable_mark := R.slotVariable_mark
  slotVariable_mark' := R.slotVariable_mark'

/-- A renaming keeps the inside. -/
def Renamed.insideComparison {L L' : DiagramMatching D D'} (Q : L.Renamed L') :
    L'.InsideComparison L where
  left :=
    ⟨Q.left.mark.symm, Q.left.mark, Q.left.mark.apply_symm_apply,
      fun m => (Q.left_follows.toMark m).trans
        (by rcases L.marking.toMark m with ⟨y, hy⟩ | f <;> rfl),
      fun y => (Q.slotVariable_left y).symm⟩
  right :=
    ⟨Q.right.mark.symm, Q.right.mark, Q.right.mark.apply_symm_apply,
      fun m => (Q.right_follows.toMark m).trans
        (by rcases L.marking'.toMark m with ⟨y, hy⟩ | f <;> rfl),
      fun y => (Q.slotVariable_right y).symm⟩
  crossings_eq := Q.crossings_eq.symm
  mark_mem m m' h := (Q.mark_mem _ _).1 (by simpa using h)
  retract_mem x x' h := (Q.mark_mem x x').2 h
  mem_range_mark x _ := Q.left.mark.symm.surjective x
  mem_range_mark' x _ := Q.right.mark.symm.surjective x
  innerArc := (Q.left.arc.subtypeEquiv fun j => (Q.arcs_eq_none_iff j).symm).symm
  get_innerArc j := by
    obtain ⟨i, hi⟩ := Q.left.arc.surjective j.1
    show L.marking.arcs.get (Q.left.arc.symm j.1) = _
    rw [← hi, Equiv.symm_apply_apply, Q.left.get_arc]
    simp [Prod.map, rename_rename]
  innerArc' := (Q.right.arc.subtypeEquiv fun j => (Q.arcs_symm_eq_none_iff j).symm).symm
  get_innerArc' j := by
    obtain ⟨i, hi⟩ := Q.right.arc.surjective j.1
    show L.marking'.arcs.get (Q.right.arc.symm j.1) = _
    rw [← hi, Equiv.symm_apply_apply, Q.right.get_arc]
    simp [Prod.map, rename_rename]
  slotVariable_mark c k _ := by
    refine Eq.trans ?_ (congrArg _ (Q.slotVariable_left (c, k))).symm
    simp [rename_rename]; rfl
  slotVariable_mark' c k _ := by
    refine Eq.trans ?_ (congrArg _ (Q.slotVariable_right (c, k))).symm
    simp [rename_rename]; rfl

variable {L M : DiagramMatching D D'} {step : MovieStep D D'}

/-- A coarser replacement is made by the step that makes the finer one. -/
theorem Refinement.isMadeBy (R : L.Refinement M) (h : M.IsMadeBy step) : L.IsMadeBy step :=
  R.insideComparison.isMadeBy h

/-- A renamed replacement is made by the step that makes the first. -/
theorem Renamed.isMadeBy (Q : L.Renamed M) (h : L.IsMadeBy step) : M.IsMadeBy step :=
  Q.insideComparison.isMadeBy h

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
