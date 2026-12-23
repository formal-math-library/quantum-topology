import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.FilledCollapse
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.Inside
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.OutsideCollapse

/-!
# Pieces that collapse outside give diagrams that collapse outside

Where the markings of the pieces of two cut diagrams collapse so that only matched marks and arcs
are added, and matched ones go to matched ones, the replacement of the finer markings collapses
outside onto that of the coarser. Which of the marks set equal to a boundary point stands for it
may be chosen: it is the one at which the inside ends.

## Main definitions

* `MarkingMatching.CollapsesOutside`;
* `FilledMarking.outsideCollapse`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open ArcCode BarNatan CutMarking

lemma mem_congrPEquiv {α α' β β' : Type*} (e : α ≃ α') (e' : β ≃ β') (f : α ≃. β) (a : α) (b : β) :
    e' b ∈ congrPEquiv e e' f (e a) ↔ b ∈ f a := by
  simp [Option.mem_def, congrPEquiv_apply]

lemma Marking.Collapse.injective_mark {b : ℕ} {T : VirtualTangleDiagram b} {μ ν : Marking T}
    (C : Marking.Collapse μ ν) : Function.Injective C.mark := fun m m' h => by
  simpa [C.retract_mark] using congrArg C.retract h

namespace MarkingMatching

variable {b : ℕ} {T T' : VirtualTangleDiagram b}

/-- The matching `M` of finer markings collapses onto `M₀` outside only: what is added is matched,
and matched marks are set equal to matched marks or to one boundary point. Each boundary point is
kept as `P` says, by itself or by a mark set equal to it, and the inside ends at kept points. -/
structure CollapsesOutside {μ ν : Marking T} {μ' ν' : Marking T'} (C : Marking.Collapse μ ν)
    (C' : Marking.Collapse μ' ν') (P : Fin b → ν.InternalMark ⊕ Fin b)
    (P' : Fin b → ν'.InternalMark ⊕ Fin b) (M₀ : MarkingMatching μ μ')
    (M : MarkingMatching ν ν') : Prop where
  retract_point : ∀ j, Sum.elim C.retract Sum.inr (P j) = .inr j
  retract_point' : ∀ j, Sum.elim C'.retract Sum.inr (P' j) = .inr j
  point_mem : ∀ j, Sum.LiftRel (fun x x' => x' ∈ M.marks x) Eq (P j) (P' j)
  crossings_eq : M₀.crossings = M.crossings
  marks_iff : ∀ m m', C'.mark m' ∈ M.marks (C.mark m) ↔ m' ∈ M₀.marks m
  retract_mem : ∀ x x', x' ∈ M.marks x →
    Sum.LiftRel (fun m m' => m' ∈ M₀.marks m) Eq (C.retract x) (C'.retract x')
  innerEnd_mem : ∀ e v, M.innerEnd e = ν.pointOf v →
    v ∈ Set.range (Sum.elim (Sum.inl ∘ C.mark) P)
  arcs_iff : ∀ j j', C'.arc j' ∈ M.arcs (C.arc j) ↔ j' ∈ M₀.arcs j
  mem_range_arc : ∀ j j', j' ∈ M.arcs j → (j ∈ Set.range C.arc ↔ j' ∈ Set.range C'.arc)
  arcs_ne_none : ∀ j, j ∉ Set.range C.arc → M.arcs j ≠ none
  arcs_symm_ne_none : ∀ j', j' ∉ Set.range C'.arc → M.arcs.symm j' ≠ none

/-- A matching collapses outside onto itself. -/
lemma collapsesOutside_self {μ : Marking T} {μ' : Marking T'} (M : MarkingMatching μ μ') :
    CollapsesOutside (Marking.Collapse.refl μ) (Marking.Collapse.refl μ') Sum.inr Sum.inr M M where
  retract_point _ := rfl
  retract_point' _ := rfl
  point_mem _ := .inr rfl
  crossings_eq := rfl
  marks_iff _ _ := Iff.rfl
  retract_mem _ _ h := .inl h
  innerEnd_mem _ v _ := ⟨v, by cases v <;> rfl⟩
  arcs_iff _ _ := Iff.rfl
  mem_range_arc j j' _ := iff_of_true ⟨j, rfl⟩ ⟨j', rfl⟩
  arcs_ne_none j h := absurd ⟨j, rfl⟩ h
  arcs_symm_ne_none j h := absurd ⟨j, rfl⟩ h

/-- A marking given twice, all matched, collapses outside onto every one it collapses onto. -/
lemma collapsesOutside_refl {μ ν : Marking T} (C : Marking.Collapse μ ν) :
    CollapsesOutside C C Sum.inr Sum.inr (MarkingMatching.refl μ) (MarkingMatching.refl ν) where
  retract_point _ := rfl
  retract_point' _ := rfl
  point_mem _ := .inr rfl
  crossings_eq := rfl
  marks_iff m m' := by simp [MarkingMatching.refl, C.injective_mark.eq_iff]
  retract_mem x x' h := by
    obtain rfl : x = x' := by simpa [MarkingMatching.refl] using h
    rcases C.retract x with m | j
    · exact .inl (by simp [MarkingMatching.refl])
    · exact .inr rfl
  innerEnd_mem e := by
    rcases e with ⟨y, hy⟩ | ⟨⟨j, hj⟩, q⟩
    · simp [MarkingMatching.refl] at hy
    · simp [MarkingMatching.refl] at hj
  arcs_iff j j' := by simp [MarkingMatching.refl, C.injective_arc.eq_iff]
  mem_range_arc j j' h := by
    obtain rfl : j = j' := by simpa [MarkingMatching.refl] using h
    rfl
  arcs_ne_none j _ := by simp [MarkingMatching.refl]
  arcs_symm_ne_none j _ := by simp [MarkingMatching.refl]

end MarkingMatching

namespace FilledMarking

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : LinkDiagram} {c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
  {c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D')}
  {hdir : A.IsDirected (fun i => (T i).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {hdir' : A.IsDirected (fun i => (T' i).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D').isInward}
  {μ ν : ∀ i, Marking (T i)} {μ' ν' : ∀ i, Marking (T' i)}
  (F₀ : FilledMarking c hdir μ) (F : FilledMarking c hdir ν) (C : ∀ i, Marking.Collapse (μ i) (ν i))
  (F₀' : FilledMarking c' hdir' μ') (F' : FilledMarking c' hdir' ν')
  (C' : ∀ i, Marking.Collapse (μ' i) (ν' i))
  (hin : ∀ i, (T' i).isInward = (T i).isInward)
  (hl : (VirtualTangleDiagram.ofLinkDiagram D').isInward =
    (VirtualTangleDiagram.ofLinkDiagram D).isInward)
  {P : ∀ i, Fin (k i) → (ν i).InternalMark ⊕ Fin (k i)}
  {P' : ∀ i, Fin (k i) → (ν' i).InternalMark ⊕ Fin (k i)}
  {M₀ : ∀ i, MarkingMatching (μ i) (μ' i)} {M : ∀ i, MarkingMatching (ν i) (ν' i)}
  (hM : ∀ i, MarkingMatching.CollapsesOutside (C i) (C' i) (P i) (P' i) (M₀ i) (M i))

/-- A name among those of the finer markings, a point at a hole being kept as `P` says. -/
def nameMarkAt (P : ∀ i, Fin (k i) → (ν i).InternalMark ⊕ Fin (k i)) : Name A μ → Name A ν :=
  Sum.elim (fun y => pieceName y.1 (P y.1 y.2)) fun m => nameMark C (.inr m)

include hM in
lemma nameRetract_nameMarkAt (n : Name A μ) : nameRetract C (nameMarkAt C P n) = n := by
  rcases n with ⟨i, j⟩ | a | ⟨i, m⟩
  · have h := (hM i).retract_point j
    show nameRetract C (pieceName i (P i j)) = _
    rcases hP : P i j with x | j' <;> rw [hP] at h
    · show Sum.elim _ _ ((C i).retract x) = _
      rw [show (C i).retract x = .inr j from h]
      rfl
    · obtain rfl : j' = j := Sum.inr.inj h
      rfl
  · rfl
  · show Sum.elim _ _ ((C i).retract ((C i).mark m)) = _
    rw [(C i).retract_mark]
    rfl

include hM in
lemma nameRetract_nameMarkAt' (n : Name A μ') : nameRetract C' (nameMarkAt C' P' n) = n := by
  rcases n with ⟨i, j⟩ | a | ⟨i, m⟩
  · have h := (hM i).retract_point' j
    show nameRetract C' (pieceName i (P' i j)) = _
    rcases hP : P' i j with x | j' <;> rw [hP] at h
    · show Sum.elim _ _ ((C' i).retract x) = _
      rw [show (C' i).retract x = .inr j from h]
      rfl
    · obtain rfl : j' = j := Sum.inr.inj h
      rfl
  · rfl
  · show Sum.elim _ _ ((C' i).retract ((C' i).mark m)) = _
    rw [(C' i).retract_mark]
    rfl

include hM in
lemma nameMarkAt_mem {n : Name A μ} {n' : Name A μ'} (h : n' ∈ namesPEquiv M₀ n) :
    nameMarkAt C' P' n' ∈ namesPEquiv M (nameMarkAt C P n) := by
  rcases n with ⟨i, j⟩ | a | ⟨i, m⟩
  · obtain rfl : Sum.inl ⟨i, j⟩ = n' := Option.some.inj h
    show pieceName i (P' i j) ∈ namesPEquiv M (pieceName i (P i j))
    have hp := (hM i).point_mem j
    generalize P i j = v, P' i j = v' at hp
    rcases hp with ⟨hx⟩ | rfl
    · exact (namesPEquiv_piece i _ _).2 ⟨_, hx, rfl⟩
    · rfl
  · obtain rfl : Sum.inr (Sum.inl a) = n' := Option.some.inj h
    rfl
  · obtain ⟨m', hm, rfl⟩ := (namesPEquiv_piece i m n').1 h
    exact (namesPEquiv_piece i _ _).2 ⟨_, ((hM i).marks_iff m m').2 hm, rfl⟩

include hM in
lemma nameRetract_mem {n : Name A ν} {n' : Name A ν'} (h : n' ∈ namesPEquiv M n) :
    nameRetract C' n' ∈ namesPEquiv M₀ (nameRetract C n) := by
  rcases n with y | a | ⟨i, x⟩
  · obtain rfl : Sum.inl y = n' := Option.some.inj h
    rfl
  · obtain rfl : Sum.inr (Sum.inl a) = n' := Option.some.inj h
    rfl
  · obtain ⟨x', hx, rfl⟩ := (namesPEquiv_piece i x n').1 h
    have := (hM i).retract_mem x x' hx
    simp only [nameRetract]
    rcases hr : (C i).retract x with m | j <;> rcases hr' : (C' i).retract x' with m' | j' <;>
      rw [hr, hr'] at this
    · obtain ⟨hm⟩ | _ := this
      exact (namesPEquiv_piece i m _).2 ⟨m', hm, rfl⟩
    · nomatch this
    · nomatch this
    · cases this with
      | inr h => subst h; rfl

include hM in
lemma arcNameMark_mem_iff (r : ArcName A (VirtualTangleDiagram.ofLinkDiagram D) μ)
    (r' : ArcName A (VirtualTangleDiagram.ofLinkDiagram D') μ') :
    arcNameMark C' r' ∈ arcNamesPEquiv hin hl M (arcNameMark C r) ↔
      r' ∈ arcNamesPEquiv hin hl M₀ r := by
  rcases r with ⟨i, a⟩ | z
  · rcases r' with ⟨i', a'⟩ | z'
    · simp only [arcNamesPEquiv, arcNameMark, sumPEquiv, sigmaPEquiv, PEquiv.coe_mk,
        Sum.map_inl, Sum.elim_inl, Sigma.map, id, Option.mem_def, Option.map_map,
        Option.map_eq_some_iff, Function.comp_apply, Sum.inl.injEq, Sigma.mk.injEq]
      constructor
      · rintro ⟨x, hx, rfl, e⟩
        obtain rfl := eq_of_heq e
        exact ⟨a', ((hM i).arcs_iff a a').1 hx, rfl, .rfl⟩
      · rintro ⟨x, hx, rfl, e⟩
        obtain rfl := eq_of_heq e
        exact ⟨_, ((hM i).arcs_iff a x).2 hx, rfl, .rfl⟩
    · simp [arcNamesPEquiv, arcNameMark, sumPEquiv, PEquiv.coe_mk]
  · rcases r' with p' | z' <;>
      simp [arcNamesPEquiv, arcNameMark, sumPEquiv, PEquiv.coe_mk]

/-- Where the matchings of the pieces collapse outside, so does the replacement. -/
def outsideCollapse :
    DiagramMatching.OutsideCollapse
      ((F₀.lift F₀' hin hl M₀).toReplacement F₀.circleMarks_pos F₀'.circleMarks_pos)
      ((F.lift F' hin hl M).toReplacement F.circleMarks_pos F'.circleMarks_pos) where
  left :=
    { collapse F₀ F C with
      mark := F.mark ∘ nameMarkAt C P ∘ F₀.mark.symm
      retract_mark := fun m => by
        obtain ⟨n, rfl⟩ := F₀.mark.surjective m
        show F₀.mark (nameRetract C (F.mark.symm (F.mark
          (nameMarkAt C P (F₀.mark.symm (F₀.mark n)))))) = _
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, nameRetract_nameMarkAt C C' hM] }
  right :=
    { collapse F₀' F' C' with
      mark := F'.mark ∘ nameMarkAt C' P' ∘ F₀'.mark.symm
      retract_mark := fun m => by
        obtain ⟨n, rfl⟩ := F₀'.mark.surjective m
        show F₀'.mark (nameRetract C' (F'.mark.symm (F'.mark
          (nameMarkAt C' P' (F₀'.mark.symm (F₀'.mark n)))))) = _
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, nameRetract_nameMarkAt' C C' hM] }
  crossings_eq := congrArg (congrPEquiv c.crossing c'.crossing)
    (congrArg sigmaPEquiv (funext fun i => (hM i).crossings_eq))
  marks_iff m m' := by
    obtain ⟨n, rfl⟩ := F₀.mark.surjective m
    obtain ⟨n', rfl⟩ := F₀'.mark.surjective m'
    show F'.mark (nameMarkAt C' P' (F₀'.mark.symm _)) ∈
        congrPEquiv F.mark F'.mark _ (F.mark (nameMarkAt C P (F₀.mark.symm _))) ↔
      F₀'.mark n' ∈ congrPEquiv F₀.mark F₀'.mark _ (F₀.mark n)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, mem_congrPEquiv, mem_congrPEquiv]
    refine ⟨fun h => ?_, nameMarkAt_mem C C' hM⟩
    have h' := nameRetract_mem C C' hM h
    rwa [nameRetract_nameMarkAt C C' hM, nameRetract_nameMarkAt' C C' hM] at h'
  retract_mem x x' h := by
    obtain ⟨n, rfl⟩ := F.mark.surjective x
    obtain ⟨n', rfl⟩ := F'.mark.surjective x'
    show F₀'.mark (nameRetract C' (F'.mark.symm _)) ∈
      congrPEquiv F₀.mark F₀'.mark _ (F₀.mark (nameRetract C (F.mark.symm _)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (mem_congrPEquiv _ _ _ _ _).2
      (nameRetract_mem C C' hM ((mem_congrPEquiv _ _ _ _ _).1 h))
  isBoundary_mem x := by
    rintro ⟨e, he, hv⟩
    let mk := F.mark ∘ nameMarkAt C P ∘ F₀.mark.symm
    have key : ∀ (i : Fin d) (u : (ν i).Ring), (ν i).IsPoint u →
        (∀ v, u = (ν i).pointOf v → v ∈ Set.range (Sum.elim (Sum.inl ∘ (C i).mark) (P i))) →
        F.piecePoint i u = X x → x ∈ Set.range mk := by
      intro i u hp hin' hx
      obtain ⟨v, rfl⟩ : ∃ v, u = (ν i).pointOf v := by
        rcases hp with ⟨m, rfl⟩ | ⟨j, rfl⟩
        exacts [⟨.inl m, rfl⟩, ⟨.inr j, rfl⟩]
      have hv : X (F.mark (pieceName i v)) = (X x : F.marking.Ring) := by
        rcases v with m | j
        exacts [(F.piecePoint_X i m).symm.trans hx, (F.piecePoint_C_X i j).symm.trans hx]
      obtain rfl := X_injective hv
      obtain ⟨m₀ | j, rfl⟩ := hin' v rfl
      · exact ⟨F₀.mark (.inr (.inr ⟨i, m₀⟩)), congrArg (F.mark ∘ nameMarkAt C P)
          (F₀.mark.symm_apply_apply _)⟩
      · exact ⟨F₀.mark (.inl ⟨i, j⟩), congrArg (F.mark ∘ nameMarkAt C P)
          (F₀.mark.symm_apply_apply _)⟩
    rcases e with ⟨w, s⟩ | ⟨j, q⟩
    · obtain ⟨⟨i, a⟩, rfl⟩ := c.crossing.surjective w
      have ha : (M i).crossings a = none := by
        change congrPEquiv c.crossing c'.crossing _ _ = none at he
        rw [congrPEquiv_apply] at he
        exact Option.map_eq_none_iff.1 (Option.map_eq_none_iff.1 he)
      change F.marking.slotVariable (_, s) = X x at hv
      rw [F.slotVariable_crossing] at hv
      exact key i _ ((ν i).isPoint_slotVariable _)
        (fun v hv => (hM i).innerEnd_mem (.inl ⟨(a, s), ha⟩) v hv) hv
    · obtain ⟨r, rfl⟩ := F.arcEquiv.surjective j
      change congrPEquiv F.arcEquiv F'.arcEquiv _ _ = none at he
      rw [congrPEquiv_apply, Option.map_eq_none_iff] at he
      change (if q then (F.marking.arcs.get _).1 else (F.marking.arcs.get _).2) = X x at hv
      rw [F.get_arcEquiv] at hv
      rcases r with ⟨i, a⟩ | z | o
      · have ha := Option.map_eq_none_iff.1 (Option.map_eq_none_iff.1 he)
        cases q
        · exact key i _ ((ν i).isPoint_arc a).2
            (fun v hv => (hM i).innerEnd_mem (.inr (⟨a, ha⟩, false)) v hv) hv
        · exact key i _ ((ν i).isPoint_arc a).1
            (fun v hv => (hM i).innerEnd_mem (.inr (⟨a, ha⟩, true)) v hv) hv
      · exact absurd he (Option.some_ne_none _)
      · exact absurd he (Option.some_ne_none _)
  arcs_iff j j' := by
    obtain ⟨r, rfl⟩ := F₀.arcEquiv.surjective j
    obtain ⟨r', rfl⟩ := F₀'.arcEquiv.surjective j'
    show F'.arcEquiv (arcNameMark C' (F₀'.arcEquiv.symm _)) ∈
        congrPEquiv F.arcEquiv F'.arcEquiv _ (F.arcEquiv (arcNameMark C (F₀.arcEquiv.symm _))) ↔
      F₀'.arcEquiv r' ∈ congrPEquiv F₀.arcEquiv F₀'.arcEquiv _ (F₀.arcEquiv r)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (mem_congrPEquiv _ _ _ _ _).trans
      ((arcNameMark_mem_iff C C' hin hl hM r r').trans (mem_congrPEquiv _ _ _ _ _).symm)
  mem_range_arc j j' h := by
    obtain ⟨r, rfl⟩ := F.arcEquiv.surjective j
    obtain ⟨r', rfl⟩ := F'.arcEquiv.surjective j'
    have h' := (mem_congrPEquiv _ _ _ _ _).1 h
    show F.arcEquiv r ∈ Set.range (F.arcEquiv ∘ arcNameMark C ∘ F₀.arcEquiv.symm) ↔
      F'.arcEquiv r' ∈ Set.range (F'.arcEquiv ∘ arcNameMark C' ∘ F₀'.arcEquiv.symm)
    simp only [Set.range_comp, Equiv.range_eq_univ, Set.image_univ,
      F.arcEquiv.injective.mem_set_image, F'.arcEquiv.injective.mem_set_image]
    rcases r with ⟨i, a⟩ | z
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h'
      obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.1 hp
      simpa [arcNameMark, Sigma.map] using (hM i).mem_range_arc a a' ha
    · obtain ⟨z', -, rfl⟩ := Option.map_eq_some_iff.1 h'
      simp [arcNameMark]
  arcs_ne_none j hj := by
    obtain ⟨r, rfl⟩ := F.arcEquiv.surjective j
    show congrPEquiv F.arcEquiv F'.arcEquiv _ (F.arcEquiv r) ≠ none
    rw [congrPEquiv_apply, Ne, Option.map_eq_none_iff]
    rcases r with ⟨i, a⟩ | z
    · refine fun h => (hM i).arcs_ne_none a (fun ⟨b, hb⟩ => hj ⟨F₀.arcEquiv (.inl ⟨i, b⟩), ?_⟩)
        (Option.map_eq_none_iff.1 (Option.map_eq_none_iff.1 h))
      simp [collapse, arcNameMark, Sigma.map, hb]
      rfl
    · exact absurd ⟨F₀.arcEquiv (.inr z), by simp [collapse, arcNameMark]; rfl⟩ hj
  arcs_symm_ne_none j' hj := by
    obtain ⟨r, rfl⟩ := F'.arcEquiv.surjective j'
    show (congrPEquiv F.arcEquiv F'.arcEquiv _).symm (F'.arcEquiv r) ≠ none
    rw [congrPEquiv_symm, congrPEquiv_apply, Ne, Option.map_eq_none_iff]
    rcases r with ⟨i, a⟩ | z
    · refine fun h => (hM i).arcs_symm_ne_none a (fun ⟨b, hb⟩ => hj
        ⟨F₀'.arcEquiv (.inl ⟨i, b⟩), ?_⟩) (Option.map_eq_none_iff.1 (Option.map_eq_none_iff.1 h))
      simp [collapse, arcNameMark, Sigma.map, hb]
      rfl
    · exact absurd ⟨F₀'.arcEquiv (.inr z), by simp [collapse, arcNameMark]; rfl⟩ hj

end FilledMarking

end Canon.LinkHomology.KhovanovRozansky

end
