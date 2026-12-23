import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.PieceCollapse
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.Collapse

/-!
# Filled markings collapse with their pieces

Where the markings of the pieces of a cut diagram collapse, so do the markings filled from them:
each piece's marks go where its collapse sends them, a boundary point being the mark at its hole.
Where two such diagrams are matched and the collapses are inside, the local replacement collapses.

## Main definitions

* `FilledMarking.collapse`: the collapse of the filled marking;
* `FilledMarking.replacementCollapse`: that of the replacement.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open ArcCode BarNatan CutMarking

section Restriction

variable {α α' β β' γ γ' δ δ' : Type*}

/-- The partial bijection `f'` is `f` carried along two maps: it matches images as `f` does and
nothing else. -/
def IsRestrictionAlong (u : α → β) (u' : α' → β') (f : α ≃. α') (f' : β ≃. β') : Prop :=
  (∀ a a', u' a' ∈ f' (u a) ↔ a' ∈ f a) ∧
    ∀ b b', b' ∈ f' b → b ∈ Set.range u ∧ b' ∈ Set.range u'

lemma isRestrictionAlong_id (f : α ≃. α') : IsRestrictionAlong id id f f :=
  ⟨fun _ _ => Iff.rfl, fun b b' _ => ⟨⟨b, rfl⟩, ⟨b', rfl⟩⟩⟩

lemma isRestrictionAlong_bot (u : α → β) (u' : α' → β') :
    IsRestrictionAlong u u' (⊥ : α ≃. α') (⊥ : β ≃. β') :=
  ⟨fun a a' => by simp, fun b b' h => by simp at h⟩

lemma IsRestrictionAlong.sum {u : α → β} {u' : α' → β'} {f : α ≃. α'} {f' : β ≃. β'}
    {v : γ → δ} {v' : γ' → δ'} {g : γ ≃. γ'} {g' : δ ≃. δ'} (hf : IsRestrictionAlong u u' f f')
    (hg : IsRestrictionAlong v v' g g') :
    IsRestrictionAlong (Sum.map u v) (Sum.map u' v') (sumPEquiv f g) (sumPEquiv f' g') := by
  constructor
  · rintro (a | c) (a' | c') <;>
      simp [sumPEquiv, PEquiv.coe_mk, Option.map_eq_some_iff]
    · exact hf.1 a a'
    · exact hg.1 c c'
  · rintro (b | e) x h
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨⟨a, rfl⟩, ⟨a', rfl⟩⟩ := hf.2 b b' hb
      exact ⟨⟨.inl a, rfl⟩, ⟨.inl a', rfl⟩⟩
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨⟨a, rfl⟩, ⟨a', rfl⟩⟩ := hg.2 e b' hb
      exact ⟨⟨.inr a, rfl⟩, ⟨.inr a', rfl⟩⟩

lemma IsRestrictionAlong.sigma {ι : Type*} {X X' Y Y' : ι → Type*} {u : ∀ i, X i → Y i}
    {u' : ∀ i, X' i → Y' i} {f : ∀ i, X i ≃. X' i} {f' : ∀ i, Y i ≃. Y' i}
    (h : ∀ i, IsRestrictionAlong (u i) (u' i) (f i) (f' i)) :
    IsRestrictionAlong (Sigma.map id u) (Sigma.map id u') (sigmaPEquiv f) (sigmaPEquiv f') := by
  constructor
  · rintro ⟨i, a⟩ ⟨j, a'⟩
    constructor <;> intro hm <;> obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.1 hm <;>
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e <;> obtain rfl := eq_of_heq e
    · exact Option.map_eq_some_iff.2 ⟨a', ((h _).1 a a').1 hz, rfl⟩
    · exact Option.map_eq_some_iff.2 ⟨u' _ z, ((h _).1 a z).2 hz, rfl⟩
  · rintro ⟨i, b⟩ x hm
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.1 hm
    obtain ⟨⟨a, rfl⟩, ⟨a', rfl⟩⟩ := (h i).2 b b' hb
    exact ⟨⟨⟨i, a⟩, rfl⟩, ⟨⟨i, a'⟩, rfl⟩⟩

lemma IsRestrictionAlong.congr {u : α → β} {u' : α' → β'} {f : α ≃. α'} {f' : β ≃. β'}
    (h : IsRestrictionAlong u u' f f') (e₀ : α ≃ γ) (e₀' : α' ≃ γ') (e : β ≃ δ) (e' : β' ≃ δ') :
    IsRestrictionAlong (e ∘ u ∘ e₀.symm) (e' ∘ u' ∘ e₀'.symm) (congrPEquiv e₀ e₀' f)
      (congrPEquiv e e' f') := by
  constructor
  · intro c c'
    obtain ⟨a, rfl⟩ := e₀.surjective c
    obtain ⟨a', rfl⟩ := e₀'.surjective c'
    simpa [congrPEquiv_apply, Option.mem_def, Option.map_eq_some_iff] using h.1 a a'
  · intro b x hm
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [Option.mem_def, congrPEquiv_apply, Option.map_eq_some_iff] at hm
    obtain ⟨b', hb, rfl⟩ := hm
    obtain ⟨⟨a, rfl⟩, ⟨a', rfl⟩⟩ := h.2 b b' hb
    exact ⟨⟨e₀ a, by simp⟩, ⟨e₀' a', by simp⟩⟩

end Restriction

/-- The matching `M` of finer markings is `M₀` of coarser ones, with all that was added inside. -/
def MarkingMatching.Collapses {b : ℕ} {T T' : VirtualTangleDiagram b} {μ ν : Marking T}
    {μ' ν' : Marking T'} (C : Marking.Collapse μ ν) (C' : Marking.Collapse μ' ν')
    (M₀ : MarkingMatching μ μ') (M : MarkingMatching ν ν') : Prop :=
  M₀.crossings = M.crossings ∧ IsRestrictionAlong C.mark C'.mark M₀.marks M.marks ∧
    IsRestrictionAlong C.arc C'.arc M₀.arcs M.arcs

namespace MarkingMatching

variable {b : ℕ} {T T' : VirtualTangleDiagram b}

lemma collapses_bot {μ ν : Marking T} {μ' ν' : Marking T'} (C : Marking.Collapse μ ν)
    (C' : Marking.Collapse μ' ν') :
    Collapses C C' (⊥ : MarkingMatching μ μ') (⊥ : MarkingMatching ν ν') :=
  ⟨rfl, isRestrictionAlong_bot _ _, isRestrictionAlong_bot _ _⟩

lemma collapses_refl {μ : Marking T} {μ' : Marking T'} (M : MarkingMatching μ μ') :
    Collapses (Marking.Collapse.refl μ) (Marking.Collapse.refl μ') M M :=
  ⟨rfl, isRestrictionAlong_id _, isRestrictionAlong_id _⟩

end MarkingMatching

namespace FilledMarking

section Lines

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : ArcCode k l} {T : ∀ i, VirtualTangleDiagram (k i)}
  {D : VirtualTangleDiagram l} {c : Cut A T D}
  {hdir : A.IsDirected (fun i => (T i).isInward) D.isInward}
  {μ ν : ∀ i, Marking (T i)}

/-- The line of an edge or free circle of the diagram. -/
def diagramLine (c : Cut A T D) :
    DiagramEdge D ⊕
        Fin D.numFreeCircles →
      Quotient (joinedSetoid A T) ⊕ (Fin A.numFreeCircles ⊕ Σ i, Fin (T i).numFreeCircles) :=
  Sum.elim (fun x => .inl (Quotient.mk _ (remainingIncl k ((place c).symm x.1))))
    fun f => circleLine (c.circle.symm f)

include μ in
lemma diagramLine_injective : Function.Injective (diagramLine c) := by
  rintro (x | f) (x' | f') h
  · exact congrArg Sum.inl (lineOf_inl_injective c μ h)
  · exact absurd h.symm (circleLine_ne_lineOf_inl c μ (c.circle.symm f') x)
  · exact absurd h (circleLine_ne_lineOf_inl c μ (c.circle.symm f) x')
  · exact congrArg Sum.inr (c.circle.symm.injective (circleLine_injective h))

/-- A name is on the line of the edge or circle of its mark. -/
lemma lineOf_mark (F : FilledMarking c hdir ν) (n : Name A ν) :
    lineOf c ν (.inr n) = diagramLine c (F.marking.itemLine (.inr (F.mark n))) := by
  rcases h : F.mark n with ⟨x, i⟩ | p
  · have hs : F.marking.next.SameCycle (Sum.map id F.mark (.inl x))
        (Sum.map id F.mark (.inr n)) := by
      show F.marking.next.SameCycle (.inl x) (.inr (F.mark n))
      rw [h]
      exact F.marking.sameCycle_of_itemLine_eq_inl rfl
    obtain ⟨e, he⟩ := hs.exists_nat_pow_eq
    have key : ∀ (e : ℕ) z, (F.marking.next ^ e) (Sum.map id F.mark z) =
        Sum.map id F.mark ((successor c hdir ν ^ e) z) := by
      intro e
      induction e with
      | zero => exact fun z => rfl
      | succ e ih =>
        intro z
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, F.next_eq]
    rw [key] at he
    have hz := Sum.map_injective.2 ⟨Function.injective_id, F.mark.injective⟩ he
    have hc : (successor c hdir ν).SameCycle (.inl x) (.inr n) := ⟨(e : ℤ), by simpa using hz⟩
    exact (lineOf_eq_of_sameCycle c hdir ν hc).symm
  · exact F.lineOf_eq n p h

end Lines

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T : ∀ i, VirtualTangleDiagram (k i)}
  {D : LinkDiagram} {c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
  {hdir : A.IsDirected (fun i => (T i).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {μ ν : ∀ i, Marking (T i)} (F₀ : FilledMarking c hdir μ) (F : FilledMarking c hdir ν)
  (C : ∀ i, Marking.Collapse (μ i) (ν i))

/-- The name to which a name is set equal. -/
def nameRetract : Name A ν → Name A μ
  | .inl y => .inl y
  | .inr (.inl a) => .inr (.inl a)
  | .inr (.inr p) => Sum.elim (fun m => .inr (.inr ⟨p.1, m⟩)) (fun j => .inl ⟨p.1, j⟩)
      ((C p.1).retract p.2)

/-- A name among those of the finer markings. -/
def nameMark : Name A μ → Name A ν :=
  Sum.map id (Sum.map id (Sigma.map id fun i => (C i).mark))

/-- An arc among those of the finer markings. -/
def arcNameMark : ArcName A (VirtualTangleDiagram.ofLinkDiagram D) μ →
    ArcName A (VirtualTangleDiagram.ofLinkDiagram D) ν :=
  Sum.map (Sigma.map id fun i => (C i).arc) id

lemma lineOf_nameRetract (n : Name A ν) :
    lineOf c μ (.inr (nameRetract C n)) = lineOf c ν (.inr n) := by
  rcases n with y | a | ⟨i, x⟩
  · rfl
  · rfl
  · have key : ∀ (ρ : ∀ i, Marking (T i)) (x : (ρ i).InternalMark),
        lineOf c ρ (.inr (.inr (.inr ⟨i, x⟩))) =
          Sum.map (fun e : DiagramEdge (T i) => Quotient.mk (joinedSetoid A T) (.inl ⟨i, e.1⟩))
            (fun f => .inr ⟨i, f⟩) ((ρ i).itemLine (.inr x)) := fun ρ x => by
      rcases x with x | x <;> rfl
    show lineOf c μ (.inr (Sum.elim _ _ ((C i).retract x))) = _
    have h := (C i).line_retract x
    rcases hx : (C i).retract x with m | j <;> rw [hx] at h
    · exact (key μ m).trans ((congrArg _ h).trans (key ν x).symm)
    · obtain ⟨e, he, hj⟩ := h
      rw [key ν x, he]
      show Sum.inl (Quotient.mk (joinedSetoid A T) (.inr (.inl ⟨i, j⟩))) = Sum.inl _
      refine congrArg Sum.inl (Quotient.sound ?_)
      have hswap : joinedSetoid A T (.inr (.inl ⟨i, j⟩)) (.inl ⟨i, .inr j⟩) :=
        .symm _ _ (.rel _ _ (.inr rfl))
      rcases hj with hj | hj
      · rw [hj]
        exact hswap
      · refine .trans _ _ _ hswap (.symm _ _ (.rel _ _ (.inl ?_)))
        show joined A T (.inl ⟨i, e.1⟩) = (Sum.inl ⟨i, .inr j⟩ : PiecePlace T 0)
        rw [← hj]
        rfl

include C in
lemma rename_piecePoint (i : Fin d) (p : (ν i).Ring) :
    rename (F₀.mark ∘ nameRetract C ∘ F.mark.symm) (F.piecePoint i p) =
      F₀.piecePoint i (Marking.collapsePoint (μ i) (ν i) (C i).retract p) := by
  suffices h : (rename (F₀.mark ∘ nameRetract C ∘ F.mark.symm)).toRingHom.comp (F.piecePoint i) =
      (F₀.piecePoint i).comp (Marking.collapsePoint (μ i) (ν i) (C i).retract) from
    RingHom.congr_fun h p
  refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
  · suffices h : ((rename (F₀.mark ∘ nameRetract C ∘ F.mark.symm)).toRingHom.comp
        (F.piecePoint i)).comp MvPolynomial.C = (F₀.piecePoint i).comp MvPolynomial.C from by
      rw [RingHom.comp_apply _ (Marking.collapsePoint _ _ _), Marking.collapsePoint_C]
      exact RingHom.congr_fun h r
    refine MvPolynomial.ringHom_ext (fun q => ?_) fun j => ?_
    · exact RingHom.congr_fun (Subsingleton.elim
        (((rename (F₀.mark ∘ nameRetract C ∘ F.mark.symm)).toRingHom.comp
          (F.piecePoint i)).comp (MvPolynomial.C.comp MvPolynomial.C))
        (((F₀.piecePoint i).comp MvPolynomial.C).comp MvPolynomial.C)) q
    · show rename _ (F.piecePoint i (MvPolynomial.C (X j))) =
        F₀.piecePoint i (MvPolynomial.C (X j))
      rw [piecePoint_C_X, piecePoint_C_X, rename_X, Function.comp_apply, Function.comp_apply,
        Equiv.symm_apply_apply]
      rfl
  · show rename _ (F.piecePoint i (X x)) =
      F₀.piecePoint i (Marking.collapsePoint (μ i) (ν i) (C i).retract (X x))
    rw [piecePoint_X, rename_X, Marking.collapsePoint_X, Function.comp_apply, Function.comp_apply,
      Equiv.symm_apply_apply, nameRetract]
    rcases (C i).retract x with m | j
    · exact (F₀.piecePoint_X i m).symm
    · exact (F₀.piecePoint_C_X i j).symm

lemma rename_codePoint (z : Point k 0) :
    rename (F₀.mark ∘ nameRetract C ∘ F.mark.symm) (F.codePoint z) = F₀.codePoint z := by
  rcases z with y | o
  · show rename _ (X (F.mark (.inl y))) = X (F₀.mark (.inl y))
    rw [rename_X, Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply]
    rfl
  · exact o.elim0

/-- Where the markings of the pieces collapse, so do the markings filled from them. -/
def collapse : LinkMarking.Collapse F₀.marking F.marking where
  mark := F.mark ∘ nameMark C ∘ F₀.mark.symm
  retract := F₀.mark ∘ nameRetract C ∘ F.mark.symm
  retract_mark m := by
    obtain ⟨n, rfl⟩ := F₀.mark.surjective m
    simp only [Function.comp_apply, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
    rcases n with y | a | ⟨i, m⟩
    · rfl
    · rfl
    · show Sum.elim _ _ ((C i).retract ((C i).mark m)) = _
      rw [(C i).retract_mark]
      rfl
  toMark_retract x := by
    obtain ⟨n, rfl⟩ := F.mark.surjective x
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    have h := diagramLine_injective (μ := μ)
      ((F₀.lineOf_mark _).symm.trans ((lineOf_nameRetract C n).trans (F.lineOf_mark n)))
    generalize F₀.mark (nameRetract C n) = m, F.mark n = x at h ⊢
    rcases m with ⟨⟨y | o, hy⟩, q⟩ | p <;> rcases x with ⟨⟨y' | o', hy'⟩, q'⟩ | p'
    all_goals first | exact o.elim0 | exact o'.elim0 | skip
    · obtain rfl := Sum.inl.inj (congrArg Subtype.val (Sum.inl.inj h))
      rfl
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact congrArg Sum.inr (Sum.inr.inj h)
  slotVariable_retract y := by
    obtain ⟨x, s⟩ := y
    obtain ⟨⟨i, a⟩, rfl⟩ := c.crossing.surjective x
    rw [F.slotVariable_crossing, F₀.slotVariable_crossing, rename_piecePoint,
      (C i).slotVariable_retract]
  arc := F.arcEquiv ∘ arcNameMark C ∘ F₀.arcEquiv.symm
  injective_arc := F.arcEquiv.injective.comp ((Sum.map_injective.2
    ⟨Function.Injective.sigma_map Function.injective_id fun i => (C i).injective_arc,
      Function.injective_id⟩).comp F₀.arcEquiv.symm.injective)
  arc_retract j := by
    obtain ⟨r, rfl⟩ := F₀.arcEquiv.surjective j
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [F.get_arcEquiv, F₀.get_arcEquiv]
    rcases r with ⟨i, a⟩ | z | o
    · have h := (C i).arc_retract a
      refine Prod.ext ?_ ?_
      · refine (rename_piecePoint F₀ F C i _).trans (congrArg (F₀.piecePoint i) ?_)
        exact congrArg Prod.fst h
      · refine (rename_piecePoint F₀ F C i _).trans (congrArg (F₀.piecePoint i) ?_)
        exact congrArg Prod.snd h
    · exact Prod.ext (rename_codePoint F₀ F C _) (rename_codePoint F₀ F C _)
    · have e : rename (F₀.mark ∘ nameRetract C ∘ F.mark.symm)
          (X (F.mark (.inr (.inl o))) : F.marking.Ring) = X (F₀.mark (.inr (.inl o))) := by
        rw [rename_X, Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply]
        rfl
      exact Prod.ext e e
  arc_retract_of_notMem j hj := by
    obtain ⟨r, rfl⟩ := F.arcEquiv.surjective j
    rw [F.get_arcEquiv]
    rcases r with ⟨i, a⟩ | z
    · show rename _ (F.piecePoint i _) = rename _ (F.piecePoint i _)
      rw [rename_piecePoint, rename_piecePoint, (C i).arc_retract_of_notMem a fun ⟨b, hb⟩ => hj
        ⟨F₀.arcEquiv (.inl ⟨i, b⟩), by simp [arcNameMark, Sigma.map, hb]⟩]
    · exact absurd ⟨F₀.arcEquiv (.inr z), by simp [arcNameMark]⟩ hj

variable {D' : LinkDiagram} {T' : ∀ i, VirtualTangleDiagram (k i)}
  {c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D')}
  {hdir' : A.IsDirected (fun i => (T' i).isInward) (VirtualTangleDiagram.ofLinkDiagram D').isInward}
  {μ' ν' : ∀ i, Marking (T' i)} (F₀' : FilledMarking c' hdir' μ')
  (F' : FilledMarking c' hdir' ν') (C' : ∀ i, Marking.Collapse (μ' i) (ν' i))
  (hin : ∀ i, (T' i).isInward = (T i).isInward)
  (hl : (VirtualTangleDiagram.ofLinkDiagram D').isInward =
    (VirtualTangleDiagram.ofLinkDiagram D).isInward)
  {M₀ : ∀ i, MarkingMatching (μ i) (μ' i)} {M : ∀ i, MarkingMatching (ν i) (ν' i)}

/-- Where the matchings of the pieces collapse, so does the replacement. -/
def replacementCollapse (hM : ∀ i, MarkingMatching.Collapses (C i) (C' i) (M₀ i) (M i)) :
    DiagramMatching.Collapse
      ((F₀.lift F₀' hin hl M₀).toReplacement F₀.circleMarks_pos F₀'.circleMarks_pos)
      ((F.lift F' hin hl M).toReplacement F.circleMarks_pos F'.circleMarks_pos) :=
  have hmarks := ((isRestrictionAlong_id (PEquiv.refl (Σ i, Fin (k i)))).sum
    ((isRestrictionAlong_id (PEquiv.refl (Fin A.numFreeCircles))).sum
      (IsRestrictionAlong.sigma fun i => (hM i).2.1))).congr F₀.mark F₀'.mark F.mark F'.mark
  have harcs := ((IsRestrictionAlong.sigma fun i => (hM i).2.2).sum
    (isRestrictionAlong_id (sumPEquiv
      (Equiv.subtypeEquivRight fun z => by rw [leaves_code_eq hin hl z]).toPEquiv
      (PEquiv.refl (Fin A.numFreeCircles))))).congr F₀.arcEquiv F₀'.arcEquiv F.arcEquiv F'.arcEquiv
  { left := collapse F₀ F C
    right := collapse F₀' F' C'
    crossings_eq := congrArg (congrPEquiv c.crossing c'.crossing)
      (congrArg sigmaPEquiv (funext fun i => (hM i).1))
    mem_range_mark := hmarks.2
    mem_range_arc := harcs.2
    marks_iff := hmarks.1
    arcs_iff := harcs.1 }

end FilledMarking

end Canon.LinkHomology.KhovanovRozansky

end
