import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.OutsideCollapse
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.PureTransfer

/-!
# Pure maps along collapses outside

Where two replacements differ by marks and arcs outside that collapse and have the same tangles
inside, a map on the coarser markings that is pure gives one on the finer. Conversely a pure map
on the finer markings is the one that its coarser map gives, so it is null-homotopic exactly when
that is and induces the same maps in homology. The inside of either replacement is that of the
other, where its marks are kept.

## Main results

* `DiagramMatching.OutsideCollapse.exists_innerTangle_up`,
  `DiagramMatching.OutsideCollapse.exists_innerTangle_down`;
* `DiagramMatching.OutsideCollapse.Carries.isPure`;
* `DiagramMatching.OutsideCollapse.exists_down_of_isPure`,
  `DiagramMatching.OutsideCollapse.exists_down_equivalence_of_isPure`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

/-- A tangle in the kept marks and arcs of a collapsed marking lies in the coarser marking. -/
lemma TangleEmbedding.exists_collapsed {D : LinkDiagram} {μ ν : LinkMarking D} {b : ℕ}
    {T : VirtualTangleDiagram b} {τ : Marking T} (C : LinkMarking.Collapse μ ν)
    (ι : TangleEmbedding ν τ) (hm : ∀ y, ι.mark y ∈ Set.range C.mark)
    (ha : ∀ j, ι.arc j ∈ Set.range C.arc) :
    ∃ ι₀ : TangleEmbedding μ τ, ι.LiesOver C.mark C.arc ι₀ := by
  choose m hm using hm
  choose a ha using ha
  have hmark : C.retract ∘ ι.mark = m := funext fun y => by
    rw [Function.comp_apply, ← hm, C.retract_mark]
  refine ⟨{ crossing := ι.crossing
            arc := ⟨a, fun j j' e => ι.arc.injective (by rw [← ha, e, ha])⟩
            mark := ⟨m, fun y y' e => ι.mark.injective (by rw [← hm, e, hm])⟩
            isPositive_crossing := ι.isPositive_crossing
            slotVariable_crossing := fun x k => ?_
            arcs_get_arc := fun j => ?_ },
    ⟨fun _ => rfl, fun y => (hm y).symm, fun j => (ha j).symm⟩⟩
  · rw [← C.slotVariable_retract, ι.slotVariable_crossing, rename_evalMarks, hmark]
    rfl
  · show μ.arcs.get (a j) = _
    rw [← C.arc_retract, ha, ι.arcs_get_arc]
    simp only [Prod.map_apply, rename_evalMarks, hmark]
    rfl

/-- A tangle lies in a finer marking where the variables at its crossings and the ends of its arcs
are kept marks. -/
lemma TangleEmbedding.exists_mapped {D : LinkDiagram} {μ ν : LinkMarking D} {b : ℕ}
    {T : VirtualTangleDiagram b} {τ : Marking T} (C : LinkMarking.Collapse μ ν)
    (ι₀ : TangleEmbedding μ τ)
    (hslot : ∀ x k, ∃ m, ν.slotVariable (ι₀.crossing x, k) = X (C.mark m))
    (harc : ∀ j, ∃ m m', ν.arcs.get (C.arc (ι₀.arc j)) = (X (C.mark m), X (C.mark m'))) :
    ∃ ι : TangleEmbedding ν τ, ι.LiesOver C.mark C.arc ι₀ := by
  have key : ∀ {P : τ.Ring} {v : ν.Ring} {m : μ.InternalMark}, v = X (C.mark m) →
      rename C.retract v = Marking.evalMarks ι₀.mark P →
        v = Marking.evalMarks (C.mark ∘ ι₀.mark) P := by
    intro P v m hv h
    rw [← rename_evalMarks, ← h, hv, rename_X, rename_X, C.retract_mark]
  refine ⟨{ crossing := ι₀.crossing
            arc := ι₀.arc.trans ⟨C.arc, C.injective_arc⟩
            mark := ι₀.mark.trans ⟨C.mark, C.mark_injective⟩
            isPositive_crossing := ι₀.isPositive_crossing
            slotVariable_crossing := fun x k => ?_
            arcs_get_arc := fun j => ?_ },
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩
  · obtain ⟨m, hm⟩ := hslot x k
    exact key hm ((C.slotVariable_retract _).trans (ι₀.slotVariable_crossing x k))
  · obtain ⟨m, m', hm⟩ := harc j
    have h := (C.arc_retract (ι₀.arc j)).trans (ι₀.arcs_get_arc j)
    exact Prod.ext (key (congrArg Prod.fst hm) (congrArg Prod.fst h))
      (key (congrArg Prod.snd hm) (congrArg Prod.snd h))

namespace DiagramMatching.OutsideCollapse

variable {D D' : LinkDiagram} {L₀ L : DiagramMatching D D'} {C : OutsideCollapse L₀ L}
  {b b' : ℕ} {T : VirtualTangleDiagram b} {T' : VirtualTangleDiagram b'} {τ : Marking T}
  {τ' : Marking T'} {ι₀ : TangleEmbedding L₀.marking τ} {ι₀' : TangleEmbedding L₀.marking' τ'}
  {f : L₀.marking.Chain →ₗ[ℚ] L₀.marking'.Chain} {g : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

/-- A map that carries a pure map is pure. -/
theorem Carries.isPure (h : C.Carries f g) {ι : TangleEmbedding L.marking τ}
    {ι' : TangleEmbedding L.marking' τ'} (hι : ι.LiesOver C.left.mark C.left.arc ι₀)
    (hι' : ι'.LiesOver C.right.mark C.right.arc ι₀') (hf : ι₀.IsPure ι₀' f) : ι.IsPure ι' g :=
  fun w => (hf w).imp fun w' => h ι₀ ι₀' ι ι' hι hι' w w'

/-- The map that carries back a pure map is pure. -/
theorem CarriesBack.isPure (h : C.CarriesBack f g) {ι : TangleEmbedding L.marking τ}
    {ι' : TangleEmbedding L.marking' τ'} (hι : ι.LiesOver C.left.mark C.left.arc ι₀)
    (hι' : ι'.LiesOver C.right.mark C.right.arc ι₀') (hg : ι.IsPure ι' g) : ι₀.IsPure ι₀' f :=
  fun w => (hg w).imp fun w' => h ι₀ ι₀' ι ι' hι hι' w w'

variable {T₁ : VirtualTangleDiagram b} {τ₁ : Marking T₁} {ι₁ : TangleEmbedding L₀.marking' τ₁}
  {n : ℕ} {p : ZMod 2} {q : ℤ}

/-- A pure map and a map that carries it act alike inside. -/
theorem Carries.component_eq (h : C.Carries f g) (I₀ : InnerTangle L₀ τ τ₁) (I : InnerTangle L τ τ₁)
    (hι : I.source.LiesOver C.left.mark C.left.arc I₀.source)
    (hι' : I.target.LiesOver C.right.mark C.right.arc I₀.target) {k : ZMod 2}
    (hf : L₀.IsOutsideLinear p k f) (hg : L.IsOutsideLinear p k g)
    (hpure : I₀.source.IsPure I₀.target f) : I.component hg 0 = I₀.component hf 0 :=
  LinearMap.ext fun w => (I.component_apply hg 0 w).trans ((congrArg (I.target.coefficient 0)
    (h _ _ _ _ hι hι' w _ (InnerTangle.IsPure.apply_extend I₀ hf hpure w))).trans
      (I.target.coefficient_zero_extend _))

/-- A pure map linear over the outside of the finer markings is the one that carries the map it
carries back. -/
lemma eq_of_carries (I : InnerTangle L τ τ₁) (hι : I.source.LiesOver C.left.mark C.left.arc ι₀)
    (hι' : I.target.LiesOver C.right.mark C.right.arc ι₁) {h : ZMod 2}
    {g₁ : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} (hg : L.IsOutsideLinear p h g)
    (hg₁ : L.IsOutsideLinear p h g₁) (hpure : I.source.IsPure I.target g)
    (hback : C.CarriesBack f g) (hc : C.Carries f g₁) : g₁ = g :=
  I.ext_of_extend hg₁ hg fun w => by
    obtain ⟨w', hw⟩ := hpure w
    rw [hw, hc ι₀ ι₁ _ _ hι hι' w w' (hback ι₀ ι₁ _ _ hι hι' w w' hw)]

/-- A pure chain map on the finer markings gives a pure one on the coarser that it carries, with
the same maps in homology, null-homotopic exactly when it is. -/
theorem exists_down_of_isPure (C : OutsideCollapse L₀ L) (I : InnerTangle L τ τ₁)
    (hι : I.source.LiesOver C.left.mark C.left.arc ι₀)
    (hι' : I.target.LiesOver C.right.mark C.right.arc ι₁) (hg : L.IsChainMap n p q g)
    (hpure : I.source.IsPure I.target g) (hp : resolutionParity D + p = resolutionParity D') :
    ∃ f, L₀.IsChainMap n p q f ∧ ι₀.IsPure ι₁ f ∧
      (L.IsNullHomotopic n p q g ↔ L₀.IsNullHomotopic n p q f) ∧
      (∀ φ : GradedMap n D D', L.Induces n q g φ ↔ L₀.Induces n q f φ) ∧ C.Carries f g := by
  obtain ⟨f, hf, -, -, hback⟩ := C.exists_down hg hp
  obtain ⟨g₁, hg₁, hnull, hind, hc⟩ := C.exists_up hf hp
  obtain rfl := eq_of_carries I hι hι' hg.1 hg₁.1 hpure hback hc
  exact ⟨f, hf, hback.isPure hι hι' hpure, hnull, hind, hc⟩

/-- A pure equivalence on the finer markings gives a pure one on the coarser that it carries, with
the same maps in homology. -/
theorem exists_down_equivalence_of_isPure (C : OutsideCollapse L₀ L) (I : InnerTangle L τ τ₁)
    (hι : I.source.LiesOver C.left.mark C.left.arc ι₀)
    (hι' : I.target.LiesOver C.right.mark C.right.arc ι₁) (hg : L.IsHomotopyEquivalence n p g)
    (hpure : I.source.IsPure I.target g) (hp : resolutionParity D + p = resolutionParity D') :
    ∃ f, L₀.IsHomotopyEquivalence n p f ∧ ι₀.IsPure ι₁ f ∧
      (∀ φ : GradedMap n D D', L.Induces n 0 g φ ↔ L₀.Induces n 0 f φ) ∧ C.Carries f g := by
  obtain ⟨f, hf, -, hback⟩ := C.exists_down_equivalence hg hp
  obtain ⟨g₁, hg₁, hind, hc⟩ := C.exists_up_equivalence hf hp
  obtain rfl := eq_of_carries I hι hι' hg.1.1 hg₁.1.1 hpure hback hc
  exact ⟨f, hf, hback.isPure hι hι' hpure, hind, hc⟩

lemma marks_eq_none_iff (C : OutsideCollapse L₀ L) (m : L₀.marking.InternalMark) :
    L.marks (C.left.mark m) = none ↔ L₀.marks m = none := by
  constructor <;> intro h <;> refine Option.eq_none_iff_forall_not_mem.2 fun x hx => ?_
  · exact Option.eq_none_iff_forall_not_mem.1 h _ ((C.marks_iff m x).2 hx)
  · have := C.retract_mem _ x hx
    rw [C.left.retract_mark] at this
    exact Option.eq_none_iff_forall_not_mem.1 h _ this

lemma marks_symm_eq_none_iff (C : OutsideCollapse L₀ L) (m' : L₀.marking'.InternalMark) :
    L.marks.symm (C.right.mark m') = none ↔ L₀.marks.symm m' = none := by
  constructor <;> intro h <;> refine Option.eq_none_iff_forall_not_mem.2 fun x hx => ?_
  · exact Option.eq_none_iff_forall_not_mem.1 h _
      ((PEquiv.mem_iff_mem _).2 ((C.marks_iff x m').2 ((PEquiv.mem_iff_mem _).1 hx)))
  · have := C.retract_mem x _ ((PEquiv.mem_iff_mem _).1 hx)
    rw [C.right.retract_mark] at this
    exact Option.eq_none_iff_forall_not_mem.1 h _ ((PEquiv.mem_iff_mem _).2 this)

lemma arcs_eq_none_iff (C : OutsideCollapse L₀ L) (j : Fin L₀.marking.arcs.length) :
    L.arcs (C.left.arc j) = none ↔ L₀.arcs j = none := by
  constructor <;> intro h <;> refine Option.eq_none_iff_forall_not_mem.2 fun x hx => ?_
  · exact Option.eq_none_iff_forall_not_mem.1 h _ ((C.arcs_iff j x).2 hx)
  · obtain ⟨x, rfl⟩ := (C.mem_range_arc _ x hx).1 ⟨j, rfl⟩
    exact Option.eq_none_iff_forall_not_mem.1 h x ((C.arcs_iff j x).1 hx)

lemma arcs_symm_eq_none_iff (C : OutsideCollapse L₀ L) (j' : Fin L₀.marking'.arcs.length) :
    L.arcs.symm (C.right.arc j') = none ↔ L₀.arcs.symm j' = none := by
  constructor <;> intro h <;> refine Option.eq_none_iff_forall_not_mem.2 fun x hx => ?_
  · exact Option.eq_none_iff_forall_not_mem.1 h _
      ((PEquiv.mem_iff_mem _).2 ((C.arcs_iff x j').2 ((PEquiv.mem_iff_mem _).1 hx)))
  · obtain ⟨x, rfl⟩ := (C.mem_range_arc x _ ((PEquiv.mem_iff_mem _).1 hx)).2 ⟨j', rfl⟩
    exact Option.eq_none_iff_forall_not_mem.1 h x
      ((PEquiv.mem_iff_mem _).2 ((C.arcs_iff x j').1 ((PEquiv.mem_iff_mem _).1 hx)))

/-- The inside of the coarser replacement is that of the finer, where the boundary points of that
are kept. -/
theorem exists_innerTangle_down (C : OutsideCollapse L₀ L) (I : InnerTangle L τ τ₁)
    (hm : ∀ y, I.source.mark y ∈ Set.range C.left.mark)
    (hm' : ∀ y, I.target.mark y ∈ Set.range C.right.mark) :
    ∃ I₀ : InnerTangle L₀ τ τ₁, I.source.LiesOver C.left.mark C.left.arc I₀.source ∧
      I.target.LiesOver C.right.mark C.right.arc I₀.target := by
  obtain ⟨κ, hκ⟩ := I.source.exists_collapsed C.left hm fun j => by
    by_contra h
    exact C.arcs_ne_none _ h ((I.arcs_eq_none_iff _).2 ⟨j, rfl⟩)
  obtain ⟨κ', hκ'⟩ := I.target.exists_collapsed C.right hm' fun j => by
    by_contra h
    exact C.arcs_symm_ne_none _ h ((I.arcs_symm_eq_none_iff _).2 ⟨j, rfl⟩)
  refine ⟨{ source := κ, target := κ', crossings_eq_none_iff := fun c => ?_
            crossings_symm_eq_none_iff := fun c => ?_, arcs_eq_none_iff := fun j => ?_
            arcs_symm_eq_none_iff := fun j => ?_, marks_eq_none_iff := fun m => ?_
            marks_symm_eq_none_iff := fun m => ?_, boundary_mem := fun j => ?_ }, hκ, hκ'⟩
  · simp only [C.crossings_eq, I.crossings_eq_none_iff, Set.mem_range, hκ.crossing_eq]
  · simp only [C.crossings_eq, I.crossings_symm_eq_none_iff, Set.mem_range, hκ'.crossing_eq]
  · simp only [← C.arcs_eq_none_iff, I.arcs_eq_none_iff, Set.mem_range, hκ.arc_eq,
      C.left.injective_arc.eq_iff]
  · simp only [← C.arcs_symm_eq_none_iff, I.arcs_symm_eq_none_iff, Set.mem_range, hκ'.arc_eq,
      C.right.injective_arc.eq_iff]
  · simp only [← C.marks_eq_none_iff, I.marks_eq_none_iff, Set.mem_range, Function.comp_apply,
      hκ.mark_eq, C.left.mark_injective.eq_iff]
  · simp only [← C.marks_symm_eq_none_iff, I.marks_symm_eq_none_iff, Set.mem_range,
      Function.comp_apply, hκ'.mark_eq, C.right.mark_injective.eq_iff]
  · exact (C.marks_iff _ _).1 (hκ.mark_eq _ ▸ hκ'.mark_eq _ ▸ I.boundary_mem j)

/-- The inside of the finer replacement is that of the coarser, where the marks with ends inside
are kept also in the second diagram. -/
theorem exists_innerTangle_up (C : OutsideCollapse L₀ L) (I₀ : InnerTangle L₀ τ τ₁)
    (hb : ∀ x, L.symm.IsBoundary x → x ∈ Set.range C.right.mark) :
    ∃ I : InnerTangle L τ τ₁, I.source.LiesOver C.left.mark C.left.arc I₀.source ∧
      I.target.LiesOver C.right.mark C.right.arc I₀.target := by
  have hend : ∀ {E E' : LinkDiagram} (M : DiagramMatching E E') (S : Set M.marking.InternalMark),
      (∀ x, M.IsBoundary x → x ∈ S) → ∀ e, M.IsInnerEnd e →
        ∃ x ∈ S, M.marking.endVariable e = X x := fun M S hS e he => by
    obtain ⟨x, hx⟩ := M.marking.exists_endVariable_eq e
    exact ⟨x, hS x ⟨e, he, hx⟩, hx⟩
  have hslot : ∀ x k, ∃ m, L.marking.slotVariable (I₀.source.crossing x, k) =
      X (C.left.mark m) := fun x k => by
    obtain ⟨_, ⟨m, rfl⟩, h⟩ := hend L _ C.isBoundary_mem (.inl (I₀.source.crossing x, k))
      ((C.crossings_eq ▸ (I₀.crossings_eq_none_iff _).2 ⟨x, rfl⟩ :))
    exact ⟨m, h⟩
  have harc : ∀ j, ∃ m m', L.marking.arcs.get (C.left.arc (I₀.source.arc j)) =
      (X (C.left.mark m), X (C.left.mark m')) := fun j => by
    have hj := (C.arcs_eq_none_iff _).2 ((I₀.arcs_eq_none_iff _).2 ⟨j, rfl⟩)
    obtain ⟨_, ⟨m, rfl⟩, h⟩ :=
      hend L _ C.isBoundary_mem (.inr (C.left.arc (I₀.source.arc j), true)) hj
    obtain ⟨_, ⟨m', rfl⟩, h'⟩ :=
      hend L _ C.isBoundary_mem (.inr (C.left.arc (I₀.source.arc j), false)) hj
    exact ⟨m, m', Prod.ext h h'⟩
  obtain ⟨κ, hκ⟩ := I₀.source.exists_mapped C.left hslot harc
  have hslot' : ∀ x k, ∃ m, L.marking'.slotVariable (I₀.target.crossing x, k) =
      X (C.right.mark m) := fun x k => by
    obtain ⟨_, ⟨m, rfl⟩, h⟩ := hend L.symm _ hb (.inl (I₀.target.crossing x, k))
      ((C.crossings_eq ▸ (I₀.crossings_symm_eq_none_iff _).2 ⟨x, rfl⟩ :))
    exact ⟨m, h⟩
  have harc' : ∀ j, ∃ m m', L.marking'.arcs.get (C.right.arc (I₀.target.arc j)) =
      (X (C.right.mark m), X (C.right.mark m')) := fun j => by
    have hj := (C.arcs_symm_eq_none_iff _).2 ((I₀.arcs_symm_eq_none_iff _).2 ⟨j, rfl⟩)
    obtain ⟨_, ⟨m, rfl⟩, h⟩ :=
      hend L.symm _ hb (.inr (C.right.arc (I₀.target.arc j), true)) hj
    obtain ⟨_, ⟨m', rfl⟩, h'⟩ :=
      hend L.symm _ hb (.inr (C.right.arc (I₀.target.arc j), false)) hj
    exact ⟨m, m', Prod.ext h h'⟩
  obtain ⟨κ', hκ'⟩ := I₀.target.exists_mapped C.right hslot' harc'
  refine ⟨{ source := κ, target := κ', crossings_eq_none_iff := fun c => ?_
            crossings_symm_eq_none_iff := fun c => ?_, arcs_eq_none_iff := fun j => ?_
            arcs_symm_eq_none_iff := fun j => ?_, marks_eq_none_iff := fun m => ?_
            marks_symm_eq_none_iff := fun m => ?_, boundary_mem := fun j => ?_ }, hκ, hκ'⟩
  · simp only [← C.crossings_eq, I₀.crossings_eq_none_iff, Set.mem_range, hκ.crossing_eq]
  · simp only [← C.crossings_eq, I₀.crossings_symm_eq_none_iff, Set.mem_range, hκ'.crossing_eq]
  · simp only [Set.mem_range, hκ.arc_eq]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ : j ∈ Set.range C.left.arc := by_contra fun hn => C.arcs_ne_none j hn h
      obtain ⟨i₀, rfl⟩ := (I₀.arcs_eq_none_iff i).1 ((C.arcs_eq_none_iff i).1 h)
      exact ⟨i₀, rfl⟩
    · rintro ⟨i, rfl⟩
      exact (C.arcs_eq_none_iff _).2 ((I₀.arcs_eq_none_iff _).2 ⟨i, rfl⟩)
  · simp only [Set.mem_range, hκ'.arc_eq]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ : j ∈ Set.range C.right.arc :=
        by_contra fun hn => C.arcs_symm_ne_none j hn h
      obtain ⟨i₀, rfl⟩ := (I₀.arcs_symm_eq_none_iff i).1 ((C.arcs_symm_eq_none_iff i).1 h)
      exact ⟨i₀, rfl⟩
    · rintro ⟨i, rfl⟩
      exact (C.arcs_symm_eq_none_iff _).2 ((I₀.arcs_symm_eq_none_iff _).2 ⟨i, rfl⟩)
  · simp only [Set.mem_range, Function.comp_apply, hκ.mark_eq]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := C.isBoundary_mem m (by_contra fun hn =>
        Option.eq_none_iff_forall_not_mem.1 h _ (L.exists_mem_of_not_isBoundary hn).choose_spec)
      obtain ⟨i₀, rfl⟩ := (I₀.marks_eq_none_iff i).1 ((C.marks_eq_none_iff i).1 h)
      exact ⟨i₀, rfl⟩
    · rintro ⟨i, rfl⟩
      exact (C.marks_eq_none_iff _).2 ((I₀.marks_eq_none_iff _).2 ⟨i, rfl⟩)
  · simp only [Set.mem_range, Function.comp_apply, hκ'.mark_eq]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := hb m (by_contra fun hn =>
        Option.eq_none_iff_forall_not_mem.1 h _ (L.symm.exists_mem_of_not_isBoundary
            hn).choose_spec)
      obtain ⟨i₀, rfl⟩ := (I₀.marks_symm_eq_none_iff i).1 ((C.marks_symm_eq_none_iff i).1 h)
      exact ⟨i₀, rfl⟩
    · rintro ⟨i, rfl⟩
      exact (C.marks_symm_eq_none_iff _).2 ((I₀.marks_symm_eq_none_iff _).2 ⟨i, rfl⟩)
  · rw [hκ.mark_eq, hκ'.mark_eq]
    exact (C.marks_iff _ _).2 (I₀.boundary_mem j)

end DiagramMatching.OutsideCollapse

end Canon.LinkHomology.KhovanovRozansky

end
