import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.Replacement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerTangle

/-!
# The inside of the replacement of a column

A piece of a cut diagram of a link is, with its marking, a marked tangle code inside the marked
diagram, its boundary points being the marks at its hole. The inside of the replacement of a
column is the pair of pieces over the disc with their markings.

## Main definitions

* `FilledMarking.embedding`: a piece in the filled marking;
* `LinkCobordism.ColumnCut.innerTangleWith`, `LinkCobordism.ColumnCut.innerTangle`: the inside of
  the replacement of a column.
-/

noncomputable section

namespace Canon

namespace LinkHomology.KhovanovRozansky

open MvPolynomial BarNatan CutMarking

/-- No crossing, mark or arc is inside the matching. -/
def MarkingMatching.IsFull {b : ℕ} {D D' : VirtualTangleDiagram b} {μ : Marking D} {μ' : Marking D'}
    (N : MarkingMatching μ μ') : Prop :=
  (∀ a, N.crossings a ≠ none) ∧ (∀ m, N.marks m ≠ none) ∧ ∀ r, N.arcs r ≠ none

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T : ∀ i, VirtualTangleDiagram (k i)}
  {D : LinkDiagram} {c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
  {hdir : A.IsDirected (fun i => (T i).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {ν : ∀ i, Marking (T i)}

namespace FilledMarking

variable (F : FilledMarking c hdir ν)

/-- The name in the filled marking of a mark or boundary point of a piece. -/
def pieceName (i : Fin d) : (ν i).InternalMark ⊕ Fin (k i) ↪ Name A ν where
  toFun := Sum.elim (fun m => .inr (.inr ⟨i, m⟩)) fun j => .inl ⟨i, j⟩
  inj' := by rintro (m | j) (m' | j') h <;> simp_all

lemma piecePoint_eq_evalMarks (i : Fin d) :
    F.piecePoint i = Marking.evalMarks ((pieceName i).trans F.mark.toEmbedding) := by
  refine MvPolynomial.ringHom_ext (fun p => ?_) fun m => ?_
  · refine RingHom.congr_fun (f := (F.piecePoint i).comp C) (g := (Marking.evalMarks _).comp C)
      (MvPolynomial.ringHom_ext (fun q => ?_) fun j => ?_) p
    · simp [piecePoint, gluedPoint, Gluing.subst, Marking.evalMarks]
    · simp [Marking.evalMarks, piecePoint_C_X, pieceName]
      rfl
  · simp [Marking.evalMarks, piecePoint_X, pieceName]
    rfl

/-- A piece with its marking inside the filled marking. -/
def embedding (i : Fin d) : TangleEmbedding F.marking (ν i) where
  crossing := ⟨fun a => c.crossing ⟨i, a⟩,
    fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 (c.crossing.injective h)).2⟩
  arc := ⟨fun r => F.arcEquiv (.inl ⟨i, r⟩), fun _ _ h =>
    eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl_injective (F.arcEquiv.injective h))).2⟩
  mark := (pieceName i).trans F.mark.toEmbedding
  isPositive_crossing a := c.isPositive_eq i a
  slotVariable_crossing a s := by
    refine (F.slotVariable_crossing i a s).trans ?_
    rw [F.piecePoint_eq_evalMarks i]
  arcs_get_arc r := by
    refine (F.get_arcEquiv _).trans ?_
    show Prod.map (F.piecePoint i) (F.piecePoint i) _ = _
    rw [F.piecePoint_eq_evalMarks i]
    rfl

variable {T' : ∀ i, VirtualTangleDiagram (k i)} {D' : LinkDiagram}
  {c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D')}
  {hdir' : A.IsDirected (fun i => (T' i).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D').isInward}
  {ν' : ∀ i, Marking (T' i)} (F' : FilledMarking c' hdir' ν')
  (hin : ∀ i, (T' i).isInward = (T i).isInward)
  (hl : (VirtualTangleDiagram.ofLinkDiagram D').isInward =
    (VirtualTangleDiagram.ofLinkDiagram D).isInward)
  (M : ∀ i, MarkingMatching (ν i) (ν' i)) (i₀ : Fin d)

variable {M i₀} in
lemma crossings_lift_eq_none_iff (h₀ : M i₀ = ⊥) (h : ∀ i, i ≠ i₀ → ∀ a, (M i).crossings a ≠ none)
    (x : Fin D.numCrossings) :
    (F.lift F' hin hl M).crossings x = none ↔ x ∈ Set.range (F.embedding i₀).crossing := by
  obtain ⟨⟨i, a⟩, rfl⟩ := c.crossing.surjective x
  show congrPEquiv c.crossing c'.crossing _ _ = none ↔ _
  rw [congrPEquiv_apply, Option.map_eq_none_iff]
  show ((M i).crossings a).map _ = none ↔ _
  rw [Option.map_eq_none_iff]
  constructor
  · intro ha
    obtain rfl : i = i₀ := by_contra fun hi => h i hi a ha
    exact ⟨a, rfl⟩
  · rintro ⟨a', ha⟩
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (c.crossing.injective ha)
    rw [h₀]
    rfl

variable {M i₀} in
lemma marks_lift_eq_none_iff (h₀ : M i₀ = ⊥) (h : ∀ i, i ≠ i₀ → ∀ m, (M i).marks m ≠ none)
    (x : F.marking.InternalMark) :
    (F.lift F' hin hl M).marks x = none ↔
      x ∈ Set.range ((F.embedding i₀).mark ∘ Sum.inl) := by
  obtain ⟨n, rfl⟩ := F.mark.surjective x
  show congrPEquiv F.mark F'.mark _ _ = none ↔ _
  rw [congrPEquiv_apply, Option.map_eq_none_iff]
  rcases n with y | o | ⟨i, m⟩
  · refine iff_of_false (Option.some_ne_none _) ?_
    rintro ⟨m, hm⟩
    exact Sum.inr_ne_inl (F.mark.injective hm)
  · refine iff_of_false (Option.some_ne_none _) ?_
    rintro ⟨m, hm⟩
    exact Sum.inr_ne_inl (Sum.inr_injective (F.mark.injective hm))
  · show ((((M i).marks m).map _).map _).map _ = none ↔ _
    rw [Option.map_eq_none_iff, Option.map_eq_none_iff, Option.map_eq_none_iff]
    constructor
    · intro hm
      obtain rfl : i = i₀ := by_contra fun hi => h i hi m hm
      exact ⟨m, rfl⟩
    · rintro ⟨m', hm⟩
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1
        (Sum.inr_injective (Sum.inr_injective (F.mark.injective hm)))
      rw [h₀]
      rfl

variable {M i₀} in
lemma arcs_lift_eq_none_iff (h₀ : M i₀ = ⊥) (h : ∀ i, i ≠ i₀ → ∀ r, (M i).arcs r ≠ none)
    (x : Fin F.marking.arcs.length) :
    (F.lift F' hin hl M).arcs x = none ↔ x ∈ Set.range (F.embedding i₀).arc := by
  obtain ⟨n, rfl⟩ := F.arcEquiv.surjective x
  show congrPEquiv F.arcEquiv F'.arcEquiv _ _ = none ↔ _
  rw [congrPEquiv_apply, Option.map_eq_none_iff]
  rcases n with ⟨i, r⟩ | z | o
  · show (((M i).arcs r).map _).map _ = none ↔ _
    rw [Option.map_eq_none_iff, Option.map_eq_none_iff]
    constructor
    · intro hr
      obtain rfl : i = i₀ := by_contra fun hi => h i hi r hr
      exact ⟨r, rfl⟩
    · rintro ⟨r', hr⟩
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (Sum.inl_injective (F.arcEquiv.injective hr))
      rw [h₀]
      rfl
  all_goals
    refine iff_of_false (Option.some_ne_none _) ?_
    rintro ⟨r, hr⟩
    exact Sum.inl_ne_inr (F.arcEquiv.injective hr)

/-- If all is inside one piece and nothing inside the others, that piece is the inside. -/
def innerTangle (h₀ : M i₀ = ⊥) (h : ∀ i, i ≠ i₀ → (M i).IsFull ∧ (M i).symm.IsFull) :
    InnerTangle ((F.lift F' hin hl M).toReplacement F.circleMarks_pos F'.circleMarks_pos)
      (ν i₀) (ν' i₀) where
  source := F.embedding i₀
  target := F'.embedding i₀
  crossings_eq_none_iff := F.crossings_lift_eq_none_iff F' hin hl h₀ fun i hi => (h i hi).1.1
  crossings_symm_eq_none_iff := by
    show ∀ x, (F.lift F' hin hl M).symm.crossings x = none ↔ _
    rw [FilledMarking.symm_lift]
    exact F'.crossings_lift_eq_none_iff F _ _ (by rw [h₀]; rfl) fun i hi => (h i hi).2.1
  arcs_eq_none_iff := F.arcs_lift_eq_none_iff F' hin hl h₀ fun i hi => (h i hi).1.2.2
  arcs_symm_eq_none_iff := by
    show ∀ x, (F.lift F' hin hl M).symm.arcs x = none ↔ _
    rw [FilledMarking.symm_lift]
    exact F'.arcs_lift_eq_none_iff F _ _ (by rw [h₀]; rfl) fun i hi => (h i hi).2.2.2
  marks_eq_none_iff := F.marks_lift_eq_none_iff F' hin hl h₀ fun i hi => (h i hi).1.2.1
  marks_symm_eq_none_iff := by
    show ∀ x, (F.lift F' hin hl M).symm.marks x = none ↔ _
    rw [FilledMarking.symm_lift]
    exact F'.marks_lift_eq_none_iff F _ _ (by rw [h₀]; rfl) fun i hi => (h i hi).2.2.1
  boundary_mem j := by
    show congrPEquiv F.mark F'.mark _ (F.mark (.inl ⟨i₀, j⟩)) = some _
    rw [congrPEquiv_apply]
    rfl

end FilledMarking

namespace MarkingMatching

lemma isFull_minimal {b : ℕ} {T T' : VirtualTangleDiagram b} (h : T' = T) :
    MarkingMatching.IsFull (minimal h) ∧ MarkingMatching.IsFull (minimal h).symm := by
  subst h
  exact ⟨⟨fun _ => Option.some_ne_none _, fun _ => Option.some_ne_none _,
    fun _ => Option.some_ne_none _⟩, fun _ => Option.some_ne_none _, fun _ => Option.some_ne_none _,
    fun _ => Option.some_ne_none _⟩

lemma isFull_cast {b : ℕ} {T T' : VirtualTangleDiagram b} {μ μ₁ : Marking T}
    {μ' μ₁' : Marking T'} (M : MarkingMatching μ μ') (e : μ₁ = μ) (e' : μ₁' = μ')
    (h : MarkingMatching μ μ' = MarkingMatching μ₁ μ₁')
    (hM : MarkingMatching.IsFull M ∧ MarkingMatching.IsFull M.symm) :
    MarkingMatching.IsFull (cast h M) ∧ MarkingMatching.IsFull (cast h M).symm := by
  subst e e'
  exact hM

end MarkingMatching

end LinkHomology.KhovanovRozansky

namespace LinkCobordism.ColumnCut

open LinkHomology.KhovanovRozansky

variable {L₀ L₁ L L' : Link} {S : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}
  {D D' : LinkDiagram} {V : D.Drawing L} {V' : D'.Drawing L'}
  (K : S.ColumnCut centre radius a b V V')
  (ν : Marking (K.tangle (Fin.castAdd K.numOutside 0)))
  (ν' : Marking (K.tangle' (Fin.castAdd K.numOutside 0)))
  (hν : ∀ f, 0 < ν.circleMarks f) (hν' : ∀ f, 0 < ν'.circleMarks f)

/-- With nothing matched over the disc, the two pieces there are the inside. -/
def innerTangleWith : InnerTangle (K.replacementWith ν ν' hν hν' ⊥) ν ν' :=
  (K.filling ν hν).innerTangle (K.filling' ν' hν') K.isInward_tangle_eq (funext fun o => o.elim0)
    (K.pieceMatchings ν ν' ⊥) (Fin.castAdd K.numOutside 0) rfl fun i hi => by
      induction i using Fin.addCases with
      | left z => exact absurd (congrArg _ (Subsingleton.elim z 0)) hi
      | right x =>
        rw [pieceMatchings, atDisc_outside]
        exact MarkingMatching.isFull_cast _ (atDisc_outside _ _ x) (atDisc_outside _ _ x) _
          (MarkingMatching.isFull_minimal _)

/-- The inside of the replacement of a column is the pair of pieces over the disc. -/
def innerTangle : InnerTangle K.replacement
    (Marking.minimal (K.tangle (Fin.castAdd K.numOutside 0)))
    (Marking.minimal (K.tangle' (Fin.castAdd K.numOutside 0))) :=
  K.innerTangleWith _ _ _ _

end LinkCobordism.ColumnCut

end Canon
