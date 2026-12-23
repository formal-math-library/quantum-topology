import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.HoleReplacement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.NestedReplacement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.PieceOutsideCollapse
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.ReindexedCut
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.Widening

/-!
# A disc inside one hole gives maps over that hole

Diagrams cut round a small disc and, more coarsely, along holes one of which holds the small disc,
all other holes being cut alike, differ over that hole only. The markings filled along both levels
refine both replacements, so a chain map over the small disc gives one over the hole that induces
the same maps in homology, pure if it is.

## Main results

* `DiscCut.nonempty_widening`, `DiscCut.nonempty_widening_hole`, `DiscCut.nonempty_widening_disc`;
* `DiscCut.exists_isChainMap_holeReplacement`.
-/

noncomputable section

open Function

namespace Canon.LinkHomology.KhovanovRozansky

open ArcCode BarNatan CutMarking

namespace MarkingMatching

variable {b : ℕ} {T T' : VirtualTangleDiagram b}

lemma refl_heq_of_eq {μ μ₁ : Marking T} (e : μ = μ₁) :
    HEq (MarkingMatching.refl μ) (MarkingMatching.refl μ₁) :=
  e ▸ HEq.rfl

lemma isFull_refl (μ : Marking T) :
    (MarkingMatching.refl μ).IsFull ∧ (MarkingMatching.refl μ).symm.IsFull :=
  ⟨⟨fun _ => Option.some_ne_none _, fun _ => Option.some_ne_none _, fun _ => Option.some_ne_none _⟩,
    fun _ => Option.some_ne_none _, fun _ => Option.some_ne_none _, fun _ => Option.some_ne_none _⟩

lemma minimal_heq_refl (h : T' = T) :
    HEq (minimal h) (MarkingMatching.refl (Marking.minimal T)) := by
  subst h
  exact HEq.rfl

end MarkingMatching

namespace FilledMarking

variable {q m : ℕ} {k : Fin q → ℕ} {E : ArcCode k m} {S S' : ∀ j, VirtualTangleDiagram (k j)}
  {T T' : VirtualTangleDiagram m} {cE : Cut E S T} {cE' : Cut E S' T'}
  {hE : E.IsDirected (fun j => (S j).isInward) T.isInward}
  {hE' : E.IsDirected (fun j => (S' j).isInward) T'.isInward}
  {ρ : ∀ j, Marking (S j)} {ρ' : ∀ j, Marking (S' j)}

/-- A marking lifted to itself from the pieces all matched is all matched. -/
lemma lift_refl (F : FilledMarking cE hE ρ) :
    F.lift F (fun _ => rfl) rfl (fun j => MarkingMatching.refl (ρ j)) =
      MarkingMatching.refl F.marking := by
  simp only [FilledMarking.lift, MarkingMatching.refl, MarkingMatching.mk.injEq]
  refine ⟨PEquiv.ext fun x => ?_, PEquiv.ext fun x => ?_, PEquiv.ext fun x => ?_⟩
  · obtain ⟨⟨j, a⟩, rfl⟩ := cE.crossing.surjective x
    rw [congrPEquiv_apply]
    rfl
  · obtain ⟨n, rfl⟩ := F.mark.surjective x
    rw [congrPEquiv_apply]
    rcases n with y | a | p <;> rfl
  · obtain ⟨r, rfl⟩ := F.arcEquiv.surjective x
    rw [congrPEquiv_apply]
    rcases r with p | z | o <;> rfl

/-- A piece cut alike on both sides and all matched has alike markings, all matched, so that they
collapse outside onto any marking of the piece that the first collapses onto. -/
lemma exists_collapsesOutside_of_heq (hS : S' = S) (hT : T' = T) (hc : HEq cE' cE)
    (hρ : HEq ρ' ρ) {M : ∀ j, MarkingMatching (ρ j) (ρ' j)}
    (hM : ∀ j, HEq (M j) (MarkingMatching.refl (ρ j))) (F : FilledMarking cE hE ρ)
    {μ : Marking T} {μ' : Marking T'} (hμ : HEq μ' μ) (C : Marking.Collapse μ F.marking)
    {M₀ : MarkingMatching μ μ'} (hM₀ : HEq M₀ (MarkingMatching.refl μ))
    (hin : ∀ j, (S' j).isInward = (S j).isInward) (hinT : T'.isInward = T.isInward) :
    ∃ (F' : FilledMarking cE' hE' ρ') (C' : Marking.Collapse μ' F'.marking),
      MarkingMatching.CollapsesOutside C C' Sum.inr Sum.inr M₀ (F.lift F' hin hinT M) ∧
        (F.lift F' hin hinT M).IsFull ∧ (F.lift F' hin hinT M).symm.IsFull := by
  subst hS hT
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hρ
  obtain rfl := eq_of_heq hμ
  obtain rfl := eq_of_heq hM₀
  obtain rfl : M = fun j => MarkingMatching.refl (ρ' j) := funext fun j => eq_of_heq (hM j)
  refine ⟨F, C, ?_⟩
  rw [lift_refl]
  exact ⟨MarkingMatching.collapsesOutside_refl C, MarkingMatching.isFull_refl _⟩

end FilledMarking

namespace FilledMarking

variable {q : ℕ} {k : Fin q → ℕ} {E : ArcCode k 0} {S : ∀ j, VirtualTangleDiagram (k j)}
  {D : LinkDiagram} {c : Cut E S (VirtualTangleDiagram.ofLinkDiagram D)}
  {hE : E.IsDirected (fun j => (S j).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {μ ν : ∀ j, Marking (S j)} (F₀ : FilledMarking c hE μ) (F : FilledMarking c hE ν)
  (C : ∀ j, Marking.Collapse (μ j) (ν j))

lemma embedding_mem_range_collapse {i : Fin q} (hC : Surjective (C i).mark)
    (y : (ν i).InternalMark ⊕ Fin (k i)) :
    (F.embedding i).mark y ∈ Set.range (collapse F₀ F C).mark := by
  rcases y with m | j
  · obtain ⟨m₀, rfl⟩ := hC m
    refine ⟨(F₀.embedding i).mark (.inl m₀), ?_⟩
    show F.mark (nameMark C (F₀.mark.symm (F₀.mark _))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · refine ⟨(F₀.embedding i).mark (.inr j), ?_⟩
    show F.mark (nameMark C (F₀.mark.symm (F₀.mark _))) = _
    rw [Equiv.symm_apply_apply]
    rfl

lemma retract_embedding (i : Fin q) :
    (∀ y, (collapse F₀ F C).retract ((F.embedding i).mark y) ∈
        Set.range (F₀.embedding i).mark) ∧
      ∀ j, (collapse F₀ F C).retract ((F.embedding i).mark (.inr j)) =
        (F₀.embedding i).mark (.inr j) := by
  have hj : ∀ j, (collapse F₀ F C).retract ((F.embedding i).mark (.inr j)) =
      (F₀.embedding i).mark (.inr j) := fun j => by
    show F₀.mark (nameRetract C (F.mark.symm (F.mark _))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  refine ⟨fun y => ?_, hj⟩
  rcases y with m | j
  · refine ⟨(C i).retract m, ?_⟩
    show F₀.mark _ = F₀.mark (nameRetract C (F.mark.symm (F.mark _)))
    rw [Equiv.symm_apply_apply]
    refine congrArg F₀.mark ?_
    show Sum.elim _ _ ((C i).retract m) = nameRetract C (.inr (.inr ⟨i, m⟩))
    simp only [nameRetract]
  · exact ⟨_, (hj j).symm⟩

end FilledMarking

namespace Nested

variable {d : ℕ} {k : Fin d → ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ} {A : ArcCode k 0}
  {E : ∀ i, ArcCode (k' i) (k i)} {S : ∀ i j, VirtualTangleDiagram (k' i j)}
  {T : ∀ i, VirtualTangleDiagram (k i)} {D : LinkDiagram}
  {cA : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)} {cE : ∀ i, Cut (E i) (S i) (T i)}
  {cC : Cut (A.comp E) (flatPieces S) (VirtualTangleDiagram.ofLinkDiagram D)}
  {hA : A.IsDirected (fun i => (T i).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {hE : ∀ i, (E i).IsDirected (fun j => (S i j).isInward) (T i).isInward}
  {hC : (A.comp E).IsDirected (fun p => (flatPieces S p).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {ρ : ∀ i j, Marking (S i j)} (Fi : ∀ i, FilledMarking (cE i) (hE i) (ρ i))
  (F : FilledMarking cA hA fun i => (Fi i).marking)
  (G : FilledMarking cC hC (flatMarkings ρ))

/-- The marks of a piece of the composite lie in the hole that holds it. -/
lemma mark_embedding_mem_range {x : Fin d} (p : Fin (∑ i, d' i))
    (hp : (finSigmaFinEquiv.symm p).1 = x) (y) :
    mark Fi F G ((G.embedding p).mark y) ∈ Set.range (F.embedding x).mark := by
  have key : ∀ i (u : Name (E i) (ρ i)), i = x →
      innerMark Fi F i u ∈ Set.range (F.embedding x).mark := by
    rintro i u rfl
    exact ⟨.inl ((Fi i).mark u), rfl⟩
  rcases y with m | j
  · show mark Fi F G (G.mark (.inr (.inr ⟨p, m⟩))) ∈ _
    simp only [mark, Equiv.symm_apply_apply]
    exact key _ _ hp
  · show mark Fi F G (G.mark (.inl ⟨p, j⟩)) ∈ _
    simp only [mark, Equiv.symm_apply_apply]
    rw [compPoint_inl]
    exact key _ _ hp

variable {S' : ∀ i j, VirtualTangleDiagram (k' i j)} {T' : ∀ i, VirtualTangleDiagram (k i)}
  {D' : LinkDiagram} {cA' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D')}
  {cE' : ∀ i, Cut (E i) (S' i) (T' i)}
  {cC' : Cut (A.comp E) (flatPieces S') (VirtualTangleDiagram.ofLinkDiagram D')}
  {hA' : A.IsDirected (fun i => (T' i).isInward) (VirtualTangleDiagram.ofLinkDiagram D').isInward}
  {hE' : ∀ i, (E i).IsDirected (fun j => (S' i j).isInward) (T' i).isInward}
  {hC' : (A.comp E).IsDirected (fun p => (flatPieces S' p).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D').isInward}
  {ρ' : ∀ i j, Marking (S' i j)} (Fi' : ∀ i, FilledMarking (cE' i) (hE' i) (ρ' i))
  (F' : FilledMarking cA' hA' fun i => (Fi' i).marking)
  (G' : FilledMarking cC' hC' (flatMarkings ρ'))
  (hin : ∀ i j, (S' i j).isInward = (S i j).isInward)
  (hinT : ∀ i, (T' i).isInward = (T i).isInward) (Mi : ∀ i j, MarkingMatching (ρ i j) (ρ' i j))
  (h : BarNatan.Cut.IsRefinement cA cE cC) (h' : BarNatan.Cut.IsRefinement cA' cE' cC')
  (hS : ∀ i j, (S i j).IsPlanar) (hS' : ∀ i j, (S' i j).IsPlanar)
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)

/-- The marks with ends inside are kept on the second diagram too. -/
lemma isBoundary_mem_right {z : F'.marking.InternalMark}
    (hz : ((levelsMatching Fi Fi' F F' hin hinT Mi).toReplacement F.circleMarks_pos
      F'.circleMarks_pos).symm.IsBoundary z) :
    z ∈ Set.range (outsideCollapse Fi Fi' F F' G G' hin hinT Mi h h' hS hS' hD hD').right.mark := by
  have e : (levelsMatching Fi Fi' F F' hin hinT Mi).symm =
      levelsMatching Fi' Fi F' F (fun i j => (hin i j).symm) (fun i => (hinT i).symm)
        (fun i j => (Mi i j).symm) := by
    simp only [levelsMatching, FilledMarking.symm_lift]
  exact (outsideCollapse Fi' Fi F' F G' G (fun i j => (hin i j).symm) (fun i => (hinT i).symm)
    (fun i j => (Mi i j).symm) h' h hS' hS hD' hD).isBoundary_mem z
      ((congrArg (fun M : MarkingMatching F'.marking F.marking =>
        (M.toReplacement F'.circleMarks_pos F.circleMarks_pos).IsBoundary z) e).mp hz)

end Nested

/-- The composite code runs as the code whose holes it has in another order. -/
lemma isDirected_comp_of_reindexing {d M : ℕ} {k : Fin d → ℕ} {q : Fin d → ℕ} {k₁ : Fin M → ℕ}
    {ξ : ∀ i, Fin (q i) → Fin M}
    {hbij : Bijective fun p : Fin (∑ i, q i) =>
      ξ (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2}
    {A : ArcCode k 0} {E : ∀ i, ArcCode (fun j => k₁ (ξ i j)) (k i)} {A₁ : ArcCode k₁ 0}
    (R : ArcCode.Reindexing (Equiv.ofBijective _ hbij) (A.comp E) A₁)
    {U : ∀ z, VirtualTangleDiagram (k₁ z)} {D : LinkDiagram}
    (hU : A₁.IsDirected (fun z => (U z).isInward)
      (VirtualTangleDiagram.ofLinkDiagram D).isInward) :
    (A.comp E).IsDirected (fun p => (flatPieces (fun i j => U (ξ i j)) p).isInward)
      (VirtualTangleDiagram.ofLinkDiagram D).isInward := by
  intro z
  have key := hU (ArcCode.reindexPoint (Equiv.ofBijective _ hbij) z)
  replace key := (congrArg (fun w => Sum.elim (fun y : Σ z, Fin (k₁ z) => !(U y.1).isInward y.2)
    (VirtualTangleDiagram.ofLinkDiagram D).isInward w) (R.arc_eq z)).trans key
  have e : ∀ w, Sum.elim
      (fun y : Σ p, Fin _ => !(flatPieces (fun i j => U (ξ i j)) y.1).isInward y.2)
      (VirtualTangleDiagram.ofLinkDiagram D).isInward w =
        Sum.elim (fun y : Σ z, Fin (k₁ z) => !(U y.1).isInward y.2)
          (VirtualTangleDiagram.ofLinkDiagram D).isInward
          (ArcCode.reindexPoint (Equiv.ofBijective _ hbij) w) := by
    rintro (⟨p, o⟩ | o)
    · rfl
    · exact o.elim0
  exact (e _).trans (key.trans (congrArg (!·) (e z).symm))

namespace DiscCut

/-- The marks of the disc lie in the hole that holds it. -/
lemma mark_embedding_disc_mem_range {N N₁ : ℕ} {k : Fin (1 + N) → ℕ} {k₁ : Fin (1 + N₁) → ℕ}
    {A : ArcCode k 0} {A₁ : ArcCode k₁ 0} {q : Fin (1 + N) → ℕ}
    {ξ : ∀ i, Fin (q i) → Fin (1 + N₁)}
    {hbij : Bijective fun p : Fin (∑ i, q i) =>
      ξ (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2}
    {E : ∀ i, ArcCode (fun j => k₁ (ξ i j)) (k i)}
    {R : ArcCode.Reindexing (Equiv.ofBijective _ hbij) (A.comp E) A₁} {x : Fin (1 + N)}
    (hkeep : ∀ i, i ≠ x → ∀ j, ξ i j ≠ Fin.castAdd N₁ 0)
    {U : ∀ z, VirtualTangleDiagram (k₁ z)} {D : LinkDiagram}
    {T : ∀ i, VirtualTangleDiagram (k i)} {cA : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
    {hA : A.IsDirected (fun i => (T i).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
    {cE : ∀ i, Cut (E i) (fun j => U (ξ i j)) (T i)}
    {hE : ∀ i, (E i).IsDirected (fun j => (U (ξ i j)).isInward) (T i).isInward}
    {cC : Cut (A.comp E) (flatPieces fun i j => U (ξ i j))
      (VirtualTangleDiagram.ofLinkDiagram D)}
    {hC : (A.comp E).IsDirected (fun p => (flatPieces (fun i j => U (ξ i j)) p).isInward)
      (VirtualTangleDiagram.ofLinkDiagram D).isInward}
    {c₁ : Cut A₁ U (VirtualTangleDiagram.ofLinkDiagram D)}
    {h₁ : A₁.IsDirected (fun z => (U z).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
    {ν : ∀ z, Marking (U z)} (Fi : ∀ i, FilledMarking (cE i) (hE i) fun j => ν (ξ i j))
    (F : FilledMarking cA hA fun i => (Fi i).marking)
    (G : FilledMarking cC hC (Nested.flatMarkings fun i j => ν (ξ i j)))
    (F₁ : FilledMarking c₁ h₁ ν) (z : Fin (1 + N₁)) (hz : z = Fin.castAdd N₁ 0)
    (y : (ν z).InternalMark ⊕ Fin (k₁ z)) :
    Nested.mark Fi F G ((FilledMarking.reindexMark G F₁ R).symm ((F₁.embedding z).mark y)) ∈
      Set.range (F.embedding x).mark := by
  obtain ⟨p, rfl⟩ := (Equiv.ofBijective _ hbij).surjective z
  have e : (FilledMarking.reindexMark G F₁ R).symm ((F₁.embedding _).mark y) =
      (G.embedding p).mark y := by
    rcases y with m | j
    · exact FilledMarking.reindexMark_symm_mark G F₁ (.inr (.inr ⟨p, m⟩))
    · exact FilledMarking.reindexMark_symm_mark G F₁ (.inl ⟨p, j⟩)
  rw [e]
  exact Nested.mark_embedding_mem_range Fi F G p (by_contra fun hne => hkeep _ hne _ hz) y

variable {N N₁ : ℕ} {k : Fin (1 + N) → ℕ} {k₁ : Fin (1 + N₁) → ℕ} {A : ArcCode k 0}
  {A₁ : ArcCode k₁ 0} {D D' : LinkDiagram} {C : DiscCut A D} {C' : DiscCut A D'}
  {C₁ : DiscCut A₁ D} {C₁' : DiscCut A₁ D'}

lemma pieceMatchings_heq (h₁ : C₁.SharesPieces C₁') {z : Fin (1 + N₁)}
    (hz : z ≠ Fin.castAdd N₁ 0) :
    HEq (pieceMatchings h₁ z) (MarkingMatching.refl (C₁.pieceMarkings z)) := by
  induction z using Fin.addCases with
  | left w => exact absurd (congrArg _ (Subsingleton.elim w 0)) hz
  | right y =>
    rw [pieceMatchings, atDisc_outside]
    exact (cast_heq _ _).trans ((MarkingMatching.minimal_heq_refl _).trans
      (MarkingMatching.refl_heq_of_eq (pieceMarkings_eq C₁ _).symm))

lemma holeMatchings_heq {x : Fin (1 + N)} (h : C.SharesPiecesOff C' x) {i : Fin (1 + N)}
    (hi : i ≠ x) : HEq (holeMatchings h i) (MarkingMatching.refl (C.pieceMarkings i)) := by
  rw [holeMatchings, dif_neg hi]
  exact (cast_heq _ _).trans ((MarkingMatching.minimal_heq_refl _).trans
    (MarkingMatching.refl_heq_of_eq (pieceMarkings_eq C i).symm))

lemma pieceMatchings_eq_bot (h : C.SharesPieces C') {i : Fin (1 + N)} (hi : i = Fin.castAdd N 0) :
    pieceMatchings h i = ⊥ := by
  subst hi
  rfl

lemma isFull_pieceMatchings (h : C.SharesPieces C') {i : Fin (1 + N)} (hi : i ≠ Fin.castAdd N 0) :
    (pieceMatchings h i).IsFull ∧ (pieceMatchings h i).symm.IsFull := by
  induction i using Fin.addCases with
  | left z => exact absurd (congrArg _ (Subsingleton.elim z 0)) hi
  | right x =>
    rw [pieceMatchings, atDisc_outside]
    exact MarkingMatching.isFull_cast _ (atDisc_outside _ _ x) (atDisc_outside _ _ x) _
      (MarkingMatching.isFull_minimal _)

lemma SharesPieces.sharesPiecesOff (h : C.SharesPieces C') :
    C.SharesPiecesOff C' (Fin.castAdd N 0) :=
  ⟨fun i hi => by
    induction i using Fin.addCases with
    | left z => exact absurd (congrArg _ (Subsingleton.elim z 0)) hi
    | right y => exact h.1 y, h.2⟩

lemma circleMarks_pieceMarkings (i : Fin (1 + N)) (f : Fin (C.tangle i).numFreeCircles) :
    0 < (C.pieceMarkings i).circleMarks f := by
  rw [pieceMarkings_eq]
  exact Nat.one_pos

lemma exists_collapse_pieceMarkings (i : Fin (1 + N)) {ν : Marking (C.tangle i)}
    (hν : ∀ f, 0 < ν.circleMarks f) :
    Nonempty (Marking.Collapse (C.pieceMarkings i) ν) := by
  rw [pieceMarkings_eq]
  exact Marking.exists_collapse_minimal ν hν

variable {x : Fin (1 + N)} (h : C.SharesPiecesOff C' x) (h₁ : C₁.SharesPieces C₁')
  {q : Fin (1 + N) → ℕ} {ξ : ∀ i, Fin (q i) → Fin (1 + N₁)}
  {hbij : Bijective fun p : Fin (∑ i, q i) =>
    ξ (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2}
  {E : ∀ i, ArcCode (fun j => k₁ (ξ i j)) (k i)}
  {cE : ∀ i, Cut (E i) (fun j => C₁.tangle (ξ i j)) (C.tangle i)}
  {cE' : ∀ i, Cut (E i) (fun j => C₁'.tangle (ξ i j)) (C'.tangle i)}
  {cC : Cut (A.comp E) (flatPieces fun i j => C₁.tangle (ξ i j))
    (VirtualTangleDiagram.ofLinkDiagram D)}
  {cC' : Cut (A.comp E) (flatPieces fun i j => C₁'.tangle (ξ i j))
    (VirtualTangleDiagram.ofLinkDiagram D')}
  {R : ArcCode.Reindexing (Equiv.ofBijective _ hbij) (A.comp E) A₁}
  (hR : Cut.IsReindexing (T := C₁.tangle) R cC C₁.cut)
  (hR' : Cut.IsReindexing (T := C₁'.tangle) R cC' C₁'.cut)
  (href : Cut.IsRefinement C.cut cE cC) (href' : Cut.IsRefinement C'.cut cE' cC')
  (hE : ∀ i, (E i).IsDirected (fun j => (C₁.tangle (ξ i j)).isInward) (C.tangle i).isInward)
  (hkeep : ∀ i, i ≠ x → ∀ j, ξ i j ≠ Fin.castAdd N₁ 0)
  (hcut : ∀ i, i ≠ x → HEq (cE i) (cE' i))
  (hplanar : ∀ z, (C₁.tangle z).IsPlanar) (hplanar' : ∀ z, (C₁'.tangle z).IsPlanar)
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)

include hR hR' href href' hE hkeep hcut hplanar hplanar' hD hD' in
/-- **A disc inside one hole**: the markings filled along both levels widen the inside from the
disc to the hole, whatever matchings of the least markings are full off the hole. -/
theorem nonempty_widening {M₀ : ∀ i, MarkingMatching (C.pieceMarkings i) (C'.pieceMarkings i)}
    (h₀ : M₀ x = ⊥) (hfull : ∀ i, i ≠ x → (M₀ i).IsFull ∧ (M₀ i).symm.IsFull)
    (hsame : ∀ i, i ≠ x → HEq (M₀ i) (MarkingMatching.refl (C.pieceMarkings i))) :
    Nonempty (InnerTangle.Widening (innerTangle h₁) (C.filling.innerTangle C'.filling
      h.isInward_tangle_eq (funext fun o => o.elim0) M₀ x h₀ hfull)) := by
  classical
  have hl : (VirtualTangleDiagram.ofLinkDiagram D').isInward =
      (VirtualTangleDiagram.ofLinkDiagram D).isInward := funext fun o => o.elim0
  have hE' : ∀ i, (E i).IsDirected (fun j => (C₁'.tangle (ξ i j)).isInward)
      (C'.tangle i).isInward := fun i => by
    rw [h.isInward_tangle_eq i]
    simp only [h₁.isInward_tangle_eq]
    exact hE i
  -- along the composite
  let ρ : ∀ i j, Marking (C₁.tangle (ξ i j)) := fun i j => C₁.pieceMarkings (ξ i j)
  let ρ' : ∀ i j, Marking (C₁'.tangle (ξ i j)) := fun i j => C₁'.pieceMarkings (ξ i j)
  let Mi : ∀ i j, MarkingMatching (ρ i j) (ρ' i j) := fun i j => pieceMatchings h₁ (ξ i j)
  obtain ⟨G⟩ := nonempty_filledMarking cC (isDirected_comp_of_reindexing R C₁.isDirected)
    (Nested.flatMarkings ρ)
    fun p f => circleMarks_pieceMarkings (C := C₁) _ f
  obtain ⟨G'⟩ := nonempty_filledMarking cC' (isDirected_comp_of_reindexing R C₁'.isDirected)
    (Nested.flatMarkings ρ')
    fun p f => circleMarks_pieceMarkings (C := C₁') _ f
  let reidx := FilledMarking.reindexOutsideCollapse G G' C₁.filling C₁'.filling
    hR hplanar hD h₁.isInward_tangle_eq hl (pieceMatchings h₁) hR' hplanar' hD'
  have hsurj : Surjective reidx.left.arc := by
    have e := (FilledMarking.reindexArc (ν := C₁.pieceMarkings) G C₁.filling R).surjective
    exact e
  -- along two levels, alike off the hole
  let Fi : ∀ i, FilledMarking (cE i) (hE i) (ρ i) := fun i =>
    (nonempty_filledMarking (cE i) (hE i) (ρ i)
      fun j f => circleMarks_pieceMarkings (C := C₁) _ f).some
  have hlevel : ∀ i, ∃ (Fi' : FilledMarking (cE' i) (hE' i) (ρ' i))
      (μ : Marking (C.tangle i)) (μ' : Marking (C'.tangle i))
      (N : MarkingMatching (Fi i).marking Fi'.marking) (N₁ : MarkingMatching μ μ')
      (K₁ : Marking.Collapse μ (Fi i).marking) (K₁' : Marking.Collapse μ' Fi'.marking)
      (K₂ : Marking.Collapse (C.pieceMarkings i) μ)
      (K₂' : Marking.Collapse (C'.pieceMarkings i) μ'),
      (∀ f, 0 < μ.circleMarks f) ∧ (∀ f, 0 < μ'.circleMarks f) ∧
      N ≤ (Fi i).lift Fi' (fun j => h₁.isInward_tangle_eq (ξ i j)) (h.isInward_tangle_eq i)
          (Mi i) ∧
      MarkingMatching.CollapsesOutside K₁ K₁' Sum.inr Sum.inr N₁ N ∧
      MarkingMatching.Collapses K₂ K₂' (M₀ i) N₁ ∧
      (i = x → N = ⊥ ∧ Surjective K₁.mark ∧ Surjective K₁'.mark) ∧
      (i ≠ x → N.IsFull ∧ N.symm.IsFull) := by
    intro i
    by_cases hi : i = x
    · obtain ⟨Fi'⟩ := nonempty_filledMarking (cE' i) (hE' i) (ρ' i)
        fun j f => circleMarks_pieceMarkings (C := C₁') _ f
      subst hi
      refine ⟨Fi', _, _, ⊥, ⊥, Marking.Collapse.refl _, Marking.Collapse.refl _,
        (exists_collapse_pieceMarkings i (Fi i).circleMarks_pos).some,
        (exists_collapse_pieceMarkings i Fi'.circleMarks_pos).some, (Fi i).circleMarks_pos,
        Fi'.circleMarks_pos, MarkingMatching.bot_le _, MarkingMatching.collapsesOutside_self _, ?_,
        fun _ => ⟨rfl, surjective_id, surjective_id⟩, fun hne => absurd rfl hne⟩
      rw [h₀]
      exact MarkingMatching.collapses_bot _ _
    · have hS : (fun j => C₁'.tangle (ξ i j)) = fun j => C₁.tangle (ξ i j) := funext fun j => by
        have key : ∀ z, z ≠ Fin.castAdd N₁ 0 → C₁'.tangle z = C₁.tangle z := fun z hz => by
          induction z using Fin.addCases with
          | left w => exact absurd (congrArg _ (Subsingleton.elim w 0)) hz
          | right y => exact h₁.1 y
        exact key _ (hkeep i hi j)
      have hρ : HEq (ρ' i) (ρ i) := Function.hfunext rfl fun j j' e => by
        obtain rfl := eq_of_heq e
        refine (heq_of_eq (pieceMarkings_eq C₁' _)).trans (HEq.trans ?_
          (heq_of_eq (pieceMarkings_eq C₁ _).symm))
        rw [show C₁'.tangle (ξ i j) = C₁.tangle (ξ i j) from congrFun hS j]
      have hμ : HEq (C'.pieceMarkings i) (C.pieceMarkings i) := by
        refine (heq_of_eq (pieceMarkings_eq C' i)).trans (HEq.trans ?_
          (heq_of_eq (pieceMarkings_eq C i).symm))
        rw [h.1 i hi]
      obtain ⟨K⟩ := exists_collapse_pieceMarkings i (Fi i).circleMarks_pos
      obtain ⟨Fi', K', hK⟩ := FilledMarking.exists_collapsesOutside_of_heq (hE' := hE' i) hS
        (h.1 i hi) (hcut i hi).symm hρ (fun j => pieceMatchings_heq h₁ (hkeep i hi j)) (Fi i) hμ K
        (hsame i hi) (fun j => h₁.isInward_tangle_eq (ξ i j))
        (h.isInward_tangle_eq i)
      exact ⟨Fi', _, _, _, M₀ i, K, K', Marking.Collapse.refl _,
        Marking.Collapse.refl _, circleMarks_pieceMarkings i, circleMarks_pieceMarkings i,
        MarkingMatching.le_refl _, hK.1, MarkingMatching.collapses_refl _, fun e => absurd e hi,
        fun _ => hK.2⟩
  choose Fi' μ μ' N N₁ K₁ K₁' K₂ K₂' hpos hpos' hle hout hin' hat hoff using hlevel
  obtain ⟨F⟩ := nonempty_filledMarking C.cut C.isDirected (fun i => (Fi i).marking)
    fun i => (Fi i).circleMarks_pos
  obtain ⟨F'⟩ := nonempty_filledMarking C'.cut C'.isDirected (fun i => (Fi' i).marking)
    fun i => (Fi' i).circleMarks_pos
  let nested := Nested.outsideCollapse Fi Fi' F F' G G'
    (fun i j => h₁.isInward_tangle_eq (ξ i j)) h.isInward_tangle_eq Mi href href'
    (fun i j => hplanar _) (fun i j => hplanar' _) hD hD'
  let fine := Nested.levelsMatching Fi Fi' F F' (fun i j => h₁.isInward_tangle_eq (ξ i j))
    h.isInward_tangle_eq Mi
  let up := (reidx.inverse hsurj).trans nested
  have hback : ∀ z, (fine.toReplacement F.circleMarks_pos F'.circleMarks_pos).symm.IsBoundary z →
      z ∈ Set.range nested.right.mark := fun z hz =>
    Nested.isBoundary_mem_right Fi F G Fi' F' G' (fun i j => h₁.isInward_tangle_eq (ξ i j))
      h.isInward_tangle_eq Mi href href' (fun i j => hplanar _) (fun i j => hplanar' _) hD hD' hz
  obtain ⟨J₀, hJ₀, hJ₀'⟩ := up.exists_innerTangle_up (innerTangle h₁) fun z hz =>
    DiagramMatching.OutsideCollapse.trans_isBoundary_mem_right (reidx.inverse hsurj) nested
      (fun y _ => ⟨_, (reidx.renamingToCoarse hsurj).right.mark.apply_symm_apply y⟩) hback hz
  -- the hole inside
  obtain ⟨F₁⟩ := nonempty_filledMarking C.cut C.isDirected μ hpos
  obtain ⟨F₁'⟩ := nonempty_filledMarking C'.cut C'.isDirected μ' hpos'
  let down := FilledMarking.outsideCollapse F₁ F K₁ F₁' F' K₁' h.isInward_tangle_eq hl hout
  let J := F.innerTangle F' h.isInward_tangle_eq hl N x (hat x rfl).1 fun i hi => hoff i hi
  obtain ⟨K, hK, hK'⟩ := down.exists_innerTangle_down J
    (fun y => FilledMarking.embedding_mem_range_collapse F₁ F K₁ (hat x rfl).2.1 y)
    fun y => FilledMarking.embedding_mem_range_collapse F₁' F' K₁' (hat x rfl).2.2 y
  let coll := FilledMarking.replacementCollapse C.filling F₁ K₂ C'.filling F₁' K₂'
    h.isInward_tangle_eq hl hin'
  refine ⟨{
    filled := (Fi x).marking
    filled' := (Fi' x).marking
    marking := F.marking
    marking' := F'.marking
    circleMarks_pos := F.circleMarks_pos
    circleMarks_pos' := F'.circleMarks_pos
    matching := fine
    wider := F.lift F' h.isInward_tangle_eq hl N
    wider_le := F.lift_mono F' h.isInward_tangle_eq hl hle
    kept := _
    up := up
    down := down
    collapse := coll
    smallTangle := J₀
    wideTangle := J
    keptTangle := K
    smallTangle_liesOver := hJ₀
    smallTangle_liesOver' := hJ₀'
    wideTangle_liesOver := hK
    wideTangle_liesOver' := hK'
    mark_mem := fun m => ?_
    mark_mem' := fun m => ?_
    retract_mem := fun m => ?_
    retract_boundary := fun j => ?_
    retract_mem' := fun m => ?_
    retract_boundary' := fun j => ?_ }⟩
  · rw [hJ₀.mark_eq]
    exact mark_embedding_disc_mem_range hkeep Fi F G C₁.filling _ rfl m
  · rw [hJ₀'.mark_eq]
    exact mark_embedding_disc_mem_range hkeep Fi' F' G' C₁'.filling _ rfl m
  all_goals
    have hk : ∀ y, K.source.mark y = down.left.retract (J.source.mark y) := fun y => by
      rw [hK.mark_eq, down.left.retract_mark]
    have hk' : ∀ y, K.target.mark y = down.right.retract (J.target.mark y) := fun y => by
      rw [hK'.mark_eq, down.right.retract_mark]
  · rw [hk]
    obtain ⟨z, hz⟩ := (FilledMarking.retract_embedding F₁ F K₁ x).1 m
    exact hz ▸ (FilledMarking.retract_embedding C.filling F₁ K₂ x).1 z
  · rw [hk]
    exact (congrArg coll.left.retract ((FilledMarking.retract_embedding F₁ F K₁ x).2 j)).trans
      ((FilledMarking.retract_embedding C.filling F₁ K₂ x).2 j)
  · rw [hk']
    obtain ⟨z, hz⟩ := (FilledMarking.retract_embedding F₁' F' K₁' x).1 m
    exact hz ▸ (FilledMarking.retract_embedding C'.filling F₁' K₂' x).1 z
  · rw [hk']
    exact (congrArg coll.right.retract ((FilledMarking.retract_embedding F₁' F' K₁' x).2 j)).trans
      ((FilledMarking.retract_embedding C'.filling F₁' K₂' x).2 j)

include hR hR' href href' hE hkeep hcut hplanar hplanar' hD hD' in
/-- The inside widens from a disc to a hole holding it. -/
theorem nonempty_widening_hole :
    Nonempty (InnerTangle.Widening (innerTangle h₁) (holeTangle h)) :=
  nonempty_widening h h₁ hR hR' href href' hE hkeep hcut hplanar hplanar' hD hD'
    (holeMatchings_self h) (fun _ hi => isFull_holeMatchings h hi)
    fun _ hi => holeMatchings_heq h hi

include hR hR' href href' hE hkeep hcut hplanar hplanar' hD hD' in
/-- A chain map over the disc gives one over the hole that induces the same maps in homology. -/
theorem exists_isChainMap_holeReplacement {n : ℕ} {p : ZMod 2} {s : ℤ}
    {f : (replacement h₁).marking.Chain →ₗ[ℚ] (replacement h₁).marking'.Chain}
    (hf : (replacement h₁).IsChainMap n p s f) (hp : resolutionParity D + p = resolutionParity D')
    {φ : GradedMap n D D'} (hφ : (replacement h₁).Induces n s f φ) :
    ∃ g, (holeReplacement h).IsChainMap n p s g ∧ (holeReplacement h).Induces n s g φ := by
  obtain ⟨H⟩ := nonempty_widening_hole h h₁ hR hR' href href' hE hkeep hcut hplanar hplanar' hD hD'
  obtain ⟨g, hg, hind⟩ := H.exists_isChainMap_induces hf hp
  exact ⟨g, hg, hind φ hφ⟩

section Disc

variable {N N₁ : ℕ} {k : Fin (1 + N) → ℕ} {k₁ : Fin (1 + N₁) → ℕ} {A : ArcCode k 0}
  {A₁ : ArcCode k₁ 0} {D D' : LinkDiagram} {C : DiscCut A D} {C' : DiscCut A D'}
  {C₁ : DiscCut A₁ D} {C₁' : DiscCut A₁ D'} (h : C.SharesPieces C') (h₁ : C₁.SharesPieces C₁')
  {q : Fin (1 + N) → ℕ} {ξ : ∀ i, Fin (q i) → Fin (1 + N₁)}
  {hbij : Bijective fun p : Fin (∑ i, q i) =>
    ξ (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2}
  {E : ∀ i, ArcCode (fun j => k₁ (ξ i j)) (k i)}
  {cE : ∀ i, Cut (E i) (fun j => C₁.tangle (ξ i j)) (C.tangle i)}
  {cE' : ∀ i, Cut (E i) (fun j => C₁'.tangle (ξ i j)) (C'.tangle i)}
  {cC : Cut (A.comp E) (flatPieces fun i j => C₁.tangle (ξ i j))
    (VirtualTangleDiagram.ofLinkDiagram D)}
  {cC' : Cut (A.comp E) (flatPieces fun i j => C₁'.tangle (ξ i j))
    (VirtualTangleDiagram.ofLinkDiagram D')}
  {R : ArcCode.Reindexing (Equiv.ofBijective _ hbij) (A.comp E) A₁}

/-- The inside widens from a disc to a larger one holding it. -/
theorem nonempty_widening_disc (hR : Cut.IsReindexing (T := C₁.tangle) R cC C₁.cut)
    (hR' : Cut.IsReindexing (T := C₁'.tangle) R cC' C₁'.cut)
    (href : Cut.IsRefinement C.cut cE cC) (href' : Cut.IsRefinement C'.cut cE' cC')
    (hE : ∀ i, (E i).IsDirected (fun j => (C₁.tangle (ξ i j)).isInward) (C.tangle i).isInward)
    (hkeep : ∀ i, i ≠ Fin.castAdd N 0 → ∀ j, ξ i j ≠ Fin.castAdd N₁ 0)
    (hcut : ∀ i, i ≠ Fin.castAdd N 0 → HEq (cE i) (cE' i))
    (hplanar : ∀ z, (C₁.tangle z).IsPlanar) (hplanar' : ∀ z, (C₁'.tangle z).IsPlanar)
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) :
    Nonempty (InnerTangle.Widening (innerTangle h₁) (innerTangle h)) :=
  nonempty_widening h.sharesPiecesOff h₁ hR hR' href href' hE hkeep hcut hplanar hplanar' hD hD'
    (pieceMatchings_eq_bot h rfl) (fun _ hi => isFull_pieceMatchings h hi)
    fun _ hi => pieceMatchings_heq h hi

end Disc

end DiscCut

end Canon.LinkHomology.KhovanovRozansky

end
