import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ColumnCut
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Renumber
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.Lift
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.InnerEdgeMarking

/-!
# The replacement of a column

The diagrams drawn at the two ends of a column, with marks where their arcs meet the disc and
the crossings outside, differ by what is over the disc only: the crossings, marks and arcs outside
correspond along the cuts. Over the disc are the two pieces there with any markings, and with any
matching of parts of these, as for a column inside the column.

## Main definitions

* `Marking.minimal`: one mark on each edge between crossings and on each free circle;
* `LinkCobordism.ColumnCut.replacementWith`: the replacement for markings of the pieces over the
  disc, a part of which may be matched;
* `LinkCobordism.ColumnCut.replacement`: that for the minimal markings, all over the disc inside.

## Main results

* `LinkCobordism.ColumnCut.hasDistinctBoundary_replacementWith`,
  `LinkCobordism.ColumnCut.hasDistinctBoundary_symm_replacementWith`;
* `LinkCobordism.ColumnCut.matchingWith_mono`.
-/

noncomputable section

namespace Canon

namespace LinkHomology.KhovanovRozansky

/-- One mark on each edge between two crossings and on each free circle, none on the other
edges. -/
def Marking.minimal {b : ℕ} (D : VirtualTangleDiagram b) : Marking D :=
  { Marking.onInnerEdges D with circleMarks := fun _ => 1 }

instance {b : ℕ} (D : VirtualTangleDiagram b) : IsEmpty (Marking.minimal D).MarklessCircle :=
  ⟨fun f => Nat.one_ne_zero f.2⟩

/-- A family over the holes of a column from its member at the disc and those at the crossings
outside. -/
def atDisc {N : ℕ} {P : Fin (1 + N) → Sort*} (p : P (Fin.castAdd N 0))
    (q : ∀ x, P (Fin.natAdd 1 x)) : ∀ i, P i :=
  Fin.addCases (fun z => Subsingleton.elim 0 z ▸ p) q

@[simp] lemma atDisc_disc {N : ℕ} {P : Fin (1 + N) → Sort*} (p : P (Fin.castAdd N 0))
    (q : ∀ x, P (Fin.natAdd 1 x)) : atDisc p q (Fin.castAdd N 0) = p := by
  simp [atDisc]

@[simp] lemma atDisc_outside {N : ℕ} {P : Fin (1 + N) → Sort*} (p : P (Fin.castAdd N 0))
    (q : ∀ x, P (Fin.natAdd 1 x)) (x : Fin N) : atDisc p q (Fin.natAdd 1 x) = q x := by
  simp [atDisc]

lemma forall_atDisc {N : ℕ} {P : Fin (1 + N) → Sort*} {C : ∀ i, P i → Prop}
    {p : P (Fin.castAdd N 0)} {q : ∀ x, P (Fin.natAdd 1 x)} (hp : C _ p)
    (hq : ∀ x, C _ (q x)) (i : Fin (1 + N)) : C i (atDisc p q i) := by
  induction i using Fin.addCases with
  | left z =>
    obtain rfl : z = 0 := Subsingleton.elim _ _
    rw [atDisc_disc]
    exact hp
  | right x =>
    rw [atDisc_outside]
    exact hq x

namespace MarkingMatching

/-- The minimal markings of one code given twice, all matched. -/
def minimal {b : ℕ} {T T' : VirtualTangleDiagram b} (h : T' = T) :
    MarkingMatching (Marking.minimal T) (Marking.minimal T') :=
  h ▸ MarkingMatching.refl (Marking.minimal T')

lemma hasDistinctBoundary_refl {b : ℕ} {T : VirtualTangleDiagram b} (ν : Marking T) :
    (MarkingMatching.refl ν).HasDistinctBoundary := by
  rintro (y | j)
  · exact absurd y.2 (by simp [MarkingMatching.refl])
  · exact absurd j.1.2 (by simp [MarkingMatching.refl])

lemma hasDistinctBoundary_minimal {b : ℕ} {T T' : VirtualTangleDiagram b} (h : T' = T) :
    (minimal h).HasDistinctBoundary ∧ (minimal h).symm.HasDistinctBoundary := by
  subst h
  exact ⟨hasDistinctBoundary_refl _, hasDistinctBoundary_refl _⟩

section Cast

variable {b : ℕ} {T T' : VirtualTangleDiagram b} {μ μ₁ : Marking T} {μ' μ₁' : Marking T'}
  (M N : MarkingMatching μ μ') (e : μ₁ = μ) (e' : μ₁' = μ')
  (h : MarkingMatching μ μ' = MarkingMatching μ₁ μ₁')

include e e' in
lemma hasDistinctBoundary_cast (hM : M.HasDistinctBoundary) : (cast h M).HasDistinctBoundary := by
  subst e e'
  exact hM

include e e' in
lemma hasDistinctBoundary_symm_cast (hM : M.symm.HasDistinctBoundary) :
    (cast h M).symm.HasDistinctBoundary := by
  subst e e'
  exact hM

include e e' in
lemma cast_le_cast (hMN : M ≤ N) : cast h M ≤ cast h N := by
  subst e e'
  exact hMN

end Cast

/-- The minimal markings of one code given twice are matched alike in both directions. -/
lemma symm_minimal {b : ℕ} {D D' : VirtualTangleDiagram b} (h : D' = D) :
    (minimal h).symm = minimal h.symm := by
  subst h
  simp [minimal, symm, MarkingMatching.refl]

/-- Reading equal markings changes nothing of the other direction. -/
lemma symm_cast {b : ℕ} {D D' : VirtualTangleDiagram b} {ν μ : Marking D} {ν' μ' : Marking D'}
    (e : μ = ν) (e' : μ' = ν') (M : MarkingMatching ν ν')
    (h : MarkingMatching ν ν' = MarkingMatching μ μ')
    (h' : MarkingMatching ν' ν = MarkingMatching μ' μ) :
    (cast h M).symm = cast h' M.symm := by
  subst e e'
  rfl

lemma symm_bot {b : ℕ} {D D' : VirtualTangleDiagram b} {ν : Marking D} {ν' : Marking D'} :
    (⊥ : MarkingMatching ν ν').symm = ⊥ :=
  rfl

end MarkingMatching

lemma congrPEquiv_symm {α α' β β' : Type*} (e : α ≃ α') (e' : β ≃ β') (f : α ≃. β) :
    (congrPEquiv e e' f).symm = congrPEquiv e' e f.symm := by
  refine PEquiv.ext fun b => ?_
  obtain ⟨b, rfl⟩ := e'.surjective b
  rw [congrPEquiv_apply]
  refine Option.ext fun a => ?_
  obtain ⟨a, rfl⟩ := e.surjective a
  rw [(congrPEquiv e e' f).eq_some_iff, congrPEquiv_apply, Option.map_eq_some_iff,
    Option.map_eq_some_iff]
  simp [f.eq_some_iff]

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : ArcCode k l}
  {T T' : ∀ i, VirtualTangleDiagram (k i)} {D D' : VirtualTangleDiagram l}
  {c : BarNatan.Cut A T D} {c' : BarNatan.Cut A T' D'}
  {hdir : A.IsDirected (fun i => (T i).isInward) D.isInward}
  {hdir' : A.IsDirected (fun i => (T' i).isInward) D'.isInward}
  {ν : ∀ i, Marking (T i)} {ν' : ∀ i, Marking (T' i)}

/-- The lift of the matchings in the other direction is the lift in the other direction. -/
lemma FilledMarking.symm_lift (F : FilledMarking c hdir ν) (F' : FilledMarking c' hdir' ν')
    (hin : ∀ i, (T' i).isInward = (T i).isInward) (hl : D'.isInward = D.isInward)
    (M : ∀ i, MarkingMatching (ν i) (ν' i)) :
    (F.lift F' hin hl M).symm =
      F'.lift F (fun i => (hin i).symm) hl.symm fun i => (M i).symm := by
  simp only [FilledMarking.lift, MarkingMatching.symm, MarkingMatching.mk.injEq,
    congrPEquiv_symm]
  exact ⟨rfl, rfl, rfl⟩

end LinkHomology.KhovanovRozansky

namespace LinkCobordism.ColumnCut

open LinkHomology.KhovanovRozansky

variable {L₀ L₁ L L' : Link} {S : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}
  {D D' : LinkDiagram} {V : D.Drawing L} {V' : D'.Drawing L'}
  (K : S.ColumnCut centre radius a b V V')

/-- Over each hole the strands run the same way at both ends of the column. -/
theorem isInward_tangle_eq (i : Fin (1 + K.numOutside)) :
    (K.tangle' i).isInward = (K.tangle i).isInward :=
  funext fun o => ((K.isFilling' i).isInward_eq o).trans ((K.isFilling i).isInward_eq o).symm

/-- The arc diagram runs as the pieces at the first time. -/
theorem isDirected : K.code.IsDirected (fun i => (K.tangle i).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D).isInward := by
  convert K.isPiece.isDirected using 1
  funext i o
  exact (K.isFilling i).isInward_eq o

/-- The arc diagram runs as the pieces at the last time. -/
theorem isDirected' : K.code.IsDirected (fun i => (K.tangle' i).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D').isInward := by
  convert K.isDirected using 1
  exact funext K.isInward_tangle_eq

variable (ν : Marking (K.tangle (Fin.castAdd K.numOutside 0)))
  (ν' : Marking (K.tangle' (Fin.castAdd K.numOutside 0)))
  (hν : ∀ f, 0 < ν.circleMarks f) (hν' : ∀ f, 0 < ν'.circleMarks f)

/-- The markings of the pieces: the given one over the disc and minimal ones outside. -/
abbrev pieceMarkings : ∀ i, Marking (K.tangle i) :=
  atDisc ν fun _ => Marking.minimal _

/-- The markings of the pieces at the last time. -/
abbrev pieceMarkings' : ∀ i, Marking (K.tangle' i) :=
  atDisc ν' fun _ => Marking.minimal _

/-- The marking of the first diagram that the markings of the pieces fill. -/
def filling : FilledMarking K.cut K.isDirected (K.pieceMarkings ν) :=
  (nonempty_filledMarking _ _ _
    (forall_atDisc (C := fun i (μ : Marking (K.tangle i)) => ∀ f, 0 < μ.circleMarks f) hν
      fun _ _ => Nat.one_pos)).some

/-- The marking of the last diagram that the markings of the pieces fill. -/
def filling' : FilledMarking K.cut' K.isDirected' (K.pieceMarkings' ν') :=
  (nonempty_filledMarking _ _ _
    (forall_atDisc (C := fun i (μ : Marking (K.tangle' i)) => ∀ f, 0 < μ.circleMarks f) hν'
      fun _ _ => Nat.one_pos)).some

/-- The matchings of the pieces: the given one over the disc and all outside. -/
abbrev pieceMatchings (M : MarkingMatching ν ν') :
    ∀ i, MarkingMatching (K.pieceMarkings ν i) (K.pieceMarkings' ν' i) :=
  atDisc (cast (by simp) M) fun x => cast (by simp) (MarkingMatching.minimal (K.tangle_outside x))

/-- The matching of the two diagrams that a matching over the disc gives. -/
def matchingWith (M : MarkingMatching ν ν') :
    MarkingMatching (K.filling ν hν).marking (K.filling' ν' hν').marking :=
  (K.filling ν hν).lift (K.filling' ν' hν') K.isInward_tangle_eq (funext fun o => o.elim0)
    (K.pieceMatchings ν ν' M)

/-- The replacement of the column that keeps, besides all outside, what a matching over the disc
matches. -/
def replacementWith (M : MarkingMatching ν ν') : DiagramMatching D D' :=
  (K.matchingWith ν ν' hν hν' M).toReplacement (K.filling ν hν).circleMarks_pos
    (K.filling' ν' hν').circleMarks_pos

/-- Distinct boundaries over the disc give distinct boundaries of the replacement. -/
theorem hasDistinctBoundary_replacementWith {M : MarkingMatching ν ν'}
    (hM : M.HasDistinctBoundary) :
    (K.replacementWith ν ν' hν hν' M).HasDistinctBoundary := by
  refine MarkingMatching.hasDistinctBoundary_toReplacement _ _ _
    (FilledMarking.hasDistinctBoundary_lift _ _ _ _ fun i => ?_)
  induction i using Fin.addCases with
  | left z =>
    obtain rfl : z = 0 := Subsingleton.elim _ _
    rw [pieceMatchings, atDisc_disc]
    exact MarkingMatching.hasDistinctBoundary_cast M (atDisc_disc _ _) (atDisc_disc _ _) _ hM
  | right x =>
    rw [pieceMatchings, atDisc_outside]
    exact MarkingMatching.hasDistinctBoundary_cast _ (atDisc_outside _ _ x) (atDisc_outside _ _ x)
      _ (MarkingMatching.hasDistinctBoundary_minimal _).1

/-- Distinct boundaries over the disc in the other direction give the same for the replacement. -/
theorem hasDistinctBoundary_symm_replacementWith {M : MarkingMatching ν ν'}
    (hM : M.symm.HasDistinctBoundary) :
    (K.replacementWith ν ν' hν hν' M).symm.HasDistinctBoundary := by
  rw [replacementWith, MarkingMatching.symm_toReplacement]
  refine MarkingMatching.hasDistinctBoundary_toReplacement _ _ _ ?_
  rw [matchingWith, FilledMarking.symm_lift]
  refine FilledMarking.hasDistinctBoundary_lift _ _ _ _ fun i => ?_
  induction i using Fin.addCases with
  | left z =>
    obtain rfl : z = 0 := Subsingleton.elim _ _
    rw [pieceMatchings, atDisc_disc]
    exact MarkingMatching.hasDistinctBoundary_symm_cast M (atDisc_disc _ _) (atDisc_disc _ _) _ hM
  | right x =>
    rw [pieceMatchings, atDisc_outside]
    exact MarkingMatching.hasDistinctBoundary_symm_cast _ (atDisc_outside _ _ x)
      (atDisc_outside _ _ x) _ (MarkingMatching.hasDistinctBoundary_minimal _).2

/-- Matching less over the disc puts more inside, with the same markings. -/
theorem matchingWith_mono {M N : MarkingMatching ν ν'} (h : M ≤ N) :
    K.matchingWith ν ν' hν hν' M ≤ K.matchingWith ν ν' hν hν' N := by
  refine FilledMarking.lift_mono _ _ _ _ fun i => ?_
  induction i using Fin.addCases with
  | left z =>
    obtain rfl : z = 0 := Subsingleton.elim _ _
    rw [pieceMatchings, pieceMatchings, atDisc_disc, atDisc_disc]
    exact MarkingMatching.cast_le_cast M N (atDisc_disc _ _) (atDisc_disc _ _) _ h
  | right x =>
    rw [pieceMatchings, pieceMatchings, atDisc_outside, atDisc_outside]
    exact MarkingMatching.le_refl _

/-- The replacement of the column, with the least markings of the pieces: inside is all that is
over the disc. -/
def replacement : DiagramMatching D D' :=
  K.replacementWith (Marking.minimal _) (Marking.minimal _) (fun _ => Nat.one_pos)
    (fun _ => Nat.one_pos) ⊥

/-- The replacement of a column has a distinct boundary. -/
theorem hasDistinctBoundary_replacement :
    K.replacement.HasDistinctBoundary ∧ K.replacement.symm.HasDistinctBoundary :=
  ⟨K.hasDistinctBoundary_replacementWith _ _ _ _ MarkingMatching.hasDistinctBoundary_bot,
    K.hasDistinctBoundary_symm_replacementWith _ _ _ _ MarkingMatching.hasDistinctBoundary_bot⟩

end LinkCobordism.ColumnCut

end Canon
