import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.Replacement

/-!
# Composing matchings of markings

Matchings compose piece by piece: those lifted to diagrams cut alike compose when those of the
pieces do. Two replacements share the outside in the diagram between them when what the one leaves
inside there is what the other does.

## Main definitions

* `MarkingMatching.IsTrans`: a matching is the composite of two;
* `DiagramMatching.SharesOutside`.

## Main results

* `FilledMarking.isTrans_lift`.
-/

noncomputable section

namespace Canon

namespace LinkHomology.KhovanovRozansky

section PartialBijections

variable {α α' α'' β β' β'' : Type*}

lemma congrPEquiv_trans (e : α ≃ α') (e' : β ≃ β') (e'' : α'' ≃ β'') (f : α ≃. β) (g : β ≃. α'') :
    (congrPEquiv e e' f).trans (congrPEquiv e' e'' g) = congrPEquiv e e'' (f.trans g) := by
  refine PEquiv.ext fun x => ?_
  obtain ⟨a, rfl⟩ := e.surjective x
  rw [congrPEquiv_apply]
  show ((congrPEquiv e e' f (e a)).bind (congrPEquiv e' e'' g)) = ((f a).bind g).map e''
  rw [congrPEquiv_apply]
  cases f a <;> simp [congrPEquiv_apply]

lemma sumPEquiv_trans (f : α ≃. α') (f' : α' ≃. α'') (g : β ≃. β') (g' : β' ≃. β'') :
    (sumPEquiv f g).trans (sumPEquiv f' g') = sumPEquiv (f.trans f') (g.trans g') := by
  refine PEquiv.ext fun x => ?_
  rcases x with a | b
  · show ((f a).map Sum.inl).bind (sumPEquiv f' g') = ((f a).bind f').map Sum.inl
    cases f a <;> rfl
  · show ((g b).map Sum.inr).bind (sumPEquiv f' g') = ((g b).bind g').map Sum.inr
    cases g b <;> rfl

lemma sigmaPEquiv_trans {ι : Type*} {A A' A'' : ι → Type*} (f : ∀ i, A i ≃. A' i)
    (g : ∀ i, A' i ≃. A'' i) :
    (sigmaPEquiv f).trans (sigmaPEquiv g) = sigmaPEquiv fun i => (f i).trans (g i) := by
  refine PEquiv.ext fun ⟨i, a⟩ => ?_
  show ((f i a).map (Sigma.mk i)).bind (sigmaPEquiv g) = ((f i a).bind (g i)).map (Sigma.mk i)
  cases f i a <;> rfl

end PartialBijections

namespace MarkingMatching

variable {b : ℕ} {D D' D'' : VirtualTangleDiagram b} {ν : Marking D} {ν' : Marking D'}
  {ν'' : Marking D''}

/-- The matching `R` matches what `M` and `N` match one after the other. -/
def IsTrans (M : MarkingMatching ν ν') (N : MarkingMatching ν' ν'')
    (R : MarkingMatching ν ν'') : Prop :=
  M.crossings.trans N.crossings = R.crossings ∧ M.marks.trans N.marks = R.marks ∧
    M.arcs.trans N.arcs = R.arcs

lemma isTrans_bot : IsTrans (⊥ : MarkingMatching ν ν') (⊥ : MarkingMatching ν' ν'') ⊥ :=
  ⟨PEquiv.bot_trans _, PEquiv.bot_trans _, PEquiv.bot_trans _⟩

lemma isTrans_minimal (h : D' = D) (h' : D'' = D') :
    IsTrans (minimal h) (minimal h') (minimal (h'.trans h)) := by
  subst h h'
  exact ⟨PEquiv.refl_trans _, PEquiv.refl_trans _, PEquiv.refl_trans _⟩

lemma IsTrans.cast {M : MarkingMatching ν ν'} {N : MarkingMatching ν' ν''}
    {R : MarkingMatching ν ν''} (hR : IsTrans M N R) {μ : Marking D} {μ' : Marking D'}
    {μ'' : Marking D''} (e : μ = ν) (e' : μ' = ν') (e'' : μ'' = ν'')
    (h : MarkingMatching ν ν' = MarkingMatching μ μ')
    (h' : MarkingMatching ν' ν'' = MarkingMatching μ' μ'')
    (h'' : MarkingMatching ν ν'' = MarkingMatching μ μ'') :
    IsTrans (_root_.cast h M) (_root_.cast h' N) (_root_.cast h'' R) := by
  subst e e' e''
  exact hR

end MarkingMatching

section Lift

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : ArcCode k l}
  {T T' T'' : ∀ i, VirtualTangleDiagram (k i)} {D D' D'' : VirtualTangleDiagram l}
  {c : BarNatan.Cut A T D} {c' : BarNatan.Cut A T' D'} {c'' : BarNatan.Cut A T'' D''}
  {hdir : A.IsDirected (fun i => (T i).isInward) D.isInward}
  {hdir' : A.IsDirected (fun i => (T' i).isInward) D'.isInward}
  {hdir'' : A.IsDirected (fun i => (T'' i).isInward) D''.isInward}
  {ν : ∀ i, Marking (T i)} {ν' : ∀ i, Marking (T' i)} {ν'' : ∀ i, Marking (T'' i)}
  (F : FilledMarking c hdir ν) (F' : FilledMarking c' hdir' ν') (F'' : FilledMarking c'' hdir'' ν'')
  (hin : ∀ i, (T' i).isInward = (T i).isInward) (hl : D'.isInward = D.isInward)
  (hin' : ∀ i, (T'' i).isInward = (T' i).isInward) (hl' : D''.isInward = D'.isInward)

/-- Composites in the pieces give a composite of the diagrams. -/
lemma FilledMarking.isTrans_lift {M : ∀ i, MarkingMatching (ν i) (ν' i)}
    {N : ∀ i, MarkingMatching (ν' i) (ν'' i)} {R : ∀ i, MarkingMatching (ν i) (ν'' i)}
    (h : ∀ i, (M i).IsTrans (N i) (R i)) :
    (F.lift F' hin hl M).IsTrans (F'.lift F'' hin' hl' N)
      (F.lift F'' (fun i => (hin' i).trans (hin i)) (hl'.trans hl) R) := by
  refine ⟨(congrPEquiv_trans _ _ _ _ _).trans (congrArg _ ?_),
    (congrPEquiv_trans _ _ _ _ _).trans (congrArg _ ?_),
    (congrPEquiv_trans _ _ _ _ _).trans (congrArg _ ?_)⟩
  · rw [sigmaPEquiv_trans]
    exact congrArg sigmaPEquiv (funext fun i => (h i).1)
  · simp only [FilledMarking.namesPEquiv, sumPEquiv_trans, PEquiv.refl_trans, sigmaPEquiv_trans]
    rw [funext fun i => (h i).2.1]
  · simp only [FilledMarking.arcNamesPEquiv, sumPEquiv_trans, PEquiv.refl_trans, sigmaPEquiv_trans,
      ← Equiv.toPEquiv_trans]
    rw [funext fun i => (h i).2.2]
    rfl

end Lift

variable {D D' D'' : LinkDiagram}

/-- The two replacements have the same outside in the diagram between them. -/
def DiagramMatching.SharesOutside (L : DiagramMatching D D') (L' : DiagramMatching D' D'')
    (e : L.marking' = L'.marking) : Prop :=
  (∀ x, L.crossings.symm x = none ↔ L'.crossings x = none) ∧
    (∀ m, L.marks.symm m = none ↔ (e ▸ L'.marks) m = none) ∧
    ∀ j, L.arcs.symm j = none ↔ (e ▸ L'.arcs) j = none

end LinkHomology.KhovanovRozansky

end Canon
