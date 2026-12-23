import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.Inside
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.MatchingComposition

/-!
# Replacements between diagrams cut alike round a disc

Diagrams cut along one arc diagram, the hole of a disc listed first, into pieces that are the same
off the disc differ over the disc only: with least markings of the pieces they give a replacement
whose inside is the pair of pieces over the disc. Three such diagrams share the outside.

## Main definitions

* `DiscCut`: a diagram cut along an arc diagram round a disc;
* `DiscCut.SharesPieces`: the pieces off the disc are the same;
* `DiscCut.replacement`, `DiscCut.innerTangle`.

## Main results

* `DiscCut.sharesOutside`, `DiscCut.crossings_trans_replacement` and its companions;
* `LinkCobordism.ColumnCut.replacement_eq_discCut`.
-/

noncomputable section

namespace Canon

namespace LinkHomology.KhovanovRozansky

open BarNatan

variable {N : ℕ} {k : Fin (1 + N) → ℕ}

/-- A link diagram cut along an arc diagram with the hole of a disc first. -/
structure DiscCut (A : ArcCode k 0) (D : LinkDiagram) where
  /-- The pieces. -/
  tangle : ∀ i, VirtualTangleDiagram (k i)
  /-- The cut. -/
  cut : Cut A tangle (VirtualTangleDiagram.ofLinkDiagram D)
  isDirected : A.IsDirected (fun i => (tangle i).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D).isInward

namespace DiscCut

variable {A : ArcCode k 0} {D D' D'' : LinkDiagram}
  (C : DiscCut A D) (C' : DiscCut A D') (C'' : DiscCut A D'')

/-- The piece over the disc. -/
abbrev disc : VirtualTangleDiagram (k (Fin.castAdd N 0)) :=
  C.tangle (Fin.castAdd N 0)

/-- The pieces off the disc are the same and the strands cross the rim of the disc alike. -/
def SharesPieces : Prop :=
  (∀ x, C'.tangle (Fin.natAdd 1 x) = C.tangle (Fin.natAdd 1 x)) ∧
    C'.disc.isInward = C.disc.isInward

variable {C C' C''}

lemma SharesPieces.refl (C : DiscCut A D) : C.SharesPieces C :=
  ⟨fun _ => rfl, Eq.refl C.disc.isInward⟩

lemma SharesPieces.symm (h : C.SharesPieces C') : C'.SharesPieces C :=
  ⟨fun x => (h.1 x).symm, h.2.symm⟩

lemma SharesPieces.trans (h : C.SharesPieces C') (h' : C'.SharesPieces C'') :
    C.SharesPieces C'' :=
  ⟨fun x => (h'.1 x).trans (h.1 x), h'.2.trans h.2⟩

lemma SharesPieces.isInward_tangle_eq (h : C.SharesPieces C') (i : Fin (1 + N)) :
    (C'.tangle i).isInward = (C.tangle i).isInward := by
  induction i using Fin.addCases with
  | left z => exact Subsingleton.elim z 0 ▸ h.2
  | right x => rw [h.1 x]

variable (C C' C'')

/-- The least markings of the pieces. -/
abbrev pieceMarkings : ∀ i, Marking (C.tangle i) :=
  atDisc (Marking.minimal _) fun _ => Marking.minimal _

/-- The marking of the diagram that the least markings of the pieces fill. -/
def filling : FilledMarking C.cut C.isDirected C.pieceMarkings :=
  (nonempty_filledMarking _ _ _
    (forall_atDisc (C := fun i (μ : Marking (C.tangle i)) => ∀ f, 0 < μ.circleMarks f)
      (fun _ => Nat.one_pos) fun _ _ => Nat.one_pos)).some

variable {C C' C''} (h : C.SharesPieces C') (h' : C'.SharesPieces C'')

/-- The pieces off the disc matched, nothing over the disc. -/
abbrev pieceMatchings : ∀ i, MarkingMatching (C.pieceMarkings i) (C'.pieceMarkings i) :=
  atDisc (cast (by simp) (⊥ : MarkingMatching (Marking.minimal C.disc) (Marking.minimal C'.disc)))
    fun x => cast (by simp) (MarkingMatching.minimal (h.1 x))

/-- The matching of the diagrams with all that is over the disc inside. -/
def matching : MarkingMatching C.filling.marking C'.filling.marking :=
  C.filling.lift C'.filling h.isInward_tangle_eq (funext fun o => o.elim0) (pieceMatchings h)

/-- The replacement: inside is all that is over the disc. -/
def replacement : DiagramMatching D D' :=
  (matching h).toReplacement C.filling.circleMarks_pos C'.filling.circleMarks_pos

/-- The inside of the replacement is the pair of pieces over the disc. -/
def innerTangle :
    InnerTangle (replacement h) (Marking.minimal C.disc) (Marking.minimal C'.disc) :=
  C.filling.innerTangle C'.filling h.isInward_tangle_eq (funext fun o => o.elim0)
    (pieceMatchings h) (Fin.castAdd N 0) rfl fun i hi => by
      induction i using Fin.addCases with
      | left z => exact absurd (congrArg _ (Subsingleton.elim z 0)) hi
      | right x =>
        rw [pieceMatchings, atDisc_outside]
        exact MarkingMatching.isFull_cast _ (atDisc_outside _ _ x) (atDisc_outside _ _ x) _
          (MarkingMatching.isFull_minimal _)

/-- The matchings of three such diagrams compose. -/
theorem isTrans_matching :
    (matching h).IsTrans (matching h') (matching (h.trans h')) := by
  refine FilledMarking.isTrans_lift _ _ _ _ _ _ _ fun i => ?_
  induction i using Fin.addCases with
  | left z =>
    obtain rfl : z = 0 := Subsingleton.elim _ _
    rw [pieceMatchings, pieceMatchings, pieceMatchings, atDisc_disc, atDisc_disc, atDisc_disc]
    exact MarkingMatching.isTrans_bot.cast (atDisc_disc _ _) (atDisc_disc _ _) (atDisc_disc _ _)
      _ _ _
  | right x =>
    rw [pieceMatchings, pieceMatchings, pieceMatchings, atDisc_outside, atDisc_outside,
      atDisc_outside]
    exact (MarkingMatching.isTrans_minimal _ _).cast (atDisc_outside _ _ x) (atDisc_outside _ _ x)
      (atDisc_outside _ _ x) _ _ _

/-- The crossings outside of three diagrams correspond one after the other. -/
theorem crossings_trans_replacement :
    (replacement h).crossings.trans (replacement h').crossings =
      (replacement (h.trans h')).crossings :=
  (isTrans_matching h h').1

/-- The marks outside of three diagrams correspond one after the other. -/
theorem marks_trans_replacement :
    (replacement h).marks.trans (replacement h').marks = (replacement (h.trans h')).marks :=
  (isTrans_matching h h').2.1

/-- The arcs outside of three diagrams correspond one after the other. -/
theorem arcs_trans_replacement :
    (replacement h).arcs.trans (replacement h').arcs = (replacement (h.trans h')).arcs :=
  (isTrans_matching h h').2.2

/-- Backwards the replacement is that in the other order. -/
theorem symm_matching : (matching h).symm = matching h.symm := by
  rw [matching, FilledMarking.symm_lift]
  refine congrArg (C'.filling.lift C.filling h.symm.isInward_tangle_eq _) (funext fun i => ?_)
  induction i using Fin.addCases with
  | left z =>
    obtain rfl : z = 0 := Subsingleton.elim _ _
    rw [pieceMatchings, pieceMatchings, atDisc_disc, atDisc_disc,
      MarkingMatching.symm_cast (atDisc_disc _ _) (atDisc_disc _ _) _ _ (by simp),
      MarkingMatching.symm_bot]
  | right x =>
    rw [pieceMatchings, pieceMatchings, atDisc_outside, atDisc_outside,
      MarkingMatching.symm_cast (atDisc_outside _ _ x) (atDisc_outside _ _ x) _ _ (by simp),
      MarkingMatching.symm_minimal]

/-- What is matched from the middle diagram of three is matched to the first. -/
theorem outside_of_mem :
    (∀ x y, y ∈ (replacement h').crossings x → (replacement h).crossings.symm x ≠ none) ∧
      (∀ x y, y ∈ (replacement h').marks x → (replacement h).marks.symm x ≠ none) ∧
        ∀ x y, y ∈ (replacement h').arcs x → (replacement h).arcs.symm x ≠ none := by
  have hs : ∀ {α β γ : Type} {u : α ≃. β} {v : α ≃. γ} {w : γ ≃. β} {v' : γ ≃. α},
      v.trans w = u → v'.symm = v → ∀ x y, y ∈ u x → v'.symm x ≠ none := by
    rintro α β γ _ v w v' rfl rfl x y hxy
    obtain ⟨z, hz, -⟩ := (PEquiv.mem_trans _ _ _ _).1 hxy
    exact fun hn => Option.not_mem_none z (hn ▸ hz)
  exact ⟨hs (crossings_trans_replacement h.symm (h.trans h'))
      (congrArg (·.crossings) (symm_matching h)),
    hs (marks_trans_replacement h.symm (h.trans h')) (congrArg (·.marks) (symm_matching h)),
    hs (arcs_trans_replacement h.symm (h.trans h')) (congrArg (·.arcs) (symm_matching h))⟩

/-- Two consecutive replacements have the same outside in the middle. -/
theorem sharesOutside : (replacement h).SharesOutside (replacement h') rfl := by
  have a := outside_of_mem h h'
  have a' := outside_of_mem h'.symm h.symm
  have key : ∀ {α β γ : Type} {u : α ≃. β} {v : β ≃. γ} {u' : β ≃. α} {v' : γ ≃. β},
      u'.symm = u → v'.symm = v → (∀ x y, y ∈ v x → u.symm x ≠ none) →
        (∀ x y, y ∈ u' x → v'.symm x ≠ none) → ∀ x, u.symm x = none ↔ v x = none := by
    rintro α β γ _ _ u' v' rfl rfl hv hu x
    rw [PEquiv.symm_symm] at hv ⊢
    refine ⟨fun hx => ?_, fun hx => ?_⟩ <;> by_contra hne <;>
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hne
    exacts [hv x y hy hx, hu x y hy hx]
  exact ⟨key (congrArg (·.crossings) (symm_matching h.symm))
      (congrArg (·.crossings) (symm_matching h'.symm)) a.1 a'.1,
    key (congrArg (·.marks) (symm_matching h.symm))
      (congrArg (·.marks) (symm_matching h'.symm)) a.2.1 a'.2.1,
    key (congrArg (·.arcs) (symm_matching h.symm))
      (congrArg (·.arcs) (symm_matching h'.symm)) a.2.2 a'.2.2⟩

end DiscCut

end LinkHomology.KhovanovRozansky

namespace LinkCobordism.ColumnCut

open LinkHomology.KhovanovRozansky

variable {L₀ L₁ L L' : Link} {S : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}
  {D D' : LinkDiagram} {V : D.Drawing L} {V' : D'.Drawing L'}
  (K : S.ColumnCut centre radius a b V V')

/-- The first diagram of a column cut round its disc. -/
def discCut : DiscCut K.code D :=
  ⟨K.tangle, K.cut, K.isDirected⟩

/-- The last diagram of a column cut round its disc. -/
def discCut' : DiscCut K.code D' :=
  ⟨K.tangle', K.cut', K.isDirected'⟩

theorem sharesPieces_discCut : K.discCut.SharesPieces K.discCut' :=
  ⟨K.tangle_outside, K.isInward_tangle_eq _⟩

/-- The replacement of a column is that of its two cut diagrams. -/
theorem replacement_eq_discCut :
    K.replacement = DiscCut.replacement K.sharesPieces_discCut :=
  rfl

end LinkCobordism.ColumnCut

end Canon

end
