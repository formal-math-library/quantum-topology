import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Grouping
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ApartHeld
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.NestedReplacement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.RadialPiece
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.RefinedHole
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InducesAlike

/-!
# Replacements over a disc do not depend on the grouping outside

Two diagrams cut along an outer picture with one pair of pieces over its disc give a replacement
with these pieces inside. Listing the holes in another order, or gathering those outside into
larger holes, gives replacements that induce alike.

## Main definitions

* `OuterPicture.pictureMatchings`, `OuterPicture.pictureTangle`;
* `OuterPicture.Grouping.cutsWith`.

## Main results

* `FilledMarking.inducesAlike_refill`, `FilledMarking.inducesAlike_reindex`;
* `OuterPicture.Grouping.inducesAlike_levels`.
-/

noncomputable section

open MvPolynomial

namespace Canon

open BarNatan LinkHomology.KhovanovRozansky

namespace LinkHomology.KhovanovRozansky

namespace FilledMarking

open ArcCode CutMarking

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : LinkDiagram} {c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
  {c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D')}
  {hdir : A.IsDirected (fun i => (T i).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {hdir' : A.IsDirected (fun i => (T' i).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D').isInward}

section Refill

variable {ν μ : ∀ i, Marking (T i)} {ν' μ' : ∀ i, Marking (T' i)}
  (F : FilledMarking c hdir ν) (F' : FilledMarking c' hdir' ν')
  (F₀ : FilledMarking c hdir μ) (F₀' : FilledMarking c' hdir' μ')
  (hin : ∀ i, (T' i).isInward = (T i).isInward)
  (hl : (VirtualTangleDiagram.ofLinkDiagram D').isInward =
    (VirtualTangleDiagram.ofLinkDiagram D).isInward)
  {M : ∀ i, MarkingMatching (ν i) (ν' i)} {M₀ : ∀ i, MarkingMatching (μ i) (μ' i)} {i₀ : Fin d}

/-- Markings filled twice from the same markings of the pieces induce alike. -/
theorem inducesAlike_refill (e : ν = μ) (e' : ν' = μ') (hM : HEq M M₀) (h₀ : M i₀ = ⊥)
    (h : ∀ i, i ≠ i₀ → (M i).IsFull ∧ (M i).symm.IsFull) (h₀' : M₀ i₀ = ⊥)
    (h' : ∀ i, i ≠ i₀ → (M₀ i).IsFull ∧ (M₀ i).symm.IsFull)
    (J : InnerTangle ((F.lift F' hin hl M).toReplacement F.circleMarks_pos F'.circleMarks_pos)
      (μ i₀) (μ' i₀))
    (hJ : HEq J (F.innerTangle F' hin hl M i₀ h₀ h)) :
    J.InducesAlike (F₀.innerTangle F₀' hin hl M₀ i₀ h₀' h') := by
  subst e e'
  obtain rfl := eq_of_heq hM
  obtain rfl := eq_of_heq hJ
  let C := outsideCollapse F₀ F (fun i => Marking.Collapse.refl (ν i)) F₀' F'
    (fun i => Marking.Collapse.refl (ν' i)) hin hl
    (fun i => MarkingMatching.collapsesOutside_self (M i))
  have key : ∀ {U : ∀ i, VirtualTangleDiagram (k i)} {E : LinkDiagram}
      {cU : Cut A U (VirtualTangleDiagram.ofLinkDiagram E)}
      {hU : A.IsDirected (fun i => (U i).isInward) (VirtualTangleDiagram.ofLinkDiagram E).isInward}
      {ρ : ∀ i, Marking (U i)} (G₀ G : FilledMarking cU hU ρ),
      (G.embedding i₀).LiesOver
        (G.mark ∘ nameMarkAt (fun i => Marking.Collapse.refl (ρ i))
          (fun _ => Sum.inr) ∘ G₀.mark.symm)
        (collapse G₀ G fun i => Marking.Collapse.refl (ρ i)).arc (G₀.embedding i₀) := by
    intro U E cU hU ρ G₀ G
    refine ⟨fun _ => rfl, fun y => ?_, fun j => ?_⟩
    · show G.mark (pieceName i₀ y) = G.mark (nameMarkAt _ _ (G₀.mark.symm (G₀.mark _)))
      rw [Equiv.symm_apply_apply]
      rcases y with m | o <;> rfl
    · show G.arcEquiv _ = G.arcEquiv (arcNameMark _ (G₀.arcEquiv.symm (G₀.arcEquiv _)))
      rw [Equiv.symm_apply_apply]
      rfl
  exact C.inducesAlike _ _ (key F₀ F) (key F₀' F')

end Refill

section Reindex

variable {d₁ : ℕ} {π : Fin d₁ ≃ Fin d} {A₁ : ArcCode (fun i => k (π i)) 0}
  {h : ArcCode.Reindexing π A₁ A}
  {c₁ : Cut A₁ (fun i => T (π i)) (VirtualTangleDiagram.ofLinkDiagram D)}
  {c₁' : Cut A₁ (fun i => T' (π i)) (VirtualTangleDiagram.ofLinkDiagram D')}
  {h₁ : A₁.IsDirected (fun i => (T (π i)).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {h₁' : A₁.IsDirected (fun i => (T' (π i)).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D').isInward}
  {ν : ∀ i, Marking (T i)} {ν' : ∀ i, Marking (T' i)}
  (G : FilledMarking c₁ h₁ fun i => ν (π i)) (G' : FilledMarking c₁' h₁' fun i => ν' (π i))
  (F : FilledMarking c hdir ν) (F' : FilledMarking c' hdir' ν')
  (hc : Cut.IsReindexing (T := T) h c₁ c) (hc' : Cut.IsReindexing (T := T') h c₁' c')
  (hT : ∀ j, (T j).IsPlanar) (hT' : ∀ j, (T' j).IsPlanar)
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
  (hin : ∀ i, (T' i).isInward = (T i).isInward)
  (hl : (VirtualTangleDiagram.ofLinkDiagram D').isInward =
    (VirtualTangleDiagram.ofLinkDiagram D).isInward)
  {M : ∀ i, MarkingMatching (ν i) (ν' i)} {i₀ : Fin d₁}

include hc hc' hT hT' hD hD' in
/-- Holes in another order give replacements that induce alike. -/
theorem inducesAlike_reindex (h₀ : M (π i₀) = ⊥)
    (hfull : ∀ i, i ≠ π i₀ → (M i).IsFull ∧ (M i).symm.IsFull) :
    (F.innerTangle F' hin hl M (π i₀) h₀ hfull).InducesAlike
      (G.innerTangle G' (fun i => hin (π i)) hl (fun i => M (π i)) i₀ h₀
        fun _ hi => hfull _ fun e => hi (π.injective e)) := by
  have key : ∀ {U : ∀ i, VirtualTangleDiagram (k i)} {E : LinkDiagram}
      {cU : Cut A U (VirtualTangleDiagram.ofLinkDiagram E)}
      {hU : A.IsDirected (fun i => (U i).isInward) (VirtualTangleDiagram.ofLinkDiagram E).isInward}
      {cV : Cut A₁ (fun i => U (π i)) (VirtualTangleDiagram.ofLinkDiagram E)}
      {hV : A₁.IsDirected (fun i => (U (π i)).isInward)
        (VirtualTangleDiagram.ofLinkDiagram E).isInward}
      {ρ : ∀ i, Marking (U i)} (G₁ : FilledMarking cV hV fun i => ρ (π i))
      (F₁ : FilledMarking cU hU ρ), Cut.IsReindexing (T := U) h cV cU →
      (F₁.embedding (π i₀)).LiesOver (reindexMark G₁ F₁ h) (reindexArc G₁ F₁ h)
        (G₁.embedding i₀) := by
    intro U E cU hU cV hV ρ G₁ F₁ hr
    refine ⟨fun a => (hr.crossing_eq i₀ a).symm, fun y => ?_, fun j => ?_⟩
    · show F₁.mark (pieceName (π i₀) y) =
        F₁.mark (reindexName h ρ (G₁.mark.symm (G₁.mark _)))
      rw [Equiv.symm_apply_apply]
      rcases y with m | o <;> rfl
    · show F₁.arcEquiv _ = F₁.arcEquiv (reindexArcName h ρ (G₁.arcEquiv.symm (G₁.arcEquiv _)))
      rw [Equiv.symm_apply_apply]
      rfl
  exact (reindexOutsideCollapse G G' F F' hc hT hD hin hl M hc' hT' hD').inducesAlike _ _
    (key G F hc) (key G' F' hc')

variable {G F} {j : Fin d} {ι : TangleEmbedding G.marking (ν j)}
  (hι : (F.embedding j).LiesOver (reindexMark G F h) (reindexArc G F h) ι)

include hι

/-- A mark of a piece in the first listing is where an embedding under it sends it. -/
lemma mark_eq_of_internal (v : (ν j).InternalMark) (u : Σ i, (ν (π i)).InternalMark)
    (hu : Equiv.sigmaCongrLeft (β := fun j => (ν j).InternalMark) π u = ⟨j, v⟩) :
    ι.mark (.inl v) = G.mark (.inr (.inr u)) := by
  refine (reindexMark G F h).injective ((hι.mark_eq (.inl v)).symm.trans ?_)
  show F.mark (pieceName j (.inl v)) = F.mark (reindexName h ν (G.mark.symm (G.mark _)))
  rw [Equiv.symm_apply_apply]
  exact congrArg (fun w => F.mark (.inr (.inr w))) hu.symm

/-- A boundary point of a piece in the first listing is where an embedding under it sends it. -/
lemma mark_eq_of_point (o : Fin (k j)) (u : Σ i, Fin (k (π i)))
    (hu : Equiv.sigmaCongrLeft (β := fun j => Fin (k j)) π u = ⟨j, o⟩) :
    ι.mark (.inr o) = G.mark (.inl u) := by
  refine (reindexMark G F h).injective ((hι.mark_eq (.inr o)).symm.trans ?_)
  show F.mark (pieceName j (.inr o)) = F.mark (reindexName h ν (G.mark.symm (G.mark _)))
  rw [Equiv.symm_apply_apply]
  exact congrArg (fun w => F.mark (.inl w)) hu.symm

/-- An arc of a piece in the first listing is where an embedding under it sends it. -/
lemma arc_eq_of_piece (r : Fin (ν j).arcs.length) (u : Σ i, Fin (ν (π i)).arcs.length)
    (hu : Equiv.sigmaCongrLeft (β := fun j => Fin (ν j).arcs.length) π u = ⟨j, r⟩) :
    ι.arc r = G.arcEquiv (.inl u) := by
  refine (reindexArc G F h).injective ((hι.arc_eq r).symm.trans ?_)
  show F.arcEquiv (.inl ⟨j, r⟩) = F.arcEquiv (reindexArcName h ν (G.arcEquiv.symm (G.arcEquiv _)))
  rw [Equiv.symm_apply_apply]
  exact congrArg (fun w => F.arcEquiv (.inl w)) hu.symm

end Reindex

end FilledMarking

namespace Nested

open ArcCode CutMarking

variable {d : ℕ} {k : Fin d → ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
  {A : ArcCode k 0} {E : ∀ i, ArcCode (k' i) (k i)}
  {S : ∀ i j, VirtualTangleDiagram (k' i j)} {T : ∀ i, VirtualTangleDiagram (k i)}
  {D : LinkDiagram} {cA : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
  {cE : ∀ i, Cut (E i) (S i) (T i)}
  {cC : Cut (A.comp E) (flatPieces S) (VirtualTangleDiagram.ofLinkDiagram D)}
  {hA : A.IsDirected (fun i => (T i).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {hE : ∀ i, (E i).IsDirected (fun j => (S i j).isInward) (T i).isInward}
  {hC : (A.comp E).IsDirected (fun p => (flatPieces S p).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {ρ : ∀ i j, Marking (S i j)}
  (Fi : ∀ i, FilledMarking (cE i) (hE i) (ρ i))
  (F : FilledMarking cA hA fun i => (Fi i).marking)
  (G : FilledMarking cC hC (flatMarkings ρ))

lemma mark_point (w : Σ i, Σ j, Fin (k' i j)) :
    mark Fi F G (G.mark (.inl ((flatEquiv fun i j => Fin (k' i j)).symm w))) =
      innerMark Fi F w.1 (.inl w.2) := by
  simp only [mark, Equiv.symm_apply_apply]
  generalize hu : (flatEquiv fun i j => Fin (k' i j)).symm w = u
  obtain rfl := (Equiv.symm_apply_eq _).1 hu
  rw [compPoint_inl]
  rfl

lemma mark_piece (w : Σ i, Σ j, (ρ i j).InternalMark) :
    mark Fi F G (G.mark (.inr (.inr ((flatEquiv fun i j => (ρ i j).InternalMark).symm w)))) =
      innerMark Fi F w.1 (.inr (.inr w.2)) := by
  simp only [mark, Equiv.symm_apply_apply]
  generalize hu : (flatEquiv fun i j => (ρ i j).InternalMark).symm w = u
  obtain rfl := (Equiv.symm_apply_eq _).1 hu
  rfl

lemma arc_piece (w : Σ i, Σ j, Fin (ρ i j).arcs.length) :
    arc Fi F G (G.arcEquiv (.inl ((flatEquiv fun i j => Fin (ρ i j).arcs.length).symm w))) =
      levelArcEquiv Fi F (.inl w) := by
  simp only [arc, Function.comp_apply, Equiv.symm_apply_apply]
  generalize hu : (flatEquiv fun i j => Fin (ρ i j).arcs.length).symm w = u
  obtain rfl := (Equiv.symm_apply_eq _).1 hu
  rfl

lemma crossing_flat (h : BarNatan.Cut.IsRefinement cA cE cC)
    (w : Σ i, Σ j, Fin (S i j).numCrossings) :
    cC.crossing ((flatEquiv fun i j => Fin (S i j).numCrossings).symm w) =
      cA.crossing ⟨w.1, (cE w.1).crossing w.2⟩ := by
  generalize hu : (flatEquiv fun i j => Fin (S i j).numCrossings).symm w = u
  obtain rfl := (Equiv.symm_apply_eq _).1 hu
  exact h.crossing_eq u.1 u.2

end Nested

end LinkHomology.KhovanovRozansky

namespace OuterPicture

variable {n : ℕ}

/-- The pieces of an outer picture off the disc are matched, nothing over the disc. -/
abbrev pictureMatchings (P : OuterPicture n) (W W' : VirtualTangleDiagram n) :
    ∀ i, MarkingMatching (Marking.minimal (P.pieces W i)) (Marking.minimal (P.pieces W' i)) :=
  Fin.cases ⊥ fun i => MarkingMatching.refl (Marking.minimal (P.tangle i))

lemma isInward_pieces {P : OuterPicture n} {W W' : VirtualTangleDiagram n}
    (hin : W'.isInward = W.isInward) :
    ∀ i, (P.pieces W' i).isInward = (P.pieces W i).isInward :=
  Fin.cases hin fun _ => rfl

variable {P Q : OuterPicture n} {W W' : VirtualTangleDiagram n} {D D' : LinkDiagram}
  (hin : W'.isInward = W.isInward)

/-- The pieces over the disc as the inside of the replacement of two diagrams cut along an outer
picture. -/
def pictureTangle {c : Cut P.code (P.pieces W) (VirtualTangleDiagram.ofLinkDiagram D)}
    {c' : Cut P.code (P.pieces W') (VirtualTangleDiagram.ofLinkDiagram D')}
    {hd : P.code.IsDirected (fun i => (P.pieces W i).isInward)
      (VirtualTangleDiagram.ofLinkDiagram D).isInward}
    {hd' : P.code.IsDirected (fun i => (P.pieces W' i).isInward)
      (VirtualTangleDiagram.ofLinkDiagram D').isInward}
    (F : FilledMarking c hd fun i => Marking.minimal (P.pieces W i))
    (F' : FilledMarking c' hd' fun i => Marking.minimal (P.pieces W' i)) :
    InnerTangle ((F.lift F' (isInward_pieces hin) (funext fun o => o.elim0)
      (P.pictureMatchings W W')).toReplacement F.circleMarks_pos F'.circleMarks_pos)
      (Marking.minimal W) (Marking.minimal W') :=
  F.innerTangle F' (isInward_pieces hin) (funext fun o => o.elim0) (P.pictureMatchings W W') 0 rfl
    (Fin.cases (fun h => absurd rfl h) fun _ _ => MarkingMatching.isFull_refl _)

namespace Grouping

/-- The cuts of the gathering holes, the one over the disc keeping a code. -/
abbrev cutsWith (G : Grouping P Q) (U : VirtualTangleDiagram n) :
    ∀ i, Cut (G.allCodes i) (fun j => P.pieces U (G.index i j)) (Q.pieces U i) :=
  Fin.cases
    (motive := fun i => Cut (G.allCodes i) (fun j => P.pieces U (G.index i j)) (Q.pieces U i))
    (Cut.keptSelf U) G.cut

variable (G : Grouping P Q)
  {cP : Cut P.code (P.pieces W) (VirtualTangleDiagram.ofLinkDiagram D)}
  {cP' : Cut P.code (P.pieces W') (VirtualTangleDiagram.ofLinkDiagram D')}
  {cC : Cut (Q.code.comp G.allCodes) (flatPieces fun i j => P.pieces W (G.index i j))
    (VirtualTangleDiagram.ofLinkDiagram D)}
  {cC' : Cut (Q.code.comp G.allCodes) (flatPieces fun i j => P.pieces W' (G.index i j))
    (VirtualTangleDiagram.ofLinkDiagram D')}
  {cA : Cut Q.code (Q.pieces W) (VirtualTangleDiagram.ofLinkDiagram D)}
  {cA' : Cut Q.code (Q.pieces W') (VirtualTangleDiagram.ofLinkDiagram D')}
  {h : ArcCode.Reindexing (k := Fin.cons n P.size) G.flatten (Q.code.comp G.allCodes) P.code}

lemma isDirected_radial (U : VirtualTangleDiagram n) :
    (ArcCode.radial n).IsDirected (fun _ => U.isInward) U.isInward := by
  rintro (⟨i, j⟩ | o)
  · exact (Bool.not_not (U.isInward j)).symm
  · rfl

variable {hdP : P.code.IsDirected (fun i => (P.pieces W i).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {hdP' : P.code.IsDirected (fun i => (P.pieces W' i).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D').isInward}
  {hdQ : Q.code.IsDirected (fun i => (Q.pieces W i).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {hdQ' : Q.code.IsDirected (fun i => (Q.pieces W' i).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D').isInward}
  (FP : FilledMarking cP hdP fun i => Marking.minimal (P.pieces W i))
  (FP' : FilledMarking cP' hdP' fun i => Marking.minimal (P.pieces W' i))
  (FQ : FilledMarking cA hdQ fun i => Marking.minimal (Q.pieces W i))
  (FQ' : FilledMarking cA' hdQ' fun i => Marking.minimal (Q.pieces W' i))

/-- A flat index of the composite over the disc is the disc. -/
private lemma flatten_zero {X : Fin (P.numHoles + 1) → Type} (v : X 0) :
    Equiv.sigmaCongrLeft (β := X) G.flatten
      ((Nested.flatEquiv fun i j => X (G.index i j)).symm ⟨0, ⟨(0 : Fin 1), v⟩⟩) = ⟨0, v⟩ := by
  generalize hu : (Nested.flatEquiv fun i j => X (G.index i j)).symm _ = u
  obtain ⟨p, x⟩ := u
  have hp := (Equiv.symm_apply_eq _).1 hu
  rw [Nested.flatEquiv_mk] at hp
  exact congrArg (fun w : Σ i, Σ j, X (G.index i j) => (⟨G.index w.1 w.2.1, w.2.2⟩ : Σ z, X z))
    hp.symm

section Disc

variable {U : VirtualTangleDiagram n} {E : LinkDiagram}
  {cU : Cut P.code (P.pieces U) (VirtualTangleDiagram.ofLinkDiagram E)}
  {cV : Cut (Q.code.comp G.allCodes) (flatPieces fun i j => P.pieces U (G.index i j))
    (VirtualTangleDiagram.ofLinkDiagram E)}
  {cB : Cut Q.code (Q.pieces U) (VirtualTangleDiagram.ofLinkDiagram E)}
  {hU : P.code.IsDirected (fun i => (P.pieces U i).isInward)
    (VirtualTangleDiagram.ofLinkDiagram E).isInward}
  {hV : (Q.code.comp G.allCodes).IsDirected
    (fun p => (flatPieces (fun i j => P.pieces U (G.index i j)) p).isInward)
    (VirtualTangleDiagram.ofLinkDiagram E).isInward}
  {hB : Q.code.IsDirected (fun i => (Q.pieces U i).isInward)
    (VirtualTangleDiagram.ofLinkDiagram E).isInward}
  {hE : ∀ i, (G.allCodes i).IsDirected (fun j => (P.pieces U (G.index i j)).isInward)
    (Q.pieces U i).isInward}
  (F₀ : FilledMarking cU hU fun i => Marking.minimal (P.pieces U i))
  (Gc : FilledMarking cV hV
    (Nested.flatMarkings fun i j => Marking.minimal (P.pieces U (G.index i j))))
  (Fi : ∀ i, FilledMarking (G.cutsWith U i) (hE i)
    fun j => Marking.minimal (P.pieces U (G.index i j)))
  (FL : FilledMarking cB hB fun i => (Fi i).marking)
  {ι : TangleEmbedding Gc.marking (Marking.minimal U)}
  {κ : TangleEmbedding FL.marking (Marking.minimal U)}

open LinkHomology.KhovanovRozansky.FilledMarking CutMarking ArcCode in
private lemma crossing_levels
    (hre : Cut.IsReindexing (T := P.pieces U) h cV cU)
    (href : Cut.IsRefinement cB (G.cutsWith U) cV)
    (hι : (F₀.embedding 0).LiesOver (reindexMark Gc F₀ h) (reindexArc Gc F₀ h) ι)
    (hκ : κ.LiesOver (Nested.mark Fi FL Gc) (Nested.arc Fi FL Gc) ι) (a) :
    κ.crossing a = cB.crossing ⟨0, a⟩ := by
  refine ((hκ.crossing_eq a).trans (hι.crossing_eq a).symm).trans ?_
  show cU.crossing ⟨0, a⟩ = cB.crossing ⟨0, a⟩
  have e : ∀ u, cV.crossing u = cU.crossing
      (Equiv.sigmaCongrLeft (β := fun i => Fin (P.pieces U i).numCrossings) G.flatten u) :=
    fun u => hre.crossing_eq u.1 u.2
  refine ((congrArg cU.crossing (G.flatten_zero (X := fun i => Fin (P.pieces U i).numCrossings)
    a)).symm.trans (e _).symm).trans ?_
  refine (Nested.crossing_flat href _).trans ?_
  exact congrArg (fun w => cB.crossing ⟨0, w⟩) (Cut.keptSelf_crossing _ a)

open LinkHomology.KhovanovRozansky.FilledMarking CutMarking ArcCode in
private lemma mark_levels
    (hι : (F₀.embedding 0).LiesOver (reindexMark Gc F₀ h) (reindexArc Gc F₀ h) ι)
    (hκ : κ.LiesOver (Nested.mark Fi FL Gc) (Nested.arc Fi FL Gc) ι) (y) :
    κ.mark y = FL.mark (pieceName (0 : Fin (Q.numHoles + 1)) (.inl ((Fi 0).mark (Sum.elim
      (fun v => .inr (.inr ⟨(0 : Fin 1), v⟩)) (fun o => .inl ⟨(0 : Fin 1), o⟩) y)))) := by
  refine (hκ.mark_eq y).trans ?_
  rcases y with v | o
  · exact (congrArg (Nested.mark Fi FL Gc) (mark_eq_of_internal hι v _
      (G.flatten_zero (X := fun i => (Marking.minimal (P.pieces U i)).InternalMark) v))).trans
        (Nested.mark_piece Fi FL Gc ⟨0, ⟨(0 : Fin 1), v⟩⟩)
  · exact (congrArg (Nested.mark Fi FL Gc) (mark_eq_of_point hι o _
      (G.flatten_zero (X := fun i => Fin (Fin.cons (α := fun _ => ℕ) n P.size i)) o))).trans
        (Nested.mark_point Fi FL Gc ⟨0, ⟨(0 : Fin 1), o⟩⟩)

open LinkHomology.KhovanovRozansky.FilledMarking CutMarking ArcCode in
private lemma arc_levels
    (hι : (F₀.embedding 0).LiesOver (reindexMark Gc F₀ h) (reindexArc Gc F₀ h) ι)
    (hκ : κ.LiesOver (Nested.mark Fi FL Gc) (Nested.arc Fi FL Gc) ι) (r) :
    κ.arc r = FL.arcEquiv (.inl ⟨0, (Fi 0).arcEquiv (.inl ⟨(0 : Fin 1), r⟩)⟩) := by
  refine (hκ.arc_eq r).trans ?_
  exact (congrArg (Nested.arc Fi FL Gc) (arc_eq_of_piece hι r _
    (G.flatten_zero (X := fun i => Fin (Marking.minimal (P.pieces U i)).arcs.length) r))).trans
      (Nested.arc_piece Fi FL Gc ⟨0, ⟨(0 : Fin 1), r⟩⟩)

open LinkHomology.KhovanovRozansky.FilledMarking CutMarking ArcCode in
/-- Where the composite keeps the disc, its mark for one of the disc goes to the further mark
there, the crossings and arcs of the disc likewise. -/
private lemma liesOver_levels
    (F₁ : FilledMarking cB hB fun i => Marking.minimal (Q.pieces U i))
    (K : ∀ i, Marking.Collapse (Marking.minimal (Q.pieces U i)) (Fi i).marking)
    (Pt : ∀ i, Fin (Fin.cons (α := fun _ => ℕ) n Q.size i) →
      (Fi i).marking.InternalMark ⊕ Fin (Fin.cons (α := fun _ => ℕ) n Q.size i))
    (hK : ∀ m, (K 0).mark m = (Fi 0).mark (.inr (.inr ⟨(0 : Fin 1), m⟩)))
    (hKa : ∀ r, (K 0).arc r = (Fi 0).arcEquiv (.inl ⟨(0 : Fin 1), r⟩))
    (hPt : ∀ o, Pt 0 o = .inl ((Fi 0).mark (.inl ⟨(0 : Fin 1), o⟩)))
    (hre : Cut.IsReindexing (T := P.pieces U) h cV cU)
    (href : Cut.IsRefinement cB (G.cutsWith U) cV)
    (hι : (F₀.embedding 0).LiesOver (reindexMark Gc F₀ h) (reindexArc Gc F₀ h) ι)
    (hκ : κ.LiesOver (Nested.mark Fi FL Gc) (Nested.arc Fi FL Gc) ι) :
    κ.LiesOver (FL.mark ∘ nameMarkAt K Pt ∘ F₁.mark.symm) (collapse F₁ FL K).arc
      (F₁.embedding 0) := by
  refine ⟨fun a => G.crossing_levels F₀ Gc Fi FL hre href hι hκ a, fun y => ?_, fun r => ?_⟩
  · show κ.mark y = FL.mark (nameMarkAt K Pt (F₁.mark.symm (F₁.mark _)))
    rw [Equiv.symm_apply_apply]
    refine (G.mark_levels F₀ Gc Fi FL hι hκ y).trans (congrArg FL.mark ?_)
    rcases y with v | o
    · exact congrArg (fun w => pieceName (0 : Fin (Q.numHoles + 1)) (Sum.inl w)) (hK v).symm
    · exact congrArg (fun w => pieceName (0 : Fin (Q.numHoles + 1)) w) (hPt o).symm
  · show κ.arc r = FL.arcEquiv (arcNameMark K (F₁.arcEquiv.symm (F₁.arcEquiv _)))
    rw [Equiv.symm_apply_apply]
    exact (G.arc_levels F₀ Gc Fi FL hι hκ r).trans
      (congrArg (fun w => FL.arcEquiv (.inl ⟨0, w⟩)) (hKa r).symm)

end Disc

variable (hcode : ∀ i, (G.code i).IsDirected (fun j => (P.tangle (G.incl i j)).isInward)
    (Q.tangle i).isInward)
  (hW : W.IsPlanar) (hW' : W'.IsPlanar)
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
  (hre : Cut.IsReindexing (T := P.pieces W) h cC cP)
  (hre' : Cut.IsReindexing (T := P.pieces W') h cC' cP')
  (href : Cut.IsRefinement cA (G.cutsWith W) cC)
  (href' : Cut.IsRefinement cA' (G.cutsWith W') cC')

include hcode hW hW' hD hD' hre hre' href href' in
open LinkHomology.KhovanovRozansky.FilledMarking in
/-- **Gathering the holes outside gives replacements that induce alike.** -/
theorem inducesAlike_levels :
    (pictureTangle hin FP FP').InducesAlike (pictureTangle hin FQ FQ') := by
  have hE : ∀ U : VirtualTangleDiagram n, ∀ i, (G.allCodes i).IsDirected
      (fun j => (P.pieces U (G.index i j)).isInward) (Q.pieces U i).isInward := fun U =>
    Fin.cases (isDirected_radial U) hcode
  have hC := h.isDirected hdP
  have hC' := h.isDirected hdP'
  have hplanar : ∀ U : VirtualTangleDiagram n, U.IsPlanar → ∀ i j,
      (P.pieces U (G.index i j)).IsPlanar := fun U hU i j => P.isPlanar_pieces hU _
  let ρ := fun (U : VirtualTangleDiagram n) i j => Marking.minimal (P.pieces U (G.index i j))
  obtain ⟨Gc⟩ := nonempty_filledMarking cC hC (Nested.flatMarkings (ρ W)) fun _ _ => Nat.one_pos
  obtain ⟨Gc'⟩ :=
    nonempty_filledMarking cC' hC' (Nested.flatMarkings (ρ W')) fun _ _ => Nat.one_pos
  let Fs := fun i : Fin Q.numHoles => (nonempty_filledMarking (G.cut i) (hcode i)
    (fun j => Marking.minimal (P.tangle (G.incl i j))) fun _ _ => Nat.one_pos).some
  let Fi : ∀ (U : VirtualTangleDiagram n) i, FilledMarking (G.cutsWith U i) (hE U i) (ρ U i) :=
    fun U => Fin.cases
      (motive := fun i => FilledMarking (G.cutsWith U i) (hE U i) (ρ U i))
      (nonempty_filledMarking (Cut.keptSelf U) (isDirected_radial U)
        (fun _ => Marking.minimal U) fun _ _ => Nat.one_pos).some Fs
  obtain ⟨FL⟩ := nonempty_filledMarking cA hdQ (fun i => (Fi W i).marking)
    fun i => (Fi W i).circleMarks_pos
  obtain ⟨FL'⟩ := nonempty_filledMarking cA' hdQ' (fun i => (Fi W' i).marking)
    fun i => (Fi W' i).circleMarks_pos
  have hinρ : ∀ i j, (P.pieces W' (G.index i j)).isInward = (P.pieces W (G.index i j)).isInward :=
    fun i j => isInward_pieces hin _
  let Mi : ∀ i j, MarkingMatching (ρ W i j) (ρ W' i j) :=
    fun i j => P.pictureMatchings W W' (G.index i j)
  let I := pictureTangle hin FP FP'
  -- to the composite
  let R := reindexOutsideCollapse (h := h) Gc Gc' FP FP' hre (P.isPlanar_pieces hW) hD
    (isInward_pieces hin) (funext fun o => o.elim0) (P.pictureMatchings W W') hre'
    (P.isPlanar_pieces hW') hD'
  obtain ⟨Ic, hs, ht⟩ := R.exists_innerTangle_down I
    (fun y => Set.mem_range.2 ((reindexMark Gc FP h).surjective (I.source.mark y)))
    fun y => Set.mem_range.2 ((reindexMark Gc' FP' h).surjective (I.target.mark y))
  -- to the two levels
  let N := Nested.outsideCollapse (Fi W) (Fi W') FL FL' Gc Gc' hinρ (isInward_pieces hin) Mi
    href href' (hplanar W hW) (hplanar W' hW') hD hD'
  obtain ⟨Il, hls, hlt⟩ := N.exists_innerTangle_up Ic fun x hx => by
    refine (Nested.outsideCollapse (Fi W') (Fi W) FL' FL Gc' Gc (fun i j => (hinρ i j).symm)
      (fun i => (isInward_pieces hin i).symm) (fun i j => (Mi i j).symm) href' href
      (hplanar W' hW') (hplanar W hW) hD' hD).isBoundary_mem x ?_
    have e : (Nested.levelsMatching (Fi W) (Fi W') FL FL' hinρ (isInward_pieces hin) Mi).symm =
        Nested.levelsMatching (Fi W') (Fi W) FL' FL (fun i j => (hinρ i j).symm)
          (fun i => (isInward_pieces hin i).symm) fun i j => (Mi i j).symm := by
      rw [Nested.levelsMatching, FilledMarking.symm_lift]
      exact congrArg _ (funext fun i => FilledMarking.symm_lift _ _ _ _ _)
    have key : ∀ M, M = (Nested.levelsMatching (Fi W) (Fi W') FL FL' hinρ (isInward_pieces hin)
          Mi).symm → (M.toReplacement FL'.circleMarks_pos FL.circleMarks_pos).IsBoundary x := by
      rintro _ rfl
      exact hx
    exact key _ e.symm
  -- the disc keeps its boundary points by the further marks
  have hcross : ∀ (U : VirtualTangleDiagram n) x, (G.cutsWith U 0).crossing ⟨(0 : Fin 1), x⟩ = x :=
    fun U x => Cut.keptSelf_crossing _ x
  have hcirc : ∀ (U : VirtualTangleDiagram n) f,
      (G.cutsWith U 0).circle (.inl (.inr ⟨(0 : Fin 1), f⟩)) = f :=
    fun U f => Cut.keptSelf_circle _ f
  let Ks := fun i => (Marking.exists_collapse_minimal _ (Fs i).circleMarks_pos).some
  let K : ∀ (U : VirtualTangleDiagram n) i,
      Marking.Collapse (Marking.minimal (Q.pieces U i)) (Fi U i).marking := fun U =>
    Fin.cases
      (motive := fun i => Marking.Collapse (Marking.minimal (Q.pieces U i)) (Fi U i).marking)
      (radialCollapse (c := Cut.keptSelf U) (ρ := Marking.minimal U) (Fi U 0)
        (RadialCarried.self (hcross U) (hcirc U))) Ks
  let Pt : ∀ (U : VirtualTangleDiagram n) i, Fin (Fin.cons (α := fun _ => ℕ) n Q.size i) →
      (Fi U i).marking.InternalMark ⊕ Fin (Fin.cons (α := fun _ => ℕ) n Q.size i) := fun U =>
    Fin.cases
      (motive := fun i => Fin (Fin.cons (α := fun _ => ℕ) n Q.size i) →
        (Fi U i).marking.InternalMark ⊕ Fin (Fin.cons (α := fun _ => ℕ) n Q.size i))
      (radialMark (c := Cut.keptSelf U) (ρ := Marking.minimal U) (Fi U 0)) fun _ => Sum.inr
  have hM : ∀ i, MarkingMatching.CollapsesOutside (K W i) (K W' i) (Pt W i) (Pt W' i)
      (Q.pictureMatchings W W' i)
      (Nested.levelMatchings (Fi W) (Fi W') hinρ (isInward_pieces hin) Mi i) :=
    Fin.cases (collapsesOutside_radial (c := Cut.keptSelf W) (ρ := Marking.minimal W)
      (c' := Cut.keptSelf W') (ρ' := Marking.minimal W') (Fi W 0)
      (RadialCarried.self (hcross W) (hcirc W)) (Fi W' 0)
      (RadialCarried.self (hcross W') (hcirc W')) hin hin) fun i => by
      have e : Nested.levelMatchings (Fi W) (Fi W') hinρ (isInward_pieces hin) Mi i.succ =
          MarkingMatching.refl (Fs i).marking := lift_refl (Fs i)
      rw [e]
      exact MarkingMatching.collapsesOutside_refl (Ks i)
  let O := FilledMarking.outsideCollapse FQ FL (K W) FQ' FL' (K W') (isInward_pieces hin)
    (funext fun o => o.elim0) hM
  exact ((R.inducesAlike I Ic hs ht).trans (N.inducesAlike Il Ic hls hlt).symm).trans
    (O.inducesAlike Il (pictureTangle hin FQ FQ')
      (G.liesOver_levels FP Gc (Fi W) FL FQ (K W) (Pt W) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) hre href hs hls)
      (G.liesOver_levels FP' Gc' (Fi W') FL' FQ' (K W') (Pt W') (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) hre' href' ht hlt))

end Grouping

end OuterPicture

end Canon

end
