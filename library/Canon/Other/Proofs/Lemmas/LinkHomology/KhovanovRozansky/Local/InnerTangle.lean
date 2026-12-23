import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.LocalMap
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The inside of a replacement as marked tangle codes

A marked tangle code lies in a marked link diagram when its crossings, arcs and marks, a boundary
point counting as a mark, are crossings, arcs and marks of the diagram. It is the inside of a
replacement when these are the unmatched crossings, arcs and marks and the boundary points are
matched, corresponding ones to each other.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

variable {D D' : LinkDiagram} {b : ℕ} {T T' : VirtualTangleDiagram b}

/-- The polynomials of a marked tangle read in a diagram, given where its marks and boundary
points lie. -/
def Marking.evalMarks {ν : Marking T} {μ : LinkMarking D}
    (mark : ν.InternalMark ⊕ Fin b → μ.InternalMark) : ν.Ring →+* μ.Ring :=
  eval₂Hom (eval₂Hom (algebraMap ℚ μ.Ring) fun j => X (mark (.inr j))) fun m => X (mark (.inl m))

/-- A marked tangle code inside a marked link diagram. -/
structure TangleEmbedding (μ : LinkMarking D) (ν : Marking T) where
  /-- The crossings of the tangle among those of the diagram. -/
  crossing : Fin T.numCrossings ↪ Fin D.numCrossings
  /-- The arcs of the tangle among those of the diagram. -/
  arc : Fin ν.arcs.length ↪ Fin μ.arcs.length
  /-- The marks and boundary points of the tangle among the marks of the diagram. -/
  mark : ν.InternalMark ⊕ Fin b ↪ μ.InternalMark
  isPositive_crossing : ∀ x, D.isPositive (crossing x) = T.isPositive x
  slotVariable_crossing : ∀ x k,
    μ.slotVariable (crossing x, k) = Marking.evalMarks mark (ν.slotVariable (x, k))
  arcs_get_arc : ∀ r, μ.arcs.get (arc r) =
    (Marking.evalMarks mark (ν.arcs.get r).1, Marking.evalMarks mark (ν.arcs.get r).2)

namespace TangleEmbedding

variable {μ : LinkMarking D} {ν : Marking T} (ι : TangleEmbedding μ ν)

/-- The ring map of an embedding. -/
def eval : ν.Ring →+* μ.Ring :=
  Marking.evalMarks ι.mark

@[simp] lemma eval_X (m : ν.InternalMark) : ι.eval (X m) = X (ι.mark (.inl m)) := by
  simp [eval, Marking.evalMarks]

@[simp] lemma eval_C_X (j : Fin b) : ι.eval (C (X j)) = X (ι.mark (.inr j)) := by
  simp [eval, Marking.evalMarks]

/-- The rows of the tangle among those of the diagram. -/
def row : Fin ν.numRows ↪ Fin μ.numRows :=
  finSumFinEquiv.symm.toEmbedding.trans
    (((finProdFinEquiv.symm.toEmbedding.trans
        (ι.crossing.prodMap (Function.Embedding.refl _))).trans
          finProdFinEquiv.toEmbedding |>.sumMap ι.arc).trans finSumFinEquiv.toEmbedding)

lemma row_crossing (x : Fin T.numCrossings) (t : Fin 2) :
    ι.row (Fin.castAdd _ (finProdFinEquiv (x, t))) =
      Fin.castAdd _ (finProdFinEquiv (ι.crossing x, t)) := by
  simp [row, finSumFinEquiv_symm_apply_castAdd, Function.Embedding.trans, Function.Embedding.sumMap]
  rfl

lemma row_arc (r : Fin ν.arcs.length) :
    ι.row (Fin.natAdd _ r) = Fin.natAdd _ (ι.arc r) := by
  simp [row, finSumFinEquiv_symm_apply_natAdd, Function.Embedding.trans, Function.Embedding.sumMap]
  rfl

end TangleEmbedding

/-- The inside of the replacement `L` is the tangle `ν` on the first diagram and `ν'` on the
second: the crossings, arcs and marks of the two are those that `L` does not match, and
corresponding boundary points are matched marks. -/
structure InnerTangle (L : DiagramMatching D D') (ν : Marking T) (ν' : Marking T') where
  /-- The tangle in the first diagram. -/
  source : TangleEmbedding L.marking ν
  /-- The tangle in the second diagram. -/
  target : TangleEmbedding L.marking' ν'
  crossings_eq_none_iff : ∀ c, L.crossings c = none ↔ c ∈ Set.range source.crossing
  crossings_symm_eq_none_iff : ∀ c, L.crossings.symm c = none ↔ c ∈ Set.range target.crossing
  arcs_eq_none_iff : ∀ r, L.arcs r = none ↔ r ∈ Set.range source.arc
  arcs_symm_eq_none_iff : ∀ r, L.arcs.symm r = none ↔ r ∈ Set.range target.arc
  marks_eq_none_iff : ∀ m, L.marks m = none ↔ m ∈ Set.range (source.mark ∘ Sum.inl)
  marks_symm_eq_none_iff : ∀ m, L.marks.symm m = none ↔ m ∈ Set.range (target.mark ∘ Sum.inl)
  boundary_mem : ∀ j, target.mark (.inr j) ∈ L.marks (source.mark (.inr j))

namespace InnerTangle

variable {L : DiagramMatching D D'} {ν : Marking T} {ν' : Marking T'}

/-- The inside of the reversed replacement. -/
def symm (I : InnerTangle L ν ν') : InnerTangle L.symm ν' ν where
  source := I.target
  target := I.source
  crossings_eq_none_iff := I.crossings_symm_eq_none_iff
  crossings_symm_eq_none_iff := I.crossings_eq_none_iff
  arcs_eq_none_iff := I.arcs_symm_eq_none_iff
  arcs_symm_eq_none_iff := I.arcs_eq_none_iff
  marks_eq_none_iff := I.marks_symm_eq_none_iff
  marks_symm_eq_none_iff := I.marks_eq_none_iff
  boundary_mem j := (PEquiv.mem_iff_mem L.marks).2 (I.boundary_mem j)

lemma trans_symm_eq_none_iff {α β : Type*} (e : α ≃. β) (a : α) :
    e.trans e.symm a = none ↔ e a = none := by
  cases h : e a with
  | none => simp [PEquiv.trans, h]
  | some c => simp [PEquiv.trans, h, (PEquiv.eq_some_iff _).2 h]

lemma symm_trans_symm {α β : Type*} (e : α ≃. β) : (e.trans e.symm).symm = e.trans e.symm := by
  rw [PEquiv.symm_trans_rev, PEquiv.symm_symm]

/-- The inside of the replacement of the first diagram by itself. -/
def self (I : InnerTangle L ν ν') : InnerTangle L.source ν ν where
  source := I.source
  target := I.source
  crossings_eq_none_iff c := (trans_symm_eq_none_iff L.crossings c).trans
      (I.crossings_eq_none_iff c)
  crossings_symm_eq_none_iff c := by
    rw [show L.source.crossings.symm = L.source.crossings from symm_trans_symm L.crossings]
    exact (trans_symm_eq_none_iff L.crossings c).trans (I.crossings_eq_none_iff c)
  arcs_eq_none_iff r := (trans_symm_eq_none_iff L.arcs r).trans (I.arcs_eq_none_iff r)
  arcs_symm_eq_none_iff r := by
    rw [show L.source.arcs.symm = L.source.arcs from symm_trans_symm L.arcs]
    exact (trans_symm_eq_none_iff L.arcs r).trans (I.arcs_eq_none_iff r)
  marks_eq_none_iff m := (trans_symm_eq_none_iff L.marks m).trans (I.marks_eq_none_iff m)
  marks_symm_eq_none_iff m := by
    rw [show L.source.marks.symm = L.source.marks from symm_trans_symm L.marks]
    exact (trans_symm_eq_none_iff L.marks m).trans (I.marks_eq_none_iff m)
  boundary_mem j := (PEquiv.mem_trans _ _ _ _).2
    ⟨_, I.boundary_mem j, (PEquiv.mem_iff_mem _).2 (I.boundary_mem j)⟩

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
