/-
Adding a free vertex by a 1–4 move.
-/
import Canon.Lemmas.SpineCalculus.Moves.AddOther
import Canon.Lemmas.SpineCalculus.Moves.Addition.Patches
import Canon.Lemmas.SpineCalculus.Moves.Flip.Linked

/-!
# Adding a free vertex

A 1–4 move at a tetrahedron adds its barycentre as a free vertex and leaves the link where it was.
Adding is such a move up to numbering, with the new vertex marked.

## Main definitions

* `SpineCalculus.LinkedTriangulation.centreSite`: the site of a 1–4 move at a tetrahedron.
* `SpineCalculus.LinkedTriangulation.FlipSite.addMarked`: the state after it with the centre marked.
* `SpineCalculus.LinkedTriangulation.Add`: adding a free vertex.

## Main results

* `SpineCalculus.LinkedTriangulation.isAddition_add`: adding is an addition.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic SpineCalculus.Flip

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] {X : LinkedTriangulation M}

/-- The site of the 1–4 move at a tetrahedron, with an order of its vertices among the names. -/
@[reducible]
def centreSite (X : LinkedTriangulation M) (t : X.tri.Tet) (π : Perm (Fin 4)) :
    X.FlipSite centreName where
  tet _ := t
  tet_injective p q _ := Subtype.ext ((mem_singleton.1 p.2).trans (mem_singleton.1 q.2).symm)
  order _ := π
  glue p q h := absurd (Subtype.ext ((mem_singleton.1 p.2).trans (mem_singleton.1 q.2).symm)) h
  nonempty := by decide
  nonempty_compl := by decide
  apex_ne h := absurd h (by decide)
  notMem e _ := Patch.not_removed _ (by decide) e

variable [T2Space M]

namespace FlipSite

variable {P : Finset (Fin 5)} (s : X.FlipSite P) (ord : ↥Pᶜ → Perm (Fin 4)) (h : P.card = 1)

/-- The new vertex of a 1–4 move. -/
def centre : M :=
  point X.tri X.quasiRegular.1 (s.tet ⟨_, s.nonempty.choose_spec⟩) stdSimplex.barycenter

include h in
/-- The free vertices after a 1–4 move are the old ones and the new vertex. -/
theorem isFree_flip_iff_or_centre (m : M) :
    (s.flip ord).IsFree m ↔ X.IsFree m ∨ m = s.centre :=
  s.isFree_flip_iff_of_card_eq_one ord h _ m

omit [T2Space M] in
/-- The new vertex is not a free vertex of the triangulation before. -/
theorem not_isFree_centre : ¬ X.IsFree s.centre := by
  rintro ⟨⟨t, a, ht⟩, -⟩
  obtain ⟨b, hb⟩ := exists_ne a
  refine FlipSite.centre_notMem_edgeSet (s.tet ⟨_, s.nonempty.choose_spec⟩)
    (edgeOf X.tri t a b) ?_
  rw [show point X.tri X.quasiRegular.1 _ stdSimplex.barycenter = cornerPoint X.quasiRegular t a
    from ht.symm, cornerPoint_mem_edgeSet_iff, edgeEnds_edgeOf _ hb.symm]
  exact Sym2.mem_mk_left _ _

/-- The state after a 1–4 move with the new vertex marked. -/
def addMarked : Marked M :=
  ⟨s.flip ord, s.centre, (s.isFree_flip_iff_or_centre ord h _).2 (Or.inr rfl)⟩

end FlipSite

/-- `P` is, up to numbering, the result of a 1–4 move in `X` with the new vertex marked. -/
def Add (X : LinkedTriangulation M) (P : Marked M) : Prop :=
  ∃ (Q : Finset (Fin 5)) (s : X.FlipSite Q) (ord : ↥Qᶜ → Perm (Fin 4)),
    Q.card = 1 ∧ Nonempty (Carrying (Homeomorph.refl M) (s.flip ord) P.base) ∧ P.mark = s.centre

/-- A 1–4 move with the new vertex marked is an addition. -/
theorem FlipSite.add_addMarked {P : Finset (Fin 5)} (s : X.FlipSite P)
    (ord : ↥Pᶜ → Perm (Fin 4)) (h : P.card = 1) : X.Add (s.addMarked ord h) :=
  ⟨P, s, ord, h, ⟨Carrying.refl _⟩, rfl⟩

/-- Adding is an addition: the old free vertices and the mark, which is new. -/
theorem isAddition_add : IsAddition (Add (M := M)) where
  isFree_iff := by
    rintro X P ⟨Q, s, ord, hQ, ⟨C⟩, hm⟩ p
    rw [hm, ← s.isFree_flip_iff_or_centre ord hQ]
    exact C.isFree_apply_iff p
  not_isFree := by
    rintro X P ⟨Q, s, ord, -, -, hm⟩
    exact hm ▸ s.not_isFree_centre

end SpineCalculus.LinkedTriangulation

end
