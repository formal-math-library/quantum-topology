import Canon.Other.Proofs.Lemmas.Algebra.NilHeckeOpposite
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.DiagramSummand

/-!
# Endomorphisms of paths without grading

When the grading group is trivial the combinations of diagrams from a path to itself act on the
path as a 2-arrow, products in reverse order, and those on a block of a longer path act on it
after whiskering.

## Main definitions

* `Canon.TwoPresentation.arrowEnd`, `Canon.TwoPresentation.whiskerEnd`,
  `Canon.TwoPresentation.blockEnd`.

## Main statements

* `Canon.TwoPresentation.IsNilHeckeStrand.nilHeckeRelations_blockEnd`: a block of nilHecke strands
  gives nilHecke relations on the path.
-/

noncomputable section

open CategoryTheory MulOpposite

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ] [Subsingleton Γ]

namespace TwoPresentation

open GradedTwoQuiver

variable {S : TwoPresentation.{w} k L X Γ} {lam mu : X} {x y z u v : List L}

/-- The combinations of diagrams from a path to itself as endomorphisms of the path. -/
def arrowEnd (hx : lam + S.quiver.pathWeight x = mu) :
    S.endDiagrams x →+* (End (⟨x, hx, 0⟩ : S.ShiftedPath lam mu))ᵐᵒᵖ where
  toFun r := op (diagramArrow hx hx r r.2)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := congrArg op ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.zero_mem _))
  map_add' _ _ := rfl

/-- Whiskering, between endomorphisms. -/
def whiskerEnd (u v : List L) (h : u ++ x ++ v = z) : S.endDiagrams x →+* S.endDiagrams z where
  toFun r := ⟨S.quiver.whisker k u v r, by
    subst h; exact whisker_mem_diagrams u v r.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

omit [Subsingleton Γ] in
@[simp] lemma coe_whiskerEnd (h : u ++ x ++ v = z) (r : S.endDiagrams x) :
    (whiskerEnd u v h r : S.quiver.DiagramAlgebra k) = S.quiver.whisker k u v r :=
  rfl

/-- Endomorphisms of a block acting on the whole path. -/
def blockEnd (hz : lam + S.quiver.pathWeight z = mu) (u v : List L) (h : u ++ x ++ v = z) :
    S.endDiagrams x →+* (End (⟨z, hz, 0⟩ : S.ShiftedPath lam mu))ᵐᵒᵖ :=
  (arrowEnd hz).comp (whiskerEnd u v h)

omit [Subsingleton Γ] in
lemma whiskerEnd_mem (h : u ++ x ++ v = z) (r : S.endDiagrams x) :
    S.quiver.whisker k u v r ∈ S.quiver.diagrams k z z :=
  (whiskerEnd u v h r).2

/-- A 2-arrow between unshifted paths is given by a combination of diagrams. -/
lemma exists_diagramArrow_eq {hx : lam + S.quiver.pathWeight x = mu}
    {hy : lam + S.quiver.pathWeight y = mu}
    (f : (⟨x, hx, 0⟩ : S.ShiftedPath lam mu) ⟶ ⟨y, hy, 0⟩) :
    ∃ (r : S.quiver.DiagramAlgebra k) (hr : r ∈ S.quiver.diagrams k x y),
      diagramArrow hx hy r hr = f := by
  obtain ⟨⟨r, hr⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  exact ⟨r, homogeneousDiagrams_le _ _ _ _ hr, rfl⟩

/-- Combinations of diagrams with one 2-arrow are congruent. -/
lemma congr_of_diagramArrow_eq {hx : lam + S.quiver.pathWeight x = mu}
    {hy : lam + S.quiver.pathWeight y = mu} {a b : S.quiver.DiagramAlgebra k}
    {ha : a ∈ S.quiver.diagrams k x y} {hb : b ∈ S.quiver.diagrams k x y}
    (h : diagramArrow hx hy a ha = diagramArrow hx hy b hb) : S.Congr lam x y a b :=
  (Submodule.Quotient.eq (S.homogeneousRelations lam x y ((0 : Γ) - 0))).1 h

namespace IsNilHeckeStrand

variable {l : L} {d c : S.quiver.Gen} (hS : S.IsNilHeckeStrand l d c)
include hS

/-- A block of nilHecke strands gives the nilHecke relations on the path. -/
lemma nilHeckeRelations_blockEnd (n : ℕ) (hz : lam + S.quiver.pathWeight z = mu)
    (h : u ++ List.replicate n l ++ v = z) :
    NilHeckeRelations n (fun a => blockEnd hz u v h ⟨_, hS.cross_mem n a⟩)
      (fun a => blockEnd hz u v h ⟨_, hS.dot_mem n a⟩) := by
  have key : ∀ r ∈ S.endRelations (lam + S.quiver.pathWeight v) (List.replicate n l),
      blockEnd hz u v h r = 0 := fun r hr => unop_injective <| by
    have hw := whisker_mem_relations u v rfl ((S.mem_endRelations).1 hr)
    rw [h] at hw
    exact (Submodule.Quotient.mk_eq_zero _).2 hw
  exact (hS.nilHeckeRelations (lam + S.quiver.pathWeight v) n).map
    (Ideal.Quotient.lift _ (blockEnd hz u v h) key)

end IsNilHeckeStrand

end TwoPresentation

end Canon

end
