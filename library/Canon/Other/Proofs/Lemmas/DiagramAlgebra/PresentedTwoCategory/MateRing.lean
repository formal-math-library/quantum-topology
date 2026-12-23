import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Mate
import Mathlib.Algebra.Ring.Opposite
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Mates on rings of endomorphisms

For a dual pair of paths, taking mates is an antihomomorphism from the ring of endomorphisms of a
path to that of its right dual.

## Main definitions

* `Canon.TwoPresentation.IsDualPair.mateHom`
-/

noncomputable section

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ}

namespace TwoPresentation.IsDualPair

open GradedTwoQuiver MulOpposite

variable {P N : List L} {u c : S.quiver.DiagramAlgebra k}

/-- The mate of an endomorphism is an endomorphism. -/
lemma mate_mem (h : S.IsDualPair P N u c) {a : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.diagrams k P P) : S.mate N u c a ∈ S.quiver.diagrams k N N :=
  mateBetween_mem h h ha

/-- Taking mates on combinations of diagrams, with values in the reversed ring of endomorphisms. -/
def mateDiagrams (h : S.IsDualPair P N u c) (lam : X) :
    S.endDiagrams P →+* (S.EndRing lam N)ᵐᵒᵖ where
  toFun a := op (S.toEndRing lam N ⟨S.mate N u c a, h.mate_mem a.2⟩)
  map_one' := by
    rw [← op_one, op_inj, ← map_one (S.toEndRing lam N), toEndRing_eq_iff]
    exact mateBetween_one h
  map_mul' a b := by
    rw [← op_mul, op_inj, ← map_mul, toEndRing_eq_iff]
    exact (h.mate_mul b.2 a.2).symm
  map_zero' := by
    rw [← op_zero, op_inj, ← map_zero (S.toEndRing lam N), toEndRing_eq_iff]
    exact Congr.of_eq (by simp [mate])
  map_add' a b := by
    rw [← op_add, op_inj, ← map_add, toEndRing_eq_iff]
    exact Congr.of_eq (by simp [mate, mul_add, add_mul])

/-- Taking mates, from the endomorphisms of a path to those of its right dual, products
reversed. -/
def mateHom (h : S.IsDualPair P N u c) (lam : X) :
    S.EndRing (lam + S.quiver.pathWeight N) P →+* (S.EndRing lam N)ᵐᵒᵖ :=
  Ideal.Quotient.lift (S.endRelations (lam + S.quiver.pathWeight N) P) (h.mateDiagrams lam)
    fun a ha => by
      show op _ = 0
      rw [← op_zero, op_inj, ← map_zero (S.toEndRing lam N), toEndRing_eq_iff]
      refine (h.mate_congr (b := 0) ?_).trans (Congr.of_eq (by simp [mate]))
      show (a : S.quiver.DiagramAlgebra k) - 0 ∈ _
      rw [sub_zero]
      exact ha

/-- The class of a combination goes to the class of its mate. -/
lemma mateHom_toEndRing (h : S.IsDualPair P N u c) (lam : X) (a : S.endDiagrams P) :
    h.mateHom lam (S.toEndRing (lam + S.quiver.pathWeight N) P a) =
      op (S.toEndRing lam N ⟨S.mate N u c a, h.mate_mem a.2⟩) :=
  rfl

end TwoPresentation.IsDualPair

end Canon

end
