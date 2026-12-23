import Canon.Lemmas.InfinityCat.DiscreteDiagram
import Canon.Lemmas.SSet.CoconeSpaceNerve

/-!
# Existence of colimits in the nerve of a preorder

In the nerve of a preorder the colimit cocones of a diagram are the least upper bounds of its
vertices (`SSet.isColimitCocone_nerve_iff_isLUB`).  Hence a diagram has a colimit cocone exactly
when its vertices have a least upper bound (`SSet.NerveColimit.exists_isColimitCocone_iff`), and
every set of elements is the set of vertices of a diagram, the discrete diagram on it
(`SSet.NerveColimit.setDiagram`, `SSet.NerveColimit.range_setDiagram`).
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

namespace NerveColimit

open InfinityCat.DiscreteDiagram

variable {P : Type u} [Preorder P] {K : SSet.{u}}

/-- A diagram in the nerve of a preorder has a colimit cocone exactly when its vertices have a
least upper bound. -/
theorem exists_isColimitCocone_iff (p : K ⟶ nerve P) :
    (∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c) ↔
      ∃ b, IsLUB (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)) b := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, (isColimitCocone_nerve_iff_isLUB p c).1 hc⟩
  · rintro ⟨b, hb⟩
    obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p b fun k => hb.1 ⟨k, rfl⟩
    exact ⟨c, (isColimitCocone_nerve_iff_isLUB p c).2 (hc.symm ▸ hb)⟩

/-- The discrete diagram on a set of elements of a preorder. -/
def setDiagram (S : Set P) : sset S ⟶ nerve P :=
  hom fun s => nerveEquiv.symm s.1

/-- The discrete diagram on a set sends an element to itself. -/
theorem setDiagram_app_zero (S : Set P) (k : S) :
    (setDiagram S).app (op ⦋0⦌) k = nerveEquiv.symm k.1 :=
  hom_app_zero (C := nerve P) (fun s : S => nerveEquiv.symm s.1) k

/-- The vertices of the discrete diagram on a set are the elements of the set. -/
theorem range_setDiagram (S : Set P) :
    (Set.range fun k : (sset S) _⦋0⦌ => nerveEquiv ((setDiagram S).app _ k)) = S := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    have e : nerveEquiv ((setDiagram S).app (op ⦋0⦌) k) = k.1 :=
      (congrArg nerveEquiv (setDiagram_app_zero S k)).trans (Equiv.apply_symm_apply _ _)
    exact Set.mem_of_eq_of_mem e k.2
  · intro hx
    exact ⟨(⟨x, hx⟩ : S), (congrArg nerveEquiv (setDiagram_app_zero S ⟨x, hx⟩)).trans
      (Equiv.apply_symm_apply _ _)⟩

end NerveColimit

end SSet
