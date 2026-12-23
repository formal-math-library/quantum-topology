import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.Segal
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.LiftedComparison

/-!
# Degenerate cells have one point

If a direction of the shape of an algebra with points is constant, the points are those of an empty
tensor product, which has one.  So there forgetting the points is an equivalence.

## Main result

* `Supplements.PointedMorita.isWeakEquivalence_forget`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat InfinityCat

namespace Supplements

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} {n : ℕ}

/-- **Degenerate cells have one point.** -/
theorem PointedMorita.isWeakEquivalence_forget (h : IsPointing q w) (P : PointedMorita q w n)
    (k : SegalGamma) (K : Fin (n + 1) → SimplexCategory) (i : Fin n) (hi : K i.castSucc = ⦋0⦌) :
    IsWeakEquivalence ((P.forget.app k).app (op K)) := by
  obtain ⟨a, b, hab⟩ := P.exists_iso_liftedAlgebras h i.pos
  have e : (P.forget.app k).app (op K) = (a.hom.app k).app (op K) ≫
      ((h.isMonoidalFibration.forget i.pos).app k).app (op K) ≫ (b.inv.app k).app (op K) :=
    congrArg (fun t => (t.app k).app (op K)) ((Iso.eq_comp_inv b).2 hab.symm)
  rw [e]
  exact (isWeakEquivalence_of_isIso _).comp
    ((h.isMonoidalFibration.isWeakEquivalence_forget i.pos k K i hi).comp
      (isWeakEquivalence_of_isIso _))

end Supplements
