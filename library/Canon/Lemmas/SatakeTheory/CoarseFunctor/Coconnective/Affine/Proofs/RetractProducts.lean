import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ProductArrow

/-!
# Products with a summand

Sheaves on a prestack are multiplied in the monoid of their isomorphism classes.  A sheaf of the
class of the product with a summand is a summand of each sheaf of the class of the product.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory DerivedGeometry InfinityCat SSet
  LanglandsSpectral LanglandsTheory
open DerivedGeometry.Prestack (sheafPullback pullbackClass sheafClass qcohHo underlyingPullback)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
  {K A B P Q : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}

/-- The product of a sheaf with a summand is a summand of the product. -/
theorem nonempty_retract_of_sheafClass_eq_mul (hP : sheafClass P = sheafClass K * sheafClass A)
    (hQ : sheafClass Q = sheafClass K * sheafClass B) (r : Retract (hoObj A) (hoObj B)) :
    Nonempty (Retract (hoObj P) (hoObj Q)) := by
  have := quasicategory_dgAlgebra k
  have : (toSheafColours Y).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (sheafTensor Y)
  have key {A P : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
      (h : sheafClass P = sheafClass K * sheafClass A) :
      Nonempty ((toSheafColours Y).obj (hoObj P) ≅
        (toSheafColours Y).obj (hoObj K) ⊗ (toSheafColours Y).obj (hoObj A)) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
      rw [Skeleton.toSkeleton_tensorObj]
      exact h)
  obtain ⟨i⟩ := key hP
  obtain ⟨j⟩ := key hQ
  let t := ((Retract.ofIso i).trans ((r.map (toSheafColours Y)).map
    (tensorLeft ((toSheafColours Y).obj (hoObj K))))).trans (Retract.ofIso j.symm)
  let e := (toSheafColours Y).asEquivalence.unitIso
  exact ⟨((Retract.ofIso (e.app _)).trans (t.map (toSheafColours Y).inv)).trans
    (Retract.ofIso (e.app _).symm)⟩

end SatakeTheory.CoarseFunctor

end
