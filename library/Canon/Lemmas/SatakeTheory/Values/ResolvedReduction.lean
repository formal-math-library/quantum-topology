import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.ReductionPoints

/-!
# The reduced components of resolutions of reduced algebras

For a reduced algebra the reduced components of its resolution are the algebra, naturally.  So
maps to a reduced algebra are determined by their effect on these components.

## Main definitions and results

* `SatakeTheory.resolvedReductionOfReduced`: the isomorphism;
* `SatakeTheory.injective_resolvedReduction_map`: maps to reduced algebras.
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

/-- The reduced components of the resolution of a reduced algebra are the algebra. -/
def resolvedReductionOfReduced (A : CommAlgCat.{u} k) [IsReduced A] :
    (resolvedReduction k).obj A ≅ A :=
  (resolvedReductionIso k).app A ≪≫ CommAlgCat.isoMk
    ((Ideal.quotientEquivAlgOfEq k (nilradical_eq_zero A)).trans (AlgEquiv.quotientBot k A))

/-- They are so naturally. -/
theorem resolvedReduction_map_comp {A B : CommAlgCat.{u} k} [IsReduced A] [IsReduced B]
    (f : A ⟶ B) : (resolvedReduction k).map f ≫ (resolvedReductionOfReduced B).hom =
      (resolvedReductionOfReduced A).hom ≫ f := by
  refine ((resolvedReductionIso k).hom.naturality_assoc f _).trans
    (Eq.trans (congrArg (_ ≫ ·) (CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)))
      (Category.assoc _ _ _).symm)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- A map to a reduced algebra is determined by its effect on reduced components. -/
theorem injective_resolvedReduction_map {A B : CommAlgCat.{u} k} [IsReduced B] :
    Function.Injective fun f : A ⟶ B => (resolvedReduction k).map f := fun f g h => by
  have h' : (CommAlgCat.nilradicalReduction k).map f =
      (CommAlgCat.nilradicalReduction k).map g := by
    rw [← cancel_epi ((resolvedReductionIso k).hom.app A), ← NatTrans.naturality,
      ← NatTrans.naturality]
    exact congrArg (· ≫ _) h
  refine CommAlgCat.hom_ext (AlgHom.ext fun a => sub_eq_zero.1 ?_)
  have ha : Ideal.Quotient.mk (nilradical B) (f.hom a) = Ideal.Quotient.mk _ (g.hom a) :=
    ConcreteCategory.congr_hom h' (Ideal.Quotient.mk _ a)
  exact IsReduced.eq_zero _ (mem_nilradical.1 (Ideal.Quotient.eq.1 ha))

end SatakeTheory

end
