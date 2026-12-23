import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.GluedSections

/-!
# Sections of the operators on an affine open

Over an affine open the differential operators on it are the free module of rank one over the
differential operators of the functions.  On the generator the multiplication by operators from the
right is that from the left.

## Main results

* `SatakeTheory.CoarseFunctor.exists_openOperators_generator`
-/

universe u

open AlgebraicGeometry CategoryTheory Opposite DerivedGeometry DerivedGeometry.SmoothCrystals
  ClassicalLanglands

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [X.left.IsSeparated] {W : X.left.Opens} (hW : IsAffineOpen W)

/-- **The operators on an affine open are free of rank one** over it, with right multiplications. -/
theorem exists_openOperators_generator : ∃ o : (openSections hW).obj (extendOperators hW),
    (Function.Bijective fun Q : differentialOperators k Γ(X.left, W) => Q • o) ∧
      ∀ P : OperatorsOn W, ((openSections hW).map (timesOperator hW hW le_rfl P)).hom o =
        openOperatorsEquiv hW P • o := by
  let R := differentialOperatorSheaf X
  let D := differentialOperators k Γ(X.left, W)
  let M := (openSections hW).obj (extendOperators hW)
  let o : M := (1 : R.obj.obj (op (W ⊓ W)))
  have ho (Q : D) : Q • o = ringRes R (inf_le_right : W ⊓ W ≤ W) ((openOperatorsEquiv hW).symm Q) :=
    mul_one (ringRes R (inf_le_right : W ⊓ W ≤ W) ((openOperatorsEquiv hW).symm Q))
  have hW' : W ≤ W ⊓ W := le_inf le_rfl le_rfl
  have hr (P : OperatorsOn W) :
      ringRes R hW' (ringRes R (inf_le_right : W ⊓ W ≤ W) P) = P := by
    rw [ringRes_ringRes, ringRes_self]
  refine ⟨o, ⟨fun P Q h => (openOperatorsEquiv hW).symm.injective ?_,
    fun s => ⟨openOperatorsEquiv hW (ringRes R hW' s), ?_⟩⟩, fun P => ?_⟩
  · exact (hr _).symm.trans ((congrArg (ringRes R hW')
      ((ho P).symm.trans (h.trans (ho Q)))).trans (hr _))
  · refine (ho _).trans ((congrArg (ringRes R _) ((openOperatorsEquiv hW).symm_apply_apply
      (ringRes R hW' s))).trans ?_)
    exact (ringRes_ringRes _ _ s).trans (ringRes_self s)
  · refine Eq.trans ?_ ((ho _).trans (congrArg (ringRes R _)
      ((openOperatorsEquiv hW).symm_apply_apply P))).symm
    exact (congrArg (· * ringRes R (inf_le_left : W ⊓ W ≤ W) P)
      (map_one (ringRes R (inf_le_inf_right W (le_refl W))))).trans (one_mul _)

end SatakeTheory.CoarseFunctor

end
