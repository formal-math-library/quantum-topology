/-
The comparison of the internal Hom pairing and the internal co-Hom pairing of a finite
bimodule category with its dual.
-/
import Canon.Lemmas.TensorCat.Dual.CohomPairingDualOp
import Canon.Lemmas.TensorCat.Dual.DualOpHom
import Canon.Lemmas.TensorCat.Dual.DualPairing
import Canon.Lemmas.TensorCat.Dual.PairingAdjunction
import Canon.Lemmas.TensorCat.Dual.PairingAssocBalanced

/-!
# The comparison of the two pairings of a finite bimodule category with its dual

Let `M` be a finite bimodule category from `A` to `B` with exact internal Homs
(`TensorCat.FinBimodCat.HasExactInternalHom`), and let `M.dualOp` be its dual, the opposite
category with the actions twisted by left duals. The internal Hom pairing
`hom : M × M.dualOp → A` (`TensorCat.FinBimodCat.dualOpHom`) and the internal co-Hom pairing
`cohom : M.dualOp × M → B` (`TensorCat.FinBimodCat.dualOpCohom`) are compared by the morphisms

`Hom(m₁, m) ⊙ₗ m' ⟶ m ⊙ᵣ ⟨m₁, m'⟩`

of `TensorCat.pairingAssoc`, one for every object `op m₁` of the dual:

* `TensorCat.FinBimodCat.dualOpAssoc M`: the comparison, as a family indexed by the objects
  of `M`, `M.dualOp` and `M`;
* `TensorCat.FinBimodCat.isLaxAssociator_dualOpAssoc`: it is a lax comparison of the two
  bracketings of `M × M.dualOp × M → M` (`TensorCat.IsLaxAssociator`);
* `TensorCat.FinBimodCat.unit_dualOpAssoc`: the coevaluation of the internal co-Hom
  `⟨m, m'⟩` is the unit of the internal Hom `Hom(m, m)` followed by the comparison;
* `TensorCat.FinBimodCat.dualOpCohomAdj'_unit_of`: hence the unit of the adjunction
  `⟨m, -⟩ ⊣ m ⊙ᵣ -` is the unit at the unit object of any adjunction
  `op m ⊙ᵣ - ⊣ Hom(-, m)` that comes from the transposed bijections of the internal Hom
  (`TensorCat.ihomTransposeEquiv`), followed by the comparison.

These are the fields `assoc`, `isLaxAssociator_assoc` and `cohomAdj'_unit` of a dual pairing
of `M` with `M.dualOp` (`TensorCat.FinBimodCat.DualPairing`).
-/

universe v u

open CategoryTheory MonoidalCategory Opposite

open scoped MonoidalLeftAction MonoidalRightAction

namespace TensorCat.FinBimodCat

variable {k : Type v} [Field k] {A B : FinTensorCat.{v, v, u} k} (M : FinBimodCat k A B)
  [M.HasExactInternalHom]

attribute [local instance] FinTensorCat.rigidCategory opLinear dualOpHomLeftLinear
  dualOpHomRightLinear dualOpCohomLeftLinear dualOpCohomRightLinear

/-- The comparison `Hom(m₁, m) ⊙ₗ m' ⟶ m ⊙ᵣ ⟨m₁, m'⟩` of the internal Hom pairing and the
internal co-Hom pairing of a finite bimodule category `M` with its dual, at the object
`n = op m₁` of the dual. -/
noncomputable def dualOpAssoc (m : M.carrier) (n : M.dualOp.carrier) (m' : M.carrier) :
    ((Composite.leftUnit M).functor.functor.obj ((M.dualOpHom.functor.obj m).obj n)).obj m' ⟶
      ((Composite.rightUnit M).functor.functor.obj m).obj
        ((M.dualOpCohom.functor.obj n).obj m') :=
  pairingAssoc M.dualOpInternalHom M.dualOpInternalCoHom (unop n) m m'

/-- The comparison `Hom(m₁, m) ⊙ₗ m' ⟶ m ⊙ᵣ ⟨m₁, m'⟩` is a lax comparison of the two
bracketings of `M × M.dualOp × M → M`: it is natural and compatible with the balancings and
the lineators of the two pairings and of the two actions. -/
theorem isLaxAssociator_dualOpAssoc :
    IsLaxAssociator (A := A.carrier) (D := B.carrier) M.dualOpHom
      (Composite.leftUnit M).functor M.dualOpCohom (Composite.rightUnit M).functor
      M.dualOpAssoc := by
  refine ⟨fun {m m' n n' x x'} f g h => ?_, fun m β n x => ?_, fun m n γ x => ?_,
    fun α m n x => ?_, fun m n x d => ?_⟩
  · exact pairingAssoc_naturality M.dualOpInternalHom M.dualOpInternalCoHom f g.unop h
  · have h := pairingAssoc_ihomBalancing_leftLineator M.dualOpInternalHom
      M.dualOpInternalCoHom β (ᘁβ) m (unop n) x
    rw [← M.dualOpCohom_δₗ x β n] at h
    exact h
  · exact pairingAssoc_ihomRightLineator_balancing M.dualOpInternalHom M.dualOpInternalCoHom γ
      (ᘁγ) m (unop n) x _ (M.dualOpHom_δᵣ_comp_ihomRightLineator m n γ)
  · exact pairingAssoc_tau_inv M.dualOpInternalHom M.dualOpInternalCoHom α (unop n) m x _
      (M.dualOpHom_δₗ_comp_tau n α m)
  · have h := pairingAssoc_sigma M.dualOpInternalHom M.dualOpInternalCoHom (unop n) m x d
    rw [← M.dualOpCohom_δᵣ n x d] at h
    exact h

/-- The coevaluation `m' ⟶ m ⊙ᵣ ⟨m, m'⟩` of the internal co-Hom is the unit `𝟙 ⟶ Hom(m, m)` of
the internal Hom acting on `m'`, followed by the comparison of the two pairings. -/
theorem unit_dualOpAssoc (m m' : M.carrier) :
    (λₗ m').inv ≫
        ((Composite.leftUnit M).functor.functor.map (M.dualOpInternalHom m m).unit).app m' ≫
          M.dualOpAssoc m (op m) m' =
      (M.dualOpInternalCoHom m m').coev :=
  unit_pairingAssoc M.dualOpInternalHom M.dualOpInternalCoHom m m'

/-- The unit of the adjunction `⟨m, -⟩ ⊣ m ⊙ᵣ -` of the internal co-Hom is the unit at the
unit object of an adjunction `op m ⊙ᵣ - ⊣ Hom(-, m)` between `A` and the dual of `M`,
followed by the comparison of the two pairings, as soon as that unit is the morphism
`𝟙 ⟶ Hom(ᘁ𝟙 ⊙ₗ m, m)` matched with the identity by the transposed bijections of the internal
Hom. -/
theorem dualOpCohomAdj'_unit_of
    (adj : ∀ m : M.carrier,
      (Composite.rightUnit M.dualOp).functor.functor.obj (op m) ⊣ M.dualOpHom.functor.obj m)
    (hadj : ∀ m : M.carrier, (adj m).unit.app (𝟙_ A.carrier) =
      @ihomTransposeEquiv A.carrier _ _ M.carrier _ _ M.dualOpInternalHom (𝟙_ A.carrier) _
        (@HasLeftDual.exact A.carrier _ _ _ (LeftRigidCategory.leftDual _)) _ m (𝟙 _))
    (m m' : M.carrier) :
    (M.dualOpCohomAdj' m).unit.app m' =
      (λₗ m').inv ≫
        ((Composite.leftUnit M).functor.functor.map
            ((adj m).unit.app (𝟙_ A.carrier : (regular A).carrier) ≫
              (M.dualOpHom.functor.obj m).map
                (MonoidalRightAction.actionUnitIso (C := A.carrier) (D := M.dualOp.carrier)
                  (op m)).hom)).app m' ≫
          M.dualOpAssoc m (op m) m' := by
  have h₁ : (adj m).unit.app (𝟙_ A.carrier : (regular A).carrier) ≫
      (M.dualOpHom.functor.obj m).map
        (MonoidalRightAction.actionUnitIso (C := A.carrier) (D := M.dualOp.carrier)
          (op m)).hom = (M.dualOpInternalHom m m).unit :=
    (congrArg (· ≫ (M.dualOpHom.functor.obj m).map
      (MonoidalRightAction.actionUnitIso (C := A.carrier) (D := M.dualOp.carrier) (op m)).hom)
      (hadj m)).trans (ihomTransposeEquiv_id_comp_ihomPre_unit M.dualOpInternalHom m)
  rw [h₁]
  exact (M.unit_dualOpAssoc m m').symm

end TensorCat.FinBimodCat
