/-
The internal Hom pairing of a finite bimodule category with its dual.
-/
import Canon.Lemmas.TensorCat.Dual.DualOp
import Canon.Lemmas.TensorCat.Dual.HomPairingDualOp
import Canon.Lemmas.TensorCat.Dual.HomPairingExact
import Canon.TensorCat.TC.Adjunction

/-!
# The internal Hom pairing of a finite bimodule category with its dual

Let `M` be a finite bimodule category from `A` to `B` and let `M.dualOp` be its dual, the
opposite category with the actions twisted by left duals (`TensorCat.FinBimodCat.dualOp`).
The internal Homs of `M` in `A` exist (`TensorCat.FinBimodCat.dualOpInternalHom`). When the
internal Hom is right exact in each variable (`TensorCat.FinBimodCat.HasExactInternalHom`),
as it is for semisimple `M`, they form the pairing `hom : M × M.dualOp → A` of a dual pairing
of `M` with `M.dualOp` (`TensorCat.FinBimodCat.DualPairing`):

* `TensorCat.FinBimodCat.dualOpHom M`: the balanced functor `(m, op m₁) ↦ Hom(m₁, m)`;
* `TensorCat.FinBimodCat.dualOpHomLeftLinear`, `TensorCat.FinBimodCat.dualOpHomRightLinear`:
  its linear structures, with `TensorCat.FinBimodCat.dualOpHom_isBimoduleBalanced`;
* `TensorCat.FinBimodCat.dualOpHomAdj`: the adjunctions `- ⊙ₗ m₁ ⊣ Hom(m₁, -)`, whose counit
  commutes with the left lineators (`TensorCat.FinBimodCat.dualOpHomAdj_counit`).

These are the fields `hom`, `homLeftLinear`, `homRightLinear`, `hom_isBimoduleBalanced`,
`homAdj` (with `rep n = n.unop`) and `homAdj_counit` of the dual pairing. The lemmas after
each definition give the functor, the balancing, the lineators, the unit and the counit in
terms of the internal Homs of `M`.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

namespace TensorCat.FinBimodCat

variable {k : Type v} [Field k] {A B : FinTensorCat.{v, v, u} k} (M : FinBimodCat k A B)

attribute [local instance] FinTensorCat.rigidCategory opLinear

/-- A choice of internal Homs `Hom(m₁, m)` in `A` for a finite bimodule category `M` from `A`
to `B`: the functor `a ↦ a ⊙ₗ m₁` is right exact, so it has a right adjoint. -/
noncomputable def dualOpInternalHom (m₁ m : M.carrier) : InternalHom A.carrier m₁ m :=
  haveI : HasFiniteColimits M.carrier := by
    obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := k) (C := M.carrier)
    infer_instance
  Classical.choice (nonempty_internalHom_of_isFiniteAbelian
    (IsLocallyFinite.finite_hom (k := k)) M.leftAction_bilinear m₁ m)

/-- A finite bimodule category `M` from `A` to `B` has exact internal Homs when the functor
of two variables `(m, m₁) ↦ Hom(m₁, m)`, given by the chosen internal Homs of `M` in `A`, is
right exact and linear in each variable. In general the internal Hom is only left exact in
each variable. -/
class HasExactInternalHom : Prop where
  /-- The internal Hom functor of the chosen internal Homs is right exact and linear in each
  variable. -/
  isRightExactBilinear : IsRightExactBilinear k (Ostrik.ihomFunctor M.dualOpInternalHom)

/-- A semisimple finite bimodule category has exact internal Homs: every additive functor out
of a semisimple category is exact. -/
instance hasExactInternalHom_of_isSemisimple [IsSemisimple M.carrier] :
    M.HasExactInternalHom :=
  haveI := actionLinear_of_isRightExactBilinear M.leftAction_bilinear
  ⟨Ostrik.isRightExactBilinear_ihomFunctor _ (IsLocallyFinite.abelian (k := k))⟩

variable [M.HasExactInternalHom]

/-- The internal Hom of a finite bimodule category with exact internal Homs is right exact
linear in each variable. -/
theorem isRightExactBilinear_ihomFunctor_dualOpInternalHom :
    IsRightExactBilinear k (Ostrik.ihomFunctor M.dualOpInternalHom) :=
  HasExactInternalHom.isRightExactBilinear

/-- The internal Hom pairing `(m, op m₁) ↦ Hom(m₁, m)` of a finite bimodule category `M`
with exact internal Homs and its dual, with values in `A` and balanced over `B`. -/
noncomputable def dualOpHom :
    BalancedFunctor k B.carrier M.carrier M.dualOp.carrier (regular A).carrier :=
  Ostrik.homPairing (A := A.carrier) (B := B.carrier) M.dualOpInternalHom
    M.isRightExactBilinear_ihomFunctor_dualOpInternalHom

/-- For every object `op m₁` of the dual the functor `m ↦ Hom(m₁, m)` is left linear over
`A`. -/
@[reducible]
noncomputable def dualOpHomLeftLinear (n : M.dualOp.carrier) :
    Functor.LeftLinear (M.dualOpHom.functor.flip.obj n) A.carrier :=
  Ostrik.homPairingLeftLinear (B := B.carrier) M.dualOpInternalHom
    M.isRightExactBilinear_ihomFunctor_dualOpInternalHom n

/-- For every object `m` the functor `op m₁ ↦ Hom(m₁, m)` on the dual is right linear over
`A`. -/
@[reducible]
noncomputable def dualOpHomRightLinear (m : M.carrier) :
    Functor.RightLinear (M.dualOpHom.functor.obj m) A.carrier :=
  Ostrik.homPairingRightLinear (B := B.carrier) M.dualOpInternalHom
    M.isRightExactBilinear_ihomFunctor_dualOpInternalHom m

attribute [local instance] dualOpHomLeftLinear dualOpHomRightLinear

/-- The left lineator `Hom(m₁, a ⊙ₗ m) ⟶ a ⊗ Hom(m₁, m)` of the internal Hom pairing is a
right inverse of the lineator of the internal Hom functor. -/
theorem dualOpHom_δₗ_comp_tau (n : M.dualOp.carrier) (a : A.carrier) (m : M.carrier) :
    δₗ (M.dualOpHom.functor.flip.obj n) a m ≫ Ostrik.tau (M.dualOpInternalHom (unop n)) a m =
      𝟙 _ :=
  (Ostrik.ihomLeftLineatorIso (M.dualOpInternalHom (unop n)) a m).inv_hom_id

/-- The right lineator `Hom(ᘁa ⊙ₗ m₁, m) ⟶ Hom(m₁, m) ⊗ a` of the internal Hom pairing is a
right inverse of the right lineator of the internal Hom. -/
theorem dualOpHom_δᵣ_comp_ihomRightLineator (m : M.carrier) (n : M.dualOp.carrier)
    (a : A.carrier) :
    δᵣ (M.dualOpHom.functor.obj m) n a ≫
        Ostrik.ihomRightLineator M.dualOpInternalHom a (ᘁa : A.carrier) (unop n) m =
      𝟙 _ :=
  (Ostrik.ihomRightLineatorIso M.dualOpInternalHom a (unop n) m).inv_hom_id

/-- The linear structures of the internal Hom pairing are compatible with each other and
with the balancing. -/
theorem dualOpHom_isBimoduleBalanced : M.dualOpHom.IsBimoduleBalanced A.carrier A.carrier :=
  Ostrik.homPairing_isBimoduleBalanced (B := B.carrier) M.dualOpInternalHom
    M.isRightExactBilinear_ihomFunctor_dualOpInternalHom

/-- For every object `op m₁` of the dual, the functor `m ↦ Hom(m₁, m)` is right adjoint to
`a ↦ a ⊙ₗ m₁`. -/
noncomputable def dualOpHomAdj (n : M.dualOp.carrier) :
    (Composite.leftUnit M).functor.functor.flip.obj (unop n) ⊣ M.dualOpHom.functor.flip.obj n :=
  Ostrik.homPairingAdjunction (B := B.carrier) M.dualOpInternalHom
    M.isRightExactBilinear_ihomFunctor_dualOpInternalHom n

/-- The counit `Hom(m₁, m) ⊙ₗ m₁ ⟶ m` of the adjunction `- ⊙ₗ m₁ ⊣ Hom(m₁, -)` commutes with
the left lineators. -/
theorem dualOpHomAdj_counit (n : M.dualOp.carrier) (a : A.carrier) (m : M.carrier) :
    ((Composite.leftUnit M).functor.functor.flip.obj (unop n)).map
          (δₗ (M.dualOpHom.functor.flip.obj n) a m) ≫
        δₗ ((Composite.leftUnit M).functor.functor.flip.obj (unop n)) a
            ((M.dualOpHom.functor.obj m).obj n) ≫
          (a ⊴ₗ (M.dualOpHomAdj n).counit.app m) =
      (M.dualOpHomAdj n).counit.app (a ⊙ₗ m) :=
  Ostrik.ihomLeftLineatorIso_inv_ev (M.dualOpInternalHom (unop n)) a m

end TensorCat.FinBimodCat
