import Canon.ClassicalLanglands.DModule.OrderFiltration

/-!
# The ring of differential operators over its semiring

The operators on an open form a subalgebra, whose semiring and ring structures are found by
different paths. This file gives the ring structure whose semiring is literally that of the
subalgebra, so that statements about rings apply to modules over the operators as they stand.

## Main definitions

* `ClassicalLanglands.opRing`: the ring of operators.
* `ClassicalLanglands.opModule`: a module over the ring of operators, over the same semiring.
-/

universe u v

open AlgebraicGeometry CategoryTheory DerivedGeometry

noncomputable section

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

/-- A ring structure with a given semiring structure, to which that of the ring is equal. -/
@[reducible] def ringOfSemiring {D : Type*} (s : Semiring D) (r : Ring D) (h : r.toSemiring = s) :
    Ring D where
  toSemiring := s
  neg := r.neg
  sub := r.sub
  zsmul := r.zsmul
  intCast := r.intCast
  sub_eq_add_neg := by subst h; exact r.sub_eq_add_neg
  zsmul_zero' := by subst h; exact r.zsmul_zero'
  zsmul_succ' := by subst h; exact r.zsmul_succ'
  zsmul_neg' := by subst h; exact r.zsmul_neg'
  neg_add_cancel := by subst h; exact r.neg_add_cancel
  intCast_ofNat := by subst h; exact r.intCast_ofNat
  intCast_negSucc := by subst h; exact r.intCast_negSucc

attribute [local instance] sectionsAlgebra

/-- A module over the ring of a subalgebra, as a module over the semiring of the subalgebra. -/
@[reducible] def subalgebraModule {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (D : Subalgebra K A) (N : ModuleCat.{v} D) : Module D N :=
  N.isModule

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (U : X.left.Opens)

/-- The semiring of the ring of operators is that of the subalgebra. -/
theorem operatorsRing_toSemiring :
    (operatorsRing X U).toSemiring =
      @Subalgebra.toSemiring _ _ _ _ _ (differentialOperatorsOn X U) := rfl

/-- The ring of operators on an open, over the semiring of the subalgebra. -/
@[reducible] def opRing : Ring (differentialOperatorsOn X U) :=
  ringOfSemiring _ (operatorsRing X U) (operatorsRing_toSemiring X U)

variable {X U} in
/-- A module over the ring of operators, as a module over the semiring of the subalgebra. -/
@[reducible] def opModule
    (N : @ModuleCat.{v} (differentialOperatorsOn X U) (operatorsRing X U)) :
    Module (differentialOperatorsOn X U) N :=
  subalgebraModule (differentialOperatorsOn X U) N

end SatakePackage.ClassicalLanglands
