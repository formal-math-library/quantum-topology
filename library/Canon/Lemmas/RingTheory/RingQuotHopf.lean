import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.Quotient

/-!
# Identifying group-like elements in a Hopf algebra

When the related pairs of a relation on a Hopf algebra consist of group-like elements, the quotient
ring by the relation is a Hopf algebra and the quotient map preserves the structure.

* `RingQuot.hopfAlgebraOfGroupLike`: the Hopf algebra structure on the quotient.
-/

noncomputable section

open TensorProduct Coalgebra

namespace RingQuot

variable {R A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A] {r : A → A → Prop}
  (hr : ∀ ⦃x y⦄, r x y → IsGroupLikeElem R x ∧ IsGroupLikeElem R y)

/-- The comultiplication of the quotient. -/
def comulOfGroupLike : RingQuot r →ₐ[R] RingQuot r ⊗[R] RingQuot r :=
  liftAlgHom R ⟨(Algebra.TensorProduct.map (mkAlgHom R r) (mkAlgHom R r)).comp (Bialgebra.comulAlgHom R A), fun x y h => by
    simp [(hr h).1.comul_eq_tmul_self, (hr h).2.comul_eq_tmul_self, mkAlgHom_rel R h]⟩

/-- The counit of the quotient. -/
def counitOfGroupLike : RingQuot r →ₐ[R] R :=
  liftAlgHom R ⟨Bialgebra.counitAlgHom R A, fun x y h => by
    simp [(hr h).1.counit_eq_one, (hr h).2.counit_eq_one]⟩

/-- The antipode of the quotient, into the opposite algebra. -/
def antipodeOfGroupLike : RingQuot r →ₐ[R] (RingQuot r)ᵐᵒᵖ :=
  liftAlgHom R ⟨(AlgHom.op (mkAlgHom R r)).comp (HopfAlgebra.antipodeAlgHomOp R A), fun x y h => by
    refine MulOpposite.unop_injective ?_
    show (mkAlgHom R r) (HopfAlgebra.antipode R x) = (mkAlgHom R r) (HopfAlgebra.antipode R y)
    refine left_inv_eq_right_inv (a := (mkAlgHom R r) x) ?_ ?_
    · rw [← map_mul, (hr h).1.antipode_mul_cancel, map_one]
    · rw [mkAlgHom_rel R h, ← map_mul, (hr h).2.mul_antipode_cancel, map_one]⟩

theorem comulOfGroupLike_mk (a : A) :
    comulOfGroupLike hr ((mkAlgHom R r) a) = Algebra.TensorProduct.map (mkAlgHom R r) (mkAlgHom R r) (comul a) :=
  liftAlgHom_mkAlgHom_apply R _ _ a

theorem counitOfGroupLike_mk (a : A) : counitOfGroupLike hr ((mkAlgHom R r) a) = counit a :=
  liftAlgHom_mkAlgHom_apply R _ _ a

theorem comulOfGroupLike_comp_mk :
    (comulOfGroupLike hr).comp (mkAlgHom R r) =
      (Algebra.TensorProduct.map (mkAlgHom R r) (mkAlgHom R r)).comp (Bialgebra.comulAlgHom R A) :=
  AlgHom.ext (comulOfGroupLike_mk hr)

theorem counitOfGroupLike_comp_mk :
    (counitOfGroupLike hr).comp (mkAlgHom R r) = Bialgebra.counitAlgHom R A :=
  AlgHom.ext (counitOfGroupLike_mk hr)

/-- The bialgebra structure on the quotient of a Hopf algebra by relations between group-like
elements. -/
@[reducible]
def bialgebraOfGroupLike : Bialgebra R (RingQuot r) :=
  Bialgebra.ofAlgHom (comulOfGroupLike hr) (counitOfGroupLike hr)
    (ringQuot_ext' R _ _ (AlgHom.ext fun a => by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, comulOfGroupLike_mk]
      have h := congrArg (Algebra.TensorProduct.map (mkAlgHom R r) (Algebra.TensorProduct.map (mkAlgHom R r) (mkAlgHom R r)))
        (coassoc_apply (R := R) a)
      refine Eq.trans ?_ (h.trans ?_)
      · induction comul (R := R) a using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp [hu, hv]
        | tmul u v =>
          simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, comulOfGroupLike_mk,
            LinearMap.rTensor_tmul]
          induction comul (R := R) u using TensorProduct.induction_on with
          | zero => simp
          | add s t hs ht => simp [TensorProduct.add_tmul, hs, ht]
          | tmul s t => simp
      · induction comul (R := R) a using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp [hu, hv]
        | tmul u v => simp [comulOfGroupLike_mk]))
    (ringQuot_ext' R _ _ (AlgHom.ext fun a => by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, comulOfGroupLike_mk]
      have h := congrArg (Algebra.TensorProduct.map (AlgHom.id R R) (mkAlgHom R r))
        (rTensor_counit_comul (R := R) a)
      refine Eq.trans ?_ (h.trans ?_)
      · induction comul (R := R) a using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp [hu, hv]
        | tmul u v => simp [counitOfGroupLike_mk]
      · simp))
    (ringQuot_ext' R _ _ (AlgHom.ext fun a => by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, comulOfGroupLike_mk]
      have h := congrArg (Algebra.TensorProduct.map (mkAlgHom R r) (AlgHom.id R R))
        (lTensor_counit_comul (R := R) a)
      refine Eq.trans ?_ (h.trans ?_)
      · induction comul (R := R) a using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp [hu, hv]
        | tmul u v => simp [counitOfGroupLike_mk]
      · simp))

/-- The Hopf algebra structure on the quotient of a Hopf algebra by relations between group-like
elements: comultiplication, counit and antipode are induced by those of `A`. -/
@[reducible]
def hopfAlgebraOfGroupLike : HopfAlgebra R (RingQuot r) :=
  letI := bialgebraOfGroupLike hr
  letI : HopfAlgebraStruct R (RingQuot r) :=
    { antipode := (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ
        (antipodeOfGroupLike hr).toLinearMap }
  HopfAlgebra.ofSurjective
    (BialgHom.ofAlgHom (mkAlgHom R r) (counitOfGroupLike_comp_mk hr) (comulOfGroupLike_comp_mk hr).symm)
    (mkAlgHom_surjective R r)
    (LinearMap.ext fun a => congrArg MulOpposite.unop (liftAlgHom_mkAlgHom_apply R _ _ a))

/-- The antipode of the quotient on the image of an element. -/
theorem antipodeOfGroupLike_mk (a : A) :
    letI := hopfAlgebraOfGroupLike hr
    HopfAlgebra.antipode R ((mkAlgHom R r) a) = (mkAlgHom R r) (HopfAlgebra.antipode R a) :=
  congrArg MulOpposite.unop (liftAlgHom_mkAlgHom_apply R _ _ a)

end RingQuot
