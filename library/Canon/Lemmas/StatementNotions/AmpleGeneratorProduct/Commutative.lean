import Canon.RingTheory.HopfAlgebra.PointDerivation
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Commutative factors of affine groups

A commutative affine group has an abelian Lie algebra, so it is not simple, and neither is a
factor of a commutative group.

## Main results

* `StatementNotions.isCocomm_of_forall_comm`
* `StatementNotions.not_isSimple_pointDerivation`
* `StatementNotions.not_isIso_toUnit_multiplicativeGroup`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open TensorProduct WithConv

namespace StatementNotions

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- A Hopf algebra is cocommutative if its points in every algebra commute. -/
theorem isCocomm_of_forall_comm (h : ∀ (T : Type u) [CommRing T] [Algebra k T]
    (x y : WithConv (A →ₐ[k] T)), x * y = y * x) : Coalgebra.IsCocomm k A where
  comm_comp_comul := by
    have h' := h (A ⊗[k] A) (toConv Algebra.TensorProduct.includeLeft)
      (toConv Algebra.TensorProduct.includeRight)
    refine LinearMap.ext fun a => ?_
    have ha := (AlgHom.convMul_apply _ _ a).symm.trans
      ((congrArg (fun f => f.ofConv a) h').trans (AlgHom.convMul_apply _ _ a))
    have h₁ : Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
        Algebra.TensorProduct.includeRight (fun _ _ => .all _ _) = AlgHom.id k _ := by
      ext <;> simp
    have h₂ : Algebra.TensorProduct.lift (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)
        Algebra.TensorProduct.includeLeft (fun _ _ => .all _ _) =
          (Algebra.TensorProduct.comm k A A).toAlgHom := by
      ext <;> simp
    exact (congrArg (· (Coalgebra.comul a)) h₂).symm.trans
      (ha.symm.trans (congrArg (· (Coalgebra.comul a)) h₁))

/-- The Lie algebra of a commutative affine group is not simple. -/
theorem not_isSimple_pointDerivation [Coalgebra.IsCocomm k A] :
    ¬ LieAlgebra.IsSimple k (HopfAlgebra.PointDerivation k A) := fun h =>
  h.non_abelian ⟨fun D D' => HopfAlgebra.PointDerivation.ext fun a => by
    rw [HopfAlgebra.PointDerivation.toForm_lie, mul_comm, sub_self, map_zero,
      LinearMap.zero_apply]⟩

/-- A factor of a commutative group has commuting points. -/
theorem isCocomm_of_retract {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsCommMonObj G]
    (p : G ⟶ (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))) [IsMonHom p]
    (s : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)) ⟶ G) (h : s ≫ p = 𝟙 _) :
    Coalgebra.IsCocomm k A := by
  refine isCocomm_of_forall_comm fun T _ _ x y => Spec.mapMulEquiv.injective ?_
  rw [map_mul, map_mul]
  have key : ∀ z : (Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of k)) ⟶ _,
      z = IsMonHom.monoidHom p _ (z ≫ s) := fun z => by simp [h]
  rw [key (Spec.mapMulEquiv x), key (Spec.mapMulEquiv y), ← map_mul, ← map_mul, mul_comm]

variable (k) in
open LaurentPolynomial in
/-- The multiplicative group is not trivial. -/
theorem not_isIso_toUnit_multiplicativeGroup : ¬ IsIso (toUnit
    ((Spec (CommRingCat.of k[T;T⁻¹])).asOver (Spec (CommRingCat.of k)))) := fun _ => by
  have h : WithConv.toConv (AlgHom.id k k[T;T⁻¹]) = 1 := Spec.mapMulEquiv.injective
    ((cancel_mono (toUnit _)).1 (toUnit_unique (_ ≫ _) (_ ≫ _)))
  have hT : (T 1 : k[T;T⁻¹]) = T 0 := by simpa using congrArg (fun f => f.ofConv (T 1)) h
  have hd := congrArg degree hT
  rw [degree_T, degree_T] at hd
  exact absurd hd (by decide)

end StatementNotions
