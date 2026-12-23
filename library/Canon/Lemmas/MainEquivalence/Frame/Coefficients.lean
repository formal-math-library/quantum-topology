import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Canon.Lemmas.ClassicalLanglands.SixOperations.ExternalFrame
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Differential frames with coefficients

For a ring `D` with a differential frame over a `k`-algebra `R` and a commutative `k`-algebra `A`
the ring `A ⊗ D` has a frame over `A ⊗ R`, with the same operators.

## Main definition

* `DifferentialFrame.withCoefficients`: the frame.
-/

noncomputable section

open MvPolynomial TensorProduct

universe u v

namespace DifferentialFrame

variable {k R D : Type*} [Field k] [CommRing R] [Algebra k R] [Ring D] [Algebra k D] {n : ℕ}
  (Φ : DifferentialFrame R D n) (hΦ : ∀ a, Φ.coeff (algebraMap k R a) = algebraMap k D a)

variable (A : Type*) [CommRing A] [Algebra k A]

/-- An additive map that satisfies the rule of Leibniz as a derivation. -/
private def ofAdditive {S : Type*} [CommRing S] (d : S →+ S)
    (h : ∀ x y, d (x * y) = x * d y + y * d x) : Derivation ℤ S S :=
  Derivation.mk' d.toIntLinearMap h

/-- **The frame with coefficients** in an algebra over the constants. -/
def withCoefficients : DifferentialFrame (A ⊗[k] R) (A ⊗[k] D) n where
  coeff := (Algebra.TensorProduct.map (AlgHom.id k A) (coeffAlgHom hΦ)).toRingHom
  der i := ofAdditive ((derLinear hΦ i).lTensor A).toAddMonoidHom (derRight hΦ i).leibniz
  op i := 1 ⊗ₜ Φ.op i
  op_commute i j := by
    simp only [commute_iff_eq, Algebra.TensorProduct.tmul_mul_tmul, (Φ.op_commute i j).eq]
  op_coeff i f := by
    induction f with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, mul_add, add_mul, hx, hy]
      abel
    | tmul a r =>
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul,
        AlgHom.coe_id, id_eq, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      exact (congrArg (a ⊗ₜ[k] ·) (Φ.op_coeff i r)).trans (tmul_add _ _ _)
  normalForm_bijective := by
    let e : A ⊗[k] MvPolynomial (Fin n) R ≃+ A ⊗[k] D :=
      (TensorProduct.congr (LinearEquiv.refl k A)
        { Φ.nf with map_smul' := nf_smul hΦ }).toAddEquiv
    convert (rTensorAlgEquiv.symm.toAddEquiv.trans e).bijective using 1
    funext p
    induction p using MvPolynomial.induction_on' with
    | monomial α x =>
      induction x with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
      | tmul a r =>
        have h : rTensorAlgEquiv.symm (monomial α (a ⊗ₜ[k] r)) = a ⊗ₜ monomial α r := by
          classical
          rw [AlgEquiv.symm_apply_eq]
          ext β
          simp [coeff_monomial, apply_ite (a ⊗ₜ[k] ·)]
        refine Eq.trans ?_ (congrArg e h).symm
        rw [normalFormHom]
        erw [AddMonoidAlgebra.liftNC_single]
        have h1 := map_monomialHom (Algebra.TensorProduct.includeRight : D →ₐ[k] A ⊗[k] D).toRingHom
          Φ.op Φ.op_commute α
        refine (congrArg _ h1.symm).trans ?_
        refine (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans ?_
        rw [mul_one]
        exact congrArg (a ⊗ₜ[k] ·) (Φ.nf_monomial α r).symm
    | add p q hp hq => rw [map_add, map_add, hp, hq]

end DifferentialFrame
