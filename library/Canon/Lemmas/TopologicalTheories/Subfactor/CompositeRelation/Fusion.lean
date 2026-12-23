/-
The fusion rule of a fusion category with its two Frobenius reciprocities.
-/
import Canon.Lemmas.Center.ForgetMultiplicity
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.HomSymm
import Canon.Lemmas.TensorCat.RankBound

/-!
# Frobenius reciprocity without a braiding, and centrality of the rows of the centre

In a fusion category, not necessarily braided, the fusion multiplicities of simple objects
satisfy `N x y z = N z y* x` and `N x y z = N x* z y`; and the multiplicities of the simple
objects in an object that carries a half-braiding are central in the fusion ring.

## Main results

* `FarTopology.Subfactor.fusionCoeff_frobenius_right`,
  `FarTopology.Subfactor.fusionCoeff_frobenius_left`.
* `FarTopology.Subfactor.sum_forgetMult_mul_fusionCoeff_comm`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat

universe w v u

namespace FarTopology.Subfactor

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- Frobenius reciprocity on the right: `N x y z = N z y* x`. -/
theorem fusionCoeff_frobenius_right (x y z : SimpleClass C) :
    fusionCoeff k x.out y.out z.out = fusionCoeff k z.out (SimpleClass.dual k y).out x.out := by
  obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k (SimpleClass.dual k y)
  rw [SimpleClass.dual_involutive k y] at p
  exact finrank_hom_tensor_eq_finrank_hom_tensor_dual k x.out y.out (SimpleClass.dual k y).out
    z.out

omit [IsAlgClosed k] in
/-- Frobenius reciprocity on the left: `N x y z = N x* z y`. -/
theorem fusionCoeff_frobenius_left (x y z : SimpleClass C) :
    fusionCoeff k x.out y.out z.out = fusionCoeff k (SimpleClass.dual k x).out z.out y.out := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k x
  unfold fusionCoeff
  rw [finrank_hom_comm_of_isSemisimple (k := k) y.out ((SimpleClass.dual k x).out ⊗ z.out)]
  exact (CategoryTheory.Semisimple.tensorLeftHomLinearEquiv (k := k) z.out x.out
    (SimpleClass.dual k x).out y.out).finrank_eq.symm

variable [MonoidalPreadditive C]

/-- The multiplicities of the simple objects in the underlying object of a simple object of the
Drinfeld centre are central for the fusion rule. -/
theorem sum_forgetMult_mul_fusionCoeff_comm [Fintype (SimpleClass C)]
    (z : SimpleClass (DrinfeldCenter C)) (y w : SimpleClass C) :
    ∑ x, CenterInduction.forgetMult k z x * fusionCoeff k x.out y.out w.out =
      ∑ x, CenterInduction.forgetMult k z x * fusionCoeff k y.out x.out w.out := by
  have h := isSplitSemisimple_out k (C := C) inferInstance
  have h0 := fun i : SimpleClass C => SimpleClass.id_out_ne_zero i
  unfold CenterInduction.forgetMult fusionCoeff
  rw [← CenterInduction.finrank_hom_tensor_decomp_left h h0 _ y.out w,
    ← CenterInduction.finrank_hom_tensor_decomp_right h h0 y.out _ w]
  exact (Linear.homCongr k (Iso.refl w.out) (z.out.2.β y.out)).finrank_eq

end FarTopology.Subfactor
