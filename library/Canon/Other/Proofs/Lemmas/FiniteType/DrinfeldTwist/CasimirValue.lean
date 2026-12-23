import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.DrinfeldValue
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.HighestCharacter
import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.InvariantForm
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.RMatrix

/-!
# The Casimir tensor of an invariant form at pairs of highest weights

The Casimir tensor of an invariant symmetric non-degenerate form is symmetric and invariant. On
Serre's algebra such a form takes invertible values on the pairs `(e i, f i)`; with these as
`1 / d i`, the Casimir tensor takes at the highest weights `a`, `b` the value `∑ C i j a i b j`,
for `C` inverse to the Gram matrix of the coroots, and `exp (ℏt/2)` the exponential of half of it.

## Main statements

* `Canon.FiniteType.IsCasimirTensor.isQuasitriangularTensor`
* `Canon.FiniteType.HighestPair.isUnit_form_genE_genF`
* `Canon.FiniteType.HighestPair.value_coeff_halfExp`: the values of `exp (ℏt/2)`.
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType

universe u

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The Casimir tensor of an invariant symmetric form with injective adjoint is a symmetric
invariant tensor. -/
theorem IsCasimirTensor.isQuasitriangularTensor {B : g →ₗ[k] g →ₗ[k] k}
    (hs : ∀ x y, B x y = B y x) (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hnd : Function.Injective B) {t : g ⊗[k] g} (ht : IsCasimirTensor B t) :
    IsQuasitriangularTensor t where
  symm := by
    refine IsCasimirTensor.unique hs (fun y ↦ hnd (LinearMap.ext fun z ↦ ?_)) ht
    have key : ∀ u : g ⊗[k] g,
        B (TensorProduct.rid k g (LinearMap.lTensor g (B.flip y) (TensorProduct.comm k g g u))) z =
          B (TensorProduct.rid k g (LinearMap.lTensor g (B.flip z) u)) y := fun u ↦ by
      induction u with
      | zero => simp
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
      | tmul p q => simp [mul_comm]
    rw [key, ht z, hs]
  invariant x := by
    suffices h : IsCasimirTensor B (t + ⁅x, t⁆) from
      add_eq_left.1 (IsCasimirTensor.unique hs h ht)
    intro y
    have key : ∀ u : g ⊗[k] g, TensorProduct.rid k g (LinearMap.lTensor g (B.flip y) ⁅x, u⁆) =
        ⁅x, TensorProduct.rid k g (LinearMap.lTensor g (B.flip y) u)⁆ -
          TensorProduct.rid k g (LinearMap.lTensor g (B.flip ⁅x, y⁆) u) := fun u ↦ by
      induction u with
      | zero => simp
      | add p q hp hq =>
        simp only [lie_add, map_add, hp, hq]
        abel
      | tmul p q =>
        have e : B ⁅x, q⁆ y = -B q ⁅x, y⁆ := by
          rw [← lie_skew x q, map_neg, LinearMap.neg_apply, hinv]
        simp [TensorProduct.LieModule.lie_tmul_right, e, lie_smul, sub_eq_add_neg]
    rw [map_add, map_add, key, ht y, ht ⁅x, y⁆, sub_self, add_zero]

end Canon.FiniteType

namespace Canon.FiniteType.HighestPair

open EnvelopingPower Canon.SerreAlgebra

universe u

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {k : Type u} [CommRing k] [Algebra ℚ k]
  (hD : D.IsFiniteType) {B : D.lieAlgebra k →ₗ[k] D.lieAlgebra k →ₗ[k] k}
  (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)

include hD hinv

/-- An invariant form at `h j` is a multiple of the value at a weight. -/
theorem form_genH_eq (j : I) (y : D.lieAlgebra k) :
    B (genH k (Matrix.of D.a) j) y = B (genE k (Matrix.of D.a) j) (genF k (Matrix.of D.a) j) *
      weightValue D k (fun l ↦ (D.a l j : k)) y := by
  have hs := isSerreFamily_gen (k := k) (A := Matrix.of D.a)
  refine DFunLike.congr_fun (ext_of_genH D k (φ := B (genH k (Matrix.of D.a) j))
    (ψ := B (genE k (Matrix.of D.a) j) (genF k (Matrix.of D.a) j) •
      weightValue D k fun l ↦ (D.a l j : k)) hD (fun x hx ↦ ?_) (fun x hx ↦ ?_) fun l ↦ ?_) y
  · obtain ⟨c, hc, i, hi⟩ := hx
    have e := congrArg (B (genH k (Matrix.of D.a) j)) (hc i)
    rw [← hinv, hs.lie_H_H, map_zero, LinearMap.zero_apply, map_smul, smul_eq_mul] at e
    exact (hi.mul_right_eq_zero).1 e.symm
  · simp [weightValue_eq_zero D k _ hx]
  · rw [LinearMap.smul_apply, weightValue_genH, smul_eq_mul]
    conv_lhs => arg 1; arg 2; rw [← hs.lie_E_F_self j]
    rw [hinv, ← lie_skew, hs.lie_H_F, neg_neg, ← Int.cast_smul_eq_zsmul k, map_smul,
      Matrix.of_apply, smul_eq_mul, mul_comm]

/-- A non-degenerate invariant symmetric form is invertible on each pair `(e i, f i)`. -/
theorem isUnit_form_genE_genF (hs : ∀ x y, B x y = B y x) (hnd : Function.Surjective B) (i : I) :
    IsUnit (B (genE k (Matrix.of D.a) i) (genF k (Matrix.of D.a) i)) := by
  obtain ⟨z, hz⟩ := hnd (weightValue D k (Pi.single i 1))
  have e := LinearMap.congr_fun hz (genH k (Matrix.of D.a) i)
  rw [hs, form_genH_eq hD hinv, weightValue_genH, Pi.single_eq_same] at e
  exact IsUnit.of_mul_eq_one _ e

variable [Fintype I] {d : I → kˣ}
  (hd : ∀ i, (d i : k) * B (genE k (Matrix.of D.a) i) (genF k (Matrix.of D.a) i) = 1)
  {C : Matrix I I k} (hC : FormalQuantumGroup.gramMatrix D.a d * C = 1)
  {t : D.lieAlgebra k ⊗[k] D.lieAlgebra k} (ht : IsCasimirTensor B t)

include hd hC ht

/-- The Casimir tensor at a pair of highest weights. -/
theorem value_placeTwo_casimir (a b : I → k) :
    value D k a b (placeTwo 0 1 t) = ∑ i, ∑ j, C i j * (a i * b j) := by
  set c : I → k := C.mulVec b
  have hu : ∀ i, B (genE k (Matrix.of D.a) i) (genF k (Matrix.of D.a) i) = ((d i)⁻¹ : kˣ) :=
    fun i ↦ ((d i).inv_eq_of_mul_eq_one_right (hd i)).symm
  have hb : weightValue D k b = ∑ j, c j • B.flip (genH k (Matrix.of D.a) j) := by
    refine ext_of_genH D k hD (fun x hx ↦ weightValue_eq_zero D k b hx) (fun x hx ↦ ?_) fun l ↦ ?_
    · have h0 : ∀ j, B x (genH k (Matrix.of D.a) j) = 0 := fun j ↦ by
        obtain ⟨c', hc, i, hi⟩ := hx
        have e := congrArg (fun z ↦ B z (genH k (Matrix.of D.a) j)) (hc i)
        rw [← lie_skew, map_neg, LinearMap.neg_apply, hinv,
          (isSerreFamily_gen (k := k) (A := Matrix.of D.a)).lie_H_H, map_zero, neg_zero, map_smul,
          LinearMap.smul_apply, smul_eq_mul] at e
        exact (hi.mul_right_eq_zero).1 e.symm
      simp [h0]
    · simp only [weightValue_genH, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.flip_apply,
        form_genH_eq hD hinv, hu, smul_eq_mul]
      calc b l = ((FormalQuantumGroup.gramMatrix D.a d * C).mulVec b) l := by
            rw [hC, Matrix.one_mulVec]
        _ = _ := by
          rw [← Matrix.mulVec_mulVec]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [FormalQuantumGroup.gramMatrix, c, mul_comm]
  rw [value_placeTwo]
  have key : ∀ (φ : D.lieAlgebra k →ₗ[k] k) (y : D.lieAlgebra k),
      LinearMap.mul' k k (TensorProduct.map φ (B.flip y) t) = φ y := fun φ y ↦ by
    conv_rhs => rw [← ht y]
    generalize t = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [mul_comm]
    | add p q hp hq => simp only [map_add, hp, hq]
  rw [hb, show ∀ φ : D.lieAlgebra k →ₗ[k] k,
      TensorProduct.map φ (∑ j, c j • B.flip (genH k (Matrix.of D.a) j)) t =
        ∑ j, c j • TensorProduct.map φ (B.flip (genH k (Matrix.of D.a) j)) t from fun φ ↦ by
      generalize t = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp [TensorProduct.tmul_sum, ← TensorProduct.tmul_smul]
      | add p q hp hq => simp only [map_add, hp, hq, smul_add, Finset.sum_add_distrib]]
  simp only [map_sum, map_smul, key, weightValue_genH, smul_eq_mul, c, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The values of `exp (ℏt/2)` at a pair of highest weights. -/
theorem value_coeff_halfExp (hB : ∀ x y, B x y = B y x) (hnd : Function.Injective B) (N : ℕ)
    (a b : I → k) :
    value D k a b (PowerSeries.coeff N (halfExp t)) =
      algebraMap ℚ k ((N.factorial : ℚ)⁻¹) *
        (algebraMap ℚ k (1 / 2) * ∑ i, ∑ j, C i j * (a i * b j)) ^ N := by
  have hq := ht.isQuasitriangularTensor hB hinv hnd
  have hw : placeTwo (k := k) (0 : Fin 2) 1 t ∈ weightZero D k :=
    (character D k hD).invariant_mem _ (isInvariant_placeTwo_zero_one hq)
  have hp : value D k a b (placeTwo 0 1 t ^ N) = (∑ i, ∑ j, C i j * (a i * b j)) ^ N := by
    induction N with
    | zero => rw [pow_zero, pow_zero, value_one]
    | succ N ih =>
      rw [pow_succ', value_mul a b hD hw, ih, value_placeTwo_casimir hD hinv hd hC ht, pow_succ']
  rw [halfExp, PowerSeries.coeff_mk, map_smul, hp, smul_eq_mul, mul_pow, ← map_pow, ← mul_assoc,
    ← map_mul]
  congr 2
  ring

end Canon.FiniteType.HighestPair

end
