/-
The differential of the residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.CriticalSection
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.FieldDifferential

/-!
# The differential of the residual fields

The de Rham differential of the forms of a space of residual fields, as a differential on the graded
space of residual fields.  Together with the odd symplectic form it gives the residual action, so
that it is adjoint to itself up to sign, and smaller spaces of residual fields are retracts of it.

## Main results

* `QuantisationTheory.BVBFV.relativeExtDeriv_residualPart`: the differential is de Rham's.
* `QuantisationTheory.BVBFV.residualForm_fieldDifferential`: the form and the action.
* `QuantisationTheory.BVBFV.zeroSection_fieldDifferential`,
  `QuantisationTheory.BVBFV.fibration_fieldDifferential`: reductions are chain maps.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P} {ι : Type} [Fintype ι]

/-- The differential squares to zero. -/
theorem fieldDifferential_comp_self (g : ℤ) (v : residualPart W ι g) :
    fieldDifferential W ι (g - 1) (fieldDifferential W ι g v) = 0 :=
  Subtype.ext <| (Matrix.vecMul_vecMul v.1 (differentialMatrix W ι) (differentialMatrix W ι)).trans
    (by rw [differentialMatrix_mul_self, Matrix.vecMul_zero]; rfl)

/-- **The differential of the residual fields is de Rham's**: the forms of the differential of `v`
are the exterior derivatives of the forms of `v`, up to sign. -/
theorem relativeExtDeriv_residualPart (q : ℕ) (i : ι) :
    (∀ v : residualPart W ι (1 - q),
      Manifold.relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q
          (formA W q fun r => v.1 (true, i, r)) =
        (((1 - q : ℤ).negOnePow : ℤ) : ℝ) •
          (formA W (q + 1) fun r => (fieldDifferential W ι _ v).1 (true, i, r)).1) ∧
      ∀ v : residualPart W ι (n - 1 - q),
        Manifold.relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q
            (formB W q fun r => v.1 (false, i, r)) =
          (((n - 1 - q : ℤ).negOnePow : ℤ) : ℝ) •
            (formB W (q + 1) fun r => (fieldDifferential W ι _ v).1 (false, i, r)).1 := by
  have hs : ∀ (g : ℤ) (f : W.Res → ℝ), (fun r => ((g.negOnePow : ℤ) : ℝ) * f r) =
      ((g.negOnePow : ℤ) : ℝ) • f := fun _ _ => rfl
  have hg : ∀ g : ℤ, ((g.negOnePow : ℤ) : ℝ) * ((g.negOnePow : ℤ) : ℝ) = 1 := fun g => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  refine ⟨fun v => ?_, fun v => ?_⟩
  · rw [extDeriv_formA W q _ fun r hr => v.2 _ fun e => hr (by simp [coordinateDegree] at e; omega)]
    simp only [fieldDifferential_apply, if_true]
    rw [hs, map_smul, Submodule.coe_smul, smul_smul, hg, one_smul]
  · rw [extDeriv_formB W q fun r hr => v.2 _ fun e => hr (by simp [coordinateDegree] at e; omega)]
    simp only [fieldDifferential_apply, Bool.false_eq_true, if_false]
    rw [hs, map_smul, Submodule.coe_smul, smul_smul, hg, one_smul]

/-- The odd symplectic form of the differential of a residual field with another one is the residual
action, up to sign. -/
theorem residualForm_fieldDifferential {g h : ℤ} (v : residualPart W ι g)
    (w : residualPart W ι h) :
    residualForm W ι (g - 1) h (fieldDifferential W ι g v) w =
      (-1) ^ (n + 1) * ((g.negOnePow : ℤ) : ℝ) * actionValue W v.1 w.1 := by
  have hP : ∀ v w : Bool × ι × W.Res → ℝ,
      coordinatePairing n W.deg v w = v ⬝ᵥ pairingMatrix n W.deg *ᵥ w := fun v w => by
    rw [← pairingMatrix_apply_pairing]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  have hv : v.1 ᵥ* parityMatrix W ι = ((g.negOnePow : ℤ) : ℝ) • v.1 := funext fun y => by
    rw [parityMatrix, Matrix.vecMul_diagonal, Pi.smul_apply, smul_eq_mul, mul_comm]
    by_cases hy : coordinateDegree W.deg y = g
    · rw [hy]
    · rw [v.2 y hy, mul_zero, mul_zero]
  have hD : differentialMatrix W ι * pairingMatrix n W.deg =
      (-1 : ℝ) ^ (n + 1) • (parityMatrix W ι * actionMatrix W ι) := by
    rw [differentialMatrix, Matrix.smul_mul, Matrix.mul_assoc (parityMatrix W ι * _),
      pairingMatrix_mul_self, Matrix.mul_one]
  refine (hP _ _).trans ?_
  refine (Matrix.dotProduct_mulVec (v.1 ᵥ* differentialMatrix W ι) _ _).trans ?_
  rw [Matrix.vecMul_vecMul, hD, ← Matrix.dotProduct_mulVec, Matrix.smul_mulVec, dotProduct_smul,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hv, smul_dotProduct,
    ← actionValue_eq_dotProduct, smul_eq_mul, smul_eq_mul, mul_assoc]
  rfl

/-- The differential is adjoint to itself up to sign. -/
theorem residualForm_fieldDifferential_right {g h : ℤ} (v : residualPart W ι g)
    (w : residualPart W ι h) :
    residualForm W ι g (h - 1) v (fieldDifferential W ι h w) =
      ((g.negOnePow : ℤ) : ℝ) *
        residualForm W ι (g - 1) h (fieldDifferential W ι g v) w := by
  rw [isOddSymplectic_residualForm.2.2.2.1, residualForm_fieldDifferential,
    residualForm_fieldDifferential]
  by_cases hgh : h + g = 0
  · obtain rfl : h = -g := by omega
    rw [actionValue_symm W _ _ w.2 v.2, koszulSign, neg_mul, Int.negOnePow_neg,
      Int.negOnePow_neg, Int.negOnePow_mul_self]
    ring
  · rw [actionValue_eq_zero W _ _ w.2 v.2 hgh,
      actionValue_eq_zero W _ _ v.2 w.2 fun e => hgh (by omega)]
    ring

variable {M : Bool → W'.Res → W.Res → ℝ} (hM : IsResidualReduction W W' M)
include hM

/-- The zero section of a smaller space of residual fields is a map of complexes. -/
theorem zeroSection_fieldDifferential (g : ℤ) (x : residualPart W' ι g) :
    fieldDifferential W ι g (zeroSection hM.1 g x) =
      zeroSection hM.1 (g - 1) (fieldDifferential W' ι g x) := by
  refine Subtype.ext ((Matrix.vecMul_vecMul x.1 (reductionMatrix W W' ι M) _).trans ?_)
  rw [componentMatrix_mul_differentialMatrix hM]
  exact (Matrix.vecMul_vecMul x.1 _ _).symm

/-- The fibration over a smaller space of residual fields is a map of complexes. -/
theorem fibration_fieldDifferential (g : ℤ) (v : residualPart W ι g) :
    fibration hM.1 (g - 1) (fieldDifferential W ι g v) =
      fieldDifferential W' ι g (fibration hM.1 g v) := by
  refine sub_eq_zero.1 (isOddSymplectic_residualForm.2.2.2.2 (g - 1) _ fun h x => ?_)
  have e : residualForm W' ι h (g - 1) x (fibration hM.1 _ (fieldDifferential W ι g v)) =
      residualForm W' ι h (g - 1) x (fieldDifferential W' ι g (fibration hM.1 g v)) := by
    refine (residualForm_zeroSection hM.1 x _).symm.trans
      ((residualForm_fieldDifferential_right (zeroSection hM.1 h x) v).trans
        (Eq.trans ?_ (residualForm_fieldDifferential_right x _).symm))
    rw [zeroSection_fieldDifferential hM h x]
    exact congrArg _ (residualForm_zeroSection hM.1 _ v)
  refine (isOddSymplectic_residualForm.2.2.2.1 _ _ _ _).trans ?_
  exact (map_sub _ _ _).trans (sub_eq_zero.2 e)

end QuantisationTheory.BVBFV
