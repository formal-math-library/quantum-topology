/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.TensorSplitActions
import Canon.OblomkovRozansky.Convolution

/-!
# The columns of the kernel of a convolution

The kernel `π₁₂* X ⊗ π₂₃* Y` of a convolution has trivial `G`, the product of the actions and the
product of the pulled back columns. A semilinear operator on the forms on an invariant subset is
determined by its columns, so the operators at the ends of two chains of stages are compared by
comparing columns.

## Main results

* `OblomkovRozansky.totalColumn_convolutionKernel`,
  `OblomkovRozansky.generatorAction_convolutionKernel`.
* `MatrixFactorization.BorelSpace.ext_locusColumn`.
-/

noncomputable section

open TensorProduct MatrixFactorization

namespace MatrixFactorization.BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {Z : SubMulAction (EquivGroup G n ℓ) S.Point} {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Semilinear operators with the same columns are equal. -/
theorem ext_locusColumn {D D' : Module.End ℂ (S.LocusForms Z W)}
    (hD : ∀ (ω : S.InvariantForms) x, D (ω • x) = S.invariantCe ω • x + ScalarForms.parity ω • D x)
    (hD' : ∀ (ω : S.InvariantForms) x,
      D' (ω • x) = S.invariantCe ω • x + ScalarForms.parity ω • D' x)
    (h : locusColumn D = locusColumn D') : D = D' := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z W).mkQ_surjective y
  induction x with
  | zero => simp
  | tmul ω w =>
    rw [show ω ⊗ₜ[ℂ] w = ω • ((1 : S.InvariantForms) ⊗ₜ[ℂ] w) by
      rw [smul_tmul', smul_eq_mul, mul_one], map_smul, hD, hD']
    congr 2
    refine ext_locusEval fun T z => ?_
    exact congrFun (congrFun (LinearMap.congr_fun h w) T) z
  | add a b ha hb => simp only [map_add, ha, hb]

end MatrixFactorization.BorelSpace

namespace OblomkovRozansky

open EquivariantFactorization

variable {n : ℕ} {X Y : MixedFactorization (configurationSpace n 2) (potential n)}
  (hX : X.LeftTrivial) (hY : Y.LeftTrivial)

include hX hY in
/-- The kernel of a convolution of factorisations with trivial `G` has trivial `G`. -/
theorem leftTrivial_convolutionKernel : (convolutionKernel X Y).LeftTrivial :=
  (hX.pullbackObj (proj12 n)).tensorObj (hY.pullbackObj (proj23 n))

/-- The torus and the parity on the kernel act factor by factor. -/
theorem generatorAction_convolutionKernel (x : ScaledTorus n 3 × ℤˣ) :
    (convolutionKernel X Y).generatorAction x =
      TensorProduct.map (((proj12 n).pullbackObj X).generatorAction x)
        (((proj23 n).pullbackObj Y).generatorAction x) :=
  generatorAction_tensorObj _ _ x

/-- The parity is the action of `-1`. -/
theorem generatorAction_neg_one {ℓ : ℕ} {F : (configurationSpace n ℓ).Point → ℂ}
    (Z : MixedFactorization (configurationSpace n ℓ) F) :
    Z.generatorAction (1, -1) = Z.sign := by
  rw [generatorAction, signedAction_neg_one, map_one, one_mul]

/-- The columns of the kernel are the product of the pulled back columns. -/
theorem totalColumn_convolutionKernel :
    totalColumn (convolutionKernel X Y) (leftTrivial_convolutionKernel hX hY) =
      tensorColumn X.sign (totalColumn ((proj12 n).pullbackObj X) (hX.pullbackObj (proj12 n)))
        (totalColumn ((proj23 n).pullbackObj Y) (hY.pullbackObj (proj23 n))) :=
  LinearMap.ext fun v => (totalColumn_ofPotentialEqObj
    (tensorObj ((proj12 n).pullbackObj X) ((proj23 n).pullbackObj Y)) (potential_proj_add n)
    _ v).trans (LinearMap.congr_fun
      (totalColumn_tensorObj (hX.pullbackObj (proj12 n)) (hY.pullbackObj (proj23 n))) v)

end OblomkovRozansky
