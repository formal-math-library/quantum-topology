/-
The skein module over `ℚ(A)` of a manifold with the reversed orientation.
-/
import Canon.Lemmas.Skein.MirrorSemilinear
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Reversing the orientation over `ℚ(A)`

Reversing the orientation exchanges `A` and `A⁻¹`, and `A ↦ A⁻¹` is an automorphism of the field
`ℚ(A)`.  So the skein module over `ℚ(A)` of the reversed manifold has the dimension of that of
the manifold.

## Main results

* `RatFunc.invX`: the involution `X ↦ X⁻¹` of `K(X)`.
* `Skein.SkeinModule.finiteDimensional_finrank_neg`: the dimension of the reversed manifold.
-/

open scoped Manifold ContDiff nonZeroDivisors

noncomputable section

namespace RatFunc

variable (K : Type*) [Field K]

/-- Evaluation of polynomials at `X⁻¹` in `K(X)` is injective. -/
theorem aeval_inv_X_injective :
    Function.Injective (Polynomial.aeval (X⁻¹ : RatFunc K) : Polynomial K →ₐ[K] RatFunc K) :=
  transcendental_iff_injective.1 fun h => transcendental_X (K := K) (IsAlgebraic.inv_iff.1 h)

/-- The endomorphism `X ↦ X⁻¹` of the field `K(X)`. -/
def invX : RatFunc K →+* RatFunc K :=
  liftRingHom (Polynomial.aeval (X⁻¹ : RatFunc K)).toRingHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_inv_X_injective K))

/-- `RatFunc.invX` sends a polynomial to its value at `X⁻¹`. -/
theorem invX_algebraMap (p : Polynomial K) :
    invX K (algebraMap (Polynomial K) (RatFunc K) p) = Polynomial.aeval (X⁻¹ : RatFunc K) p :=
  liftRingHom_algebraMap _ _ _

/-- `RatFunc.invX` sends `X` to `X⁻¹`. -/
@[simp] theorem invX_X : invX K X = X⁻¹ := by
  simpa using invX_algebraMap K Polynomial.X

/-- `RatFunc.invX` fixes the constants. -/
@[simp] theorem invX_C (a : K) : invX K (C a) = C a := by
  simpa [algebraMap_C, algebraMap_eq_C] using invX_algebraMap K (Polynomial.C a)

/-- `RatFunc.invX` is an involution. -/
theorem invX_comp_invX : (invX K).comp (invX K) = RingHom.id _ := by
  refine IsLocalization.ringHom_ext (Polynomial K)⁰ (Polynomial.ringHom_ext (fun a => ?_) ?_)
  · simp [algebraMap_C]
  · simp

instance : RingHomInvPair (invX K) (invX K) :=
  ⟨invX_comp_invX K, invX_comp_invX K⟩

end RatFunc

namespace Skein.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M)

/-- Over `ℚ(A)` the skein module of the reversed manifold is finite-dimensional when that of the
manifold is, and has the same dimension. -/
theorem finiteDimensional_finrank_neg
    (h : FiniteDimensional (RatFunc ℚ)
      (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) :
    FiniteDimensional (RatFunc ℚ)
        (SkeinModule (-o) (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) ∧
      Module.finrank (RatFunc ℚ)
          (SkeinModule (-o) (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
        Module.finrank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) := by
  set u := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero
  have hA : RatFunc.invX ℚ ((u⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) = (u : RatFunc ℚ) := by
    simp [u, map_inv₀]
  let e := mirrorEquiv o (A := u) (A' := u) (RatFunc.invX ℚ) hA
  refine ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective, ?_⟩
  have hr := lift_rank_eq_of_equiv_equiv (RatFunc.invX ℚ) e.toAddEquiv
    (Function.Involutive.bijective fun x =>
      DFunLike.congr_fun (RatFunc.invX_comp_invX ℚ) x) fun r m => e.map_smulₛₗ r m
  simp only [Cardinal.lift_id] at hr
  exact congrArg Cardinal.toNat hr

end Skein.SkeinModule
