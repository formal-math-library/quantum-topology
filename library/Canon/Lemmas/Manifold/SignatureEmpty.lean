/-
The signature of the empty manifold.
-/
import Canon.Manifold.Signature
import Canon.Lemmas.Inertia.QuadraticForm
import Canon.Lemmas.Manifold.SignaturePointValue

/-!
# The signature of the empty manifold

* `Manifold.IsSignature.eq_zero_of_isEmpty`: a signature of a manifold without points is zero.
* `Manifold.isSignature_zero_of_isEmpty`: a manifold without points whose model has dimension
  `4k` has signature zero.
-/

open scoped Manifold
open Module AlgebraicTopology

namespace Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type u} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]
  {o : Orientation J W} {k : ℕ} {s : ℤ}

/-- Over a space without points, the relative cohomology is zero. -/
theorem subsingleton_relativeCohomology_of_isEmpty [IsEmpty W] (S : Set W) (n : ℕ) :
    Subsingleton (relativeCohomology ℝ W ℝ S n) := by
  have h1 : Subsingleton (singularCochain W ℝ n) :=
    ⟨fun φ ψ => funext fun σ =>
      (IsEmpty.false (SingularSimplex.toMap σ (stdSimplex.vertex 0))).elim⟩
  have h2 : Subsingleton (relativeCocycles ℝ W ℝ S n) :=
    ⟨fun φ ψ => Subtype.ext (Subsingleton.elim _ _)⟩
  exact Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)

/-- A signature of a manifold without points is zero. -/
theorem IsSignature.eq_zero_of_isEmpty [IsEmpty W] (h : IsSignature k o s) : s = 0 := by
  have := subsingleton_relativeCohomology_of_isEmpty (W := W) (J.boundary W) (2 * k)
  obtain ⟨z, Q, -, -, hs⟩ := isSignature_iff_exists_sigPos_sub_sigNeg.1 h
  have hQ : Q = 0 := by
    ext x
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  rw [hs, hQ, QuadraticForm.sigPos_zero, QuadraticForm.sigNeg_zero]
  simp

/-- A manifold without points whose model has dimension `4k` has signature zero. -/
theorem isSignature_zero_of_isEmpty [IsEmpty W] (hE : finrank ℝ E = 2 * k + 2 * k) :
    IsSignature k o 0 := by
  refine isSignature_iff_exists_sigPos_sub_sigNeg.2
    ⟨0, 0, ⟨hE, ?_, fun x => isEmptyElim x⟩, fun φ => ?_, ?_⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · rw [zero_apply, map_zero]
  · rw [QuadraticForm.sigPos_zero, QuadraticForm.sigNeg_zero]
    simp

end Manifold
