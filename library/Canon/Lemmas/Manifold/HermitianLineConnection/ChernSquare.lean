/-
The square of the first Chern class is one number.
-/
import Canon.Lemmas.Manifold.HermitianLineConnection.Curvature
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise
import Canon.Manifold.ChernSquare

/-!
# Existence and uniqueness of the Chern-Weil square

A line bundle with connection on a closed oriented four-manifold has exactly one curvature form,
so exactly one number is its `c₁²`.

## Main result

* `Manifold.HermitianLineConnection.existsUnique_isChernSquare`.
* `Manifold.HermitianLineConnection.isChernSquare_iff_exists_hasCurvature`: the square is
  `∫ w ∧ w` for the form `w` with `B.HasCurvature w`.
-/

open scoped Manifold ContDiff

namespace Manifold.HermitianLineConnection

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]

/-- The integral of the square of a two-form is homogeneous of degree two. -/
private theorem integral_wedgeForms_smul (o : Orientation (𝓡 4) M) (c : ℝ)
    (w : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    integral (𝓡 4) o (wedgeForms (c • w) (c • w)) =
      c * c * integral (𝓡 4) o (wedgeForms w w) := by
  have h : 2 + 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
  have key (a : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ) :
      wedgeAt (c • a) (c • a) = (c * c) • wedgeAt a a := by
    rw [WedgeAlgebra.wedgeAt_smul_left, WedgeAlgebra.wedgeAt_smul_right, smul_smul]
  have e : wedgeForms (c • w) (c • w) = fun x => (c * c) • wedgeForms w w x :=
    funext fun x => key (w x)
  rw [e, integral, integral, dif_pos h, dif_pos h]
  exact chartSum_smul (𝓡 4) o (c * c) _ h _ _ _ _

/-- In terms of the form `w`, which is `i/2π` times the curvature, the square is `∫ w ∧ w`. -/
theorem isChernSquare_iff_exists_hasCurvature (B : HermitianLineConnection (𝓡 4) M)
    (o : Orientation (𝓡 4) M) (q : ℝ) :
    B.IsChernSquare o q ↔
      ∃ w, B.HasCurvature w ∧ q = integral (𝓡 4) o (wedgeForms w w) := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    refine ⟨(-(2 * Real.pi)⁻¹) • F, fun i x hx => ?_, ?_⟩
    · rw [hF i x hx]
      change F x = -((2 * Real.pi) • (-(2 * Real.pi)⁻¹) • F x)
      rw [smul_smul, mul_neg, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero),
        eq_comm]
      exact (congrArg Neg.neg (neg_one_smul ℝ (F x))).trans (neg_neg _)
    · rw [integral_wedgeForms_smul]
      congr 1
      field_simp
      ring
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(-(2 * Real.pi)) • w, fun i x hx => ?_, ?_⟩
    · rw [hw i x hx]
      exact (neg_smul (2 * Real.pi) (w x)).symm
    · rw [integral_wedgeForms_smul]
      field_simp
      ring

/-- The square of the first Chern class of a line bundle with connection is one number. -/
theorem existsUnique_isChernSquare (B : HermitianLineConnection (𝓡 4) M)
    (o : Orientation (𝓡 4) M) : ∃! q, B.IsChernSquare o q := by
  obtain ⟨w, hw⟩ := B.exists_hasCurvature
  refine ⟨_, (B.isChernSquare_iff_exists_hasCurvature o _).2 ⟨w, hw, rfl⟩, fun q hq => ?_⟩
  obtain ⟨w', hw', rfl⟩ := (B.isChernSquare_iff_exists_hasCurvature o q).1 hq
  rw [hw'.eq hw]

/-- With a given curvature form `w`, the square of the first Chern class is `∫ w ∧ w`. -/
theorem HasCurvature.isChernSquare_iff {B : HermitianLineConnection (𝓡 4) M}
    {w : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hw : B.HasCurvature w)
    (o : Orientation (𝓡 4) M) (q : ℝ) :
    B.IsChernSquare o q ↔ q = integral (𝓡 4) o (wedgeForms w w) :=
  (B.isChernSquare_iff_exists_hasCurvature o q).trans
    ⟨fun ⟨_, hw', hq⟩ => hw'.eq hw ▸ hq, fun hq => ⟨w, hw, hq⟩⟩

end Manifold.HermitianLineConnection
