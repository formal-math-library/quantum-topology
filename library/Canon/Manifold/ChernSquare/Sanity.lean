/-
Tests for the square of the first Chern class of a line bundle with connection.
-/
import Canon.Lemmas.Manifold.HermitianLineConnection.ChernSquare
import Canon.Lemmas.Manifold.HermitianLineConnection.TorusBundle
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz
import Canon.Manifold.ChernSquare
import Canon.Manifold.Integral.Sanity

/-!
# Tests for `Manifold.HermitianLineConnection.IsChernSquare`

* A bundle with connection has one square, and it is `∫ w ∧ w` for the form `w` with
  `B.HasCurvature w`.
* On `ℝ⁴ / ℤ⁴` the bundle of curvature `a dx₀ ∧ dx₁ + b dx₂ ∧ dx₃` has square `2 a b`, and
  `-2 a b` for the opposite orientation: every even integer occurs, and a bundle which is not
  flat may have square zero.
* A bundle with a frame on all of the manifold has square zero, whatever its connection.
-/

noncomputable section

namespace Manifold.ChernSquareSanity

open Set Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3
open FlatTorus HermitianLineConnection

section General

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  (B : HermitianLineConnection (𝓡 4) M) (o : Orientation (𝓡 4) M)

/-- The square exists and is unique. -/
theorem isChernSquare_existsUnique : ∃! q, B.IsChernSquare o q :=
  B.existsUnique_isChernSquare o

/-- The square is given back in terms of the curvature form: it is `∫ w ∧ w`, where `w` is `i/2π`
times the curvature. -/
theorem isChernSquare_iff_hasCurvature (q : ℝ) :
    B.IsChernSquare o q ↔
      ∃ w, B.HasCurvature w ∧ q = integral (𝓡 4) o (wedgeForms w w) :=
  B.isChernSquare_iff_exists_hasCurvature o q

/-- Reversing the orientation changes the sign of the square. -/
theorem isChernSquare_neg_orientation (q : ℝ) :
    B.IsChernSquare (-o) q ↔ B.IsChernSquare o (-q) := by
  obtain ⟨w, hw⟩ := B.exists_hasCurvature
  rw [hw.isChernSquare_iff, hw.isChernSquare_iff, integral_neg_orientation, neg_eq_iff_eq_neg]

/-- With a frame on all of the manifold the curvature form is exact and the square is zero. -/
theorem isChernSquare_of_domain_eq_univ {i : B.Index} (hi : B.domain i = univ) (q : ℝ) :
    B.IsChernSquare o q ↔ q = 0 := by
  obtain ⟨w, hw⟩ := B.exists_hasCurvature
  have hθ : IsSmoothForm (𝓡 4) (B.form i) := fun x₀ => by
    simpa [hi] using B.contDiffOn_form i x₀
  have hd : extDeriv (𝓡 4) (B.form i) = -((2 * Real.pi) • w) :=
    funext fun x => hw i x (by simp [hi])
  have hds : IsSmoothForm (𝓡 4) (extDeriv (𝓡 4) (B.form i)) :=
    hd ▸ (hw.isSmoothForm.const_smul _).neg
  have hdd : extDeriv (𝓡 4) (extDeriv (𝓡 4) (B.form i)) = 0 := funext fun x =>
    extDeriv_extDeriv_apply isOpen_univ
      (fun y _ => B.contDiffWithinAt_form (hi ▸ mem_univ y)) (mem_univ x)
  have hleib : extDeriv (𝓡 4) (wedgeForms (B.form i) (extDeriv (𝓡 4) (B.form i))) =
      fun x => (2 * Real.pi) ^ 2 • wedgeForms w w x := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [WedgeAlgebra.extDeriv_wedgeForms_apply hθ hds, hdd, hd]
    have h0 : ∀ a : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ,
        wedgeAt a (0 : EuclideanSpace ℝ (Fin 4) [⋀^Fin 3]→L[ℝ] ℝ) = 0 := fun a => by
      rw [← zero_smul ℝ (0 : EuclideanSpace ℝ (Fin 4) [⋀^Fin 3]→L[ℝ] ℝ),
        WedgeAlgebra.wedgeAt_smul_right, zero_smul]
    have h2 : ∀ a : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ,
        wedgeAt (-((2 * Real.pi) • a)) (-((2 * Real.pi) • a)) =
          (2 * Real.pi) ^ 2 • wedgeAt a a := fun a => by
      rw [← neg_smul, WedgeAlgebra.wedgeAt_smul_left, WedgeAlgebra.wedgeAt_smul_right, smul_smul]
      ring_nf
    refine (congrArg₂ (fun (f g : ℝ) => f + (-1 : ℝ) ^ 1 • g)
      (congrFun (congrArg DFunLike.coe (h2 (w x))) _)
      (congrFun (congrArg DFunLike.coe (h0 (B.form i x))) _)).trans ?_
    refine (congrArg₂ (· + ·) rfl (show (-1 : ℝ) ^ 1 • (0 : ℝ) = 0 from smul_zero _)).trans ?_
    rw [add_zero]
    rfl
  have hz := integral_extDeriv_eq_zero o (by rw [finrank_euclideanSpace_fin])
    (WedgeAlgebra.isSmoothForm_wedgeForms hθ hds)
  rw [hleib, integral_smul, smul_eq_mul, mul_eq_zero] at hz
  rw [hw.isChernSquare_iff, hz.resolve_left (pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero))]

end General

/-- Value: on the flat four-torus the square of `lineBundle a b` is `2 a b`. -/
theorem isChernSquare_lineBundle_iff (a b : ℤ) (q : ℝ) :
    (lineBundle a b).IsChernSquare (FlatTorus.orientation 4) q ↔ q = 2 * a * b := by
  rw [(hasCurvature_lineBundle a b).isChernSquare_iff, integral_wedgeForms_lineCurvature]

/-- Value: for the opposite orientation it is `-2 a b`. -/
theorem isChernSquare_lineBundle_neg_iff (a b : ℤ) (q : ℝ) :
    (lineBundle a b).IsChernSquare (-FlatTorus.orientation 4) q ↔ q = -(2 * a * b) := by
  rw [isChernSquare_neg_orientation, isChernSquare_lineBundle_iff, neg_eq_iff_eq_neg]

/-- Value: the curvature `dx₀ ∧ dx₁ + dx₂ ∧ dx₃` has square `2`. -/
theorem isChernSquare_lineBundle_one_one :
    (lineBundle 1 1).IsChernSquare (FlatTorus.orientation 4) 2 := by
  simp [isChernSquare_lineBundle_iff]

/-- Value: the curvature `dx₀ ∧ dx₁ - dx₂ ∧ dx₃` has square `-2`, which is not its absolute
value. -/
theorem isChernSquare_lineBundle_one_neg_one :
    (lineBundle 1 (-1)).IsChernSquare (FlatTorus.orientation 4) (-2) := by
  simp [isChernSquare_lineBundle_iff]

/-- The number is determined: `1` is not the square of a bundle of square `2`. -/
theorem not_isChernSquare_lineBundle_one_one :
    ¬ (lineBundle 1 1).IsChernSquare (FlatTorus.orientation 4) 1 := by
  simp [isChernSquare_lineBundle_iff]

/-- A bundle which is not flat may have square zero. -/
theorem exists_isChernSquare_zero_not_flat :
    (lineBundle 1 0).IsChernSquare (FlatTorus.orientation 4) 0 ∧
      ¬ (lineBundle 1 0).HasCurvature 0 := by
  refine ⟨by simp [isChernSquare_lineBundle_iff], fun h => ?_⟩
  have h' := congrArg (fun w : (q : FlatTorus 4) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ =>
    w 0 ![coordBasis 0 0, coordBasis 0 1]) ((hasCurvature_lineBundle 1 0).eq h)
  simp only [lineCurvature_coordBasis] at h'
  simp [coordValue] at h'

end Manifold.ChernSquareSanity

end
