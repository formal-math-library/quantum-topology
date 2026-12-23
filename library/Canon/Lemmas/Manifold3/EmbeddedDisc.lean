/-
Embedded closed discs as surfaces with boundary.
-/
import Canon.Lemmas.TopManifold.Boundary

/-!
# Embedded closed discs

The range of an embedding of the closed unit disc of `ℂ` is a surface with boundary: each of its
points has a chart with values in the closed half-plane, and its boundary is the image of the
unit circle.  Two flat discs, in the closed half-space and in `ℝ³`, are written as such ranges.

## Main results

* `EuclideanHalfSpace.exists_lt_of_isOpen`: an open subset of the closed half-space is not
  contained in the bounding hyperplane.
* `Manifold3.exists_chart_range_closedBall`, `Manifold3.boundary_range_closedBall`: the charts
  and the boundary of an embedded closed disc.
* `Manifold3.exists_isEmbedding_range_eq_halfSpaceDisc`,
  `Manifold3.exists_isEmbedding_range_eq_flatDisc`: two flat discs.
-/

open Set Topology Metric

/-- An open subset of the closed half-space contains, with each of its points, a point that is
farther from the bounding hyperplane. -/
theorem EuclideanHalfSpace.exists_lt_of_isOpen {n : ℕ} [NeZero n]
    {V : Set (EuclideanHalfSpace n)} (hV : IsOpen V) {y : EuclideanHalfSpace n} (hy : y ∈ V) :
    ∃ y' ∈ V, y.1 0 < y'.1 0 := by
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW y.1 hy
  have h1 : (y.1 + EuclideanSpace.single (0 : Fin n) (ε / 2)) 0 = y.1 0 + ε / 2 := by
    simp [EuclideanSpace.single]
  have h0 : (0 : ℝ) ≤ (y.1 + EuclideanSpace.single (0 : Fin n) (ε / 2)) 0 := by
    have := y.2
    rw [h1]
    linarith
  refine ⟨⟨y.1 + EuclideanSpace.single (0 : Fin n) (ε / 2), h0⟩, hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.single,
      PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  · change y.1 0 < (y.1 + EuclideanSpace.single (0 : Fin n) (ε / 2)) 0
    rw [h1]
    linarith

namespace Manifold3

variable {X : Type*} [TopologicalSpace X]

/-- Every point of an embedded closed disc has a chart with values in the closed half-plane. -/
theorem exists_chart_range_closedBall {f : closedBall (0 : ℂ) 1 → X} (hf : IsEmbedding f)
    (p : ↥(range f)) :
    ∃ φ : OpenPartialHomeomorph ↥(range f) (EuclideanHalfSpace 2), p ∈ φ.source := by
  obtain ⟨Φ, hΦ⟩ := exists_complexClosedBall_chart (hf.toHomeomorph.symm p)
  exact ⟨hf.toHomeomorph.symm.transOpenPartialHomeomorph Φ, hΦ⟩

/-- The boundary of an embedded closed disc is the image of the unit circle. -/
theorem boundary_range_closedBall {f : closedBall (0 : ℂ) 1 → X} (hf : IsEmbedding f) :
    TopManifold.boundary 2 ↥(range f) =
      Subtype.val ⁻¹' (f '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) := by
  rw [← TopManifold.image_boundary (n := 2) hf.toHomeomorph,
    TopManifold.boundary_complexClosedBall]
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨z, hz, Subtype.ext h⟩

/-- The unit disc of the bounding plane of the closed half-space is an embedded closed disc. -/
theorem exists_isEmbedding_range_eq_halfSpaceDisc :
    ∃ f : closedBall (0 : ℂ) 1 → EuclideanHalfSpace 3, IsEmbedding f ∧
      range f = {x : EuclideanHalfSpace 3 | x.1 0 = 0 ∧ x.1 1 ^ 2 + x.1 2 ^ 2 ≤ 1} := by
  have hcont : Continuous fun z : closedBall (0 : ℂ) 1 =>
      (⟨!₂[0, (z : ℂ).re, (z : ℂ).im], le_refl _⟩ : EuclideanHalfSpace 3) := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact continuous_const
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
  have hinj : Function.Injective fun z : closedBall (0 : ℂ) 1 =>
      (⟨!₂[0, (z : ℂ).re, (z : ℂ).im], le_refl _⟩ : EuclideanHalfSpace 3) := by
    intro z w h
    have h' := congrArg Subtype.val h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'
    simp at h1 h2
    exact Subtype.ext (Complex.ext h1 h2)
  refine ⟨_, (hcont.isClosedEmbedding hinj).isEmbedding, ?_⟩
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    have hz := z.2
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_apply] at hz
    refine ⟨by simp, ?_⟩
    simp
    nlinarith
  · rintro ⟨h0, h⟩
    refine ⟨⟨⟨x.1 1, x.1 2⟩, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_apply]
      simp
      nlinarith
    · apply Subtype.ext
      ext i
      fin_cases i <;> simp [h0]

/-- The flat unit disc `x₂ = 0`, `x₀² + x₁² ≤ 1` of `ℝ³` is an embedded closed disc. -/
theorem exists_isEmbedding_range_eq_flatDisc :
    ∃ f : closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3), IsEmbedding f ∧
      range f = {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
  have hcont : Continuous fun z : closedBall (0 : ℂ) 1 =>
      (!₂[(z : ℂ).re, (z : ℂ).im, 0] : EuclideanSpace ℝ (Fin 3)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
    · exact continuous_const
  have hinj : Function.Injective fun z : closedBall (0 : ℂ) 1 =>
      (!₂[(z : ℂ).re, (z : ℂ).im, 0] : EuclideanSpace ℝ (Fin 3)) := by
    intro z w h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp at h0 h1
    exact Subtype.ext (Complex.ext h0 h1)
  refine ⟨_, (hcont.isClosedEmbedding hinj).isEmbedding, ?_⟩
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    have hz := z.2
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_apply] at hz
    refine ⟨by simp, ?_⟩
    simp
    nlinarith
  · rintro ⟨h2, h⟩
    refine ⟨⟨⟨x 0, x 1⟩, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_apply]
      simp
      nlinarith
    · ext i
      fin_cases i <;> simp [h2]

end Manifold3
