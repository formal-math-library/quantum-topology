/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.PuncturedHalfPlane
import Canon.Lemmas.Surface.HalfSpaceIsotopy

/-!
# Squeezing the half-plane towards its boundary line

The trivial arc of the stated skein relations sits in a chart of the surface at a boundary point.
To bring such a chart off a wall curve, which does not meet the boundary, the half-plane is
squeezed towards its boundary line: this keeps every boundary point where it is, so the ends of
the arc do not move.

## Main definitions

* `Skein.halfPlaneSqueeze r`: the squeeze `(x₀, x₁) ↦ (r² x₀, x₁)` of the half-plane.

## Main statements

* `Skein.contMDiff_preserves_halfPlaneSqueeze`: a squeeze by a nonzero factor is smooth and
  preserves the orientation.
* `Skein.contMDiff_halfPlaneSqueeze_family`: the squeezes by the factors of a smooth path form a
  smooth family.
* `Skein.IsOrientedHalfDisc.comp_halfPlaneSqueeze`: an orientation-preserving chart at a
  boundary point precomposed with a squeeze is such a chart.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

/-! ### Squeezing the half-plane towards its boundary -/

/-- The squeeze of the half-plane towards its boundary line by the factor `r²`: the point
`(x₀, x₁)` goes to `(r² x₀, x₁)`. -/
def halfPlaneSqueeze (r : ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨!₂[r ^ 2 * x.1 0, x.1 1], by simpa using mul_nonneg (sq_nonneg r) x.2⟩

/-- The first coordinate of a squeezed point. -/
theorem halfPlaneSqueeze_val_zero (r : ℝ) (x : EuclideanHalfSpace 2) :
    (halfPlaneSqueeze r x).val 0 = r ^ 2 * x.val 0 :=
  rfl

/-- The second coordinate of a squeezed point. -/
theorem halfPlaneSqueeze_val_one (r : ℝ) (x : EuclideanHalfSpace 2) :
    (halfPlaneSqueeze r x).val 1 = x.val 1 :=
  rfl

/-- The squeeze by the factor `1` is the identity. -/
theorem halfPlaneSqueeze_one (x : EuclideanHalfSpace 2) : halfPlaneSqueeze 1 x = x :=
  PuncturedHalfPlane.ext_val (by rw [halfPlaneSqueeze_val_zero, one_pow, one_mul])
    (halfPlaneSqueeze_val_one 1 x)

/-- The squeezes fix the points of the boundary line. -/
theorem halfPlaneSqueeze_of_val_zero (r : ℝ) {x : EuclideanHalfSpace 2} (hx : x.val 0 = 0) :
    halfPlaneSqueeze r x = x :=
  PuncturedHalfPlane.ext_val (by rw [halfPlaneSqueeze_val_zero, hx, mul_zero])
    (halfPlaneSqueeze_val_one r x)

/-- A squeezed point lies on the boundary line exactly when the point does. -/
theorem halfPlaneSqueeze_val_zero_eq_zero_iff {r : ℝ} (hr : r ≠ 0) (x : EuclideanHalfSpace 2) :
    (halfPlaneSqueeze r x).val 0 = 0 ↔ x.val 0 = 0 := by
  rw [halfPlaneSqueeze_val_zero, mul_eq_zero, or_iff_right (pow_ne_zero 2 hr)]

/-- The squeezes by nonzero factors are injective. -/
theorem injective_halfPlaneSqueeze {r : ℝ} (hr : r ≠ 0) :
    Function.Injective (halfPlaneSqueeze r) := by
  intro x y hxy
  refine PuncturedHalfPlane.ext_val ?_ ?_
  · have h := congrArg (fun z : EuclideanHalfSpace 2 => z.val 0) hxy
    simp only [halfPlaneSqueeze_val_zero] at h
    exact mul_left_cancel₀ (pow_ne_zero 2 hr) h
  · have h := congrArg (fun z : EuclideanHalfSpace 2 => z.val 1) hxy
    simpa only [halfPlaneSqueeze_val_one] using h

/-- The squeezes by factors at most `1` map the standard half-disc into itself. -/
theorem halfPlaneSqueeze_mem_standardHalfDisc {r : ℝ} (hr : r ^ 2 ≤ 1)
    {x : EuclideanHalfSpace 2} (hx : x ∈ standardHalfDisc) :
    halfPlaneSqueeze r x ∈ standardHalfDisc := by
  intro k
  fin_cases k
  · change |(halfPlaneSqueeze r x).val 0| ≤ 3
    rw [halfPlaneSqueeze_val_zero, abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans (hx 0)
  · exact hx 1

/-- A squeeze by a nonzero factor is a shear of the half-plane. -/
theorem halfPlaneSqueeze_eq_shearHomeomorph {r : ℝ} (hr : r ≠ 0) :
    ∃ (d : EuclideanSpace ℝ (Fin 2)) (hd : 0 < 1 + d 0),
      halfPlaneSqueeze r = Surface.HalfSpace.shearHomeomorph d hd := by
  have hd : 0 < 1 + ((r ^ 2 - 1) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) 0 := by
    have := pow_pos (abs_pos.2 hr) 2
    rw [sq_abs] at this
    simpa using this
  refine ⟨_, hd, funext fun x => PuncturedHalfPlane.ext_val ?_ ?_⟩
  · rw [halfPlaneSqueeze_val_zero, Surface.HalfSpace.shearHomeomorph_apply_val]
    simp
    ring
  · rw [halfPlaneSqueeze_val_one, Surface.HalfSpace.shearHomeomorph_apply_val]
    simp

/-- A squeeze by a nonzero factor is smooth and preserves the standard orientation of the
half-plane. -/
theorem contMDiff_preserves_halfPlaneSqueeze {r : ℝ} (hr : r ≠ 0) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (halfPlaneSqueeze r) ∧
      halfPlaneOrientation.Preserves halfPlaneOrientation (halfPlaneSqueeze r) := by
  obtain ⟨d, hd, h⟩ := halfPlaneSqueeze_eq_shearHomeomorph hr
  rw [h]
  have key := Surface.HalfSpace.contMDiff_preserves_shearHomeomorph
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation) d hd
  exact ⟨key.1, key.2.2⟩

/-- The squeezes by the factors of a smooth path depend smoothly on the time and the point
together. -/
theorem contMDiff_halfPlaneSqueeze_family {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      fun p : ℝ × EuclideanHalfSpace 2 => halfPlaneSqueeze (ρ p.1) p.2 := by
  refine Surface.HalfSpace.contMDiff_prod_of_contDiffOn
    (F := fun t x => halfPlaneSqueeze (ρ t) x)
    (Ψ := fun q : ℝ × EuclideanSpace ℝ (Fin 2) => !₂[ρ q.1 ^ 2 * q.2 0, q.2 1]) ?_
    fun t x => rfl
  have hcoord : ∀ k : Fin 2, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => q.2 k :=
    fun k => (contDiff_euclidean.1 contDiff_id k).comp contDiff_snd
  refine ContDiff.contDiffOn ?_
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using ((hρ.comp contDiff_fst).pow 2).mul (hcoord 0)
  · simpa using hcoord 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- An orientation-preserving chart at a boundary point, precomposed with a squeeze of the
half-plane by a nonzero factor at most `1`, is such a chart. -/
theorem IsOrientedHalfDisc.comp_halfPlaneSqueeze {o : Manifold.Orientation I S}
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ) {r : ℝ} (hr : r ≠ 0)
    (hr1 : r ^ 2 ≤ 1) : IsOrientedHalfDisc o (ψ ∘ halfPlaneSqueeze r) := by
  obtain ⟨hs, hp⟩ := contMDiff_preserves_halfPlaneSqueeze hr
  obtain ⟨h1, h2, h3, h4⟩ := hψ
  refine ⟨h1.comp hs, fun x => ?_, ?_, fun x => ?_⟩
  · exact (h2 _).comp (hp x) (h1.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  · exact h3.comp (injective_halfPlaneSqueeze hr).injOn
      fun x hx => halfPlaneSqueeze_mem_standardHalfDisc hr1 hx
  · rw [Function.comp_apply, h4, halfPlaneSqueeze_val_zero_eq_zero_iff hr]

end Skein
