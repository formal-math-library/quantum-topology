/-
The sides of a ribbon, seen in space.
-/
import Canon.Bridge.Proofs.CGP.State.Reading
import Canon.Lemmas.CGP.GraphCollar
import Canon.Lemmas.Skein.BallSign
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Blend
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.CouponBall

/-!
# The sides of a ribbon, seen in space

A ribbon graph of the proofs follows one of the source if the vectors of its bands are on the side
of the drawn normals.  This can be seen in space, and the legs of the coupon of the proofs have this
property.

## Main results

* `Links5.bandAt_of_inCone`: the side of a vector at a point of a figure is seen in space.
* `Links5.inCone_bandField`: the framings of the legs of the coupon of the proofs.
-/

open scoped Manifold ContDiff Topology
open Set Function CGP
open RibbonGraphB (det3 spaceOrientation outward)
open Canon (IsOrientationPreserving standardOrientation)
open Canon.CouponBall (legUnit legRay bandField)
open Canon.Skein (leftSign legBend)
open Knot (coords3 coords3_apply)
open Skein (ofCoords3)

noncomputable section

namespace Links5

/-- A diffeomorphism of space that keeps the orientation has positive determinant. -/
theorem det3_fderiv_pos {Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hΦ : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) Φ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    0 < det3 (coords3 (fderiv ℝ Φ x (ofCoords3 (1, 0, 0))))
      (coords3 (fderiv ℝ Φ x (ofCoords3 (0, 1, 0))))
      (coords3 (fderiv ℝ Φ x (ofCoords3 (0, 0, 1)))) := by
  have h := Canon.GraphSplitting.preservesOrientationAt_iff_det_pos.1 (hΦ x)
  rw [← Skein.det3_coords3_eq_det] at h
  refine lt_of_lt_of_eq h ?_
  simp only [GaussLinking.det3, RibbonGraphB.det3]

/-- The framing of a leg in the ball of the proofs is on the side of the image of the vector that
points to the viewer. -/
theorem inCone_bandField {n : ℕ} (j : Fin n) (up : Bool) {ρ : ℝ} (hρ : 0 < ρ)
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 3)}
    {c : ℝ} (hc : 0 < c) (hp : D p = c • legUnit n j) (hN : 0 < D !₂[0, -1, 0] 2) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (e : ℝ) :
    InCone (coords3 (D ((a * outward up) • p))) (coords3 (bandField up j ρ))
      (coords3 (D (b • !₂[0, -1, 0] + e • p))) := by
  set u := legUnit n j with hu
  have hs := Canon.CouponBall.norm_legRay_pos j
  have hu1 : 0 < u 1 := by
    simp [hu, legUnit, hs]
  have hu2 : u 2 = 0 := by
    simp [hu, legUnit]
  obtain ⟨κ, α, β, hκ, hα, hv⟩ : ∃ κ α β : ℝ, 0 < κ ∧ 0 < α ∧ bandField up j ρ =
      (leftSign up * κ) • (α • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - u 0 • u) - β • u) := by
    refine ⟨ρ * ((1 + ‖legRay n j‖) / ‖legRay n j‖ ^ 2),
      1 + legBend (1 + 4 * Real.log ρ) * (‖legRay n j‖ ^ 2 - 1),
      (1 - legBend (1 + 4 * Real.log ρ)) * u 0 * (2 * Real.log ρ * (1 + 4 * Real.log ρ)),
      by positivity, ?_, ?_⟩
    · have h1 := Canon.CouponBall.one_le_norm_legRay j
      have : 0 ≤ ‖legRay n j‖ ^ 2 - 1 := by nlinarith
      have := mul_nonneg (Canon.Skein.legBend_nonneg (1 + 4 * Real.log ρ)) this
      linarith
    · rw [bandField, mul_assoc]
  refine Or.inl ?_
  rw [hv, map_smul D, hp, map_add D, map_smul D, map_smul D, hp]
  generalize D !₂[0, -1, 0] = N at hN
  have key : 0 < a * c * κ * α * (b * N 2) * u 1 := by positivity
  cases up <;> simp [det3, coords3_apply, leftSign, outward, hu2] <;> nlinarith [key]

/-- A linear map of positive determinant reflects representatives. -/
theorem inCone_of_map {A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ}
    (hA : 0 < det3 (A (1, 0, 0)) (A (0, 1, 0)) (A (0, 0, 1))) {T v ν : ℝ × ℝ × ℝ}
    (h : InCone (A T) (A v) (A ν)) : InCone T v ν := by
  have h1 : LinearMap.det (A : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) ≠ 0 := by
    rw [det_eq_det3]
    exact hA.ne'
  have hi : Injective A := (LinearMap.equivOfDetNeZero _ h1).injective
  rcases h with h | ⟨b, hb, c, h⟩
  · rw [RibbonGraphB.det3_map] at h
    exact Or.inl (pos_of_mul_pos_right h hA.le)
  · exact Or.inr ⟨b, hb, c, hi (by rw [h, map_add, map_smul, map_smul])⟩

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}

/-- **Sides of a ribbon seen in space.**  At a point of a figure a vector is on the side of the
drawn normal if it is there in space, under a map that keeps the orientation. -/
theorem bandAt_of_inCone (T : CobordismGraph (S := S) (S' := S') W)
    {z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x ×
      QuantumGroup.UnrolledSl2.WeightModuleB r} (hz : z ∈ T.figure.1) {g : W.carrier → ℝ × ℝ × ℝ}
    (hg : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) g z.1)
    (ho : W.orientation.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      g z.1) {v : EuclideanSpace ℝ (Fin (2 + 1))}
    (h : InCone (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) g z.1 z.2.1)
      (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) g z.1 v)
      (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) g z.1 z.2.2.1)) :
    BandAt W.orientation z.1 (show EuclideanSpace ℝ (Fin (2 + 1)) from z.2.1) v
      (show EuclideanSpace ℝ (Fin (2 + 1)) from z.2.2.1) := by
  obtain ⟨hn, ρ, s, hs, a, ha, b, hb, c, hN, rfl⟩ := T.exists_of_mem_figure_fst hz
  set q := T.diagram.strand ρ s
  have hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart hn) q :=
    ((T.contMDiffOn_chart hn).contMDiffAt (T.isOpen_nhd.mem_nhds hN)).mdifferentiableAt (by simp)
  have hφo := T.preservesAt_chart hn q hN
  obtain ⟨v₀, rfl⟩ : ∃ v₀ : ℝ × ℝ × ℝ,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart hn) q v₀ = v :=
    (T.bijective_mfderiv_chart hn hN).surjective v
  have ho' : W.orientation.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
    spaceOrientation) g (T.chart hn q) := ho
  have hg' : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) g (T.chart hn q) := hg
  obtain ⟨A, hA, hAd⟩ := exists_positive_change (ho'.comp hφo hg' hφ)
    ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).preservesAt_id _) rfl
  have e : ∀ w, A w = mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) g (T.chart hn q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart hn) q w) := fun w ↦ by
    have := hAd w
    rw [mfderiv_id, mfderiv_comp q hg' hφ] at this
    exact this
  refine ⟨T.chart hn, q, _, v₀, _, rfl, hφ, hφo, rfl, rfl, rfl, inCone_of_map hA ?_⟩
  rw [e, e, e]
  exact h

end Links5

end
