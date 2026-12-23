/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonPicture
import Canon.Lemmas.Skein.BigonSlabChart
import Canon.Lemmas.Skein.Fibred.CompactLinear
import Canon.Lemmas.Skein.Fibred.CompactLinearise
import Canon.Lemmas.Skein.Wall.OrientedImplant

/-!
# A ball of the thickened strip is made affine

An oriented coordinate ball `φ` of the thickened strip `([0, 1] × ℝ) × ℝ` is carried by an
interior diffeotopy, whose maps preserve the orientation, to a ball which is *affine* on the
standard cube, in the upright position turned by `45` degrees (`Skein.Bigon.IsAffineBall`).

The diffeotopy is the composition of three diffeotopies, each implanted from a compactly
supported isotopy of `ℝ³` through an injective oriented coordinate ball
(`Skein.exists_isInteriorDiffeotopy_of_isCompactIsotopy`).  The first shrinks the ball radially
towards its centre, until it lies in a slab of the strip on which the three coordinates are
inverted by a chart `χ₀` (`Skein.Bigon.exists_slabChart`).  The second makes the shrunk ball
affine in the chart: it becomes `x ↦ χ₀ (q₀ + r • A x)`, where `A` is the differential at the
centre of the ball read in the coordinates, of positive determinant.  The third is the linear
map `A⁻¹ ∘ M₀` on the ball (`Skein.Fibred.exists_isCompactIsotopy_linear`), where `M₀` is the
map `(q₀, q₁, q₂) ↦ (q₀ + q₁, q₁ - q₀, q₂)`: after it the ball is `x ↦ χ₀ (q₀ + r • M₀ x)`.

## Main definitions and statements

* `Skein.Bigon.affineTurn`: the linear automorphism `(q₀, q₁, q₂) ↦ (q₀ + q₁, q₁ - q₀, q₂)`.
* `Skein.IsOrientedBall.comp_affineEquiv`: an injective oriented coordinate ball composed with
  an affine automorphism of `ℝ³` of positive determinant is an oriented coordinate ball.
* `Skein.Bigon.exists_diffeotopy_isAffineBall`: a ball of the thickened strip is made affine.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

open BallStandard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- An injective oriented coordinate ball composed with the affine map `p ↦ c + l • A p`, for a
linear automorphism `A` of `ℝ³` of positive determinant and `l > 0`, is an oriented coordinate
ball. -/
theorem IsOrientedBall.comp_affineEquiv {o : Manifold.Orientation I M} {φ : E3 → M}
    (hφ : IsOrientedBall o φ) (hinj : Function.Injective φ) (A : E3 ≃L[ℝ] E3)
    (hA : 0 < (A : E3 →L[ℝ] E3).det) (c : E3) {l : ℝ} (hl : 0 < l) :
    IsOrientedBall o fun p => φ (c + l • A p) := by
  have haff : ContDiff ℝ ∞ fun p : E3 => c + l • A p :=
    contDiff_const.add (A.contDiff.const_smul l)
  refine ⟨hφ.1.comp haff.contMDiff, fun x => ?_, fun p _ q _ hpq => ?_⟩
  · have hder : HasFDerivAt (fun p : E3 => c + l • A p) (l • (A : E3 →L[ℝ] E3)) x :=
      ((A : E3 →L[ℝ] E3).hasFDerivAt.const_smul l).const_add c
    have hdet : 0 < (fderiv ℝ (fun p : E3 => c + l • A p) x).det := by
      rw [hder.fderiv]
      have h3 : (l • (A : E3 →L[ℝ] E3)).det = l ^ 3 * (A : E3 →L[ℝ] E3).det := by
        rw [ContinuousLinearMap.det, ContinuousLinearMap.det]
        simp [LinearMap.det_smul]
      rw [h3]
      positivity
    have h1 := Manifold.Orientation.preservesAt_ofModel_of_det_pos
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) hdet
    exact Manifold.Orientation.PreservesAt.comp
      (f := fun p : E3 => c + l • A p) (g := φ) (x := x)
      (hφ.2.1 (c + l • A x)) h1 (hφ.1.mdifferentiableAt (by simp))
      (haff.contMDiff.mdifferentiableAt (by simp))
  · have h : l • A p = l • A q := add_left_cancel (hinj hpq)
    exact A.injective (smul_right_injective _ hl.ne' h)

namespace Bigon

open GaussLinking Fibred

/-- The matrix of the linear map `(q₀, q₁, q₂) ↦ (q₀ + q₁, q₁ - q₀, q₂)` of `ℝ³`. -/
def affineTurnMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 0; -1, 1, 0; 0, 0, 1]

/-- The matrix of the map `(q₀, q₁, q₂) ↦ (q₀ + q₁, q₁ - q₀, q₂)` has determinant `2`. -/
theorem det_affineTurnMatrix : affineTurnMatrix.det = 2 := by
  simp [affineTurnMatrix, Matrix.det_fin_three]
  norm_num

/-- The linear map `(q₀, q₁, q₂) ↦ (q₀ + q₁, q₁ - q₀, q₂)` of `ℝ³`: the turn by `-45` degrees
about the third axis, stretched by `√2` in the plane of the first two coordinates. -/
def affineTurnLin : E3 →ₗ[ℝ] E3 :=
  Matrix.toLpLin 2 2 affineTurnMatrix

/-- The linear map `(q₀, q₁, q₂) ↦ (q₀ + q₁, q₁ - q₀, q₂)` has determinant `2`. -/
theorem det_affineTurnLin : LinearMap.det affineTurnLin = 2 := by
  unfold affineTurnLin
  rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, det_affineTurnMatrix]

/-- The value of the linear map `(q₀, q₁, q₂) ↦ (q₀ + q₁, q₁ - q₀, q₂)`. -/
theorem affineTurnLin_apply (p : E3) : affineTurnLin p = !₂[p 0 + p 1, p 1 - p 0, p 2] := by
  ext k
  fin_cases k
  · simp [affineTurnLin, affineTurnMatrix, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  · simp [affineTurnLin, affineTurnMatrix, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    ring
  · simp [affineTurnLin, affineTurnMatrix, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

/-- The linear automorphism `(q₀, q₁, q₂) ↦ (q₀ + q₁, q₁ - q₀, q₂)` of `ℝ³`, which carries the
standard cube to the upright position of an affine ball of the thickened strip. -/
def affineTurn : E3 ≃L[ℝ] E3 :=
  (LinearMap.equivOfDetNeZero affineTurnLin
    (by rw [det_affineTurnLin]; exact two_ne_zero)).toContinuousLinearEquiv

/-- The value of the linear automorphism `(q₀, q₁, q₂) ↦ (q₀ + q₁, q₁ - q₀, q₂)`. -/
theorem affineTurn_apply (p : E3) : affineTurn p = !₂[p 0 + p 1, p 1 - p 0, p 2] :=
  affineTurnLin_apply p

/-- (A) **A ball of the thickened strip is made affine.**  Some interior diffeotopy of the
thickened strip, whose maps preserve the orientation, ends at a map which carries the oriented
coordinate ball `φ`, on the standard cube, to an affine ball in the upright position. -/
theorem exists_diffeotopy_isAffineBall {φ : E3 → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation orientation) φ) :
    ∃ (Θ : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (x₀ y₀ h₀ ρ : ℝ),
      IsInteriorDiffeotopy (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) Θ ∧
      (thickenedOrientation orientation).Preserves (thickenedOrientation orientation) (Θ 1) ∧
      IsAffineBall x₀ y₀ h₀ ρ (Θ 1 ∘ φ) := by
  -- an injective ball with the same values on the standard ball
  obtain ⟨φ', hφ', hinj', heq⟩ := hφ.exists_injective
  -- the ball in the three coordinates of the thickened strip
  obtain ⟨θ, hθdef⟩ : ∃ θ : E3 → E3, θ = fun x => ofCoords3 (thickCoord (φ' x)) := ⟨_, rfl⟩
  have hθball : IsOrientedBall (Manifold.Orientation.euclidean 3) θ := by
    rw [hθdef]
    exact isOrientedBall_ofCoords3_thickCoord_comp hφ'
  have hθs : ContDiff ℝ ∞ θ := contMDiff_iff_contDiff.1 hθball.1
  have hθ0 : ∀ x, θ x 0 = ((φ' x).1.1 : ℝ) := fun x => by
    rw [hθdef]
    simp only [ofCoords3_apply]
    rfl
  -- the centre of the ball keeps a distance from the two walls
  obtain ⟨ξ, hξ0, hξ1, hξ⟩ := exists_ball_margin hφ'
  have hcentre : ξ ≤ θ 0 0 ∧ θ 0 0 ≤ 1 - ξ := by
    rw [hθ0]
    exact hξ (φ' 0) ⟨0, fun k => by simp, rfl⟩
  -- a chart of a slab round the centre
  obtain ⟨χ₀, hχ₀, hχ₀inj, hχ₀eq⟩ :=
    exists_slabChart (a := ξ / 2) (b := 1 - ξ / 2) (by positivity) (by linarith) (by linarith)
  obtain ⟨V, hVdef⟩ : ∃ V : Set E3, V = {x | ξ / 2 < θ x 0 ∧ θ x 0 < 1 - ξ / 2} := ⟨_, rfl⟩
  have hc0 : Continuous fun x : E3 => θ x 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).continuous.comp hθs.continuous
  have hVo : IsOpen V := by
    rw [hVdef]
    exact (isOpen_lt continuous_const hc0).inter (isOpen_lt hc0 continuous_const)
  have h0V : (0 : E3) ∈ V := by
    rw [hVdef]
    exact ⟨by linarith [hcentre.1], by linarith [hcentre.2]⟩
  have hψθ : ∀ x ∈ V, χ₀ (θ x) = φ' x := by
    intro x hx
    rw [hVdef] at hx
    have h1 : ofCoords3 (thickCoord (χ₀ (θ x))) = θ x := hχ₀eq (θ x) ⟨hx.1.le, hx.2.le⟩
    have h2 : ofCoords3 (thickCoord (χ₀ (θ x))) = ofCoords3 (thickCoord (φ' x)) := by
      rw [h1, hθdef]
    have h3 := congrArg Knot.coords3 h2
    rw [coords3_ofCoords3, coords3_ofCoords3] at h3
    exact thickCoord_injective h3
  -- the differential of the ball read in the coordinates has positive determinant
  have hpres := hθball.2.1 0
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos] at hpres
  have hdetA : 0 < (fderiv ℝ θ 0).det := by
    have h1 : (fun j => fderiv ℝ θ 0 (EuclideanSpace.single j (1 : ℝ))) =
        ⇑((fderiv ℝ θ 0 : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) ∘
          ⇑(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
      funext j
      simp
    rw [h1, Module.Basis.det_comp, Module.Basis.det_self, mul_one] at hpres
    exact hpres
  obtain ⟨A, hA⟩ : ∃ A : E3 ≃L[ℝ] E3, ∀ x, A x = fderiv ℝ θ 0 x :=
    ⟨(fderiv ℝ θ 0).toContinuousLinearEquivOfDetNeZero hdetA.ne', fun x =>
      ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply _ _ x⟩
  have hAcoe : (A : E3 →L[ℝ] E3) = fderiv ℝ θ 0 := ContinuousLinearMap.ext hA
  have hAdet : 0 < (A : E3 →L[ℝ] E3).det := by
    rw [hAcoe]
    exact hdetA
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : E3, q₀ = θ 0 := ⟨_, rfl⟩
  -- the ball read in the coordinates, normalised to have the identity as differential at the
  -- centre
  obtain ⟨ϑ, hϑdef⟩ : ∃ ϑ : E3 → E3, ϑ = fun x => A.symm (θ x - q₀) := ⟨_, rfl⟩
  have hϑ : ContDiffOn ℝ ∞ ϑ V := by
    rw [hϑdef]
    exact (A.symm.contDiff.comp (hθs.sub contDiff_const)).contDiffOn
  have hϑ0 : ϑ 0 = 0 := by
    rw [hϑdef]
    simp [hq₀]
  have hϑd : HasFDerivAt ϑ (ContinuousLinearMap.id ℝ E3) 0 := by
    have h1 : HasFDerivAt θ (A : E3 →L[ℝ] E3) 0 := by
      rw [hAcoe]
      exact ((hθs.differentiable (by simp)) 0).hasFDerivAt
    have h2 : HasFDerivAt (fun x => θ x - q₀) (A : E3 →L[ℝ] E3) 0 := h1.sub_const q₀
    have h3 := (A.symm : E3 →L[ℝ] E3).hasFDerivAt.comp (0 : E3) h2
    have h4 : (A.symm : E3 →L[ℝ] E3).comp (A : E3 →L[ℝ] E3) = ContinuousLinearMap.id ℝ E3 := by
      ext1 x
      simp
    rw [h4] at h3
    rw [hϑdef]
    exact h3
  obtain ⟨r₀, hr₀, hlin⟩ := exists_isCompactIsotopy_linearise hVo h0V hϑ hϑ0 hϑd
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min (min r₀ 1) (ξ / 12) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hrdef]
    exact lt_min (lt_min hr₀ one_pos) (by positivity)
  have hr1 : r ≤ 1 := by
    rw [hrdef]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hrξ : r ≤ ξ / 12 := by
    rw [hrdef]
    exact min_le_right _ _
  obtain ⟨D₂, K₂, hD₂, hD₂1⟩ :=
    hlin r hr0 (by rw [hrdef]; exact (min_le_left _ _).trans (min_le_left _ _))
  -- the shrinking of the ball towards its centre
  obtain ⟨m, a, b, -, hab, hcube, -, hK⟩ :=
    exists_gauge_between (ρ := 3) (by norm_num) isOpen_univ (subset_univ _)
  have hD₁ := isCompactIsotopy_shrink (m := m) hab hr0 hr1 hK
  obtain ⟨Θ₁, hΘ₁d, hΘ₁o, hΘ₁, -⟩ :=
    exists_isInteriorDiffeotopy_of_isCompactIsotopy hφ' hinj' hD₁
  -- the chart of the slab composed with the affine map
  obtain ⟨χ, hχdef⟩ : ∃ χ : E3 → (Icc (0 : ℝ) 1 × ℝ) × ℝ, χ = fun y => χ₀ (q₀ + r • A y) :=
    ⟨_, rfl⟩
  have hχball : IsOrientedBall (thickenedOrientation orientation) χ := by
    rw [hχdef]
    exact hχ₀.comp_affineEquiv hχ₀inj A hAdet q₀ hr0
  have hχinj : Function.Injective χ := by
    intro y y' hyy
    rw [hχdef] at hyy
    have h1 : r • A y = r • A y' := add_left_cancel (hχ₀inj hyy)
    exact A.injective (smul_right_injective E3 hr0.ne' h1)
  obtain ⟨Θ₂, hΘ₂d, hΘ₂o, hΘ₂, -⟩ :=
    exists_isInteriorDiffeotopy_of_isCompactIsotopy hχball hχinj hD₂
  -- the linear map which puts the ball in the upright position
  obtain ⟨N, hNdef⟩ : ∃ N : E3 ≃L[ℝ] E3, N = affineTurn.trans A.symm := ⟨_, rfl⟩
  have hNx : ∀ x, A (N x) = affineTurn x := fun x => by
    rw [hNdef]
    exact A.apply_symm_apply _
  have hNdet : 0 < (N : E3 →L[ℝ] E3).det := by
    have h1 : ((A : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) ∘ₗ ((N : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) =
        affineTurnLin := by
      ext1 x
      exact hNx x
    have h2 : LinearMap.det ((A : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) *
        LinearMap.det ((N : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) = 2 := by
      rw [← LinearMap.det_comp, h1, det_affineTurnLin]
    have h3 : 0 < LinearMap.det ((A : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) := hAdet
    change 0 < LinearMap.det ((N : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3)
    exact (mul_pos_iff_of_pos_left h3).1 (by rw [h2]; exact two_pos)
  obtain ⟨D₃, K₃, hD₃, hD₃1⟩ := exists_isCompactIsotopy_linear N hNdet 6
  obtain ⟨Θ₃, hΘ₃d, hΘ₃o, hΘ₃, -⟩ :=
    exists_isInteriorDiffeotopy_of_isCompactIsotopy hχball hχinj hD₃
  -- the three diffeotopies one after the other
  have hval : ∀ x ∈ standardBall, Θ₃ 1 (Θ₂ 1 (Θ₁ 1 (φ x))) = χ₀ (q₀ + r • affineTurn x) := by
    intro x hx
    have hx6 : ‖x‖ ≤ 6 := norm_le_six_of_mem_standardBall hx
    obtain ⟨hrxV, hD₂x⟩ := hD₂1 x hx6
    have hs1 : Θ₁ 1 (φ x) = φ' (r • x) := by
      rw [← heq x hx, hΘ₁, Real.smoothTransition.one_of_one_le le_rfl,
        shrink_of_gauge_le hab (hcube x hx)]
    have hs2 : Θ₂ 1 (φ' (r • x)) = χ x := by
      have h1 : φ' (r • x) = χ (r⁻¹ • ϑ (r • x)) := by
        rw [hχdef, hϑdef]
        simp only
        rw [map_smul, A.apply_symm_apply, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul,
          add_sub_cancel, hψθ _ hrxV]
      rw [h1, hΘ₂, hD₂x]
    have hs3 : Θ₃ 1 (χ x) = χ₀ (q₀ + r • affineTurn x) := by
      rw [hΘ₃, hD₃1 x hx6, hχdef]
      simp only
      rw [hNx]
    rw [hs1, hs2, hs3]
  have hmd : ∀ {Θ : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ},
      IsInteriorDiffeotopy (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) Θ → ∀ s,
      MDifferentiable (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (Θ s) := fun h s =>
    (h.contMDiff_apply s).mdifferentiable (by simp)
  refine ⟨fun s => Θ₃ s ∘ (Θ₂ s ∘ Θ₁ s), q₀ 0, q₀ 1, q₀ 2, r, hΘ₃d.comp (hΘ₂d.comp hΘ₁d), ?_,
    hr0, fun q hq => ?_⟩
  · intro p
    exact Manifold.Orientation.PreservesAt.comp (f := Θ₂ 1 ∘ Θ₁ 1) (g := Θ₃ 1) (x := p)
      (hΘ₃o 1 _)
      (Manifold.Orientation.PreservesAt.comp (f := Θ₁ 1) (g := Θ₂ 1) (x := p) (hΘ₂o 1 _)
        (hΘ₁o 1 p) (hmd hΘ₂d 1 _) (hmd hΘ₁d 1 p))
      (hmd hΘ₃d 1 _) ((hmd hΘ₂d 1 _).comp p (hmd hΘ₁d 1 p))
  · have hv : (Θ₃ 1 ∘ (Θ₂ 1 ∘ Θ₁ 1) ∘ φ) q = χ₀ (q₀ + r • affineTurn q) := hval q hq
    obtain ⟨z, hz⟩ : ∃ z : E3, z = q₀ + r • affineTurn q := ⟨_, rfl⟩
    have hz0 : z 0 = q₀ 0 + r * (q 0 + q 1) := by
      rw [hz, affineTurn_apply]
      simp
    have hz1 : z 1 = q₀ 1 + r * (q 1 - q 0) := by
      rw [hz, affineTurn_apply]
      simp
    have hz2 : z 2 = q₀ 2 + r * q 2 := by
      rw [hz, affineTurn_apply]
      simp
    have hsum : |q 0 + q 1| ≤ 6 :=
      (abs_add_le _ _).trans (by linarith [hq 0, hq 1])
    have hmem : z 0 ∈ Icc (ξ / 2) (1 - ξ / 2) := by
      rw [hz0]
      have h1 : |r * (q 0 + q 1)| ≤ ξ / 2 := by
        rw [abs_mul, abs_of_pos hr0]
        calc r * |q 0 + q 1| ≤ ξ / 12 * 6 :=
              mul_le_mul hrξ hsum (abs_nonneg _) (by positivity)
          _ = ξ / 2 := by ring
      rw [hq₀]
      constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2, hcentre.1, hcentre.2]
    have hco : ofCoords3 (thickCoord (χ₀ z)) = z := hχ₀eq z hmem
    rw [ofCoords3_apply] at hco
    have e0 := congrArg (fun v : E3 => v 0) hco
    have e1 := congrArg (fun v : E3 => v 1) hco
    have e2 := congrArg (fun v : E3 => v 2) hco
    simp only [thickCoord] at e0 e1 e2
    rw [← hz] at hv
    change ((Θ₃ 1 ∘ (Θ₂ 1 ∘ Θ₁ 1) ∘ φ) q).1.1.1 = _ ∧ ((Θ₃ 1 ∘ (Θ₂ 1 ∘ Θ₁ 1) ∘ φ) q).1.2 = _ ∧
      ((Θ₃ 1 ∘ (Θ₂ 1 ∘ Θ₁ 1) ∘ φ) q).2 = _
    rw [hv]
    exact ⟨e0.trans hz0, e1.trans hz1, e2.trans hz2⟩

end Bigon

end Skein
