import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Start
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic

/-!
# The exterior in the tube of its spanning map

In the tube of the spanning map of the exterior of an adapted tube the height of the exterior is a
function of the radius, negative below radius `1 / √3`, and about the exterior the angle of the
spanning map is its sheet. The tube leaves an open set free.

## Main results

* `Canon.Sutured.IsSurfaceExterior.height_spanningTube`
* `Canon.Sutured.IsSurfaceExterior.mem_side_spanningTube_iff`
* `Canon.Sutured.IsSurfaceExterior.exists_spanningTube_of_height_nonpos`
* `Canon.Sutured.IsSurfaceExterior.eventuallyEq_angle`
* `Canon.Sutured.IsSurfaceExterior.exists_open_disjoint_spanningTube`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured

open BorromeanTubes (squeeze)

/-- The square of the radius of a point of the plane squeezed into the disc of radius two. -/
theorem norm_squeeze_two_sq (w : ℂ) : ‖squeeze 2 w‖ ^ 2 = 4 * ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2) := by
  rw [squeeze, OpenPartialHomeomorph.univUnitBall_apply, norm_smul, norm_smul, Real.norm_two,
    Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, inv_pow,
    Real.sq_sqrt (by positivity)]
  ring

/-- The disc of radius two is the plane squeezed. -/
theorem exists_squeeze_two {v : ℂ} (hv : ‖v‖ < 2) : ∃ w : ℂ, squeeze 2 w = v := by
  have hball : (2 : ℝ)⁻¹ • v ∈ (OpenPartialHomeomorph.univUnitBall (E := ℂ)).target := by
    show _ ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  exact ⟨OpenPartialHomeomorph.univUnitBall.symm ((2 : ℝ)⁻¹ • v), by
    rw [squeeze, OpenPartialHomeomorph.univUnitBall.right_inv hball, smul_inv_smul₀ two_ne_zero]⟩

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ} {S : SpanningMap K}

/-- In the tube the height of the exterior is a function of the radius. -/
theorem IsSurfaceExterior.height_spanningTube (hX : IsSurfaceExterior F τ E φ)
    (hS : ∀ z w, S.tube (z, w) = toSphereThree (τ (z, squeeze 2 w))) (z : Circle) (w : ℂ) :
    E.height (S.tube (z, w)) = (3 * ‖w‖ ^ 2 - 1) / (1 + ‖w‖ ^ 2) := by
  rw [hS, hX.height_tube z _ (BorromeanTubes.norm_squeeze_lt two_pos w), norm_squeeze_two_sq]
  field_simp
  ring

theorem IsSurfaceExterior.mem_side_spanningTube_iff (hX : IsSurfaceExterior F τ E φ)
    (hS : ∀ z w, S.tube (z, w) = toSphereThree (τ (z, squeeze 2 w))) (z : Circle) (w : ℂ) :
    S.tube (z, w) ∈ E.side ↔ 1 ≤ 3 * ‖w‖ ^ 2 := by
  show 0 ≤ E.height (S.tube (z, w)) ↔ _
  rw [hX.height_spanningTube hS, le_div_iff₀ (by positivity), zero_mul, sub_nonneg]

/-- Where the height of the exterior is not positive is the tube within the radius of its edge. -/
theorem IsSurfaceExterior.exists_spanningTube_of_height_nonpos (hX : IsSurfaceExterior F τ E φ)
    (hS : ∀ z w, S.tube (z, w) = toSphereThree (τ (z, squeeze 2 w))) {x : SphereThree}
    (hx : E.height x ≤ 0) : ∃ z w, 3 * ‖w‖ ^ 2 ≤ 1 ∧ x = S.tube (z, w) := by
  obtain ⟨⟨z, v⟩, ⟨-, hv⟩, rfl⟩ := not_not.1 fun h => (hX.one_le_height x h).not_gt (by linarith)
  rw [mem_ball_zero_iff] at hv
  obtain ⟨w, hw⟩ := exists_squeeze_two hv
  have he : (toSphereThree ∘ τ) (z, v) = S.tube (z, w) := by rw [hS, hw]; rfl
  rw [he] at hx ⊢
  rw [hX.height_spanningTube hS, div_le_iff₀ (by positivity), zero_mul, sub_nonpos] at hx
  exact ⟨z, w, hx, rfl⟩

/-- About each point of the exterior the sheet is the angle of the spanning map. -/
theorem IsSurfaceExterior.eventuallyEq_angle (hX : IsSurfaceExterior F τ E φ)
    (hS : ∀ z w, S.tube (z, w) = toSphereThree (τ (z, squeeze 2 w)))
    (hA : ∀ x ∈ E.side, S.angle x = φ x) {x : SphereThree} (hx : x ∈ E.side) :
    φ =ᶠ[𝓝 x] S.angle := by
  rcases (show 0 ≤ E.height x from hx).eq_or_lt with h0 | hpos
  · obtain ⟨z, v, hv, rfl⟩ : ∃ z v, ‖v‖ < 2 ∧ toSphereThree (τ (z, v)) = x := by
      obtain ⟨⟨z, v⟩, ⟨-, hv⟩, e⟩ := not_not.1 fun h => by
        linarith [hX.one_le_height x h]
      exact ⟨z, v, mem_ball_zero_iff.1 hv, e⟩
    have hv1 : ‖v‖ = 1 := by
      have := hX.height_tube z v hv
      nlinarith [norm_nonneg v]
    have hA' : IsOpen {u : ℂ | 1 / 2 < ‖u‖ ∧ ‖u‖ < 2} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    filter_upwards [(hX.isSeifertFramedTube.1.isOpenEmbedding.isOpenMap _
      (isOpen_univ.prod hA')).mem_nhds ⟨(z, v), ⟨mem_univ _, by linarith, by linarith⟩, rfl⟩]
      with y hy
    obtain ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩ := hy
    obtain ⟨u', hu'⟩ := exists_squeeze_two (v := u) hu.2
    have hne : u' ≠ 0 := fun h => by
      rw [h, BorromeanTubes.squeeze_zero] at hu'
      have h' : (1 : ℝ) / 2 < ‖u‖ := hu.1
      rw [← hu', norm_zero] at h'
      linarith
    show φ (toSphereThree (τ (t, u))) = S.angle (toSphereThree (τ (t, u)))
    rw [hX.angle_tube t u hu.1 hu.2, ← hu', ← hS, S.angle_tube t u' hne]
    have hpos : (0 : ℝ) < 2 * (√(1 + ‖u'‖ ^ 2))⁻¹ := by positivity
    rw [show squeeze 2 u' = (2 * (√(1 + ‖u'‖ ^ 2))⁻¹ : ℝ) • u' by
        rw [squeeze, OpenPartialHomeomorph.univUnitBall_apply, smul_smul],
      norm_smul, Real.norm_of_nonneg hpos.le, Complex.real_smul,
      Complex.ofReal_mul (2 * (√(1 + ‖u'‖ ^ 2))⁻¹) ‖u'‖, mul_div_mul_left]
    exact_mod_cast hpos.ne'
  · filter_upwards [(isOpen_lt continuous_const E.continuous_height).mem_nhds hpos] with y hy
    exact (hA y (le_of_lt hy)).symm

/-- The tube leaves an open set free. -/
theorem IsSurfaceExterior.exists_open_disjoint_spanningTube (hX : IsSurfaceExterior F τ E φ)
    (hS : ∀ z w, S.tube (z, w) = toSphereThree (τ (z, squeeze 2 w))) :
    ∃ U : Set SphereThree, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, x ∉ range S.tube := by
  have hfo := hX.isSeifertFramedTube.1.isOpenEmbedding
  refine ⟨(toSphereThree ∘ τ) '' (univ ×ˢ (closedBall (0 : ℂ) 2)ᶜ),
    hfo.isOpenMap _ (isOpen_univ.prod isClosed_closedBall.isOpen_compl),
    ⟨_, (1, 3), ⟨mem_univ _, by norm_num [mem_closedBall_zero_iff]⟩, rfl⟩, ?_⟩
  rintro _ ⟨⟨z, v⟩, ⟨-, hv⟩, rfl⟩ ⟨⟨t, w⟩, h⟩
  rw [hS] at h
  refine hv (mem_closedBall_zero_iff.2 ?_)
  rw [← show squeeze 2 w = v from congrArg Prod.snd (hfo.injective h)]
  exact (BorromeanTubes.norm_squeeze_lt two_pos w).le

end Canon.Sutured

end
