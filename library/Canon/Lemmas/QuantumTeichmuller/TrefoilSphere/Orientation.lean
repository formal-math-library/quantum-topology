/-
The orientation of the folded prism at the barycentre of the tetrahedron.
-/
import Canon.Lemmas.QuantumTeichmuller.ConeSign
import Canon.Lemmas.QuantumTeichmuller.TrefoilSphere.Sphere
import Canon.Lemmas.Topology.LocalDegree
import Canon.Manifold.Orientation.Sphere
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The local degree at the barycentre

Near the barycentre the angle of the folded prism is given by one formula, and the Jacobian of
the radial extension of the map is positive there, so that the map of the tetrahedron has the local
sign `1`.
-/

open Filter TuraevViro
open scoped Real Topology Manifold

noncomputable section

namespace QuantumTeichmuller.TrefoilSphere

/-- The barycentre. -/
def centre : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun _ => 1 / 4

/-- The point of the tetrahedron on the ray of a point of the cone. -/
def normalise (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) : ℝ := y i * (∑ j, y j)⁻¹

/-- The radial extension of the map to the sphere. -/
def coneMap (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (∑ j, y j) • spherePoint (prism (normalise y)) (height (normalise y))

/-- The angle near the barycentre. -/
def nearAngle (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (normalise y 1 - normalise y 2) * (3 * size (prism (normalise y)))⁻¹

/-- The real part of the second coordinate near the barycentre. -/
def nearRe (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (1 - 3 / 4 * rad (prism (normalise y))) * Real.cos (2 * π * height (normalise y)) +
    rad (prism (normalise y)) / 4 *
      Real.cos (2 * π * (height (normalise y) + 3 * nearAngle y))

/-- The imaginary part of the second coordinate near the barycentre. -/
def nearIm (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (1 - 3 / 4 * rad (prism (normalise y))) * Real.sin (2 * π * height (normalise y)) +
    rad (prism (normalise y)) / 4 *
      Real.sin (2 * π * (height (normalise y) + 3 * nearAngle y))

/-- The coordinates of the extension near the barycentre. -/
def nearMap (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![(∑ j, y j) * (Real.sqrt (1 - (nearRe y ^ 2 + nearIm y ^ 2)) *
        Real.cos (2 * π * (nearAngle y + 2 * height (normalise y) / 3))),
      (∑ j, y j) * (Real.sqrt (1 - (nearRe y ^ 2 + nearIm y ^ 2)) *
        Real.sin (2 * π * (nearAngle y + 2 * height (normalise y) / 3))),
      (∑ j, y j) * nearRe y, (∑ j, y j) * nearIm y]

/-- The linear function with the given coefficients. -/
def row (a : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  ∑ j, a j • EuclideanSpace.proj (𝕜 := ℝ) j

theorem row_apply (a : Fin 4 → ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    row a v = a 0 * v 0 + a 1 * v 1 + a 2 * v 2 + a 3 * v 3 := by
  simp [row, Fin.sum_univ_four]

/-- A product with a factor that vanishes at the point needs the other one only continuous. -/
theorem hasFDerivAt_mul_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (h0 : f x = 0)
    (hg : ContinuousAt g x) : HasFDerivAt (fun y => f y * g y) (g x • f') x := by
  rw [hasFDerivAt_iff_isLittleO]
  have h1 := hf.isLittleO.norm_right
  have hb : g =O[𝓝 x] fun _ => (1 : ℝ) := hg.tendsto.isBigO_one ℝ
  have h2 : (fun y => g y - g x) =o[𝓝 x] fun _ => (1 : ℝ) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hg)
  have h3 := (hb.mul_isLittleO h1).add (h2.mul_isBigO (f'.isBigO_sub (𝓝 x) x).norm_right)
  simp only [one_mul] at h3
  refine Asymptotics.IsLittleO.of_norm_right (h3.congr_left fun y => ?_)
  simp [h0]
  ring

theorem centre_apply (i : Fin 4) : centre i = 1 / 4 := by simp [centre]

theorem values_at_centre : (∑ j, centre j) = 1 ∧ (∀ i, normalise centre i = 1 / 4) ∧
    size (prism (normalise centre)) = 1 / 4 ∧ rad (prism (normalise centre)) = 5 / 32 ∧
    height (normalise centre) = 3 / 2 ∧ nearAngle centre = 0 := by
  have hS : (∑ j, centre j) = 1 := by simp [centre]
  have hu : ∀ i, normalise centre i = 1 / 4 := fun i => by rw [normalise, hS, centre_apply]; simp
  refine ⟨hS, hu, ?_, ?_, ?_, ?_⟩ <;>
    simp [nearAngle, size, rad, prism, height, hu] <;> norm_num

/-- The derivatives of the coordinates of the prism at the barycentre. -/
theorem hasFDerivAt_coordinates :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => ∑ j, y j) (row ![1, 1, 1, 1]) centre ∧
    HasFDerivAt (fun y => height (normalise y)) (row ![-3 / 2, -1 / 2, 1 / 2, 3 / 2]) centre ∧
    HasFDerivAt (fun y => rad (prism (normalise y)))
      (row ![27 / 32, -27 / 32, -27 / 32, 27 / 32]) centre ∧
    HasFDerivAt nearAngle (row ![0, 4 / 3, -4 / 3, 0]) centre := by
  obtain ⟨hS, hu, hρ, -, -, -⟩ := values_at_centre
  have hp : ∀ i : Fin 4, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) centre := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => ∑ j, y j) (row ![1, 1, 1, 1])
      centre := (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hp j).congr_fderiv
    (ContinuousLinearMap.ext fun v => by simp [row_apply, Fin.sum_univ_four])
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => (∑ j, y j)⁻¹)
      (row ![-1, -1, -1, -1]) centre :=
    ((hasDerivAt_inv (by rw [hS]; norm_num : (∑ j, centre j) ≠ 0)).comp_hasFDerivAt centre
      hsum).congr_fderiv (ContinuousLinearMap.ext fun v => by simp [row_apply, hS]; ring)
  have hn : ∀ i, HasFDerivAt (fun y => normalise y i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) - row fun _ => 1 / 4) centre :=
    fun i => ((hp i).mul hinv).congr_fderiv (ContinuousLinearMap.ext fun v => by
      simp [row_apply, centre_apply]; ring)
  refine ⟨hsum, ?_, ?_, ?_⟩
  · refine ((((hn 1).add ((hn 2).const_mul 2)).add ((hn 3).const_mul 3))).congr_fderiv ?_
    ext v; simp [row_apply]; ring
  · refine (((((hn 0).add (hn 3)).mul (hn 1)).mul (hn 2)).const_mul 27).const_sub 1 |>.congr_fderiv
      ?_
    ext v; simp [row_apply, hu]; ring
  · have hc : ContinuousAt (fun y => (3 * size (prism (normalise y)))⁻¹) centre := by
      refine ContinuousAt.inv₀ (continuousAt_const.mul (continuous_size.continuousAt.comp ?_))
        (by rw [hρ]; norm_num)
      refine continuousAt_pi.2 fun i => ?_
      fin_cases i
      exacts [(hn 0).continuousAt.add (hn 3).continuousAt, (hn 1).continuousAt,
        (hn 2).continuousAt]
    refine (hasFDerivAt_mul_of_eq_zero ((hn 1).sub (hn 2)) (by simp [hu]) hc).congr_fderiv ?_
    ext v; simp [row_apply, hρ]; ring

/-- The Jacobian of the extension at the barycentre. -/
def jacobian : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.sqrt 615 / 64 + 1593 / (64 * Real.sqrt 615),
      Real.sqrt 615 / 64 - 1593 / (64 * Real.sqrt 615),
      Real.sqrt 615 / 64 - 1593 / (64 * Real.sqrt 615),
      Real.sqrt 615 / 64 + 1593 / (64 * Real.sqrt 615);
    -(π * Real.sqrt 615 / 32), π * Real.sqrt 615 / 32, -(π * Real.sqrt 615 / 32),
      π * Real.sqrt 615 / 32;
    -1 / 2, -43 / 32, -43 / 32, -1 / 2;
    177 * π / 64, 39 * π / 64, -(39 * π / 64), -(177 * π / 64)]

theorem det_jacobian_pos : 0 < jacobian.det := by
  have hs : 0 < Real.sqrt 615 := by positivity
  have e : jacobian.det = 4 * (43 / 32 * (Real.sqrt 615 / 64 + 1593 / (64 * Real.sqrt 615)) -
      1 / 2 * (Real.sqrt 615 / 64 - 1593 / (64 * Real.sqrt 615))) *
      (π * Real.sqrt 615 / 32) * (39 * π / 64 + 177 * π / 64) := by
    rw [jacobian, Matrix.det_succ_row_zero]
    simp [Matrix.det_fin_three, Fin.sum_univ_four, Fin.succAbove]
    ring
  rw [e]
  have : Real.sqrt 615 / 64 - 1593 / (64 * Real.sqrt 615) < 0 := by
    rw [sub_neg, div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 615 by norm_num)]
  have : 0 < Real.sqrt 615 / 64 + 1593 / (64 * Real.sqrt 615) := by positivity
  refine mul_pos (mul_pos (mul_pos (by norm_num) ?_) (by positivity)) (by positivity)
  linarith

/-- The derivative of the extension at the barycentre. -/
theorem hasFDerivAt_nearMap (i : Fin 4) :
    HasFDerivAt (fun y => nearMap y i)
      (∑ j, jacobian i j • EuclideanSpace.proj (𝕜 := ℝ) j) centre := by
  obtain ⟨hS, -, -, hr, hψ, hA⟩ := values_at_centre
  obtain ⟨dS, dψ, dr, dA⟩ := hasFDerivAt_coordinates
  have c3 : Real.cos (2 * π * (3 / 2)) = -1 := by
    rw [show 2 * π * (3 / 2) = π + 2 * π by ring, Real.cos_add_two_pi, Real.cos_pi]
  have s3 : Real.sin (2 * π * (3 / 2)) = 0 := by
    rw [show 2 * π * (3 / 2) = π + 2 * π by ring, Real.sin_add_two_pi, Real.sin_pi]
  have vre : nearRe centre = -59 / 64 := by simp [nearRe, hr, hψ, hA, c3]; norm_num
  have vim : nearIm centre = 0 := by simp [nearIm, hr, hψ, hA, s3]
  have dγ := dψ.add (dA.const_mul 3)
  have dre : HasFDerivAt nearRe (row ![27 / 64, -27 / 64, -27 / 64, 27 / 64]) centre := by
    refine ((((dr.const_mul (3 / 4)).const_sub 1).mul (dψ.const_mul (2 * π)).cos).add
      ((dr.mul_const (4⁻¹ : ℝ)).mul (dγ.const_mul (2 * π)).cos)).congr_fderiv ?_
    ext v; simp [row_apply, hr, hψ, hA, c3, s3]; ring
  have dim : HasFDerivAt nearIm
      (row ![177 * π / 64, 39 * π / 64, -(39 * π / 64), -(177 * π / 64)]) centre := by
    refine ((((dr.const_mul (3 / 4)).const_sub 1).mul (dψ.const_mul (2 * π)).sin).add
      ((dr.mul_const (4⁻¹ : ℝ)).mul (dγ.const_mul (2 * π)).sin)).congr_fderiv ?_
    ext v; simp [row_apply, hr, hψ, hA, c3, s3]; ring
  have hs : 0 < Real.sqrt 615 := by positivity
  have hroot : Real.sqrt (1 - (nearRe centre ^ 2 + nearIm centre ^ 2)) = Real.sqrt 615 / 64 := by
    rw [vre, vim, show (1 : ℝ) - ((-59 / 64) ^ 2 + 0 ^ 2) = 615 / 64 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have dR : HasFDerivAt (fun y => Real.sqrt (1 - (nearRe y ^ 2 + nearIm y ^ 2)))
      (row fun j => 59 / (2 * Real.sqrt 615) * ![27 / 32, -27 / 32, -27 / 32, 27 / 32] j)
      centre := by
    refine ((((dre.pow 2).add (dim.pow 2)).const_sub 1).sqrt
      (by rw [Pi.add_apply, vre, vim]; norm_num)).congr_fderiv ?_
    ext v
    have hroot' : Real.sqrt (615 / 4096) = Real.sqrt 615 / 64 := by
      rw [Real.sqrt_div (by norm_num), show (4096 : ℝ) = 64 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    simp [row_apply, vre, vim]
    norm_num [hroot']
    field_simp
  have dθ := (dA.add ((dψ.const_mul 2).mul_const (3⁻¹ : ℝ))).const_mul (2 * π)
  have vθ : 2 * π * (nearAngle centre + 2 * height (normalise centre) * (3⁻¹ : ℝ)) = 2 * π := by
    rw [hA, hψ]; ring
  have key : ∀ {f : EuclideanSpace ℝ (Fin 4) → ℝ} {f' : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ},
      HasFDerivAt f f' centre →
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => (∑ j, y j) * f y)
        (f' + f centre • row ![1, 1, 1, 1]) centre := fun hf =>
    (dS.mul hf).congr_fderiv (by rw [hS, one_smul])
  change HasFDerivAt _ (row (jacobian i)) centre
  fin_cases i
  · refine (key (dR.mul dθ.cos)).congr_fderiv ?_
    ext v
    simp only [Pi.add_apply, Pi.mul_apply, vθ]
    simp [row_apply, jacobian, hroot]
    field_simp
    ring
  · refine (key (dR.mul dθ.sin)).congr_fderiv ?_
    ext v
    simp only [Pi.add_apply, Pi.mul_apply, vθ]
    simp [row_apply, jacobian, hroot]
    ring
  · refine (key dre).congr_fderiv ?_
    ext v; simp [row_apply, jacobian, vre]; ring
  · refine (key dim).congr_fderiv ?_
    ext v; simp [row_apply, jacobian, vim]

/-- The extension is differentiable at the barycentre, with the matrix `jacobian` of positive
determinant as derivative, and continuous near it. -/
theorem hasFDerivAt_coneMap :
    HasFDerivAt coneMap (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) jacobian) centre ∧
      ∀ᶠ y in 𝓝 centre, ContinuousAt coneMap y := by
  obtain ⟨hS, hu, hρ, -, -, -⟩ := values_at_centre
  have hcS : Continuous fun y : EuclideanSpace ℝ (Fin 4) => ∑ j, y j := by fun_prop
  have hn : ∀ y : EuclideanSpace ℝ (Fin 4), (∑ j, y j) ≠ 0 → ∀ i,
      ContinuousAt (fun y => normalise y i) y := fun y hy i =>
    (PiLp.continuous_apply 2 _ i).continuousAt.mul (hcS.continuousAt.inv₀ hy)
  have hprism : ∀ y : EuclideanSpace ℝ (Fin 4), (∑ j, y j) ≠ 0 →
      ContinuousAt (fun y => prism (normalise y)) y := fun y hy => continuousAt_pi.2 fun i => by
    fin_cases i
    exacts [(hn y hy 0).add (hn y hy 3), hn y hy 1, hn y hy 2]
  have h0 : (∑ j, centre j) ≠ 0 := by rw [hS]; norm_num
  have hev : ∀ᶠ y in 𝓝 centre, ((∑ j, y j) ≠ 0 ∧ size (prism (normalise y)) ≠ 0) ∧
      min (prism (normalise y) 1) (prism (normalise y) 2) < prism (normalise y) 0 := by
    refine ((hcS.continuousAt.eventually_ne h0).and ?_).and ?_
    · exact ((continuous_size.continuousAt).comp (hprism _ h0)).eventually_ne
        (by simp only [Function.comp_apply, hρ]; norm_num)
    · have hc : ContinuousAt (fun y => prism (normalise y) 0 -
          min (prism (normalise y) 1) (prism (normalise y) 2)) centre := by
        have := hprism _ h0
        exact ((continuous_apply 0).sub
            ((continuous_apply 1).min (continuous_apply 2))).continuousAt.comp
          this
      filter_upwards [hc.eventually (lt_mem_nhds (a := 0) (by simp [prism, hu]))] with y hy
      linarith
  have heq : nearMap =ᶠ[𝓝 centre] coneMap := by
    filter_upwards [hev] with y hy
    have ha : ang (prism (normalise y)) = nearAngle y := by
      rw [ang, if_pos hy.2.le, nearAngle, div_eq_mul_inv]; rfl
    have hre : (wPart (prism (normalise y)) (height (normalise y))).re = nearRe y := by
      rw [wPart, mul_add, mul_left_comm, ← turn_add, ha, mul_comm, Complex.add_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, turn_re, turn_re]
      rfl
    have him : (wPart (prism (normalise y)) (height (normalise y))).im = nearIm y := by
      rw [wPart, mul_add, mul_left_comm, ← turn_add, ha, mul_comm, Complex.add_im,
        Complex.im_ofReal_mul, Complex.im_ofReal_mul, turn_im, turn_im]
      rfl
    have hn2 : ‖wPart (prism (normalise y)) (height (normalise y))‖ ^ 2 =
        nearRe y ^ 2 + nearIm y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
    ext i
    fin_cases i <;>
      simp [nearMap, coneMap, spherePoint, zPart, hre, him, hn2, ha, turn_re, turn_im]
  refine ⟨(EuclideanSpace.hasFDerivAt_toEuclideanCLM hasFDerivAt_nearMap).congr_of_eventuallyEq
    heq.symm, ?_⟩
  filter_upwards [hev, heq.eventuallyEq_nhds] with y hy he
  refine ContinuousAt.congr ?_ he
  have hP := hprism y hy.1.1
  have h1 : ∀ i, ContinuousAt (fun y => normalise y i) y := hn y hy.1.1
  have hh : ContinuousAt (fun y => height (normalise y)) y := by unfold height; fun_prop
  have hr : ContinuousAt (fun y => rad (prism (normalise y))) y :=
    continuous_rad.continuousAt.comp hP
  have hA : ContinuousAt nearAngle y := by
    unfold nearAngle
    exact ((h1 1).sub (h1 2)).mul ((continuousAt_const.mul
      (continuous_size.continuousAt.comp hP)).inv₀ (mul_ne_zero (by norm_num) hy.1.2))
  have hre : ContinuousAt nearRe y := by unfold nearRe; fun_prop
  have him : ContinuousAt nearIm y := by unfold nearIm; fun_prop
  refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
  fin_cases i <;> dsimp <;> fun_prop

/-- The tetrahedron in barycentric coordinates at the vertices `1`, `2`, `3` has at its barycentre
the local sign `1` for the orientation of the sphere. -/
theorem exists_map_hasLocalSign :
    ∃ g : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ (y : EuclideanSpace ℝ (Fin 3)) (x : truncatedTetrahedron (triangulation.ideal ())),
        (∀ i : Fin 3, (x : Fin 4 → ℝ) i.succ = y i) →
          g y = (triangulation.homeo (Quot.mk _ ⟨(), x⟩) :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
        (Manifold.sphereOrientation 3).HasLocalSign g (WithLp.toLp 2 fun _ => 1 / 4) 1 := by
  classical
  let g : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun y =>
    if h : ∀ i, 0 ≤ ConeSign.bary y i then
      triangulation.homeo (Quot.mk _ ⟨(), ⟨(ConeSign.bary y).ofLp, ⟨h, by
        simp [ConeSign.bary, Fin.sum_univ_four]; ring⟩, fun _ hI => hI.elim⟩⟩)
    else triangulation.homeo (Quot.mk _ ⟨(), point 1 0 0 0
      ⟨zero_le_one, le_rfl, le_rfl, le_rfl⟩ (by ring)⟩)
  refine ⟨g, fun y x hx => ?_, ?_⟩
  · have hb : (ConeSign.bary y).ofLp = (x : Fin 4 → ℝ) := by
      have hs := x.2.1.2
      rw [Fin.sum_univ_four] at hs
      have h1 : (x : Fin 4 → ℝ) 1 = y 0 := hx 0
      have h2 : (x : Fin 4 → ℝ) 2 = y 1 := hx 1
      have h3 : (x : Fin 4 → ℝ) 3 = y 2 := hx 2
      funext i
      fin_cases i <;> simp [ConeSign.bary, h1, h2, h3]
      linarith
    have hpos : ∀ i, 0 ≤ ConeSign.bary y i := fun i => by
      show 0 ≤ (ConeSign.bary y).ofLp i
      rw [hb]; exact x.2.1.1 i
    simp only [g, dif_pos hpos]
    have key : ∀ z : Point, z = x →
        (triangulation.homeo (Quot.mk _ ⟨(), z⟩) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          triangulation.homeo (Quot.mk _ ⟨(), x⟩) := fun z hz => by rw [hz]
    exact key _ (Subtype.ext hb)
  · refine ConeSign.hasLocalSign_of_det_pos hasFDerivAt_coneMap.1 hasFDerivAt_coneMap.2 ?_ ?_
      (by rw [Matrix.det_toEuclideanCLM]; exact det_jacobian_pos)
    · filter_upwards [lt_mem_nhds one_pos] with r hr
      have hn : normalise (r • centre) = normalise centre := by
        funext i
        simp [normalise, centre]
        field_simp
      show coneMap (r • centre) = r • coneMap centre
      simp only [coneMap, hn, smul_smul]
      congr 1
      simp [centre]
      ring
    · have hev : ∀ᶠ y in 𝓝 (WithLp.toLp 2 fun _ : Fin 3 => (1 / 4 : ℝ)),
          ∀ i, 0 < ConeSign.bary y i := eventually_all.2 fun i =>
        ((PiLp.continuous_apply 2 _ i).comp
          ConeSign.continuous_bary).continuousAt.eventually
          (lt_mem_nhds (by fin_cases i <;> simp [ConeSign.bary] <;> norm_num))
      filter_upwards [hev] with y hy
      have e1 : (∑ j, ConeSign.bary y j) = 1 := by
        simp [ConeSign.bary, Fin.sum_univ_four]; ring
      have e : normalise (ConeSign.bary y) = (ConeSign.bary y).ofLp := by
        funext i
        simp only [normalise, e1, inv_one, mul_one]
      simp only [g, dif_pos fun i => (hy i).le]
      conv_rhs => rw [coneMap, e, e1, one_smul]
      rfl

end QuantumTeichmuller.TrefoilSphere

end
