/-
The cylinder coordinates of the half-plane around a point, and the coordinate ball of the kink.
-/
import Canon.Lemmas.Skein.BoundaryKink.Defs
import Canon.Lemmas.Skein.Kink.Chart

/-!
# The coordinate ball of the kink at the boundary

The wrapping `Skein.BoundaryKink.cyl` of the plane around the point `(1, 0)` of the open
half-plane is, in the coordinates `(log x₀, x₁)`, the exponential polar covering
`Skein.Kink.cover` after an affine change of variables.  So two points of the plane have the
same image exactly when their first coordinates agree and their second coordinates differ by a
multiple of `64`, and the map `Skein.BoundaryKink.kinkBall` is an oriented coordinate ball of
the thickened half-plane.

## Main statements

* `Skein.BoundaryKink.cyl_eq_iff`: the fibres of the wrapping.
* `Skein.BoundaryKink.isOrientedBall_kinkBall`: the coordinate ball of the kink.
* `Skein.BoundaryKink.kinkBall_eq_iff`: two points of the plane with heights have the same image
  as the point `(u, v, z)` of the standard ball exactly when their coordinates are its
  coordinates, up to the period.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.BoundaryKink

open HalfPlaneBand

/-! ### The wrapping and the exponential polar covering -/

/-- The point of the source of the exponential polar covering over the cylinder coordinates
`(a, b)`, at the height `h`. -/
def lift (a b h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[48 - 3 * (a + b) / 2, 48 - 3 * (b - a) / 2, h]

/-- The first coordinate of the lifted point. -/
theorem lift_apply_zero (a b h : ℝ) : lift a b h 0 = 48 - 3 * (a + b) / 2 := by
  simp [lift]

/-- The second coordinate of the lifted point. -/
theorem lift_apply_one (a b h : ℝ) : lift a b h 1 = 48 - 3 * (b - a) / 2 := by
  simp [lift]

/-- The third coordinate of the lifted point. -/
theorem lift_apply_two (a b h : ℝ) : lift a b h 2 = h := by
  simp [lift]

/-- The first coordinate of the exponential polar covering over cylinder coordinates. -/
theorem cover_lift_zero (a b h : ℝ) :
    Kink.cover (lift a b h) 0 = -(exp (-(π / 32 * a)) * cos (π / 32 * b)) := by
  rw [Kink.cover_apply_zero]
  have e1 : π / 96 * (lift a b h 0 - lift a b h 1) = -(π / 32 * a) := by
    rw [lift_apply_zero, lift_apply_one]
    ring
  have e2 : π / 96 * (lift a b h 0 + lift a b h 1) = π - π / 32 * b := by
    rw [lift_apply_zero, lift_apply_one]
    ring
  rw [e1, e2, cos_pi_sub]
  ring

/-- The second coordinate of the exponential polar covering over cylinder coordinates. -/
theorem cover_lift_one (a b h : ℝ) :
    Kink.cover (lift a b h) 1 = exp (-(π / 32 * a)) * sin (π / 32 * b) := by
  rw [Kink.cover_apply_one]
  have e1 : π / 96 * (lift a b h 0 - lift a b h 1) = -(π / 32 * a) := by
    rw [lift_apply_zero, lift_apply_one]
    ring
  have e2 : π / 96 * (lift a b h 0 + lift a b h 1) = π - π / 32 * b := by
    rw [lift_apply_zero, lift_apply_one]
    ring
  rw [e1, e2, sin_pi_sub]

/-- The third coordinate of the exponential polar covering over cylinder coordinates. -/
theorem cover_lift_two (a b h : ℝ) : Kink.cover (lift a b h) 2 = h := by
  rw [Kink.cover_apply_two, lift_apply_two]

/-- The first coordinate of a point in cylinder coordinates, through the covering. -/
theorem cylX_eq (a b : ℝ) : cylX a b = exp (Kink.cover (lift a b 0) 0) := by
  rw [cover_lift_zero, cylX]

/-- The second coordinate of a point in cylinder coordinates, through the covering. -/
theorem cylY_eq (a b : ℝ) : cylY a b = Kink.cover (lift a b 0) 1 := by
  rw [cover_lift_one, cylY]

/-- **The fibres of the wrapping.**  Two points of the plane have the same image in the
half-plane exactly when their first coordinates agree and their second coordinates differ by a
multiple of `64`. -/
theorem cyl_eq_iff {a b a' b' : ℝ} :
    cyl a b = cyl a' b' ↔ a = a' ∧ ∃ k : ℤ, b' = b + 64 * k := by
  have key : cyl a b = cyl a' b' ↔ Kink.cover (lift a b 0) = Kink.cover (lift a' b' 0) := by
    rw [cyl, cyl, pt_eq_iff, max_eq_left (cylX_pos a b).le, max_eq_left (cylX_pos a' b').le,
      cylX_eq, cylX_eq, cylY_eq, cylY_eq]
    constructor
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i
      · exact exp_injective h0
      · exact h1
      · change Kink.cover (lift a b 0) 2 = Kink.cover (lift a' b' 0) 2
        rw [cover_lift_two, cover_lift_two]
    · intro h
      rw [h]
      exact ⟨rfl, rfl⟩
  rw [key, Kink.cover_eq_iff, Kink.mem_lattice_iff]
  constructor
  · rintro ⟨k, h0, h1, -⟩
    rw [PiLp.sub_apply, lift_apply_zero, lift_apply_zero] at h0
    rw [PiLp.sub_apply, lift_apply_one, lift_apply_one] at h1
    refine ⟨by linarith, k, by linarith⟩
  · rintro ⟨rfl, k, rfl⟩
    refine ⟨k, ?_, ?_, ?_⟩
    · rw [PiLp.sub_apply, lift_apply_zero, lift_apply_zero]
      ring
    · rw [PiLp.sub_apply, lift_apply_one, lift_apply_one]
      ring
    · rw [PiLp.sub_apply, lift_apply_two, lift_apply_two, sub_zero]

/-- The wrapping has the period `64` in its second variable. -/
theorem cyl_add (a b : ℝ) : cyl a (b + 64) = cyl a b :=
  (cyl_eq_iff.2 ⟨rfl, 1, by push_cast; ring⟩).symm

/-- The wrapping has the period `64` in its second variable. -/
theorem cyl_sub (a b : ℝ) : cyl a (b - 64) = cyl a b := by
  rw [← cyl_add a (b - 64), sub_add_cancel]

/-! ### The coordinate ball -/

/-- The linear part of the change of variables from the coordinate ball of the kink to the
source of the exponential polar covering: `(u, v, z) ↦ (-3 u, -3 v, z + v - u)`. -/
def kinkLin : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((-3 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    ((-3 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) -
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

/-- The first coordinate of the linear change of variables. -/
theorem kinkLin_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : kinkLin p 0 = -3 * p 0 := by
  simp [kinkLin]

/-- The second coordinate of the linear change of variables. -/
theorem kinkLin_apply_one (p : EuclideanSpace ℝ (Fin 3)) : kinkLin p 1 = -3 * p 1 := by
  simp [kinkLin]

/-- The third coordinate of the linear change of variables. -/
theorem kinkLin_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    kinkLin p 2 = p 2 + p 1 - p 0 := by
  simp [kinkLin]

/-- The linear change of variables has determinant `9`. -/
theorem det_kinkLin : kinkLin.det = 9 := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, kinkLin_apply_zero, kinkLin_apply_one, kinkLin_apply_two]
  norm_num

/-- The change of variables from the coordinate ball of the kink to the source of the
exponential polar covering. -/
theorem lift_eq (p : EuclideanSpace ℝ (Fin 3)) :
    lift (p 0 - p 1) (p 0 + p 1) (p 2 + (p 1 - p 0)) =
      (!₂[48, 48, 0] : EuclideanSpace ℝ (Fin 3)) + kinkLin p := by
  have h0 : (!₂[48, 48, 0] : EuclideanSpace ℝ (Fin 3)) 0 = 48 := by simp
  have h1 : (!₂[48, 48, 0] : EuclideanSpace ℝ (Fin 3)) 1 = 48 := by simp
  have h2 : (!₂[48, 48, 0] : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by simp
  ext i
  fin_cases i
  · change lift (p 0 - p 1) (p 0 + p 1) (p 2 + (p 1 - p 0)) 0 =
      (!₂[48, 48, 0] : EuclideanSpace ℝ (Fin 3)) 0 + kinkLin p 0
    rw [lift_apply_zero, kinkLin_apply_zero, h0]
    ring
  · change lift (p 0 - p 1) (p 0 + p 1) (p 2 + (p 1 - p 0)) 1 =
      (!₂[48, 48, 0] : EuclideanSpace ℝ (Fin 3)) 1 + kinkLin p 1
    rw [lift_apply_one, kinkLin_apply_one, h1]
    ring
  · change lift (p 0 - p 1) (p 0 + p 1) (p 2 + (p 1 - p 0)) 2 =
      (!₂[48, 48, 0] : EuclideanSpace ℝ (Fin 3)) 2 + kinkLin p 2
    rw [lift_apply_two, kinkLin_apply_two, h2]
    ring

/-- The coordinate ball of the kink is the coordinate ball `halfPlaneBall` of the half-plane
after the exponential polar covering and an affine change of variables. -/
theorem kinkBall_eq (p : EuclideanSpace ℝ (Fin 3)) :
    kinkBall p = halfPlaneBall
      (Kink.cover ((!₂[48, 48, 0] : EuclideanSpace ℝ (Fin 3)) + kinkLin p)) := by
  rw [← lift_eq, halfPlaneBall_eq_band]
  refine Prod.ext ?_ ?_
  · change cyl (p 0 - p 1) (p 0 + p 1) =
      pt (exp (Kink.cover (lift (p 0 - p 1) (p 0 + p 1) (p 2 + (p 1 - p 0))) 0))
        (Kink.cover (lift (p 0 - p 1) (p 0 + p 1) (p 2 + (p 1 - p 0))) 1)
    rw [cyl, cylX_eq, cylY_eq, cover_lift_zero, cover_lift_zero, cover_lift_one, cover_lift_one]
  · change p 2 + (p 1 - p 0) =
      Kink.cover (lift (p 0 - p 1) (p 0 + p 1) (p 2 + (p 1 - p 0))) 2
    rw [cover_lift_two]

/-- Two points of the coordinate ball of the kink with the same image, the first one in the
standard ball, and the second given by its cylinder coordinates. -/
theorem kinkBall_eq_iff {p : EuclideanSpace ℝ (Fin 3)} {a b h : ℝ} :
    kinkBall p = (cyl a b, h) ↔
      p 0 - p 1 = a ∧ (∃ k : ℤ, b = p 0 + p 1 + 64 * k) ∧ p 2 + (p 1 - p 0) = h := by
  rw [kinkBall, Prod.mk.injEq, cyl_eq_iff, and_assoc]

/-- **The coordinate ball of the kink** is an oriented coordinate ball of the thickened
half-plane. -/
theorem isOrientedBall_kinkBall :
    IsOrientedBall (thickenedOrientation halfPlaneOrientation) kinkBall := by
  have he : kinkBall = fun p => halfPlaneBall
      (Kink.cover ((!₂[48, 48, 0] : EuclideanSpace ℝ (Fin 3)) + kinkLin p)) := funext kinkBall_eq
  obtain ⟨h1, h2, -⟩ := isOrientedBall_halfPlaneBall
  have haff : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) =>
      (!₂[48, 48, 0] : EuclideanSpace ℝ (Fin 3)) + kinkLin p) :=
    contDiff_const.add kinkLin.contDiff
  have hf : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) =>
      Kink.cover ((!₂[48, 48, 0] : EuclideanSpace ℝ (Fin 3)) + kinkLin p)) :=
    Kink.contDiff_cover.comp haff
  refine ⟨?_, fun x => ?_, fun p hp q hq hpq => ?_⟩
  · rw [he]
    exact h1.comp hf.contMDiff
  · rw [he]
    have hder : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) =>
        (!₂[48, 48, 0] : EuclideanSpace ℝ (Fin 3)) + kinkLin p) kinkLin x :=
      kinkLin.hasFDerivAt.const_add _
    have hcov : HasFDerivAt Kink.cover
        (fderiv ℝ Kink.cover ((!₂[48, 48, 0] : EuclideanSpace ℝ (Fin 3)) + kinkLin x))
        ((!₂[48, 48, 0] : EuclideanSpace ℝ (Fin 3)) + kinkLin x) :=
      (Kink.contDiff_cover.differentiable (by simp) _).hasFDerivAt
    have hcomp := hcov.comp x hder
    have hdet : 0 < (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
        Kink.cover ((!₂[48, 48, 0] : EuclideanSpace ℝ (Fin 3)) + kinkLin p)) x).det := by
      have e : (fun p : EuclideanSpace ℝ (Fin 3) =>
          Kink.cover ((!₂[48, 48, 0] : EuclideanSpace ℝ (Fin 3)) + kinkLin p)) =
          Kink.cover ∘ fun p => (!₂[48, 48, 0] : EuclideanSpace ℝ (Fin 3)) + kinkLin p := rfl
      rw [e, hcomp.fderiv]
      have e' : ((fderiv ℝ Kink.cover
          ((!₂[48, 48, 0] : EuclideanSpace ℝ (Fin 3)) + kinkLin x)).comp kinkLin).det =
          (fderiv ℝ Kink.cover ((!₂[48, 48, 0] : EuclideanSpace ℝ (Fin 3)) + kinkLin x)).det *
            kinkLin.det := LinearMap.det_comp _ _
      rw [e', det_kinkLin]
      exact mul_pos (Kink.det_fderiv_cover_pos _) (by norm_num)
    have h3 := Manifold.Orientation.preservesAt_ofModel_of_det_pos
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) hdet
    exact Manifold.Orientation.PreservesAt.comp
      (f := fun p : EuclideanSpace ℝ (Fin 3) =>
        Kink.cover ((!₂[48, 48, 0] : EuclideanSpace ℝ (Fin 3)) + kinkLin p))
      (g := halfPlaneBall) (x := x) (h2 _) h3 (h1.mdifferentiableAt (by simp))
      (hf.contMDiff.mdifferentiableAt (by simp))
  · have h := kinkBall_eq_iff.1 (show kinkBall p = (cyl (q 0 - q 1) (q 0 + q 1),
      q 2 + (q 1 - q 0)) from hpq)
    obtain ⟨ha, ⟨k, hk⟩, hh⟩ := h
    have hp0 := abs_le.1 (hp 0)
    have hp1 := abs_le.1 (hp 1)
    have hq0 := abs_le.1 (hq 0)
    have hq1 := abs_le.1 (hq 1)
    have hk0 : k = 0 := by
      have h1 : (64 : ℝ) * k ≤ 12 := by linarith
      have h2 : (-12 : ℝ) ≤ 64 * k := by linarith
      have h3 : (k : ℝ) < 1 := by linarith
      have h4 : (-1 : ℝ) < k := by linarith
      have h5 : k < 1 := by exact_mod_cast h3
      have h6 : -1 < k := by exact_mod_cast h4
      omega
    rw [hk0] at hk
    simp only [Int.cast_zero, mul_zero, add_zero] at hk
    ext i
    fin_cases i
    · change p 0 = q 0
      linarith
    · change p 1 = q 1
      linarith
    · change p 2 = q 2
      linarith

end Skein.BoundaryKink
