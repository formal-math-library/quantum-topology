/-
The open solid torus about the great circle, read into the tube of a knot.
-/
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumAxis

/-!
# Reading the tube of the great circle into a tube

The points of the sphere whose first coordinate is not `0` form the open solid torus
`Knot.SphereTube.tubeMap 0`.  Following it by a tube `T` of a knot gives `intoTube T`, which takes
the great circle `b = 0` to the knot and near the circle `a = 0` leaves every compact part of the
tube.

## Main definitions

* `Manifold3.CableSurgery.intoTube`

## Main results

* `Manifold3.CableSurgery.intoTube_tubeMap`, `Manifold3.CableSurgery.isLocalDiffeomorphAt_intoTube`
* `Manifold3.CableSurgery.eventually_exists_intoTube_eq`: near a point outside the tube, the points
  of the tube come from points near the circle `a = 0`.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open Metric Manifold3.WeightedAction Manifold3.TorusKnotSum Knot

noncomputable section

namespace Manifold3.CableSurgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The point of the tube with the angle of the first coordinate and the disc coordinate
`b / ‖a‖`. -/
def intoTube (T : Tube K) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  T 0 (Complex.arg (fstCoord x), sndCoord x / (‖fstCoord x‖ : ℂ))

/-- The tube of the great circle misses the circle `a = 0`. -/
theorem fstCoord_tubeMap_ne_zero (z : ℝ × ℂ) : fstCoord (SphereTube.tubeMap 0 z) ≠ 0 := by
  rw [fstCoord_tubeMap]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero (SphereTube.rho_pos z).ne'))
    (Complex.exp_ne_zero _)

/-- Every point off the circle `a = 0` lies in the tube of the great circle. -/
theorem exists_tubeMap_eq {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : fstCoord x ≠ 0) :
    ∃ z : ℝ × ℂ, SphereTube.tubeMap 0 z = x := by
  refine ⟨(Complex.arg (fstCoord x), sndCoord x / (‖fstCoord x‖ : ℂ)), ?_⟩
  set t := Complex.arg (fstCoord x)
  set w := sndCoord x / (‖fstCoord x‖ : ℂ)
  have hρ : 0 < (SphereTube.rho (t, w))⁻¹ := inv_pos.2 (SphereTube.rho_pos _)
  have h1 : (‖fstCoord x‖ : ℂ) * Complex.exp (t * Complex.I) = fstCoord x :=
    Complex.norm_mul_exp_arg_mul_I _
  have hn : (‖fstCoord x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
  rw [← ofPair_coord (SphereTube.tubeMap 0 (t, w)), fstCoord_tubeMap, sndCoord_tubeMap,
    ofPair_smul hρ, ← ofPair_smul (norm_pos_iff.2 hx), h1, show (‖fstCoord x‖ : ℂ) * w = sndCoord x
      from mul_div_cancel₀ _ hn, ofPair_coord]

/-- `intoTube` carries the tube of the great circle to the tube of the knot. -/
theorem intoTube_tubeMap (T : Tube K) (z : ℝ × ℂ) :
    intoTube T (SphereTube.tubeMap 0 z) = T 0 z := by
  obtain ⟨t, w⟩ := z
  have hρ : 0 < (SphereTube.rho (t, w))⁻¹ := inv_pos.2 (SphereTube.rho_pos _)
  have hx := fstCoord_tubeMap_ne_zero (t, w)
  obtain ⟨hn, harg⟩ : ‖fstCoord (SphereTube.tubeMap 0 (t, w))‖ = (SphereTube.rho (t, w))⁻¹ ∧
      Complex.arg (fstCoord (SphereTube.tubeMap 0 (t, w))) =
        Complex.arg (Complex.exp (t * Complex.I)) := by
    rw [fstCoord_tubeMap]
    exact ⟨by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      Complex.norm_exp_ofReal_mul_I, mul_one], Complex.arg_real_mul _ hρ⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Complex.arg (Complex.exp (t * Complex.I)) = t + m * (2 * Real.pi) := by
    rw [Complex.arg_exp_mul_I]
    exact ⟨-toIocDiv Real.two_pi_pos (-Real.pi) t, by
      rw [toIocMod, zsmul_eq_mul]
      push_cast
      ring⟩
  rw [intoTube, hn, harg, hm, sndCoord_tubeMap,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hρ.ne')]
  exact T.periodic_int 0 t m w

/-- Off the circle `a = 0` the map is a local diffeomorphism, which preserves orientation when
the tube does. -/
theorem isLocalDiffeomorphAt_intoTube (T : Tube K)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : fstCoord x ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (intoTube T) x ∧
      (T.PreservesOrientation (Manifold.sphereOrientation 3) →
        (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) (intoTube T)
          x) := by
  obtain ⟨z, rfl⟩ := exists_tubeMap_eq hx
  have hj : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (SphereTube.tubeMap 0) z :=
    (SphereTube.tube 0).isLocalDiffeomorphAt_self 0 z
  have he : intoTube T ∘ SphereTube.tubeMap 0 = T 0 := funext (intoTube_tubeMap T)
  have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (intoTube T) (SphereTube.tubeMap 0 z) :=
    Manifold.isLocalDiffeomorphAt_of_comp_right hj
      (by rw [he]; exact T.isLocalDiffeomorphAt_self 0 z)
  refine ⟨hd, fun hT => Manifold.Orientation.PreservesAt.of_comp_right
    (SphereTube.preservesOrientation_tube 0 0 z) (by rw [he]; exact hT 0 z)
    (hd.contMDiffAt.mdifferentiableAt (by simp)) (hj.contMDiffAt.mdifferentiableAt (by simp))⟩

/-- Off the circle `a = 0` the map is injective. -/
theorem injOn_intoTube (T : Tube K) : InjOn (intoTube T) {x | fstCoord x ≠ 0} := by
  intro x hx y hy h
  obtain ⟨⟨t, w⟩, rfl⟩ := exists_tubeMap_eq hx
  obtain ⟨⟨t', w'⟩, rfl⟩ := exists_tubeMap_eq hy
  rw [intoTube_tubeMap, intoTube_tubeMap] at h
  obtain ⟨-, rfl, m, hm⟩ := T.injective h
  rw [show t = t' + m * (2 * Real.pi) by linarith]
  exact (SphereTube.tube 0).periodic_int 0 t' m w

/-- The image of the points off the circle `a = 0` is the tube. -/
theorem image_intoTube (T : Tube K) : intoTube T '' {x | fstCoord x ≠ 0} = range (T 0) := by
  ext y
  constructor
  · rintro ⟨x, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨SphereTube.tubeMap 0 z, fstCoord_tubeMap_ne_zero z, intoTube_tubeMap T z⟩

/-- Near a point outside the tube, the points of the tube come from every neighbourhood of the
circle `a = 0`. -/
theorem eventually_exists_intoTube_eq (T : Tube K)
    {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U)
    (hU' : ∀ x, fstCoord x = 0 → x ∈ U) {y₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy₀ : y₀ ∉ range (T 0)) :
    ∀ᶠ y in 𝓝 y₀, y ∈ range (T 0) → ∃ x ∈ U, fstCoord x ≠ 0 ∧ intoTube T x = y := by
  have hcl : IsClosed (intoTube T '' Uᶜ) :=
    (hU.isClosed_compl.isCompact.image_of_continuousOn fun x hx =>
      ((isLocalDiffeomorphAt_intoTube T fun h => hx (hU' x h)).1.contMDiffAt.continuousAt
        ).continuousWithinAt).isClosed
  have hnot : y₀ ∉ intoTube T '' Uᶜ := fun ⟨x, _, h⟩ => hy₀ (h ▸ ⟨_, rfl⟩)
  filter_upwards [hcl.isOpen_compl.mem_nhds hnot] with y hy hyT
  rw [← image_intoTube T] at hyT
  obtain ⟨x, hx, rfl⟩ := hyT
  exact ⟨x, by_contra fun h => hy ⟨x, h, rfl⟩, hx, rfl⟩

end Manifold3.CableSurgery

end
