/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CrossChart
import Canon.Lemmas.Skein.Wall.HalfBallImplant

/-!
# The chart of the crossing at the boundary in rotated coordinates

The chart `Skein.crossHalfPlane` of the crossing of two strands at the boundary is, in the
rotated coordinates `d = p₁ - p₀` and `s = p₀ + p₁` of the plane and as long as `|d| ≤ 6`, the
map `(d, s) ↦ (11/8 - d / 16, twistCoord d s)`.  This file studies that map for all `d`, without
the compression that `Skein.crossHalfPlane` needs to be a global chart: it is a diffeomorphism
of the plane onto the strip `|x₁| < √2`, and it sends the half-plane `d ≤ 22` into the closed
half-plane `x₀ ≥ 0`.  In these coordinates the cap which a smoothing of the crossing leaves is a
graph over the second coordinate, as is the standard cap, so that one can be moved to the other.

## Main definitions

* `Skein.twistPlane`: the map `(d, s) ↦ (11/8 - d / 16, twistCoord d s)` of the plane.
* `Skein.twistChart`: the same map, into the closed half-plane.
* `Skein.twistBox ψ f`: the map `twistChart × id` followed by a chart `ψ × f` at the boundary of
  a surface.

## Main statements

* `Skein.twistCoord_mul_smoothAbs_div`: the inverse of `twistCoord d`.
* `Skein.isLocalDiffeomorphAt_twistPlane`: `twistPlane` is a local diffeomorphism.
* `Skein.IsOrientedHalfDisc.isLocalDiffeomorphAt_twistBox`,
  `Skein.IsOrientedHalfDisc.injOn_twistBox`: in a chart at the boundary of a surface, the map
  is a local diffeomorphism where `d < 22` and injective where `-26 ≤ d ≤ 22`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open HalfPlaneBand

/-- The chart of the crossing at the boundary in the rotated coordinates `(d, s)`, as a map of
the plane: `(d, s) ↦ (11/8 - d / 16, twistCoord d s)`. -/
def twistPlane (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[11 / 8 - z 0 / 16, twistCoord (z 0) (z 1)]

/-- The chart of the crossing at the boundary in the rotated coordinates `(d, s)`, as a map into
the closed half-plane: `(d, s) ↦ (11/8 - d / 16, twistCoord d s)` where `d ≤ 22`. -/
def twistChart (z : EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 2 :=
  pt (11 / 8 - z 0 / 16) (twistCoord (z 0) (z 1))

/-- The first coordinate of the map `twistPlane`. -/
@[simp]
theorem twistPlane_zero (z : EuclideanSpace ℝ (Fin 2)) : twistPlane z 0 = 11 / 8 - z 0 / 16 :=
  rfl

/-- The first coordinate of a point of the chart, where `d ≤ 22`. -/
theorem twistChart_val_zero {z : EuclideanSpace ℝ (Fin 2)} (hz : z 0 ≤ 22) :
    (twistChart z).val 0 = 11 / 8 - z 0 / 16 := by
  rw [twistChart, pt_val_zero, max_eq_left (by linarith)]

/-- The second coordinate of a point of the chart. -/
theorem twistChart_val_one (z : EuclideanSpace ℝ (Fin 2)) :
    (twistChart z).val 1 = twistCoord (z 0) (z 1) := by
  rw [twistChart, pt_val_one]

/-! ### The inverse of the map of the plane -/

/-- The second coordinate of the chart is inverted, in its second variable, by
`x ↦ x * smoothAbs d / √(2 - x²)` on the interval `x² < 2`. -/
theorem twistCoord_mul_smoothAbs_div (d : ℝ) {x : ℝ} (hx : x ^ 2 < 2) :
    twistCoord d (x * smoothAbs d / √(2 - x ^ 2)) = x := by
  have ha := smoothAbs_pos d
  have h2 : 0 < 2 - x ^ 2 := by linarith
  have hs := Real.sqrt_pos.2 h2
  have hsq : √(2 - x ^ 2) ^ 2 = 2 - x ^ 2 := Real.sq_sqrt h2.le
  have h3 : (x * smoothAbs d / √(2 - x ^ 2)) ^ 2 + smoothAbs d ^ 2 =
      (√2 * smoothAbs d / √(2 - x ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsq]
    field_simp
    ring
  rw [twistCoord_eq, h3, Real.sqrt_sq (by positivity)]
  field_simp

/-- The inverse of the map `twistPlane`, defined on the strip `x₁² < 2`. -/
def twistPlaneInv (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[22 - 16 * w 0, w 1 * smoothAbs (22 - 16 * w 0) / √(2 - w 1 ^ 2)]

/-- The inverse after the map. -/
theorem twistPlaneInv_twistPlane (z : EuclideanSpace ℝ (Fin 2)) :
    twistPlaneInv (twistPlane z) = z := by
  have h0 : 22 - 16 * (11 / 8 - z 0 / 16) = z 0 := by ring
  ext i
  fin_cases i
  · change 22 - 16 * (11 / 8 - z 0 / 16) = z 0
    exact h0
  · change twistCoord (z 0) (z 1) * smoothAbs (22 - 16 * (11 / 8 - z 0 / 16)) /
      √(2 - twistCoord (z 0) (z 1) ^ 2) = z 1
    rw [h0, twistCoord_mul_smoothAbs_div_sqrt]

/-- The map after the inverse, on the strip. -/
theorem twistPlane_twistPlaneInv {w : EuclideanSpace ℝ (Fin 2)} (hw : w 1 ^ 2 < 2) :
    twistPlane (twistPlaneInv w) = w := by
  ext i
  fin_cases i
  · change 11 / 8 - (22 - 16 * w 0) / 16 = w 0
    ring
  · change twistCoord (22 - 16 * w 0)
      (w 1 * smoothAbs (22 - 16 * w 0) / √(2 - w 1 ^ 2)) = w 1
    exact twistCoord_mul_smoothAbs_div _ hw

/-- The map `twistPlane` is injective. -/
theorem injective_twistPlane : Function.Injective twistPlane :=
  Function.LeftInverse.injective twistPlaneInv_twistPlane

/-- The map `twistPlane` is smooth. -/
theorem contDiff_twistPlane : ContDiff ℝ ∞ twistPlane := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => 11 / 8 - z 0 / 16
    fun_prop
  · change ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => twistCoord (z 0) (z 1)
    exact contDiff_twistCoord_comp (by fun_prop) (by fun_prop)

/-- The strip `x₁² < 2` of the plane is open. -/
theorem isOpen_twistStrip : IsOpen {w : EuclideanSpace ℝ (Fin 2) | w 1 ^ 2 < 2} :=
  isOpen_lt (by fun_prop) continuous_const

/-- The inverse of the map `twistPlane` is smooth on the strip. -/
theorem contDiffOn_twistPlaneInv :
    ContDiffOn ℝ ∞ twistPlaneInv {w : EuclideanSpace ℝ (Fin 2) | w 1 ^ 2 < 2} := by
  intro w hw
  have hw' : (0 : ℝ) < 2 - w 1 ^ 2 := by linarith [show w 1 ^ 2 < 2 from hw]
  refine ContDiffAt.contDiffWithinAt ?_
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · change ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) => 22 - 16 * w 0) w
    fun_prop
  · change ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) =>
      w 1 * smoothAbs (22 - 16 * w 0) / √(2 - w 1 ^ 2)) w
    have h1 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) => w 1) w := by fun_prop
    have h2 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) =>
        smoothAbs (22 - 16 * w 0)) w :=
      (contDiff_smoothAbs.comp (by fun_prop)).contDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) => √(2 - w 1 ^ 2)) w :=
      ContDiffAt.sqrt (by fun_prop) hw'.ne'
    exact (h1.mul h2).div h3 (Real.sqrt_pos.2 hw').ne'

/-- The map `twistPlane` takes its values in the strip. -/
theorem twistPlane_mem_strip (z : EuclideanSpace ℝ (Fin 2)) : twistPlane z 1 ^ 2 < 2 :=
  twistCoord_sq_lt_two _ _

/-- **The map `twistPlane` is a local diffeomorphism**: it is a diffeomorphism of the plane onto
the strip `x₁² < 2`. -/
theorem isLocalDiffeomorphAt_twistPlane (z : EuclideanSpace ℝ (Fin 2)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      twistPlane z :=
  ⟨{ toFun := twistPlane
     invFun := twistPlaneInv
     source := univ
     target := {w | w 1 ^ 2 < 2}
     map_source' := fun z _ => twistPlane_mem_strip z
     map_target' := fun _ _ => mem_univ _
     left_inv' := fun z _ => twistPlaneInv_twistPlane z
     right_inv' := fun _ hw => twistPlane_twistPlaneInv hw
     open_source := isOpen_univ
     open_target := isOpen_twistStrip
     contMDiffOn_toFun := contDiff_twistPlane.contMDiff.contMDiffOn
     contMDiffOn_invFun := contDiffOn_twistPlaneInv.contMDiffOn }, mem_univ _, fun _ _ => rfl⟩

/-! ### The map in a chart at the boundary of a surface -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

/-- The chart of the crossing at the boundary in the rotated coordinates `(d, s)`, thickened and
followed by a chart `ψ × f` at the boundary of a surface: the point `((d, s), h)` goes to
`(ψ (11/8 - d / 16, twistCoord d s), f h)`. -/
def twistBox (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × ℝ) : S × ℝ :=
  (ψ (twistChart z.1), f z.2)

/-- Where `-26 ≤ d ≤ 22` the chart takes its values in the standard half-disc. -/
theorem twistChart_mem_standardHalfDisc {z : EuclideanSpace ℝ (Fin 2)} (h1 : -26 ≤ z 0)
    (h2 : z 0 ≤ 22) : twistChart z ∈ standardHalfDisc := by
  have h3 : √2 < 3 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h4 := abs_lt.1 (abs_twistCoord_lt (z 0) (z 1))
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [twistChart_val_zero h2]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [twistChart_val_one]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The chart is injective where `d ≤ 22`. -/
theorem injOn_twistChart : InjOn twistChart {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ 22} := by
  intro z hz z' hz' h
  have h0 : (twistChart z).val 0 = (twistChart z').val 0 := by rw [h]
  have h1 : (twistChart z).val 1 = (twistChart z').val 1 := by rw [h]
  rw [twistChart_val_zero hz, twistChart_val_zero hz'] at h0
  rw [twistChart_val_one, twistChart_val_one] at h1
  refine injective_twistPlane ?_
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- **In a chart at the boundary of a surface the map is a local diffeomorphism** at the points
with `d < 22`, which it sends to interior points. -/
theorem IsOrientedHalfDisc.isLocalDiffeomorphAt_twistBox (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {z : EuclideanSpace ℝ (Fin 2) × ℝ} (hz : z.1 0 < 22) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (twistBox ψ f) z := by
  have hpos : 0 < twistPlane z.1 0 := by
    rw [twistPlane_zero]
    linarith
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map (ψ ∘ (𝓡∂ 2).symm) f) (twistPlane z.1, z.2) :=
    IsLocalDiffeomorphAt.prodMap (hψ.isLocalDiffeomorphAt_comp_symm hpos)
      (Manifold.isLocalDiffeomorph_of_deriv_ne_zero hf.1 (fun t => (hf.2 t).ne') _)
  have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map twistPlane (id : ℝ → ℝ)) (z.1, z.2) :=
    IsLocalDiffeomorphAt.prodMap (isLocalDiffeomorphAt_twistPlane z.1)
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph z.2)
  have h3 := IsLocalDiffeomorphAt.comp (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) h2 h1
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact h3

omit [FiniteDimensional ℝ E] in
/-- **In a chart at the boundary of a surface the map is injective** on the part
`-26 ≤ d ≤ 22`, which the plane chart sends into the standard half-disc. -/
theorem IsOrientedHalfDisc.injOn_twistBox (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) :
    InjOn (twistBox ψ f) {z : EuclideanSpace ℝ (Fin 2) × ℝ | -26 ≤ z.1 0 ∧ z.1 0 ≤ 22} := by
  rintro z ⟨hz1, hz2⟩ z' ⟨hz1', hz2'⟩ h
  have hmono : StrictMono f := strictMono_of_deriv_pos hf.2
  have e1 : ψ (twistChart z.1) = ψ (twistChart z'.1) := congrArg Prod.fst h
  have e2 : f z.2 = f z'.2 := congrArg Prod.snd h
  have e3 := hψ.2.2.1 (twistChart_mem_standardHalfDisc hz1 hz2)
    (twistChart_mem_standardHalfDisc hz1' hz2') e1
  exact Prod.ext (injOn_twistChart hz2 hz2' e3) (hmono.injective e2)

end Skein
