/-
The covering of the first solid torus of the Clifford splitting of the 3-sphere, and the curves of
the torus which run once along its core.
-/
import Canon.Lemmas.WRT.CliffordSplitting
import Canon.Lemmas.Skein.CoverTwist
import Canon.Lemmas.Skein.TorusCrossing
import Canon.Lemmas.Skein.TorusFrameCover
import Canon.Lemmas.Skein.TorusChart
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# The framing relation in the first solid torus of the Clifford splitting

The first solid torus `WRT.Clifford.lower` of the 3-sphere is covered by `ℝ³`: with
`s = √(1 + y² + z²)`, the point `(θ, y, z)` goes to the point with complex coordinates
`(√((s + 1) / (2 s)) e^{iθ}, (y - i z) / √(2 s (s + 1)))`.  The axis `y = z = 0` covers the core
circle, and in polar coordinates `(y, z) = r (cos φ, sin φ)` the covering is the two-sided collar
of the Clifford torus over the point `(e^{iθ}, e^{-iφ})` at the height `-1/r`.  This covering is
a cover with fibres the cosets of a subgroup (`Skein.IsLatticeCover`), and it preserves
orientation when the 3-sphere is oriented so that the two-sided collar does.

A band over the curve of slope `(1, -m)` of the torus, pushed into the solid torus, is covered by
a band which makes `m` turns about the axis, and sliding it to the axis is an isotopy.  Around
the axis the band with `m` turns and the flat band have the same core, so by the framing relation
their classes in the Kauffman bracket skein module differ by the factor `(-A³)^m`.

## Main definitions and results

* `WRT.Clifford.cover`, `WRT.Clifford.coverLattice`, `WRT.Clifford.isLatticeCover_cover`: the
  covering, its deck lattice, and the fact that it is a cover.
* `WRT.Clifford.coe_cover_polar`: the covering in polar coordinates is the two-sided collar.
* `WRT.Clifford.preserves_cover`: the covering preserves orientation.
* `WRT.Clifford.twistBand`, `WRT.Clifford.isBandFamilyMod_twistBand`: the bands with `m` turns.
* `WRT.Clifford.mk_link_twistBand`: turning a band about the axis multiplies its class by
  `(-A³)^m`.
* `WRT.Clifford.image_cover_twistBand`: the bands away from the axis cover the bands over the
  curves of slope `(1, -m)`.
* `WRT.Clifford.mk_collar_torusCurve`: in the skein module of the solid torus, the band over the
  curve of slope `(1, -m)` is `(-A³)^m` times the band over the curve of slope `(1, 0)`.
* `Skein.curveClass_torusCurve_eq_mk`: the class of a slope curve in the skein algebra of the
  torus is the class of the band over it between any two heights.
-/

open scoped Manifold ContDiff
open Metric Module Set

noncomputable section
namespace WRT
namespace Clifford

/-- The Euclidean space of dimension `4` has the dimension `3 + 1` over the real numbers. -/
local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-! ### The covering of the first solid torus -/

/-- The number `s = √(1 + y² + z²)` attached to the point `(θ, y, z)` of `ℝ³`. -/
def coverScale (p : EuclideanSpace ℝ (Fin 3)) : ℝ := √(1 + p 1 ^ 2 + p 2 ^ 2)

/-- The square of the scale. -/
theorem coverScale_sq (p : EuclideanSpace ℝ (Fin 3)) :
    coverScale p ^ 2 = 1 + p 1 ^ 2 + p 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The scale is at least one. -/
theorem one_le_coverScale (p : EuclideanSpace ℝ (Fin 3)) : 1 ≤ coverScale p := by
  rw [coverScale, Real.one_le_sqrt]
  nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]

/-- The covering of the first solid torus by `ℝ³`, as a map into `ℝ⁴`: with
`s = √(1 + y² + z²)`, the point `(θ, y, z)` goes to the point with complex coordinates
`(√((s + 1) / (2 s)) e^{iθ}, (y - i z) / √(2 s (s + 1)))`. -/
def coverFun (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[√((coverScale p + 1) / (2 * coverScale p)) * Real.cos (p 0),
    √((coverScale p + 1) / (2 * coverScale p)) * Real.sin (p 0),
    p 1 / √(2 * coverScale p * (coverScale p + 1)),
    -p 2 / √(2 * coverScale p * (coverScale p + 1))]

/-- The squared modulus of the first complex coordinate of a point of the covering. -/
theorem normSq₁_coverFun (p : EuclideanSpace ℝ (Fin 3)) :
    normSq₁ (coverFun p) = (coverScale p + 1) / (2 * coverScale p) := by
  have hs := one_le_coverScale p
  have h0 : 0 ≤ (coverScale p + 1) / (2 * coverScale p) := by positivity
  have e0 : coverFun p 0 = √((coverScale p + 1) / (2 * coverScale p)) * Real.cos (p 0) := rfl
  have e1 : coverFun p 1 = √((coverScale p + 1) / (2 * coverScale p)) * Real.sin (p 0) := rfl
  rw [normSq₁, e0, e1, mul_pow, mul_pow, Real.sq_sqrt h0]
  linear_combination ((coverScale p + 1) / (2 * coverScale p)) * Real.cos_sq_add_sin_sq (p 0)

/-- The squared modulus of the second complex coordinate of a point of the covering. -/
theorem normSq₂_coverFun (p : EuclideanSpace ℝ (Fin 3)) :
    normSq₂ (coverFun p) = (coverScale p - 1) / (2 * coverScale p) := by
  have hs := one_le_coverScale p
  have hsq := coverScale_sq p
  have h0 : 0 < 2 * coverScale p * (coverScale p + 1) := by positivity
  have e2 : coverFun p 2 = p 1 / √(2 * coverScale p * (coverScale p + 1)) := rfl
  have e3 : coverFun p 3 = -p 2 / √(2 * coverScale p * (coverScale p + 1)) := rfl
  rw [normSq₂, e2, e3, div_pow, div_pow, Real.sq_sqrt h0.le]
  field_simp
  nlinarith

/-- The covering has its values in the unit sphere. -/
theorem coverFun_mem_sphere (p : EuclideanSpace ℝ (Fin 3)) :
    coverFun p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have hs := one_le_coverScale p
  rw [mem_sphere_iff_normSq, normSq₁_coverFun, normSq₂_coverFun]
  field_simp
  ring

/-- The covering has its values in the first solid torus. -/
theorem coverFun_mem_lower (p : EuclideanSpace ℝ (Fin 3)) :
    (⟨coverFun p, coverFun_mem_sphere p⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ lower := by
  have hs := one_le_coverScale p
  rw [mem_lower_iff]
  change normSq₂ (coverFun p) < 1 / 2
  rw [normSq₂_coverFun, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The covering of the first solid torus of the 3-sphere by `ℝ³`: with `s = √(1 + y² + z²)`,
the point `(θ, y, z)` goes to the point with complex coordinates
`(√((s + 1) / (2 s)) e^{iθ}, (y - i z) / √(2 s (s + 1)))`.  The axis `y = z = 0` covers the core
circle, and the translation of `θ` by `2π` generates the deck transformations. -/
def cover (p : EuclideanSpace ℝ (Fin 3)) : lower :=
  ⟨⟨coverFun p, coverFun_mem_sphere p⟩, coverFun_mem_lower p⟩

/-- The covering, as a map into `ℝ⁴`. -/
theorem coe_cover (p : EuclideanSpace ℝ (Fin 3)) :
    ((cover p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      coverFun p := rfl

/-- The scale is smooth. -/
theorem contDiff_coverScale : ContDiff ℝ ∞ coverScale := by
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    contDiff_euclidean.1 contDiff_id 1
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    contDiff_euclidean.1 contDiff_id 2
  exact ((contDiff_const.add (h1.pow 2)).add (h2.pow 2)).sqrt fun p => by positivity

/-- The covering is smooth as a map into `ℝ⁴`. -/
theorem contDiff_coverFun : ContDiff ℝ ∞ coverFun := by
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    contDiff_euclidean.1 contDiff_id 0
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    contDiff_euclidean.1 contDiff_id 1
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    contDiff_euclidean.1 contDiff_id 2
  have hs := contDiff_coverScale
  have hpos : ∀ p : EuclideanSpace ℝ (Fin 3), 0 < coverScale p := fun p =>
    lt_of_lt_of_le one_pos (one_le_coverScale p)
  have hA : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      √((coverScale p + 1) / (2 * coverScale p)) :=
    ((hs.add contDiff_const).div (contDiff_const.mul hs) fun p => by
      have := hpos p
      positivity).sqrt fun p => by
        have := hpos p
        exact (div_pos (by linarith) (by linarith)).ne'
  have hD : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      √(2 * coverScale p * (coverScale p + 1)) :=
    ((contDiff_const.mul hs).mul (hs.add contDiff_const)).sqrt fun p => by
      have := hpos p
      positivity
  have hD0 : ∀ p : EuclideanSpace ℝ (Fin 3), √(2 * coverScale p * (coverScale p + 1)) ≠ 0 :=
    fun p => by
      have := hpos p
      exact (Real.sqrt_pos.2 (by positivity)).ne'
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hA.mul (Real.contDiff_cos.comp h0)
  · exact hA.mul (Real.contDiff_sin.comp h0)
  · exact h1.div hD hD0
  · exact h2.neg.div hD hD0

/-- The covering is smooth. -/
theorem contMDiff_cover : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ cover := by
  have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞
      (fun p : EuclideanSpace ℝ (Fin 3) =>
        (⟨coverFun p, coverFun_mem_sphere p⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    ContMDiff.codRestrict_sphere contDiff_coverFun.contMDiff _
  exact contMDiff_of_coe_eq (fun _ => rfl) h1

/-- A local inverse of the covering near the points of angle `θ₀`. -/
def coverInv (θ₀ : ℝ) (a : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[θ₀ + Real.arctan ((a 1 * Real.cos θ₀ - a 0 * Real.sin θ₀) /
      (a 0 * Real.cos θ₀ + a 1 * Real.sin θ₀)),
    2 * a 2 * √(1 - normSq₂ a) / (1 - 2 * normSq₂ a),
    -(2 * a 3 * √(1 - normSq₂ a) / (1 - 2 * normSq₂ a))]

/-- The local inverse undoes the covering at the points whose angle differs from `θ₀` by less
than a quarter turn. -/
theorem coverInv_coverFun {θ₀ : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : |p 0 - θ₀| < Real.pi / 2) : coverInv θ₀ (coverFun p) = p := by
  have hs := one_le_coverScale p
  have hspos : 0 < coverScale p := lt_of_lt_of_le one_pos hs
  have hA : 0 < √((coverScale p + 1) / (2 * coverScale p)) := Real.sqrt_pos.2 (by positivity)
  have hD : 0 < √(2 * coverScale p * (coverScale p + 1)) := Real.sqrt_pos.2 (by positivity)
  have e0 : coverFun p 0 = √((coverScale p + 1) / (2 * coverScale p)) * Real.cos (p 0) := rfl
  have e1 : coverFun p 1 = √((coverScale p + 1) / (2 * coverScale p)) * Real.sin (p 0) := rfl
  have e2 : coverFun p 2 = p 1 / √(2 * coverScale p * (coverScale p + 1)) := rfl
  have e3 : coverFun p 3 = -p 2 / √(2 * coverScale p * (coverScale p + 1)) := rfl
  have hn : 1 - normSq₂ (coverFun p) = (coverScale p + 1) / (2 * coverScale p) := by
    rw [normSq₂_coverFun]
    field_simp
    ring
  have hn' : 1 - 2 * normSq₂ (coverFun p) = 1 / coverScale p := by
    rw [normSq₂_coverFun]
    field_simp
    ring
  have hAD : √((coverScale p + 1) / (2 * coverScale p)) * coverScale p * 2 =
      √(2 * coverScale p * (coverScale p + 1)) := by
    have h2 : (0 : ℝ) ≤ coverScale p * 2 := by positivity
    calc √((coverScale p + 1) / (2 * coverScale p)) * coverScale p * 2
        = √((coverScale p + 1) / (2 * coverScale p)) * √((coverScale p * 2) ^ 2) := by
          rw [Real.sqrt_sq h2]
          ring
      _ = √((coverScale p + 1) / (2 * coverScale p) * (coverScale p * 2) ^ 2) :=
          (Real.sqrt_mul (by positivity) _).symm
      _ = √(2 * coverScale p * (coverScale p + 1)) := by
          congr 1
          field_simp
  have hcos : 0 < Real.cos (p 0 - θ₀) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 h).1], (abs_lt.1 h).2⟩
  ext i
  fin_cases i
  · show θ₀ + Real.arctan ((coverFun p 1 * Real.cos θ₀ - coverFun p 0 * Real.sin θ₀) /
      (coverFun p 0 * Real.cos θ₀ + coverFun p 1 * Real.sin θ₀)) = p 0
    have e : (coverFun p 1 * Real.cos θ₀ - coverFun p 0 * Real.sin θ₀) /
        (coverFun p 0 * Real.cos θ₀ + coverFun p 1 * Real.sin θ₀) = Real.tan (p 0 - θ₀) := by
      have hc' : Real.cos (p 0) * Real.cos θ₀ + Real.sin (p 0) * Real.sin θ₀ ≠ 0 := by
        rw [← Real.cos_sub]
        exact hcos.ne'
      have hden : √((coverScale p + 1) / (2 * coverScale p)) * Real.cos (p 0) * Real.cos θ₀ +
          √((coverScale p + 1) / (2 * coverScale p)) * Real.sin (p 0) * Real.sin θ₀ =
          √((coverScale p + 1) / (2 * coverScale p)) *
            (Real.cos (p 0) * Real.cos θ₀ + Real.sin (p 0) * Real.sin θ₀) := by ring
      rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, e0, e1,
        div_eq_div_iff (by rw [hden]; exact mul_ne_zero hA.ne' hc') hc']
      ring
    rw [e, Real.arctan_tan (by linarith [(abs_lt.1 h).1]) (abs_lt.1 h).2]
    ring
  · show 2 * coverFun p 2 * √(1 - normSq₂ (coverFun p)) / (1 - 2 * normSq₂ (coverFun p)) = p 1
    rw [hn, hn', e2]
    field_simp
    linear_combination p 1 * hAD
  · show -(2 * coverFun p 3 * √(1 - normSq₂ (coverFun p)) / (1 - 2 * normSq₂ (coverFun p))) =
      p 2
    rw [hn, hn', e3]
    field_simp
    linear_combination p 2 * hAD

/-- The local inverse with base angle the angle of a point is differentiable at the image of
this point. -/
theorem differentiableAt_coverInv (p : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (coverInv (p 0)) (coverFun p) := by
  have hs := one_le_coverScale p
  have hspos : 0 < coverScale p := lt_of_lt_of_le one_pos hs
  have hA : 0 < √((coverScale p + 1) / (2 * coverScale p)) := Real.sqrt_pos.2 (by positivity)
  have e0 : coverFun p 0 = √((coverScale p + 1) / (2 * coverScale p)) * Real.cos (p 0) := rfl
  have e1 : coverFun p 1 = √((coverScale p + 1) / (2 * coverScale p)) * Real.sin (p 0) := rfl
  have d0 : ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 4) => a 0) (coverFun p) :=
    (contDiffAt_euclidean.1 contDiffAt_id) 0
  have d1 : ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 4) => a 1) (coverFun p) :=
    (contDiffAt_euclidean.1 contDiffAt_id) 1
  have d2 : ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 4) => a 2) (coverFun p) :=
    (contDiffAt_euclidean.1 contDiffAt_id) 2
  have d3 : ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 4) => a 3) (coverFun p) :=
    (contDiffAt_euclidean.1 contDiffAt_id) 3
  have dn2 : ContDiffAt ℝ ∞ normSq₂ (coverFun p) := contDiff_normSq₂.contDiffAt
  have hn : 1 - normSq₂ (coverFun p) ≠ 0 := by
    have e : 1 - normSq₂ (coverFun p) = (coverScale p + 1) / (2 * coverScale p) := by
      rw [normSq₂_coverFun]
      field_simp
      ring
    rw [e]
    positivity
  have hn' : 1 - 2 * normSq₂ (coverFun p) ≠ 0 := by
    have e : 1 - 2 * normSq₂ (coverFun p) = 1 / coverScale p := by
      rw [normSq₂_coverFun]
      field_simp
      ring
    rw [e]
    positivity
  have hden : coverFun p 0 * Real.cos (p 0) + coverFun p 1 * Real.sin (p 0) ≠ 0 := by
    have e : coverFun p 0 * Real.cos (p 0) + coverFun p 1 * Real.sin (p 0) =
        √((coverScale p + 1) / (2 * coverScale p)) := by
      rw [e0, e1]
      linear_combination √((coverScale p + 1) / (2 * coverScale p)) *
        Real.cos_sq_add_sin_sq (p 0)
    rw [e]
    exact hA.ne'
  have dsq : ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 4) => √(1 - normSq₂ a))
      (coverFun p) := (contDiffAt_const.sub dn2).sqrt hn
  have dden : ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 4) => 1 - 2 * normSq₂ a)
      (coverFun p) := contDiffAt_const.sub (contDiffAt_const.mul dn2)
  refine ContDiffAt.differentiableAt (n := ∞) ?_ (by simp)
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp _
      (((d1.mul contDiffAt_const).sub (d0.mul contDiffAt_const)).div
        ((d0.mul contDiffAt_const).add (d1.mul contDiffAt_const)) hden))
  · exact ((contDiffAt_const.mul d2).mul dsq).div dden hn'
  · exact (((contDiffAt_const.mul d3).mul dsq).div dden hn').neg

/-- The differential of the covering is invertible at every point. -/
theorem bijective_mfderiv_cover (p : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) cover p) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : lower => coverInv (p 0)
        ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
      (cover p) := by
    have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun x : lower => ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4))) (cover p) :=
      ((contMDiff_coe_sphere (n := 3)).comp contMDiff_subtype_val).mdifferentiableAt hn
    have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (coverInv (p 0))
        (((cover p : lower) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) :=
      (differentiableAt_coverInv p).mdifferentiableAt
    have h3 := MDifferentiableAt.comp (cover p) h2 h1
    exact h3
  have hfd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) cover p :=
    contMDiff_cover.mdifferentiableAt hn
  have hev : ((fun x : lower => coverInv (p 0)
      ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) ∘ cover)
      =ᶠ[nhds p] id := by
    have hcont : Continuous fun q : EuclideanSpace ℝ (Fin 3) => |q 0 - p 0| :=
      continuous_abs.comp ((EuclideanSpace.proj (0 : Fin 3)).continuous.sub continuous_const)
    have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 3) | |q 0 - p 0| < Real.pi / 2} :=
      isOpen_lt hcont continuous_const
    have hmem : p ∈ {q : EuclideanSpace ℝ (Fin 3) | |q 0 - p 0| < Real.pi / 2} := by
      simp [Real.pi_pos]
    filter_upwards [hopen.mem_nhds hmem] with q hq
    exact coverInv_coverFun hq
  have hcomp : (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : lower => coverInv (p 0)
        ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
      (cover p)).comp (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) cover p) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← mfderiv_comp p hgd hfd, hev.mfderiv_eq, mfderiv_id]
    rfl
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) cover p) := by
    intro v w hvw
    have h2 : ∀ u : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun x : lower => coverInv (p 0)
            ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
          (cover p) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) cover p u) = u := fun u =>
      congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L u) hcomp
    have h1 := congrArg (fun u => mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : lower => coverInv (p 0)
        ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
      (cover p) u) hvw
    exact (h2 v).symm.trans (h1.trans (h2 w))
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) cover p
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) rfl).1 hinj⟩

/-- The deck lattice of the covering: the integer multiples of the vector `(2π, 0, 0)`. -/
def coverLattice : AddSubgroup (EuclideanSpace ℝ (Fin 3)) :=
  AddSubgroup.zmultiples (EuclideanSpace.single (0 : Fin 3) (2 * Real.pi))

/-- A vector lies in the deck lattice exactly when its first coordinate is an integer multiple
of `2π` and the two others vanish. -/
theorem mem_coverLattice {γ : EuclideanSpace ℝ (Fin 3)} :
    γ ∈ coverLattice ↔ ∃ k : ℤ, γ 0 = 2 * Real.pi * k ∧ γ 1 = 0 ∧ γ 2 = 0 := by
  rw [coverLattice, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_, ?_, ?_⟩ <;> simp [mul_comm]
  · rintro ⟨k, h0, h1, h2⟩
    refine ⟨k, ?_⟩
    ext i
    fin_cases i
    · simp [h0, mul_comm]
    · simp [h1]
    · simp [h2]

/-- Two points have the same image under the covering exactly when they differ by an element
of the deck lattice. -/
theorem cover_eq_iff (p q : EuclideanSpace ℝ (Fin 3)) :
    cover p = cover q ↔ p - q ∈ coverLattice := by
  rw [mem_coverLattice]
  have hsp := one_le_coverScale p
  have hsq := one_le_coverScale q
  constructor
  · intro h
    have hf : coverFun p = coverFun q := by rw [← coe_cover, ← coe_cover, h]
    have hn : normSq₂ (coverFun p) = normSq₂ (coverFun q) := by rw [hf]
    rw [normSq₂_coverFun, normSq₂_coverFun, div_eq_div_iff (by positivity) (by positivity)] at hn
    have hs : coverScale p = coverScale q := by linarith
    have hA : 0 < √((coverScale q + 1) / (2 * coverScale q)) := Real.sqrt_pos.2 (by positivity)
    have hD : 0 < √(2 * coverScale q * (coverScale q + 1)) := Real.sqrt_pos.2 (by positivity)
    have h0 : coverFun p 0 = coverFun q 0 := by rw [hf]
    have h1 : coverFun p 1 = coverFun q 1 := by rw [hf]
    have h2 : coverFun p 2 = coverFun q 2 := by rw [hf]
    have h3 : coverFun p 3 = coverFun q 3 := by rw [hf]
    change √((coverScale p + 1) / (2 * coverScale p)) * Real.cos (p 0) =
      √((coverScale q + 1) / (2 * coverScale q)) * Real.cos (q 0) at h0
    change √((coverScale p + 1) / (2 * coverScale p)) * Real.sin (p 0) =
      √((coverScale q + 1) / (2 * coverScale q)) * Real.sin (q 0) at h1
    change p 1 / √(2 * coverScale p * (coverScale p + 1)) =
      q 1 / √(2 * coverScale q * (coverScale q + 1)) at h2
    change -p 2 / √(2 * coverScale p * (coverScale p + 1)) =
      -q 2 / √(2 * coverScale q * (coverScale q + 1)) at h3
    rw [hs] at h0 h1 h2 h3
    have hc : Real.cos (p 0) = Real.cos (q 0) := mul_left_cancel₀ hA.ne' h0
    have hsn : Real.sin (p 0) = Real.sin (q 0) := mul_left_cancel₀ hA.ne' h1
    obtain ⟨k, hk⟩ := Skein.TorusChart.exists_int_of_cos_eq_of_sin_eq hc hsn
    have h2' : p 1 = q 1 := by
      field_simp at h2
      exact h2
    have h3' : p 2 = q 2 := by
      field_simp at h3
      linarith
    refine ⟨-k, ?_, ?_, ?_⟩
    · simp only [PiLp.sub_apply, Int.cast_neg]
      linarith
    · simp only [PiLp.sub_apply]
      linarith
    · simp only [PiLp.sub_apply]
      linarith
  · rintro ⟨k, h0, h1, h2⟩
    simp only [PiLp.sub_apply] at h0 h1 h2
    have e1 : p 1 = q 1 := by linarith
    have e2 : p 2 = q 2 := by linarith
    have e0 : p 0 = q 0 + k * (2 * Real.pi) := by linarith
    have hs : coverScale p = coverScale q := by rw [coverScale, coverScale, e1, e2]
    apply Subtype.ext
    apply Subtype.ext
    change coverFun p = coverFun q
    unfold coverFun
    rw [hs, e0, e1, e2, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The covering of the first solid torus is a smooth immersion whose fibres are the cosets of
the deck lattice. -/
theorem isLatticeCover_cover : Skein.IsLatticeCover (𝓡 3) cover coverLattice :=
  ⟨contMDiff_cover, fun x => (bijective_mfderiv_cover x).1,
    fun _ => BoundarylessManifold.isInteriorPoint, cover_eq_iff⟩

/-! ### The covering and the collar -/

/-- The weight of the height `-1/r`, for `r > 0`. -/
theorem weight_neg_inv {r : ℝ} (hr : 0 < r) :
    weight (-1 / r) = (√(1 + r ^ 2) - 1) / (2 * √(1 + r ^ 2)) := by
  have hs : 0 < √(1 + r ^ 2) := Real.sqrt_pos.2 (by positivity)
  have e : √(1 + (-1 / r) ^ 2) = √(1 + r ^ 2) / r := by
    have e1 : 1 + (-1 / r) ^ 2 = (1 + r ^ 2) / r ^ 2 := by
      field_simp
      ring
    rw [e1, Real.sqrt_div (by positivity), Real.sqrt_sq hr.le]
  rw [weight, e]
  field_simp
  ring

/-- The coordinates of a point of the two-sided collar. -/
theorem coe_bicollar (u w : Circle) (t : ℝ) :
    (bicollar ((u, w), t) : EuclideanSpace ℝ (Fin 4)) =
      !₂[√(1 - weight t) * (u : ℂ).re, √(1 - weight t) * (u : ℂ).im,
        √(weight t) * (w : ℂ).re, √(weight t) * (w : ℂ).im] := by
  ext i
  fin_cases i <;> simp [bicollar, Complex.spherePair]

/-- **The covering in polar coordinates is the collar.**  For `r > 0` the point
`(θ, r cos φ, r sin φ)` goes to the point of the two-sided collar of the Clifford torus over the
point `(e^{iθ}, e^{-iφ})` of the torus, at the height `-1/r`. -/
theorem coe_cover_polar (θ φ : ℝ) {r : ℝ} (hr : 0 < r) :
    (cover !₂[θ, r * Real.cos φ, r * Real.sin φ] : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      bicollar ((Circle.exp θ, Circle.exp (-φ)), -1 / r) := by
  have hs : 0 < √(1 + r ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs1 : 1 < √(1 + r ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hsq : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hscale : coverScale !₂[θ, r * Real.cos φ, r * Real.sin φ] = √(1 + r ^ 2) := by
    unfold coverScale
    congr 1
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ
  have hw := weight_neg_inv hr
  have hw1 : 1 - weight (-1 / r) = (√(1 + r ^ 2) + 1) / (2 * √(1 + r ^ 2)) := by
    rw [hw]
    field_simp
    ring
  have hw2 : √(weight (-1 / r)) = r / √(2 * √(1 + r ^ 2) * (√(1 + r ^ 2) + 1)) := by
    have e : weight (-1 / r) = r ^ 2 / (2 * √(1 + r ^ 2) * (√(1 + r ^ 2) + 1)) := by
      rw [hw]
      field_simp
      nlinarith
    rw [e, Real.sqrt_div (by positivity), Real.sqrt_sq hr.le]
  apply Subtype.ext
  rw [coe_cover, coe_bicollar, hw1, hw2, Circle.coe_exp, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  unfold coverFun
  rw [hscale]
  ext i
  fin_cases i
  · rfl
  · rfl
  · show r * Real.cos φ / √(2 * √(1 + r ^ 2) * (√(1 + r ^ 2) + 1)) =
      r / √(2 * √(1 + r ^ 2) * (√(1 + r ^ 2) + 1)) * Real.cos φ
    ring
  · show -(r * Real.sin φ) / √(2 * √(1 + r ^ 2) * (√(1 + r ^ 2) + 1)) =
      r / √(2 * √(1 + r ^ 2) * (√(1 + r ^ 2) + 1)) * -Real.sin φ
    ring

/-- Polar coordinates around the core circle, in the coordinates of the standard covering of the
thickened torus: the point `(a, b, t)` with `t < 0` goes to the point of angle `2π a` whose two
other coordinates have the polar radius `-1/t` and the polar angle `-2π b`. -/
def coverPolar (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * Real.pi * q 0, -Real.cos (2 * Real.pi * q 1) / q 2, Real.sin (2 * Real.pi * q 1) / q 2]

/-- At negative heights the covering in polar coordinates is the two-sided collar after the
standard covering of the thickened torus. -/
theorem cover_coverPolar {q : EuclideanSpace ℝ (Fin 3)} (hq : q 2 < 0) :
    (cover (coverPolar q) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      bicollar (Skein.frameCover (1, 0) (0, 1) q) := by
  have hr : 0 < -1 / q 2 := div_pos_of_neg_of_neg (by norm_num) hq
  have e : coverPolar q = !₂[2 * Real.pi * q 0, -1 / q 2 * Real.cos (-(2 * Real.pi * q 1)),
      -1 / q 2 * Real.sin (-(2 * Real.pi * q 1))] := by
    unfold coverPolar
    rw [Real.cos_neg, Real.sin_neg]
    ext i
    fin_cases i
    · simp
    · simp
      ring
    · simp
      ring
  rw [e, coe_cover_polar _ _ hr, Skein.frameCover_apply]
  have e2 : -1 / (-1 / q 2) = q 2 := by
    field_simp
  simp only [mul_one, mul_zero, add_zero, zero_add, neg_neg, e2]

/-! ### The orientation of the covering -/

/-- The polar coordinates are differentiable at the point `(0, 0, -1)`. -/
theorem differentiableAt_coverPolar :
    DifferentiableAt ℝ coverPolar (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) := by
  have d0 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => q 0) !₂[0, 0, -1] :=
    (contDiffAt_euclidean.1 contDiffAt_id) 0
  have d1 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => q 1) !₂[0, 0, -1] :=
    (contDiffAt_euclidean.1 contDiffAt_id) 1
  have d2 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => q 2) !₂[0, 0, -1] :=
    (contDiffAt_euclidean.1 contDiffAt_id) 2
  have h2 : (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := by simp
  refine ContDiffAt.differentiableAt (n := ∞) ?_ (by simp)
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact contDiffAt_const.mul d0
  · exact ((Real.contDiff_cos.contDiffAt.comp _ (contDiffAt_const.mul d1)).neg).div d2 h2
  · exact (Real.contDiff_sin.contDiffAt.comp _ (contDiffAt_const.mul d1)).div d2 h2

/-- The differential of the polar coordinates at the point `(0, 0, -1)`. -/
theorem fderiv_coverPolar_apply (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ coverPolar (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) v =
      !₂[2 * Real.pi * v 0, v 2, -(2 * Real.pi * v 1)] := by
  have hline : ∀ i : Fin 3, HasDerivAt
      (fun t : ℝ => ((!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) + t • v) i) (v i) 0 := by
    intro i
    have h1 : HasDerivAt (fun t : ℝ => (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) i + t * v i)
        (v i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add
        ((!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) i)
    exact h1
  have hang : HasDerivAt (fun t : ℝ => 2 * Real.pi *
      ((!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) + t • v) 1) (2 * Real.pi * v 1) 0 :=
    (hline 1).const_mul (2 * Real.pi)
  have hden : ((!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) + (0 : ℝ) • v) 2 ≠ 0 := by simp
  ext k
  fin_cases k
  · have h1 := Skein.TorusChart.hasDerivAt_line_apply differentiableAt_coverPolar v 0
    have h2 : HasDerivAt (fun t : ℝ => coverPolar
        ((!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) + t • v) 0) (2 * Real.pi * v 0) 0 :=
      (hline 0).const_mul (2 * Real.pi)
    exact h1.unique h2
  · have h1 := Skein.TorusChart.hasDerivAt_line_apply differentiableAt_coverPolar v 1
    have h2 := (hang.cos.neg).div (hline 2) hden
    have h3 : HasDerivAt (fun t : ℝ => coverPolar
        ((!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) + t • v) 1) (v 2) 0 := by
      refine h2.congr_deriv ?_
      simp
    exact h1.unique h3
  · have h1 := Skein.TorusChart.hasDerivAt_line_apply differentiableAt_coverPolar v 2
    have h2 := hang.sin.div (hline 2) hden
    have h3 : HasDerivAt (fun t : ℝ => coverPolar
        ((!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) + t • v) 2) (-(2 * Real.pi * v 1)) 0 := by
      refine h2.congr_deriv ?_
      simp
    exact h1.unique h3

/-- The Jacobian determinant of the polar coordinates at the point `(0, 0, -1)` is positive. -/
theorem det_fderiv_coverPolar_pos :
    0 < (fderiv ℝ coverPolar (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3))).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, fderiv_coverPolar_apply]
  simp

/-- **The covering preserves orientation**, from `ℝ³` with its standard orientation to the first
solid torus, when the solid torus is oriented as a part of the 3-sphere and the 3-sphere is
oriented so that the two-sided collar of the Clifford torus preserves orientation. -/
theorem preserves_cover
    {oN : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {o₁ : Manifold.Orientation (𝓡 3) lower} (h₁ : o₁.Preserves oN Subtype.val)
    (hB : (Skein.thickenedOrientation Surface.torusOrientation).Preserves oN bicollar) :
    (Manifold.Orientation.euclidean 3).Preserves o₁ cover := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set q₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, -1] with hq₀
  -- the collar after the standard covering of the thickened torus preserves orientation
  have hΨ : (Manifold.Orientation.euclidean 3).PreservesAt oN
      (bicollar ∘ Skein.frameCover (1, 0) (0, 1)) q₀ :=
    Manifold.Orientation.PreservesAt.comp (hB _)
      (Skein.preserves_frameCover (e₁ := (1, 0)) (e₂ := (0, 1)) (by norm_num) q₀)
      (contMDiff_bicollar.mdifferentiableAt hn)
      ((Skein.isLatticeCover_frameCover (e₁ := (1, 0)) (e₂ := (0, 1))
        (by norm_num)).1.mdifferentiableAt hn)
  -- the polar coordinates preserve orientation at `q₀`
  have hκ : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      coverPolar q₀ :=
    Manifold.Orientation.preservesAt_ofModel_of_det_pos
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) det_fderiv_coverPolar_pos
  -- near `q₀` the covering in polar coordinates is the collar
  have heq : (bicollar ∘ Skein.frameCover (1, 0) (0, 1)) =ᶠ[nhds q₀]
      ((fun x : lower => (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∘ cover) ∘ coverPolar := by
    have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 3) | q 2 < 0} :=
      isOpen_lt (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const
    have hmem : q₀ ∈ {q : EuclideanSpace ℝ (Fin 3) | q 2 < 0} := by simp [hq₀]
    filter_upwards [hopen.mem_nhds hmem] with q hq
    exact (cover_coverPolar hq).symm
  have hcomp : (Manifold.Orientation.euclidean 3).PreservesAt oN
      (((fun x : lower => (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∘ cover) ∘ coverPolar)
      q₀ := hΨ.congr_of_eventuallyEq heq
  have hcd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3)
      ((fun x : lower => (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∘ cover)
      (coverPolar q₀) :=
    (contMDiff_subtype_val.comp contMDiff_cover).mdifferentiableAt hn
  have hval : (Manifold.Orientation.euclidean 3).PreservesAt oN
      ((fun x : lower => (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∘ cover)
      (coverPolar q₀) :=
    Manifold.Orientation.PreservesAt.of_comp_right hκ hcomp hcd
      differentiableAt_coverPolar.mdifferentiableAt
  -- so the covering preserves orientation at one point
  have hpt : (Manifold.Orientation.euclidean 3).PreservesAt o₁ cover (coverPolar q₀) := by
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3) o₁
      (bijective_mfderiv_cover (coverPolar q₀)) with h | h
    · exact h
    · exfalso
      have hv : (-o₁).PreservesAt (-oN) Subtype.val (cover (coverPolar q₀)) :=
        Manifold.Orientation.preservesAt_neg_neg_iff.2 (h₁ _)
      have hc := Manifold.Orientation.PreservesAt.comp hv h
        (contMDiff_subtype_val.mdifferentiableAt hn) (contMDiff_cover.mdifferentiableAt hn)
      exact hval.not_neg hc
  -- and hence everywhere
  intro x
  exact hpt.of_isPreconnected isPreconnected_univ (fun y _ => (contMDiff_cover y).of_le (by simp))
    (fun y _ => bijective_mfderiv_cover y) (mem_univ _) (mem_univ x)

/-! ### Bands in the source of the covering -/

/-- A band in the source of the covering: at the angle `θ = 2π s` its cross-section is the
segment of the points at the signed distances `c + w t`, `t ∈ [-1, 1]`, from the axis, in the
direction of polar angle `m θ`.  For `m = 0` the band is flat, and in general it makes `m` turns
about the axis; for `c = 0` its core is the axis. -/
def twistBand (m : ℤ) (c w : ℝ) (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * Real.pi * x.1, (c + w * x.2) * Real.cos (m * (2 * Real.pi * x.1)),
    (c + w * x.2) * Real.sin (m * (2 * Real.pi * x.1))]

/-- A left inverse of the band. -/
def twistBandInv (m : ℤ) (c w : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  (p 0 / (2 * Real.pi), (p 1 * Real.cos (m * p 0) + p 2 * Real.sin (m * p 0) - c) / w)

/-- The left inverse undoes the band. -/
theorem twistBandInv_twistBand (m : ℤ) (c : ℝ) {w : ℝ} (hw : w ≠ 0) (x : ℝ × ℝ) :
    twistBandInv m c w (twistBand m c w x) = x := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine Prod.ext ?_ ?_
  · show 2 * Real.pi * x.1 / (2 * Real.pi) = x.1
    field_simp
  · show ((c + w * x.2) * Real.cos (m * (2 * Real.pi * x.1)) *
        Real.cos (m * (2 * Real.pi * x.1)) +
      (c + w * x.2) * Real.sin (m * (2 * Real.pi * x.1)) *
        Real.sin (m * (2 * Real.pi * x.1)) - c) / w = x.2
    rw [div_eq_iff hw]
    linear_combination (c + w * x.2) * Real.cos_sq_add_sin_sq (m * (2 * Real.pi * x.1))

/-- The band is smooth, jointly with the position of its core. -/
theorem contDiff_twistBand_family (m : ℤ) (c w : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => twistBand m (p.1 * c) w p.2 := by
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hang : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (m : ℝ) * (2 * Real.pi * p.2.1) :=
    contDiff_const.mul (contDiff_const.mul hs)
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 * c + w * p.2.2 :=
    (hu.mul contDiff_const).add (contDiff_const.mul ht)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.mul hs
  · exact hr.mul (Real.contDiff_cos.comp hang)
  · exact hr.mul (Real.contDiff_sin.comp hang)

/-- The band is smooth. -/
theorem contDiff_twistBand (m : ℤ) (c w : ℝ) : ContDiff ℝ ∞ (twistBand m c w) := by
  have h := (contDiff_twistBand_family m c w).comp
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun x : ℝ × ℝ => ((1 : ℝ), x))
  have e : ((fun p : ℝ × ℝ × ℝ => twistBand m (p.1 * c) w p.2) ∘ fun x : ℝ × ℝ => ((1 : ℝ), x)) =
      twistBand m c w := by
    funext x
    simp
  rwa [e] at h

/-- The left inverse of the band is smooth. -/
theorem contDiff_twistBandInv (m : ℤ) (c w : ℝ) : ContDiff ℝ ∞ (twistBandInv m c w) := by
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    contDiff_euclidean.1 contDiff_id 0
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    contDiff_euclidean.1 contDiff_id 1
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    contDiff_euclidean.1 contDiff_id 2
  have hang : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => (m : ℝ) * p 0 :=
    contDiff_const.mul h0
  exact (h0.div_const _).prodMk ((((h1.mul (Real.contDiff_cos.comp hang)).add
    (h2.mul (Real.contDiff_sin.comp hang))).sub contDiff_const).div_const _)

/-- The cosine of the polar angle of the band does not change when the parameter along the band
changes by an integer. -/
theorem cos_twist_sub_int (m : ℤ) (s : ℝ) (k : ℤ) :
    Real.cos (m * (2 * Real.pi * (s - k))) = Real.cos (m * (2 * Real.pi * s)) := by
  have e : (m : ℝ) * (2 * Real.pi * (s - k)) =
      m * (2 * Real.pi * s) - ((m * k : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [e, Real.cos_sub_int_mul_two_pi]

/-- The sine of the polar angle of the band does not change when the parameter along the band
changes by an integer. -/
theorem sin_twist_sub_int (m : ℤ) (s : ℝ) (k : ℤ) :
    Real.sin (m * (2 * Real.pi * (s - k))) = Real.sin (m * (2 * Real.pi * s)) := by
  have e : (m : ℝ) * (2 * Real.pi * (s - k)) =
      m * (2 * Real.pi * s) - ((m * k : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [e, Real.sin_sub_int_mul_two_pi]

/-- **The bands are bands modulo the deck lattice**, for every position of the core and every
nonzero half-width. -/
theorem isBandFamilyMod_twistBand (m : ℤ) (c : ℝ) {w : ℝ} (hw : w ≠ 0) :
    Skein.IsBandFamilyMod coverLattice (fun _ : Fin 1 => twistBand m c w) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨fun _ => contDiff_twistBand m c w, fun _ s t => ?_, fun _ s t _ => ?_,
    fun i j s t s' t' _ _ h => ?_⟩
  · rw [mem_coverLattice]
    refine ⟨1, ?_, ?_, ?_⟩
    · show 2 * Real.pi * (s + 1) - 2 * Real.pi * s = 2 * Real.pi * ((1 : ℤ) : ℝ)
      push_cast
      ring
    · show (c + w * t) * Real.cos (m * (2 * Real.pi * (s + 1))) -
        (c + w * t) * Real.cos (m * (2 * Real.pi * s)) = 0
      have := cos_twist_sub_int m (s + 1) 1
      push_cast at this
      rw [show s + 1 - 1 = s by ring] at this
      rw [this]
      ring
    · show (c + w * t) * Real.sin (m * (2 * Real.pi * (s + 1))) -
        (c + w * t) * Real.sin (m * (2 * Real.pi * s)) = 0
      have := sin_twist_sub_int m (s + 1) 1
      push_cast at this
      rw [show s + 1 - 1 = s by ring] at this
      rw [this]
      ring
  · have hf : DifferentiableAt ℝ (twistBand m c w) (s, t) :=
      (contDiff_twistBand m c w).differentiable (by simp) _
    have hg : DifferentiableAt ℝ (twistBandInv m c w) (twistBand m c w (s, t)) :=
      (contDiff_twistBandInv m c w).differentiable (by simp) _
    have hcomp : (fderiv ℝ (twistBandInv m c w) (twistBand m c w (s, t))).comp
        (fderiv ℝ (twistBand m c w) (s, t)) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [← fderiv_comp _ hg hf]
      have e : twistBandInv m c w ∘ twistBand m c w = id :=
        funext (twistBandInv_twistBand m c hw)
      rw [e, fderiv_id]
    have key : ∀ u : ℝ × ℝ, fderiv ℝ (twistBandInv m c w) (twistBand m c w (s, t))
        (fderiv ℝ (twistBand m c w) (s, t) u) = u := fun u =>
      congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L u) hcomp
    intro v v' hv
    have h1 := congrArg (fderiv ℝ (twistBandInv m c w) (twistBand m c w (s, t))) hv
    exact (key v).symm.trans (h1.trans (key v'))
  · rw [mem_coverLattice] at h
    obtain ⟨k, h0, h1, h2⟩ := h
    change 2 * Real.pi * s - 2 * Real.pi * s' = 2 * Real.pi * k at h0
    change (c + w * t) * Real.cos (m * (2 * Real.pi * s)) -
      (c + w * t') * Real.cos (m * (2 * Real.pi * s')) = 0 at h1
    change (c + w * t) * Real.sin (m * (2 * Real.pi * s)) -
      (c + w * t') * Real.sin (m * (2 * Real.pi * s')) = 0 at h2
    have hs : s' = s - k := by
      have : 2 * Real.pi * (s - s' - k) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hpi
      · linarith
    rw [hs, cos_twist_sub_int] at h1
    rw [hs, sin_twist_sub_int] at h2
    have hd : w * (t - t') = 0 := by
      linear_combination Real.cos (m * (2 * Real.pi * s)) * h1 +
        Real.sin (m * (2 * Real.pi * s)) * h2 -
        w * (t - t') * Real.cos_sq_add_sin_sq (m * (2 * Real.pi * s))
    refine ⟨Subsingleton.elim _ _, ?_, -k, ?_⟩
    · rcases mul_eq_zero.1 hd with h | h
      · exact absurd h hw
      · linarith
    · rw [hs]
      push_cast
      ring

/-! ### The framing of the bands around the axis -/

/-- A band around the axis is affine in its transverse parameter. -/
theorem twistBand_zero_eq (m : ℤ) (w s r : ℝ) :
    twistBand m 0 w (s, r) = !₂[2 * Real.pi * s, 0, 0] +
      r • !₂[0, w * Real.cos (m * (2 * Real.pi * s)), w * Real.sin (m * (2 * Real.pi * s))] := by
  ext i
  fin_cases i
  · simp [twistBand]
  · simp [twistBand]
    ring
  · simp [twistBand]
    ring

/-- The derivative across the core of a band around the axis. -/
theorem coreField_twistBand (m : ℤ) (w : ℝ) (i : Fin 1) (s : ℝ) :
    Skein.coreField (fun _ : Fin 1 => twistBand m 0 w) i s =
      !₂[0, w * Real.cos (m * (2 * Real.pi * s)), w * Real.sin (m * (2 * Real.pi * s))] := by
  have h1 := Skein.hasDerivAt_snd_of_contDiff (contDiff_twistBand m 0 w) s 0
  have h2 : HasDerivAt (fun r : ℝ => twistBand m 0 w (s, r))
      !₂[0, w * Real.cos (m * (2 * Real.pi * s)), w * Real.sin (m * (2 * Real.pi * s))] 0 := by
    have e : (fun r : ℝ => twistBand m 0 w (s, r)) = fun r : ℝ => !₂[2 * Real.pi * s, 0, 0] +
        r • !₂[0, w * Real.cos (m * (2 * Real.pi * s)),
          w * Real.sin (m * (2 * Real.pi * s))] := funext fun r => twistBand_zero_eq m w s r
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (!₂[0, w * Real.cos (m * (2 * Real.pi * s)), w * Real.sin (m * (2 * Real.pi * s))] :
        EuclideanSpace ℝ (Fin 3))).const_add (!₂[2 * Real.pi * s, 0, 0] : EuclideanSpace ℝ (Fin 3))
  exact h1.unique h2

/-- The velocity of the core of the flat band around the axis. -/
theorem coreVel_twistBand (w : ℝ) (i : Fin 1) (s : ℝ) :
    Skein.coreVel (fun _ : Fin 1 => twistBand 0 0 w) i s = !₂[2 * Real.pi, 0, 0] := by
  have h1 := Skein.hasDerivAt_fst_of_contDiff (contDiff_twistBand 0 0 w) s 0
  have h2 : HasDerivAt (fun r : ℝ => twistBand 0 0 w (r, 0))
      (!₂[2 * Real.pi, 0, 0] : EuclideanSpace ℝ (Fin 3)) s := by
    have e : (fun r : ℝ => twistBand 0 0 w (r, 0)) =
        fun r : ℝ => r • (!₂[2 * Real.pi, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
      funext r
      ext i
      fin_cases i
      · simp [twistBand]
        ring
      · simp [twistBand]
      · simp [twistBand]
    rw [e]
    simpa using (hasDerivAt_id s).smul_const (!₂[2 * Real.pi, 0, 0] : EuclideanSpace ℝ (Fin 3))
  exact h1.unique h2

/-- The normal of the flat band around the axis, turned by an angle. -/
theorem frameField_twistBand {w : ℝ} (θ : Fin 1 → ℝ → ℝ) (i : Fin 1) (s : ℝ) :
    Skein.frameField (fun _ : Fin 1 => twistBand 0 0 w) θ i s =
      !₂[0, w * Real.cos (θ i s), w * Real.sin (θ i s)] := by
  have hT : ‖(!₂[2 * Real.pi, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 2 * Real.pi := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [abs_of_pos Real.pi_pos]
    exact Real.sqrt_sq (by positivity)
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [Skein.frameField, Skein.coreNormal, coreVel_twistBand, coreField_twistBand]
  ext k
  fin_cases k
  · simp [Knot.normalRot, Knot.normalQuarter, Knot.normalPart, Knot.cross, hT, PiLp.inner_apply,
      Fin.sum_univ_three]
  · simp [Knot.normalRot, Knot.normalQuarter, Knot.normalPart, Knot.cross, hT, PiLp.inner_apply,
      Fin.sum_univ_three]
    ring
  · simp [Knot.normalRot, Knot.normalQuarter, Knot.normalPart, Knot.cross, hT, PiLp.inner_apply,
      Fin.sum_univ_three]
    field_simp

variable {R : Type*} [CommRing R]

/-- **Turning a band about the axis.**  In the skein module of the first solid torus, the class
of the band around the core circle which makes `m` turns, for the orientation of `ℝ³`, is
`(-A³)^m` times the class of the flat band around the core circle. -/
theorem mk_link_twistBand {o₁ : Manifold.Orientation (𝓡 3) lower}
    (ho : (Manifold.Orientation.euclidean 3).Preserves o₁ cover) (A : Rˣ) (m : ℤ) {w : ℝ}
    (hw : 0 < w) :
    Skein.SkeinModule.mk o₁ R A
        (isLatticeCover_cover.link (isBandFamilyMod_twistBand m 0 hw.ne')) =
      (((-(A ^ 3)) ^ m : Rˣ) : R) • Skein.SkeinModule.mk o₁ R A
        (isLatticeCover_cover.link (isBandFamilyMod_twistBand 0 0 hw.ne')) := by
  have hπ := isLatticeCover_cover
  have hb := isBandFamilyMod_twistBand 0 0 hw.ne'
  have hb' := isBandFamilyMod_twistBand m 0 hw.ne'
  have hg := hb.isBandGermMod
  have hθ₁ : Skein.IsAngleSystem (fun (_ : Fin 1) (τ : ℝ) => (m : ℝ) * (2 * Real.pi * τ))
      (fun _ => m) :=
    ⟨fun _ => contDiff_const.mul (contDiff_const.mul contDiff_id), fun _ τ => by ring⟩
  obtain ⟨ε, hε, hband⟩ := hπ.exists_pos_forall_isBandFamilyMod_frameBand hg hθ₁
  have h₁ := hband ε hε le_rfl
  have hcore : ∀ (i : Fin 1) (s : ℝ), twistBand m 0 w (s, 0) = twistBand 0 0 w (s, 0) := by
    intro i s
    simp [twistBand]
  have hpos : ∀ (i : Fin 1) (s : ℝ), 0 < inner ℝ
      (Skein.coreField (fun _ : Fin 1 => twistBand m 0 w) i s)
      (Skein.frameField (fun _ : Fin 1 => twistBand 0 0 w)
        (fun (_ : Fin 1) (τ : ℝ) => (m : ℝ) * (2 * Real.pi * τ)) i s) := by
    intro i s
    rw [coreField_twistBand, frameField_twistBand]
    have e : inner ℝ
        (!₂[0, w * Real.cos (m * (2 * Real.pi * s)), w * Real.sin (m * (2 * Real.pi * s))] :
          EuclideanSpace ℝ (Fin 3))
        (!₂[0, w * Real.cos (m * (2 * Real.pi * s)), w * Real.sin (m * (2 * Real.pi * s))] :
          EuclideanSpace ℝ (Fin 3)) = w ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, inner_self_eq_norm_sq_to_K, RCLike.ofReal_real_eq_id,
        id_eq, Real.norm_eq_abs, sq_abs]
      linear_combination w ^ 2 * Real.cos_sq_add_sin_sq (m * (2 * Real.pi * s))
    rw [e]
    positivity
  have e1 := hπ.isotopic_link_frameBand_of_inner_pos hb hb' hcore hθ₁ hε h₁ hpos
  obtain ⟨θ', w', h, h', hw', hθ', hmk⟩ := hπ.exists_mk_frameBand_update ho R A hg
    (Skein.isAngleSystem_zero (n := 1)) 0 rfl m
  have hk : Function.update (0 : Fin 1 → ℤ) 0 m = fun _ => m := by
    funext i
    fin_cases i
    simp
  rw [hk] at hθ'
  have e2 := hπ.isotopic_frameBand hg hθ₁ hθ' hε hw' h₁ h'
  have e3 := hπ.isotopic_link_frameBand_zero hb hw' h
  rw [Skein.SkeinModule.mk_eq_of_isotopic _ R A e1, Skein.SkeinModule.mk_eq_of_isotopic _ R A e2,
    hmk, Skein.SkeinModule.mk_eq_of_isotopic _ R A e3]

/-! ### The curves of the torus running once along the core -/

/-- For `r > 1` the point `(θ, r cos φ, r sin φ)` of the source of the covering goes to the point
of the collar of the first solid torus over the point `(e^{iθ}, e^{-iφ})` of the torus, at the
height `log (r - 1)`. -/
theorem cover_polar_eq_collar (θ φ : ℝ) {r : ℝ} (hr : 1 < r) :
    cover !₂[θ, r * Real.cos φ, r * Real.sin φ] =
      collar ((Circle.exp θ, Circle.exp (-φ)), Real.log (r - 1)) := by
  apply Subtype.ext
  rw [coe_cover_polar θ φ (by linarith)]
  show bicollar ((Circle.exp θ, Circle.exp (-φ)), -1 / r) =
    bicollar ((Circle.exp θ, Circle.exp (-φ)), -1 / (1 + Real.exp (Real.log (r - 1))))
  rw [Real.exp_log (by linarith)]
  congr 3
  ring

/-- **The bands at a distance from the axis cover the bands over the curves of the torus.**  The
band which makes `m` turns at the distances between `3/2` and `2` from the axis covers the band
over the curve of slope `(1, -m)` of the torus between the heights `-log 2` and `0`, seen in the
first solid torus through its collar. -/
theorem image_cover_twistBand (m : ℤ) :
    cover '' Skein.bandSet (fun _ : Fin 1 => twistBand m (7 / 4) (1 / 4)) =
      collar '' (Skein.torusCurve 1 (-m) ×ˢ Icc (-Real.log 2) 0) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hlog : -Real.log 2 = Real.log (1 / 2) := by
    rw [one_div, Real.log_inv]
  have hpt : ∀ (s : ℝ) {r : ℝ}, 1 < r →
      cover !₂[2 * Real.pi * s, r * Real.cos (m * (2 * Real.pi * s)),
        r * Real.sin (m * (2 * Real.pi * s))] =
      collar ((Circle.exp (2 * Real.pi * s) ^ (1 : ℤ), Circle.exp (2 * Real.pi * s) ^ (-m)),
        Real.log (r - 1)) := by
    intro s r hr
    rw [cover_polar_eq_collar _ _ hr, zpow_one, ← Circle.exp_zsmul]
    congr 3
    simp
  ext x
  constructor
  · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    have ht' := abs_le.1 ht
    have hr : 1 < 7 / 4 + 1 / 4 * t := by linarith [ht'.1]
    refine ⟨((Circle.exp (2 * Real.pi * s) ^ (1 : ℤ), Circle.exp (2 * Real.pi * s) ^ (-m)),
      Real.log (7 / 4 + 1 / 4 * t - 1)), ⟨⟨Circle.exp (2 * Real.pi * s), rfl⟩, ?_, ?_⟩,
      (hpt s hr).symm⟩
    · rw [hlog]
      exact Real.log_le_log (by norm_num) (by linarith [ht'.1])
    · exact Real.log_nonpos (by linarith [ht'.1]) (by linarith [ht'.2])
  · rintro ⟨⟨⟨a, b⟩, τ⟩, ⟨⟨z, hz⟩, hτ1, hτ2⟩, rfl⟩
    simp only [Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    change -Real.log 2 ≤ τ at hτ1
    change τ ≤ 0 at hτ2
    have hexp : 0 < Real.exp τ := Real.exp_pos _
    have he1 : 1 / 2 ≤ Real.exp τ := by
      rw [hlog] at hτ1
      have := Real.exp_le_exp.2 hτ1
      rwa [Real.exp_log (by norm_num)] at this
    have he2 : Real.exp τ ≤ 1 := by
      have := Real.exp_le_exp.2 hτ2
      rwa [Real.exp_zero] at this
    have hz' : Circle.exp (2 * Real.pi * (Complex.arg (z : ℂ) / (2 * Real.pi))) = z := by
      rw [show 2 * Real.pi * (Complex.arg (z : ℂ) / (2 * Real.pi)) = Complex.arg (z : ℂ) by
        field_simp, Circle.exp_arg]
    refine ⟨twistBand m (7 / 4) (1 / 4) (Complex.arg (z : ℂ) / (2 * Real.pi),
      4 * Real.exp τ - 3), ⟨0, _, _, abs_le.2 ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    have hr : 1 < 7 / 4 + 1 / 4 * (4 * Real.exp τ - 3) := by linarith
    have e := hpt (Complex.arg (z : ℂ) / (2 * Real.pi)) hr
    have e2 : Real.log (7 / 4 + 1 / 4 * (4 * Real.exp τ - 3) - 1) = τ := by
      rw [show 7 / 4 + 1 / 4 * (4 * Real.exp τ - 3) - 1 = Real.exp τ by ring, Real.log_exp]
    rw [hz', e2] at e
    exact e

/-- **The curves of the torus which run once along the core of the solid torus.**  In the skein
module of the first solid torus, oriented as a part of the 3-sphere in which the two-sided
collar of the Clifford torus preserves orientation, the band over the curve of slope `(1, -m)`
of the torus, pushed into the solid torus, is `(-A³)^m` times the band over the curve of slope
`(1, 0)`: the curve of slope `(1, -m)` is the longitude with `m` more twists of the framing. -/
theorem mk_collar_torusCurve
    {oN : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {o₁ : Manifold.Orientation (𝓡 3) lower} (h₁ : o₁.Preserves oN Subtype.val)
    (hB : (Skein.thickenedOrientation Surface.torusOrientation).Preserves oN bicollar)
    (A : Rˣ) (m : ℤ) {K K' : Skein.FramedLink (𝓡 3) lower}
    (hK : (K : Set lower) = collar '' (Skein.torusCurve 1 0 ×ˢ Icc (-Real.log 2) 0))
    (hK' : (K' : Set lower) = collar '' (Skein.torusCurve 1 (-m) ×ˢ Icc (-Real.log 2) 0)) :
    Skein.SkeinModule.mk o₁ R A K' =
      (((-(A ^ 3)) ^ m : Rˣ) : R) • Skein.SkeinModule.mk o₁ R A K := by
  have hπ := isLatticeCover_cover
  have hw : (0 : ℝ) < 1 / 4 := by norm_num
  -- sliding a band from the axis to the distance `7/4`
  have hslide : ∀ (n : ℤ) {L : Skein.FramedLink (𝓡 3) lower},
      (L : Set lower) = collar '' (Skein.torusCurve 1 (-n) ×ˢ Icc (-Real.log 2) 0) →
      Skein.SkeinModule.mk o₁ R A (hπ.link (isBandFamilyMod_twistBand n 0 hw.ne')) =
        Skein.SkeinModule.mk o₁ R A L := by
    intro n L hL
    refine Skein.SkeinModule.mk_eq_of_isotopic _ R A (hπ.bandIsotopic
      (F := fun u _ => twistBand n (u * (7 / 4)) (1 / 4))
      (fun _ => contDiff_twistBand_family n (7 / 4) (1 / 4))
      (fun u _ => isBandFamilyMod_twistBand n (u * (7 / 4)) hw.ne') ?_ ?_).isotopic
    · rw [hπ.coe_link, zero_mul]
    · rw [hL, one_mul, image_cover_twistBand]
  have hK0 : (K : Set lower) =
      collar '' (Skein.torusCurve 1 (-(0 : ℤ)) ×ˢ Icc (-Real.log 2) 0) := by
    rw [hK, neg_zero]
  rw [← hslide m hK', ← hslide 0 hK0]
  exact mk_link_twistBand (preserves_cover h₁ hB) A m hw

end Clifford
end WRT

namespace Skein

/-- The class of the curve of slope `(p, q)` in the skein algebra of the torus is the class of
every framed link of the thickened torus whose set of points is the band over this curve between
two heights. -/
theorem curveClass_torusCurve_eq_mk (R : Type*) [CommRing R] (A : Rˣ) {p q : ℤ}
    (h : IsCoprime p q) {a b : ℝ} (hab : a < b)
    {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (hL : (L : Set ((Circle × Circle) × ℝ)) = torusCurve p q ×ˢ Icc a b) :
    curveClass Surface.torusOrientation R A (torusCurve p q) =
      SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L := by
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at h
    exact not_isCoprime_zero_zero h
  rw [curveClass_of_boundaryless]
  refine SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.bandIsotopic_of_iUnion_prod_Icc
    (n := 1) (γ := fun _ => Torus.slopeParam p q) (a := fun _ => -1) (b := fun _ => 1)
    (a' := fun _ => a) (b' := fun _ => b) (fun _ => by norm_num) (fun _ => hab)
    (fun _ => Torus.contMDiff_slopeParam _ _) (fun _ => Torus.periodic_slopeParam _ _)
    (fun _ t => Torus.mfderiv_slopeParam_ne_zero hne t)
    (fun _ t t' e => (Torus.slopeParam_eq_iff h).1 e)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) ?_ ?_).isotopic
  · rw [coe_ofSet_torusCurve_prod_Icc h (by norm_num), iUnion_const,
      range_slopeParam_eq_torusCurve]
  · rw [hL, iUnion_const, range_slopeParam_eq_torusCurve]

end Skein
