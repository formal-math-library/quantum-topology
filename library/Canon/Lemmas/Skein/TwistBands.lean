/-
Explicit annuli and Möbius bands around the unit circle in three-space.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.Analysis.NormalBand
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.UnitInterval

/-!
# Bands around the unit circle

For a function `θ : ℝ → ℝ`, the band `Skein.twistBand θ` around the unit circle of the plane
`z = 0` in `ℝ³` has, over the point `(cos s, sin s, 0)` of the circle, the segment of half-length
`1 / 2` which lies in the plane through the point and the axis of the circle and makes the angle
`θ s` with the radius.  For `θ = 0` this is the flat annulus between the radii `1 / 2` and
`3 / 2`, for `θ = π / 2` the cylinder of height `1` over the circle, and for `θ s = s / 2` a
Möbius band.

The file proves what makes these maps embedded bands: smoothness, injectivity of the
differential on the strip `ℝ × [-1, 1]`, and injectivity on `[0, 2π) × [-1, 1]`.

It also treats bands in the thickened plane `ℝ² × [0, 1]`, a manifold with boundary: the flat
annulus at a fixed level, and the cylinder over the unit circle.

The last part is about the thickened plane with the product of its standard orientations, and
about two branches of a link which lie over each other there:

* `Skein.preservesAt_thick_iff`: a map from `ℝ³` into the thickened plane preserves orientation
  at a point exactly when its Jacobian determinant is positive there;
* `Skein.crossingChart_height`, `Skein.crossingChart_height_level`: a chart of the thickened
  plane which sends vertical lines into vertical segments and preserves orientation along a
  vertical segment has the branch through the upper end of the segment above the branch through
  the lower end exactly when the directions of the two branches form a positive frame of the
  plane;
* `Skein.exists_crossingChart`, `Skein.exists_crossingChart_level`: conversely such a chart
  exists for two branches whose heights stay in `[1/4, 3/4]`;
* `Skein.twoCircles`, `Skein.stackedAnnuli`: two round circles which cross in two points, and
  two flat annuli over them at the levels `3 / 4` and `1 / 4`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- The field along the unit circle which spans the band `Skein.twistBand θ`: at the parameter
`s` it has length `1 / 2` and makes the angle `θ s` with the radius of the circle, in the plane
through the radius and the axis. -/
def twistField (θ : ℝ → ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (θ s) * Real.cos s / 2, Real.cos (θ s) * Real.sin s / 2, Real.sin (θ s) / 2]

/-- The band around the unit circle of the plane `z = 0` with twisting angle `θ`: the point of
parameter `(s, u)` lies over the point of parameter `s` of the circle, at the signed distance
`u / 2` along the segment which makes the angle `θ s` with the radius. -/
def twistBand (θ : ℝ → ℝ) (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 + x.2 / 2 * Real.cos (θ x.1)) * Real.cos x.1,
    (1 + x.2 / 2 * Real.cos (θ x.1)) * Real.sin x.1, x.2 / 2 * Real.sin (θ x.1)]

/-- The band is the band map of the unit circle with the field `Skein.twistField θ`. -/
theorem twistBand_eq_bandMap (θ : ℝ → ℝ) :
    twistBand θ = NormalBand.bandMap Knot.unknotCurve (twistField θ) := by
  funext x
  ext i
  fin_cases i <;>
    simp [twistBand, NormalBand.bandMap, Knot.unknotCurve, twistField] <;> ring

/-- The spanning field of a band with smooth twisting angle is smooth. -/
theorem contDiff_twistField {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (twistField θ) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ((Real.contDiff_cos.comp hθ).mul Real.contDiff_cos).div_const 2
  · exact ((Real.contDiff_cos.comp hθ).mul Real.contDiff_sin).div_const 2
  · exact (Real.contDiff_sin.comp hθ).div_const 2

/-- A band with smooth twisting angle is a smooth map of the plane. -/
theorem contDiff_twistBand {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (twistBand θ) := by
  rw [twistBand_eq_bandMap]
  exact (Knot.contDiff_unknotCurve.comp contDiff_fst).add
    (contDiff_snd.smul ((contDiff_twistField hθ).comp contDiff_fst))

/-- The derivative of the spanning field of a band. -/
theorem hasDerivAt_twistField {θ : ℝ → ℝ} {θ' s : ℝ} (hθ : HasDerivAt θ θ' s) :
    HasDerivAt (twistField θ)
      (!₂[(-Real.sin (θ s) * θ' * Real.cos s + Real.cos (θ s) * -Real.sin s) / 2,
        (-Real.sin (θ s) * θ' * Real.sin s + Real.cos (θ s) * Real.cos s) / 2,
        Real.cos (θ s) * θ' / 2] : EuclideanSpace ℝ (Fin 3)) s := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (hθ.cos.mul (Real.hasDerivAt_cos s)).div_const 2
  · exact (hθ.cos.mul (Real.hasDerivAt_sin s)).div_const 2
  · exact hθ.sin.div_const 2

/-- On the strip `ℝ × [-1, 1]` the two partial derivatives of a band are linearly independent. -/
theorem linearIndependent_twistBand {θ : ℝ → ℝ} (hθ : Differentiable ℝ θ) (s : ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    LinearIndependent ℝ
      ![deriv Knot.unknotCurve s + u • deriv (twistField θ) s, twistField θ s] := by
  rw [(Knot.hasDerivAt_unknotCurve s).deriv, (hasDerivAt_twistField (hθ s).hasDerivAt).deriv]
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have e0 := congrFun (congrArg WithLp.ofLp h) 0
  have e1 := congrFun (congrArg WithLp.ofLp h) 1
  have e2 := congrFun (congrArg WithLp.ofLp h) 2
  simp [twistField] at e0 e1 e2
  have hs := Real.sin_sq_add_cos_sq s
  have hc := Real.sin_sq_add_cos_sq (θ s)
  have hC : |Real.cos (θ s)| ≤ 1 := Real.abs_cos_le_one _
  have hpos : 0 < 1 + u / 2 * Real.cos (θ s) := by
    have h1 : |u / 2 * Real.cos (θ s)| ≤ 1 / 2 := by
      rw [abs_mul, abs_div, abs_two]
      have hu' : |u| ≤ 1 := abs_le.2 hu
      calc |u| / 2 * |Real.cos (θ s)| ≤ 1 / 2 * 1 :=
            mul_le_mul (by linarith) hC (abs_nonneg _) (by norm_num)
        _ = 1 / 2 := by ring
    linarith [(abs_le.1 h1).1]
  have ha : a * (1 + u / 2 * Real.cos (θ s)) = 0 := by
    linear_combination (-Real.sin s) * e0 + Real.cos s * e1 -
      a * (1 + u / 2 * Real.cos (θ s)) * hs
  have ha0 : a = 0 := (mul_eq_zero.1 ha).resolve_right hpos.ne'
  subst ha0
  refine ⟨rfl, ?_⟩
  linear_combination (2 * Real.cos (θ s) * Real.cos s) * e0 +
    (2 * Real.cos (θ s) * Real.sin s) * e1 + (2 * Real.sin (θ s)) * e2 -
    b * Real.cos (θ s) ^ 2 * hs - b * hc

/-- On the strip `ℝ × [-1, 1]` the differential of a band with smooth twisting angle is
injective. -/
theorem injective_mfderiv_twistBand {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (s : ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (twistBand θ) (s, u)) := by
  have hc1 : ContDiff ℝ 1 Knot.unknotCurve := Knot.contDiff_unknotCurve.of_le (by simp)
  have hv1 : ContDiff ℝ 1 (twistField θ) := (contDiff_twistField hθ).of_le (by simp)
  have h := (NormalBand.hasStrictFDerivAt_bandMap hc1 hv1 (s, u)).hasFDerivAt
  have hd : Differentiable ℝ θ := hθ.differentiable (by simp)
  have hli := linearIndependent_twistBand hd s hu
  have h3 : fderiv ℝ (twistBand θ) (s, u) =
      NormalBand.bandDeriv Knot.unknotCurve (twistField θ) (s, u) := by
    rw [twistBand_eq_bandMap]
    exact h.fderiv
  have key : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (twistBand θ) (s, u) :
      ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) =
      NormalBand.bandDeriv Knot.unknotCurve (twistField θ) (s, u) := by
    rw [mfderiv_eq_fderiv, h3]
    rfl
  have hinj : Function.Injective (NormalBand.bandDeriv Knot.unknotCurve (twistField θ) (s, u)) :=
    NormalBand.bandDeriv_injective hli
  intro x y hxy
  refine hinj ?_
  rw [← congrFun key x, ← congrFun key y]
  exact hxy

/-- A band is injective on the part `[0, 2π) × [-1, 1]` of the strip. -/
theorem injOn_twistBand (θ : ℝ → ℝ) :
    Set.InjOn (twistBand θ)
      {x | x.1 ∈ Set.Ico 0 (2 * Real.pi) ∧ x.2 ∈ Set.Icc (-1 : ℝ) 1} := by
  rintro ⟨s, u⟩ ⟨hs, hu⟩ ⟨s', u'⟩ ⟨hs', hu'⟩ h
  have e0 := congrFun (congrArg WithLp.ofLp h) 0
  have e1 := congrFun (congrArg WithLp.ofLp h) 1
  have e2 := congrFun (congrArg WithLp.ofLp h) 2
  simp [twistBand] at e0 e1 e2
  have key : ∀ (v t : ℝ), v ∈ Set.Icc (-1 : ℝ) 1 → 0 < 1 + v / 2 * Real.cos (θ t) := by
    intro v t hv
    have h1 : |v / 2 * Real.cos (θ t)| ≤ 1 / 2 := by
      rw [abs_mul, abs_div, abs_two]
      have hv' : |v| ≤ 1 := abs_le.2 hv
      calc |v| / 2 * |Real.cos (θ t)| ≤ 1 / 2 * 1 :=
            mul_le_mul (by linarith) (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
        _ = 1 / 2 := by ring
    linarith [(abs_le.1 h1).1]
  have hr := key u s hu
  have hr' := key u' s' hu'
  set r := 1 + u / 2 * Real.cos (θ s) with hrdef
  set r' := 1 + u' / 2 * Real.cos (θ s') with hr'def
  have hsq : r ^ 2 = r' ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq s
    have h2 := Real.sin_sq_add_cos_sq s'
    calc r ^ 2 = (r * Real.cos s) ^ 2 + (r * Real.sin s) ^ 2 := by
          linear_combination (-r ^ 2) * h1
      _ = (r' * Real.cos s') ^ 2 + (r' * Real.sin s') ^ 2 := by rw [e0, e1]
      _ = r' ^ 2 := by linear_combination (r' ^ 2) * h2
  have hrr : r = r' := by
    have hprod : (r - r') * (r + r') = 0 := by linear_combination hsq
    rcases mul_eq_zero.1 hprod with h' | h'
    · linarith
    · linarith
  rw [← hrr] at e0 e1
  have hcos : Real.cos s = Real.cos s' := mul_left_cancel₀ hr.ne' e0
  have hsin : Real.sin s = Real.sin s' := mul_left_cancel₀ hr.ne' e1
  obtain ⟨k, hk⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hcos hsin
  have hpi := Real.pi_pos
  have hk0 : k = 0 := by
    have h1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
      rw [← hk]
      linarith [hs.1, hs.2, hs'.1, hs'.2]
    have h2 : (-1 : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by
      rw [← hk]
      linarith [hs.1, hs.2, hs'.1, hs'.2]
    have h3 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h1 (by positivity)
    have h4 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right h2 (by positivity)
    have h5 : k < 1 := by exact_mod_cast h3
    have h6 : -1 < k := by exact_mod_cast h4
    omega
  have hss : s = s' := by
    rw [hk0] at hk
    simpa [sub_eq_zero] using hk
  subst hss
  have hc := Real.sin_sq_add_cos_sq (θ s)
  have huu : u = u' := by
    have h3 : u / 2 * Real.cos (θ s) = u' / 2 * Real.cos (θ s) := by
      have := hrr
      rw [hrdef, hr'def] at this
      linarith
    linear_combination (2 * Real.cos (θ s)) * h3 + (2 * Real.sin (θ s)) * e2 -
      (u - u') * hc
  rw [huu]

/-! ### The flat annulus seen from above -/

/-- The round annulus of the plane between the circles of radius `1 / 2` and `3 / 2`: the
projection to the plane `z = 0` of the band with twisting angle `0`. -/
def planeAnnulus (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 + x.2 / 2) * Real.cos x.1, (1 + x.2 / 2) * Real.sin x.1]

/-- The plane annulus is a smooth map. -/
theorem contDiff_planeAnnulus : ContDiff ℝ ∞ planeAnnulus := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_const.add (contDiff_snd.div_const 2)).mul (Real.contDiff_cos.comp contDiff_fst)
  · exact (contDiff_const.add (contDiff_snd.div_const 2)).mul (Real.contDiff_sin.comp contDiff_fst)

/-- On the strip `ℝ × [-1, 1]` the differential of the plane annulus is injective. -/
theorem injective_mfderiv_planeAnnulus (s : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planeAnnulus (s, u)) := by
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => !₂[Real.cos t, Real.sin t]
  let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => !₂[Real.cos t / 2, Real.sin t / 2]
  have hc : ContDiff ℝ ∞ c := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin
  have hv : ContDiff ℝ ∞ v := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact Real.contDiff_cos.div_const 2
    · exact Real.contDiff_sin.div_const 2
  have hc' : ∀ t, HasDerivAt c (!₂[-Real.sin t, Real.cos t] : EuclideanSpace ℝ (Fin 2)) t := by
    intro t
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · exact Real.hasDerivAt_cos t
    · exact Real.hasDerivAt_sin t
  have hv' : ∀ t,
      HasDerivAt v (!₂[-Real.sin t / 2, Real.cos t / 2] : EuclideanSpace ℝ (Fin 2)) t := by
    intro t
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · exact (Real.hasDerivAt_cos t).div_const 2
    · exact (Real.hasDerivAt_sin t).div_const 2
  have heq : planeAnnulus = NormalBand.bandMap c v := by
    funext x
    ext i
    fin_cases i <;> simp [planeAnnulus, NormalBand.bandMap, c, v] <;> ring
  have hli : LinearIndependent ℝ ![deriv c s + u • deriv v s, v s] := by
    rw [(hc' s).deriv, (hv' s).deriv]
    refine LinearIndependent.pair_iff.2 fun a b h => ?_
    have e0 := congrFun (congrArg WithLp.ofLp h) 0
    have e1 := congrFun (congrArg WithLp.ofLp h) 1
    simp [v] at e0 e1
    have hs := Real.sin_sq_add_cos_sq s
    have ha : a * (1 + u / 2) = 0 := by
      linear_combination (-Real.sin s) * e0 + Real.cos s * e1 - a * (1 + u / 2) * hs
    have ha0 : a = 0 := (mul_eq_zero.1 ha).resolve_right (by linarith [hu.1])
    subst ha0
    refine ⟨rfl, ?_⟩
    linear_combination (2 * Real.cos s) * e0 + (2 * Real.sin s) * e1 - b * hs
  have h := (NormalBand.hasStrictFDerivAt_bandMap (hc.of_le (by simp)) (hv.of_le (by simp))
    (s, u)).hasFDerivAt
  have h3 : fderiv ℝ planeAnnulus (s, u) = NormalBand.bandDeriv c v (s, u) := by
    rw [heq]
    exact h.fderiv
  have key : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planeAnnulus (s, u) :
      ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) = NormalBand.bandDeriv c v (s, u) := by
    rw [mfderiv_eq_fderiv, h3]
    rfl
  have hinj : Function.Injective (NormalBand.bandDeriv c v (s, u)) :=
    NormalBand.bandDeriv_injective hli
  intro x y hxy
  refine hinj ?_
  rw [← congrFun key x, ← congrFun key y]
  exact hxy


/-! ### Bands in the thickened plane `ℝ² × [0, 1]` -/

/-- A smooth map of the strip into the thickened plane `ℝ² × [0, 1]`, with plane part `f` and
height `g`, parametrises an embedded annulus in the interior if it is `2π`-periodic in the first
variable, its differential is injective on the strip `ℝ × [-1, 1]`, it is injective on the part
of the strip with first coordinate in `[0, 2π)`, and the heights lie strictly between `0` and
`1`: the map is smooth for the product model, periodic, has injective differential on the strip,
is injective on the same part of the strip, and takes its values in the interior. -/
theorem prodMk_band {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {g : ℝ × ℝ → unitInterval}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ fun x => (g x : ℝ))
    (hper : ∀ s u, f (s + 2 * Real.pi, u) = f (s, u) ∧ g (s + 2 * Real.pi, u) = g (s, u))
    (hinj : ∀ s, ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v : ℝ × ℝ,
      fderiv ℝ f (s, u) v = 0 → fderiv ℝ (fun x => (g x : ℝ)) (s, u) v = 0 → v = 0)
    (hinjOn : Set.InjOn (fun x : ℝ × ℝ => (f x, g x))
      {x | x.1 ∈ Set.Ico 0 (2 * Real.pi) ∧ x.2 ∈ Set.Icc (-1 : ℝ) 1})
    (hint : ∀ x, 0 < (g x : ℝ) ∧ (g x : ℝ) < 1) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1)) ∞
        (fun x : ℝ × ℝ => (f x, g x)) ∧
      (∀ s u, (f (s + 2 * Real.pi, u), g (s + 2 * Real.pi, u)) = (f (s, u), g (s, u))) ∧
      (∀ s, ∀ u ∈ Set.Icc (-1 : ℝ) 1, Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1))
          (fun x : ℝ × ℝ => (f x, g x)) (s, u))) ∧
      Set.InjOn (fun x : ℝ × ℝ => (f x, g x))
        {x | x.1 ∈ Set.Ico 0 (2 * Real.pi) ∧ x.2 ∈ Set.Icc (-1 : ℝ) 1} ∧
      ∀ s u, ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1)).IsInteriorPoint
        (f (s, u), g (s, u)) := by
  have hgc : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) ∞ g := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    exact ⟨Continuous.subtype_mk hg.continuous _, hg.contMDiff⟩
  refine ⟨hf.contMDiff.prodMk hgc, fun s u => Prod.ext (hper s u).1 (hper s u).2,
    fun s u hu => ?_, hinjOn, fun s u => ?_⟩
  · have hfm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f (s, u) :=
      (hf.contMDiff (s, u)).mdifferentiableAt (by simp)
    have hgm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) g (s, u) :=
      (hgc (s, u)).mdifferentiableAt (by simp)
    have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun z : unitInterval => (z : ℝ)) (g (s, u)) :=
      (contMDiff_subtypeVal_Icc (n := ∞) (g (s, u))).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (s, u) hval hgm
    have hpair := mfderiv_prodMk hfm hgm
    intro v w hvw
    have hvw' : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1))
        (fun x => (f x, g x)) (s, u) (v - w) = 0 := by
      rw [map_sub, hvw, sub_self]
    rw [hpair] at hvw'
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f (s, u) (v - w) = 0 :=
      congrArg Prod.fst hvw'
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) g (s, u) (v - w) = 0 := congrArg Prod.snd hvw'
    have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ((fun z : unitInterval => (z : ℝ)) ∘ g) (s, u)
        (v - w) = 0 := by
      rw [hcomp]
      show mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun z : unitInterval => (z : ℝ)) (g (s, u))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) g (s, u) (v - w)) = 0
      rw [h2, map_zero]
    rw [mfderiv_eq_fderiv] at h1 h3
    exact sub_eq_zero.1 (hinj s u hu (v - w) h1 h3)
  · have h := ModelWithCorners.interior_prod (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (J := 𝓡∂ 1) (M := EuclideanSpace ℝ (Fin 2)) (N := unitInterval)
    have h2 : ((f (s, u), g (s, u)) : EuclideanSpace ℝ (Fin 2) × unitInterval) ∈
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)).interior
          (EuclideanSpace ℝ (Fin 2) × unitInterval) := by
      rw [h]
      exact ⟨BoundarylessManifold.isInteriorPoint, Icc_isInteriorPoint_interior (hint (s, u))⟩
    exact h2

/-- The plane annulus is `2π`-periodic in the first variable. -/
theorem planeAnnulus_add_two_pi (s u : ℝ) :
    planeAnnulus (s + 2 * Real.pi, u) = planeAnnulus (s, u) := by
  simp [planeAnnulus]

/-- The plane annulus is injective on the part `[0, 2π) × [-1, 1]` of the strip. -/
theorem injOn_planeAnnulus :
    Set.InjOn planeAnnulus {x | x.1 ∈ Set.Ico 0 (2 * Real.pi) ∧ x.2 ∈ Set.Icc (-1 : ℝ) 1} := by
  intro x hx y hy hxy
  refine injOn_twistBand (fun _ => 0) hx hy ?_
  have e0 := congrFun (congrArg WithLp.ofLp hxy) 0
  have e1 := congrFun (congrArg WithLp.ofLp hxy) 1
  simp [planeAnnulus] at e0 e1
  ext i
  fin_cases i <;> simp [twistBand, e0, e1]

/-- The flat annulus at a level `c` strictly between `0` and `1` of the thickened plane
`ℝ² × [0, 1]` is an embedded annulus in the interior. -/
theorem levelAnnulus_band (c : unitInterval) (h0 : 0 < (c : ℝ)) (h1 : (c : ℝ) < 1) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1)) ∞
        (fun x : ℝ × ℝ => (planeAnnulus x, c)) ∧
      (∀ s u, (planeAnnulus (s + 2 * Real.pi, u), c) = (planeAnnulus (s, u), c)) ∧
      (∀ s, ∀ u ∈ Set.Icc (-1 : ℝ) 1, Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1))
          (fun x : ℝ × ℝ => (planeAnnulus x, c)) (s, u))) ∧
      Set.InjOn (fun x : ℝ × ℝ => (planeAnnulus x, c))
        {x | x.1 ∈ Set.Ico 0 (2 * Real.pi) ∧ x.2 ∈ Set.Icc (-1 : ℝ) 1} ∧
      ∀ s u, ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1)).IsInteriorPoint
        (planeAnnulus (s, u), c) := by
  refine prodMk_band (g := fun _ => c) contDiff_planeAnnulus contDiff_const
    (fun s u => ⟨planeAnnulus_add_two_pi s u, rfl⟩) (fun s u hu v hv _ => ?_)
    (fun x hx y hy hxy => injOn_planeAnnulus hx hy (congrArg Prod.fst hxy)) fun _ => ⟨h0, h1⟩
  have h := injective_mfderiv_planeAnnulus s hu
  rw [mfderiv_eq_fderiv] at h
  exact h (hv.trans (map_zero _).symm)

/-- The cylinder over the unit circle in the thickened plane `ℝ² × [0, 1]`, between the heights
`1 / 2 - sin 1 / 4` and `1 / 2 + sin 1 / 4`, is an embedded annulus in the interior: the point of
parameter `(s, u)` is `(cos s, sin s)` at the height `1 / 2 + sin u / 4`. -/
theorem levelCylinder_band (g : ℝ × ℝ → unitInterval)
    (hg : ∀ x, (g x : ℝ) = 1 / 2 + Real.sin x.2 / 4) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1)) ∞
        (fun x : ℝ × ℝ => ((!₂[Real.cos x.1, Real.sin x.1] : EuclideanSpace ℝ (Fin 2)), g x)) ∧
      (∀ s u, ((!₂[Real.cos (s + 2 * Real.pi), Real.sin (s + 2 * Real.pi)] :
          EuclideanSpace ℝ (Fin 2)), g (s + 2 * Real.pi, u)) =
        ((!₂[Real.cos s, Real.sin s] : EuclideanSpace ℝ (Fin 2)), g (s, u))) ∧
      (∀ s, ∀ u ∈ Set.Icc (-1 : ℝ) 1, Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1))
          (fun x : ℝ × ℝ => ((!₂[Real.cos x.1, Real.sin x.1] : EuclideanSpace ℝ (Fin 2)), g x))
          (s, u))) ∧
      Set.InjOn
        (fun x : ℝ × ℝ => ((!₂[Real.cos x.1, Real.sin x.1] : EuclideanSpace ℝ (Fin 2)), g x))
        {x | x.1 ∈ Set.Ico 0 (2 * Real.pi) ∧ x.2 ∈ Set.Icc (-1 : ℝ) 1} ∧
      ∀ s u, ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1)).IsInteriorPoint
        ((!₂[Real.cos s, Real.sin s] : EuclideanSpace ℝ (Fin 2)), g (s, u)) := by
  have hgfun : (fun x => (g x : ℝ)) = fun x : ℝ × ℝ => 1 / 2 + Real.sin x.2 / 4 := funext hg
  have hf : ContDiff ℝ ∞
      (fun x : ℝ × ℝ => (!₂[Real.cos x.1, Real.sin x.1] : EuclideanSpace ℝ (Fin 2))) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact Real.contDiff_cos.comp contDiff_fst
    · exact Real.contDiff_sin.comp contDiff_fst
  have hgs : ContDiff ℝ ∞ (fun x => (g x : ℝ)) := by
    rw [hgfun]
    exact contDiff_const.add ((Real.contDiff_sin.comp contDiff_snd).div_const 4)
  have hpi := Real.pi_gt_three
  refine prodMk_band hf hgs (fun s u => ⟨by simp, Subtype.ext (by rw [hg, hg])⟩)
    (fun s u hu v hv hv' => ?_) ?_ fun x => ?_
  · have h0 : HasFDerivAt (fun x : ℝ × ℝ => Real.cos x.1)
        ((-Real.sin s) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, u) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, u))).cos
    have h1 : HasFDerivAt (fun x : ℝ × ℝ => Real.sin x.1)
        ((Real.cos s) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, u) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, u))).sin
    have hd := (hf.differentiable (by simp) (s, u)).hasFDerivAt
    have e0 := (hasFDerivWithinAt_univ.1
      (hasFDerivWithinAt_euclidean.1 (hasFDerivWithinAt_univ.2 hd) 0)).unique h0
    have e1 := (hasFDerivWithinAt_univ.1
      (hasFDerivWithinAt_euclidean.1 (hasFDerivWithinAt_univ.2 hd) 1)).unique h1
    have a0 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) e0
    have a1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) e1
    simp only [ContinuousLinearMap.comp_apply, hv] at a0 a1
    simp at a0 a1
    have hv1 : v.1 = 0 := by
      rcases a0 with h | h
      · rcases a1 with h' | h'
        · have := Real.sin_sq_add_cos_sq s
          rw [h, h'] at this
          norm_num at this
        · exact h'
      · exact h
    have h2 : HasFDerivAt (fun x : ℝ × ℝ => 1 / 2 + Real.sin x.2 / 4)
        ((4 : ℝ)⁻¹ • (Real.cos u • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, u) := by
      have := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, u))).sin).const_smul
        (4 : ℝ)⁻¹
      refine (this.const_add (1 / 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => ?_)
      simp [div_eq_inv_mul]
    rw [hgfun, h2.fderiv] at hv'
    have hcos : 0 < Real.cos u :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hv2 : v.2 = 0 := by
      simp at hv'
      exact hv'.resolve_left hcos.ne'
    exact Prod.ext hv1 hv2
  · rintro ⟨s, u⟩ ⟨hs, hu⟩ ⟨s', u'⟩ ⟨hs', hu'⟩ h
    have hp := congrArg Prod.fst h
    have hq := congrArg (fun z : EuclideanSpace ℝ (Fin 2) × unitInterval => (z.2 : ℝ)) h
    have e0 : Real.cos s = Real.cos s' := congrFun (congrArg WithLp.ofLp hp) 0
    have e1 : Real.sin s = Real.sin s' := congrFun (congrArg WithLp.ofLp hp) 1
    obtain ⟨k, hk⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq e0 e1
    have hpos := Real.pi_pos
    have hk0 : k = 0 := by
      have h1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
        rw [← hk]
        linarith [hs.2, hs'.1]
      have h2 : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by
        rw [← hk]
        linarith [hs.1, hs'.2]
      have h3 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h1 (by positivity)
      have h4 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right h2 (by positivity)
      have h5 : k < 1 := by exact_mod_cast h3
      have h6 : -1 < k := by exact_mod_cast h4
      omega
    have hss : s = s' := by
      rw [hk0] at hk
      simpa [sub_eq_zero] using hk
    have hsin : Real.sin u = Real.sin u' := by
      simp only [hg] at hq
      linarith
    have huu : u = u' := Real.injOn_sin ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith [hu'.1], by linarith [hu'.2]⟩ hsin
    rw [hss, huu]
  · rw [hg]
    constructor <;> linarith [Real.neg_one_le_sin x.2, Real.sin_le_one x.2]

end Skein

/-! ### The orientation of the thickened plane -/

section ThickenedPlane

open Module

open scoped Topology

namespace Orientation

/-- The product orientation in terms of bases indexed by initial segments of the integers: the
product of the orientations of a basis of `E` with `m` vectors and a basis of `F` with `n` vectors
is the orientation of the basis of `E × F` formed by the first basis followed by the second. -/
private theorem prod_orientation_reindex_aux {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] {m n : ℕ}
    (hE : finrank ℝ E = m) (hF : finrank ℝ F = n) (hn : finrank ℝ (E × F) = m + n)
    (e : Basis (Fin m) ℝ E) (f : Basis (Fin n) ℝ F) :
    Orientation.prod (e.reindex (finCongr hE.symm)).orientation
        (f.reindex (finCongr hF.symm)).orientation =
      (((e.prod f).reindex finSumFinEquiv).reindex (finCongr hn.symm)).orientation := by
  subst hE
  subst hF
  rw [Orientation.prod_basis_orientation]
  congr 1
  apply Basis.eq_of_apply_eq
  intro k
  obtain ⟨s, rfl⟩ := (finSumFinrankEquiv ℝ E F).surjective k
  rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.reindex_apply, Basis.reindex_apply]
  rcases s with i | j
  · have h : finSumFinEquiv.symm ((finCongr hn.symm).symm (finSumFinrankEquiv ℝ E F (Sum.inl i))) =
        Sum.inl i := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [finSumFinrankEquiv]
    rw [h]
    simp
  · have h : finSumFinEquiv.symm ((finCongr hn.symm).symm (finSumFinrankEquiv ℝ E F (Sum.inr j))) =
        Sum.inr j := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [finSumFinrankEquiv]
    rw [h]
    simp

end Orientation

namespace Skein

/-- The basis `(e₀, 0)`, `(e₁, 0)`, `(0, e₀)` of the product of the Euclidean plane and the
Euclidean line. -/
def thickBasis : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
  ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.prod
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis).reindex finSumFinEquiv

/-- The coordinates of a vector in `Skein.thickBasis`. -/
theorem thickBasis_repr (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    thickBasis.repr v 0 = v.1 0 ∧ thickBasis.repr v 1 = v.1 1 ∧ thickBasis.repr v 2 = v.2 0 := by
  unfold thickBasis
  have h0 : (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 := by decide
  have h1 : (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 := by decide
  have h2 : (finSumFinEquiv (m := 2) (n := 1)).symm 2 = Sum.inr 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [Basis.repr_reindex_apply, h0]
    simp
  · rw [Basis.repr_reindex_apply, h1]
    simp
  · rw [Basis.repr_reindex_apply, h2]
    simp

/-- The product of the Euclidean plane and the Euclidean line has dimension three. -/
theorem finrank_thick : finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3 := by
  simp

/-- Below the top level, the thickened plane `ℝ² × [0, 1]` is oriented by the basis `(e₀, 0)`,
`(e₁, 0)`, `(0, e₀)`. -/
theorem prod_icc_toFun_of_lt (q : EuclideanSpace ℝ (Fin 2) × unitInterval) (hq : (q.2 : ℝ) < 1) :
    ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.icc 0 1)).toFun q =
      (thickBasis.reindex (finCongr finrank_thick.symm)).orientation := by
  rw [Manifold.Orientation.prod_toFun, Manifold.Orientation.icc_toFun_of_lt hq]
  show Orientation.prod (R := ℝ) (E := EuclideanSpace ℝ (Fin 2)) (F := EuclideanSpace ℝ (Fin 1))
        (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)
        Manifold.Orientation.line = _
  rw [← Basis.orientation_reindex]
  exact Orientation.prod_orientation_reindex_aux (E := EuclideanSpace ℝ (Fin 2))
    (F := EuclideanSpace ℝ (Fin 1)) (m := 2) (n := 1) finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin (by simp) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis

/-- The differential of a map from `ℝ³` into the thickened plane `ℝ² × [0, 1]` in terms of the
ordinary derivatives of its plane part and of its height, given the differential `L` of the
inclusion of the segment into the line at the height of the point. -/
theorem mfderiv_thick_aux {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × unitInterval}
    {q : EuclideanSpace ℝ (Fin 3)}
    (hΨ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) Ψ q)
    {L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ}
    (hval : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) (Ψ q).2 L)
    {A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hA : HasFDerivAt (fun x => (Ψ x).1) A q) (hB : HasFDerivAt (fun x => ((Ψ x).2 : ℝ)) B q)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ w : EuclideanSpace ℝ (Fin 1),
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) Ψ q v :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = (A v, w) ∧ L w = B v := by
  have hfm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x => (Ψ x).1) q := hA.differentiableAt.mdifferentiableAt
  have hgm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 1) (fun x => (Ψ x).2) q :=
    hΨ.snd
  have hcomp := mfderiv_comp q hval.mdifferentiableAt hgm
  have hpair := mfderiv_prodMk hfm hgm
  have h1 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x => (Ψ x).1) q = A := by
    rw [mfderiv_eq_fderiv]
    exact hA.fderiv
  have h2 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ)
      ((Subtype.val : unitInterval → ℝ) ∘ fun x => (Ψ x).2) q = B := by
    rw [mfderiv_eq_fderiv]
    exact hB.fderiv
  refine ⟨mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 1) (fun x => (Ψ x).2) q v, ?_, ?_⟩
  · have : Ψ = fun x => ((Ψ x).1, (Ψ x).2) := rfl
    conv_lhs => rw [this]
    rw [hpair, ← h1]
    rfl
  · rw [← h2, hcomp, hval.mfderiv]
    rfl

/-- The differential of a map from `ℝ³` into the thickened plane `ℝ² × [0, 1]`, at a point which
is not sent to the top level, in terms of the ordinary derivatives of its plane part and of its
height. -/
theorem mfderiv_thick {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × unitInterval}
    {q : EuclideanSpace ℝ (Fin 3)}
    (hΨ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) Ψ q)
    (hq : ((Ψ q).2 : ℝ) < 1)
    {A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hA : HasFDerivAt (fun x => (Ψ x).1) A q) (hB : HasFDerivAt (fun x => ((Ψ x).2 : ℝ)) B q)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) Ψ q v :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      (A v, EuclideanSpace.single 0 (B v)) := by
  obtain ⟨w, hw, hL⟩ := mfderiv_thick_aux hΨ (Manifold.hasMFDerivAt_subtypeVal_Icc_of_lt 0 1 hq)
    hA hB v
  rw [hw]
  refine Prod.ext rfl ?_
  ext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simpa using hL

/-- If the differential of a map from `ℝ³` into the thickened plane is injective at a point, a
non-zero vector which the derivative of the plane part kills is not killed by the derivative of
the height. -/
theorem fderiv_height_ne_zero
    {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × unitInterval}
    {q : EuclideanSpace ℝ (Fin 3)}
    (hΨ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) Ψ q)
    {A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hA : HasFDerivAt (fun x => (Ψ x).1) A q) (hB : HasFDerivAt (fun x => ((Ψ x).2 : ℝ)) B q)
    (hinj : Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) Ψ q))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) (hAv : A v = 0) : B v ≠ 0 := by
  intro hBv
  have key : ∀ (L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ),
      (∀ w : EuclideanSpace ℝ (Fin 1), L w = 0 → w = 0) →
      HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) (Ψ q).2 L → False := by
    intro L hL hval
    obtain ⟨w, hw, hLw⟩ := mfderiv_thick_aux hΨ hval hA hB v
    have hw0 : w = 0 := hL w (hLw.trans hBv)
    refine hv (hinj ?_)
    have hz := map_zero (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) Ψ q)
    rw [hAv, hw0] at hw
    exact hw.trans hz.symm
  rcases lt_or_ge ((Ψ q).2 : ℝ) 1 with h | h
  · refine key _ (fun w hw => ?_) (Manifold.hasMFDerivAt_subtypeVal_Icc_of_lt 0 1 h)
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simpa using hw
  · refine key _ (fun w hw => ?_) (Manifold.hasMFDerivAt_subtypeVal_Icc_of_le 0 1 h)
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simpa using hw

/-- The determinant of three vectors with respect to `thickBasis`. -/
theorem thickBasis_det (w : Fin 3 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    thickBasis.det w = Matrix.det !![(w 0).1 0, (w 1).1 0, (w 2).1 0;
      (w 0).1 1, (w 1).1 1, (w 2).1 1; (w 0).2 0, (w 1).2 0, (w 2).2 0] := by
  rw [Basis.det_apply]
  congr 1
  ext i j
  rw [Basis.toMatrix_apply]
  have h0 := thickBasis_repr (w 0)
  have h1 := thickBasis_repr (w 1)
  have h2 := thickBasis_repr (w 2)
  fin_cases i <;> fin_cases j <;>
    simp [h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]

/-- A map from `ℝ³` into the thickened plane `ℝ² × [0, 1]`, with the product of the standard
orientations, preserves orientation at a point which is not sent to the top level exactly when
the Jacobian determinant of its plane part and its height is positive. -/
theorem preservesAt_thick_iff
    {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × unitInterval}
    {q : EuclideanSpace ℝ (Fin 3)}
    (hΨ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) Ψ q)
    (hq : ((Ψ q).2 : ℝ) < 1)
    {A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hA : HasFDerivAt (fun x => (Ψ x).1) A q) (hB : HasFDerivAt (fun x => ((Ψ x).2 : ℝ)) B q) :
    (Manifold.Orientation.euclidean 3).PreservesAt
        ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.icc 0 1)) Ψ q ↔
      0 < Matrix.det !![A (EuclideanSpace.single 0 1) 0, A (EuclideanSpace.single 1 1) 0,
          A (EuclideanSpace.single 2 1) 0;
        A (EuclideanSpace.single 0 1) 1, A (EuclideanSpace.single 1 1) 1,
          A (EuclideanSpace.single 2 1) 1;
        B (EuclideanSpace.single 0 1), B (EuclideanSpace.single 1 1),
          B (EuclideanSpace.single 2 1)] := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hb : (Manifold.Orientation.euclidean 3).toFun q =
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr hn.symm)).orientation :=
    (Basis.orientation_reindex _ _).symm
  have hb' := prod_icc_toFun_of_lt (Ψ q) hq
  have hw := mfderiv_thick hΨ hq hA hB
  set w : Fin 3 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) := fun i =>
    (A ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i),
      EuclideanSpace.single 0 (B ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i))) with hwdef
  have key : thickBasis.det w =
      Matrix.det !![A (EuclideanSpace.single 0 1) 0, A (EuclideanSpace.single 1 1) 0,
          A (EuclideanSpace.single 2 1) 0;
        A (EuclideanSpace.single 0 1) 1, A (EuclideanSpace.single 1 1) 1,
          A (EuclideanSpace.single 2 1) 1;
        B (EuclideanSpace.single 0 1), B (EuclideanSpace.single 1 1),
          B (EuclideanSpace.single 2 1)] := by
    rw [thickBasis_det]
    simp [hwdef]
  rw [← key]
  constructor
  · rintro ⟨T, hT, h⟩
    rw [hb, hb'] at h
    have h' := (Manifold.reindex_map_orientation_eq_iff hn finrank_thick _
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis thickBasis T).1 h
    have e : (fun i => T ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) = w :=
      funext fun i => (hT _).trans (hw _)
    exact lt_of_lt_of_eq h' (congrArg thickBasis.det e)
  · intro h
    refine Manifold.Orientation.preservesAt_of_basis_det_pos hn finrank_thick
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis thickBasis hb hb' ?_
    have e : (fun i => (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) Ψ q
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) = w :=
      funext fun i => hw _
    exact lt_of_lt_of_eq h (congrArg thickBasis.det e.symm)

/-- For a map into the thickened plane whose plane part does not change in the vertical
direction, the Jacobian determinant is the product of the Jacobian determinant of the plane part
and the vertical derivative of the height. -/
theorem preservesAt_thick_iff_of_vertical
    {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × unitInterval}
    {q : EuclideanSpace ℝ (Fin 3)}
    (hΨ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) Ψ q)
    (hq : ((Ψ q).2 : ℝ) < 1)
    {A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hA : HasFDerivAt (fun x => (Ψ x).1) A q) (hB : HasFDerivAt (fun x => ((Ψ x).2 : ℝ)) B q)
    (hA2 : A (EuclideanSpace.single 2 1) = 0) :
    (Manifold.Orientation.euclidean 3).PreservesAt
        ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.icc 0 1)) Ψ q ↔
      0 < (A (EuclideanSpace.single 0 1) 0 * A (EuclideanSpace.single 1 1) 1 -
        A (EuclideanSpace.single 0 1) 1 * A (EuclideanSpace.single 1 1) 0) *
          B (EuclideanSpace.single 2 1) := by
  rw [preservesAt_thick_iff hΨ hq hA hB, hA2, Matrix.det_fin_three]
  refine Iff.of_eq (congrArg (fun x : ℝ => 0 < x) ?_)
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.tail_cons, PiLp.zero_apply,
    Matrix.vecHead]
  ring

/-! ### The rule at a vertex -/

/-- The derivative of a function along a line. -/
theorem hasDerivAt_comp_line {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → Y} {A : X →L[ℝ] Y} {q : X}
    (hF : HasFDerivAt F A q) (e : X) : HasDerivAt (fun t : ℝ => F (q + t • e)) (A e) 0 := by
  have hline : HasDerivAt (fun t : ℝ => q + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add q
  have hF' : HasFDerivAt F A (q + (0 : ℝ) • e) := by simpa using hF
  exact hF'.comp_hasDerivAt 0 hline

/-- Moving a point of `ℝ³` along the three coordinate axes. -/
theorem vec3_add_smul_single (x y z t : ℝ) :
    (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) + t • EuclideanSpace.single 0 1 = !₂[x + t, y, z] ∧
    (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) + t • EuclideanSpace.single 1 1 = !₂[x, y + t, z] ∧
    (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) + t • EuclideanSpace.single 2 1 = !₂[x, y, z + t] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- **The rule at a vertex, read in the thickened plane.**  Let `Ψ` be a smooth map from `ℝ³`
into the thickened plane `ℝ² × [0, 1]` which sends vertical lines into vertical segments and
preserves orientation along the segment from `(0, 0, 0)` to `(0, 0, 1)`, for the product of the
standard orientations.  If the plane part of `Ψ` follows a curve with velocity `v₁` along the
line `(τ, 0, 1)` and a curve with velocity `v₂` along the line `(0, τ, 0)`, and the lower end of
the segment is not sent to the top level, then the image of `(0, 0, 1)` lies above the image of
`(0, 0, 0)` exactly when `(v₁, v₂)` is a positive frame of the plane: the product of the
determinant of `(v₁, v₂)` and the difference of the heights is positive. -/
theorem crossingChart_height
    {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × unitInterval}
    (hΨ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) ∞ Ψ)
    (hfib : ∀ q, (Ψ q).1 = (Ψ !₂[q 0, q 1, 0]).1)
    (hor : ∀ z ∈ Set.Icc (0 : ℝ) 1, (Manifold.Orientation.euclidean 3).PreservesAt
      ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.icc 0 1)) Ψ !₂[0, 0, z])
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : ∀ᶠ τ in 𝓝 (0 : ℝ), (Ψ !₂[τ, 0, 1]).1 = c₁ τ) (hv₁ : HasDerivAt c₁ v₁ 0)
    (h₂ : ∀ᶠ τ in 𝓝 (0 : ℝ), (Ψ !₂[0, τ, 0]).1 = c₂ τ) (hv₂ : HasDerivAt c₂ v₂ 0)
    (hlow : ((Ψ !₂[0, 0, 0]).2 : ℝ) < 1) :
    0 < (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) *
      (((Ψ !₂[0, 0, 1]).2 : ℝ) - ((Ψ !₂[0, 0, 0]).2 : ℝ)) := by
  set F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun q => (Ψ q).1 with hFdef
  set G : EuclideanSpace ℝ (Fin 3) → ℝ := fun q => ((Ψ q).2 : ℝ) with hGdef
  have hF : ContDiff ℝ ∞ F := (contMDiff_fst.comp hΨ).contDiff
  have hG : ContDiff ℝ ∞ G :=
    ((contMDiff_subtypeVal_Icc (n := ∞)).comp (contMDiff_snd.comp hΨ)).contDiff
  have hFd : ∀ q, HasFDerivAt F (fderiv ℝ F q) q := fun q =>
    (hF.differentiable (by simp) q).hasFDerivAt
  have hGd : ∀ q, HasFDerivAt G (fderiv ℝ G q) q := fun q =>
    (hG.differentiable (by simp) q).hasFDerivAt
  have hmd : ∀ q, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) Ψ q := fun q =>
    (hΨ q).mdifferentiableAt (by simp)
  have hfib' : ∀ x y z, F !₂[x, y, z] = F !₂[x, y, 0] := fun x y z => by
    simpa using hfib !₂[x, y, z]
  -- the derivative of the plane part along the segment
  have hA0 : ∀ z, fderiv ℝ F !₂[0, 0, z] (EuclideanSpace.single 0 1) = v₁ := by
    intro z
    have h := hasDerivAt_comp_line (hFd !₂[0, 0, z]) (EuclideanSpace.single 0 1)
    refine h.unique (hv₁.congr_of_eventuallyEq ?_)
    filter_upwards [h₁] with t ht
    rw [(vec3_add_smul_single 0 0 z t).1, zero_add, hfib', ← ht]
    exact (hfib' t 0 1).symm
  have hA1 : ∀ z, fderiv ℝ F !₂[0, 0, z] (EuclideanSpace.single 1 1) = v₂ := by
    intro z
    have h := hasDerivAt_comp_line (hFd !₂[0, 0, z]) (EuclideanSpace.single 1 1)
    refine h.unique (hv₂.congr_of_eventuallyEq ?_)
    filter_upwards [h₂] with t ht
    rw [(vec3_add_smul_single 0 0 z t).2.1, zero_add, hfib', ← ht]
  have hA2 : ∀ z, fderiv ℝ F !₂[0, 0, z] (EuclideanSpace.single 2 1) = 0 := by
    intro z
    have h := hasDerivAt_comp_line (hFd !₂[0, 0, z]) (EuclideanSpace.single 2 1)
    refine h.unique ((hasDerivAt_const (0 : ℝ) (F !₂[0, 0, 0])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_))
    show F _ = F !₂[0, 0, 0]
    rw [(vec3_add_smul_single 0 0 z t).2.2, hfib']
  -- the height along the segment
  set H : ℝ → ℝ := fun z => G !₂[0, 0, z] with hHdef
  set H' : ℝ → ℝ := fun z => fderiv ℝ G !₂[0, 0, z] (EuclideanSpace.single 2 1) with hH'def
  have hH : ∀ z, HasDerivAt H (H' z) z := by
    intro z
    have h0 : HasDerivAt (fun t : ℝ => G (!₂[0, 0, z] + t • EuclideanSpace.single 2 1)) (H' z)
        (z - z) := by
      rw [sub_self]
      exact hasDerivAt_comp_line (hGd !₂[0, 0, z]) (EuclideanSpace.single 2 1)
    have h : HasDerivAt (fun x => G (!₂[0, 0, z] + (x - z) • EuclideanSpace.single 2 1)) (H' z)
        z := h0.comp_sub_const z z
    have e : (fun x => G (!₂[0, 0, z] + (x - z) • EuclideanSpace.single 2 1)) = H := by
      funext x
      rw [(vec3_add_smul_single 0 0 z (x - z)).2.2]
      show G _ = G _
      congr 2
      ring_nf
    rwa [e] at h
  set d : ℝ := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 with hd
  -- orientation along the segment
  have hdet : ∀ z, H z < 1 → ((Manifold.Orientation.euclidean 3).PreservesAt
      ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.icc 0 1)) Ψ !₂[0, 0, z] ↔
        0 < d * H' z) := by
    intro z hz
    rw [preservesAt_thick_iff_of_vertical (hmd _) hz (hFd _) (hGd _) (hA2 z), hA0, hA1]
  have hne : ∀ z ∈ Set.Icc (0 : ℝ) 1, H' z ≠ 0 := by
    intro z hz
    obtain ⟨T, hT, -⟩ := hor z hz
    exact fderiv_height_ne_zero (hmd _) (hFd _) (hGd _)
      (fun x y hxy => T.injective ((hT x).trans (hxy.trans (hT y).symm)))
      (v := EuclideanSpace.single 2 1) (by simp) (hA2 z)
  have hsign := hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc (0 : ℝ) 1)
    (fun x _ => (hH x).hasDerivWithinAt) hne
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope H H' zero_lt_one
    (fun x _ => (hH x).continuousAt.continuousWithinAt) (fun x _ => hH x)
  have hc' : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2.le⟩
  have h0 : 0 < d * H' 0 := (hdet 0 hlow).1 (hor 0 ⟨le_rfl, zero_le_one⟩)
  have hdiff : ((Ψ !₂[0, 0, 1]).2 : ℝ) - ((Ψ !₂[0, 0, 0]).2 : ℝ) = H' c := by
    rw [hslope]
    simp [hHdef, hGdef]
  rw [hdiff]
  rcases hsign with hneg | hpos
  · have h00 := hneg 0 ⟨le_rfl, zero_le_one⟩
    have hdn : d < 0 := by
      by_contra hcon
      have := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hcon) h00.le
      linarith
    exact mul_pos_of_neg_of_neg hdn (hneg c hc')
  · have h00 := hpos 0 ⟨le_rfl, zero_le_one⟩
    have hdp : 0 < d := by
      by_contra hcon
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) h00.le
      linarith
    exact mul_pos hdp (hpos c hc')

/-- A smooth increasing reparametrisation of the segment `[0, 1]` by a bounded function on the
line. -/
def clamp (z : ℝ) : ℝ := 1 / 2 + 5 / 4 * ((z - 1 / 2) / (1 + (z - 1 / 2) ^ 2))

/-- The clamp vanishes at `0`. -/
theorem clamp_zero : clamp 0 = 0 := by
  unfold clamp
  norm_num

/-- The clamp is `1` at `1`. -/
theorem clamp_one : clamp 1 = 1 := by
  unfold clamp
  norm_num

/-- The clamp takes its values between `-1 / 8` and `9 / 8`. -/
theorem clamp_mem (z : ℝ) : -(1 / 8) ≤ clamp z ∧ clamp z ≤ 9 / 8 := by
  unfold clamp
  have h : 0 < 1 + (z - 1 / 2) ^ 2 := by positivity
  have h1 : -(1 / 2) ≤ (z - 1 / 2) / (1 + (z - 1 / 2) ^ 2) := by
    rw [le_div_iff₀ h]
    nlinarith [sq_nonneg (1 + (z - 1 / 2))]
  have h2 : (z - 1 / 2) / (1 + (z - 1 / 2) ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ h]
    nlinarith [sq_nonneg (1 - (z - 1 / 2))]
  constructor <;> linarith

/-- The clamp is smooth. -/
theorem contDiff_clamp : ContDiff ℝ ∞ clamp := by
  unfold clamp
  refine contDiff_const.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).div
    (contDiff_const.add ((contDiff_id.sub contDiff_const).pow 2)) fun z => ?_))
  positivity

/-- The derivative of the clamp. -/
theorem hasDerivAt_clamp (z : ℝ) :
    HasDerivAt clamp (5 / 4 * ((1 - (z - 1 / 2) ^ 2) / (1 + (z - 1 / 2) ^ 2) ^ 2)) z := by
  have h : (1 : ℝ) + (z - 1 / 2) ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun z : ℝ => z - 1 / 2) 1 z := (hasDerivAt_id z).sub_const _
  have h2 : HasDerivAt (fun z : ℝ => 1 + (z - 1 / 2) ^ 2) (2 * (z - 1 / 2)) z := by
    have := (h1.pow 2).const_add 1
    simpa using this
  have h3 : HasDerivAt clamp _ z := ((h1.div h2 h).const_mul (5 / 4 : ℝ)).const_add (1 / 2)
  have e : (5 / 4 : ℝ) * ((1 - (z - 1 / 2) ^ 2) / (1 + (z - 1 / 2) ^ 2) ^ 2) =
      5 / 4 * ((1 * (1 + (z - 1 / 2) ^ 2) - (z - 1 / 2) * (2 * (z - 1 / 2))) /
        (1 + (z - 1 / 2) ^ 2) ^ 2) := by
    congr 2
    ring
  rw [e]
  exact h3

/-- The derivative of the clamp is positive on the segment `[0, 1]`. -/
theorem clamp_deriv_pos {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 < 5 / 4 * ((1 - (z - 1 / 2) ^ 2) / (1 + (z - 1 / 2) ^ 2) ^ 2) := by
  have h : 0 < 1 - (z - 1 / 2) ^ 2 := by nlinarith [hz.1, hz.2]
  positivity

/-- Interpolating with the clamp between two heights in `[1/4, 3/4]` stays strictly between `0`
and `1`. -/
theorem clamp_height_mem {a b ζ : ℝ} (ha : a ∈ Set.Icc (1 / 4 : ℝ) (3 / 4))
    (hb : b ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) (hζ : -(1 / 8) ≤ ζ ∧ ζ ≤ 9 / 8) :
    0 < b + ζ * (a - b) ∧ b + ζ * (a - b) < 1 := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨h1, h2⟩ := hζ
  rcases le_total b a with hab | hab
  · constructor
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ζ + 1 / 8) (sub_nonneg.2 hab)]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 9 / 8 - ζ) (sub_nonneg.2 hab)]
  · constructor
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 9 / 8 - ζ) (sub_nonneg.2 hab)]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ζ + 1 / 8) (sub_nonneg.2 hab)]

/-- **A chart at a vertex of the thickened plane.**  Let `c₁`, `c₂` be smooth plane curves through
the same point at the parameter `0`, lifted to the heights `h₁`, `h₂`, which take their values
in `[1/4, 3/4]`.  If the determinant of the velocities of `c₁` and `c₂` at `0` and the difference
`h₁ 0 - h₂ 0` have the same sign, there is a smooth map from `ℝ³` into the thickened plane
`ℝ² × [0, 1]` which sends vertical lines into vertical segments, preserves orientation along the
segment from `(0, 0, 0)` to `(0, 0, 1)`, and sends the line `(τ, 0, 1)` to the lift of `c₁` and
the line `(0, τ, 0)` to the lift of `c₂`. -/
theorem exists_crossingChart {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {h₁ h₂ : ℝ → ℝ}
    (hc₁ : ContDiff ℝ ∞ c₁) (hc₂ : ContDiff ℝ ∞ c₂) (hh₁ : ContDiff ℝ ∞ h₁)
    (hh₂ : ContDiff ℝ ∞ h₂) (hm₁ : ∀ τ, h₁ τ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4))
    (hm₂ : ∀ τ, h₂ τ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) (h0 : c₁ 0 = c₂ 0)
    (hpos : 0 < (deriv c₁ 0 0 * deriv c₂ 0 1 - deriv c₁ 0 1 * deriv c₂ 0 0) * (h₁ 0 - h₂ 0)) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × unitInterval,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) ∞
        Ψ ∧
      (∀ q, (Ψ q).1 = (Ψ !₂[q 0, q 1, 0]).1) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1, (Manifold.Orientation.euclidean 3).PreservesAt
        ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.icc 0 1)) Ψ !₂[0, 0, z]) ∧
      ∀ τ, (Ψ !₂[τ, 0, 1]).1 = c₁ τ ∧ ((Ψ !₂[τ, 0, 1]).2 : ℝ) = h₁ τ ∧
        (Ψ !₂[0, τ, 0]).1 = c₂ τ ∧ ((Ψ !₂[0, τ, 0]).2 : ℝ) = h₂ τ := by
  set F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun q => c₁ (q 0) + c₂ (q 1) - c₁ 0 with hF
  set G : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun q => h₂ (q 1) + clamp (q 2) * (h₁ (q 0) - h₂ (q 1)) with hG
  have hGmem : ∀ q, 0 < G q ∧ G q < 1 := fun q =>
    clamp_height_mem (hm₁ _) (hm₂ _) (clamp_mem _)
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hFs : ContDiff ℝ ∞ F := ((hc₁.comp (hp 0)).add (hc₂.comp (hp 1))).sub contDiff_const
  have hGs : ContDiff ℝ ∞ G := (hh₂.comp (hp 1)).add
    ((contDiff_clamp.comp (hp 2)).mul ((hh₁.comp (hp 0)).sub (hh₂.comp (hp 1))))
  let g : EuclideanSpace ℝ (Fin 3) → unitInterval := fun q =>
    ⟨G q, (hGmem q).1.le, (hGmem q).2.le⟩
  have hgc : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 1) ∞ g := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    exact ⟨Continuous.subtype_mk hGs.continuous _, hGs.contMDiff⟩
  have hΨ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) ∞ (fun q => (F q, g q)) :=
    hFs.contMDiff.prodMk hgc
  refine ⟨fun q => (F q, g q), hΨ, fun q => ?_, fun z hz => ?_, fun τ => ?_⟩
  · simp [hF]
  · have hFd := (hFs.differentiable (by simp) !₂[0, 0, z]).hasFDerivAt
    have hGd := (hGs.differentiable (by simp) !₂[0, 0, z]).hasFDerivAt
    have hd₁ := (hc₁.differentiable (by simp) 0).hasDerivAt
    have hd₂ := (hc₂.differentiable (by simp) 0).hasDerivAt
    have hA0 : fderiv ℝ F !₂[0, 0, z] (EuclideanSpace.single 0 1) = deriv c₁ 0 := by
      have h := hasDerivAt_comp_line hFd (EuclideanSpace.single 0 1)
      have h' : HasDerivAt (fun t : ℝ => c₁ t + c₂ 0 - c₁ 0) (deriv c₁ 0) 0 :=
        (hd₁.add_const _).sub_const _
      refine h.unique (h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
      show F _ = _
      rw [(vec3_add_smul_single 0 0 z t).1]
      simp [hF]
    have hA1 : fderiv ℝ F !₂[0, 0, z] (EuclideanSpace.single 1 1) = deriv c₂ 0 := by
      have h := hasDerivAt_comp_line hFd (EuclideanSpace.single 1 1)
      have h' : HasDerivAt (fun t : ℝ => c₁ 0 + c₂ t - c₁ 0) (deriv c₂ 0) 0 :=
        (hd₂.const_add _).sub_const _
      refine h.unique (h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
      show F _ = _
      rw [(vec3_add_smul_single 0 0 z t).2.1]
      simp [hF]
    have hA2 : fderiv ℝ F !₂[0, 0, z] (EuclideanSpace.single 2 1) = 0 := by
      have h := hasDerivAt_comp_line hFd (EuclideanSpace.single 2 1)
      refine h.unique ((hasDerivAt_const (0 : ℝ) (c₁ 0 + c₂ 0 - c₁ 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_))
      show F _ = _
      rw [(vec3_add_smul_single 0 0 z t).2.2]
      simp [hF]
    have hB2 : fderiv ℝ G !₂[0, 0, z] (EuclideanSpace.single 2 1) =
        5 / 4 * ((1 - (z - 1 / 2) ^ 2) / (1 + (z - 1 / 2) ^ 2) ^ 2) * (h₁ 0 - h₂ 0) := by
      have h := hasDerivAt_comp_line hGd (EuclideanSpace.single 2 1)
      have hcl : HasDerivAt (fun t : ℝ => clamp (z + t))
          (5 / 4 * ((1 - (z - 1 / 2) ^ 2) / (1 + (z - 1 / 2) ^ 2) ^ 2)) 0 := by
        have h1 : HasDerivAt clamp
            (5 / 4 * ((1 - (z - 1 / 2) ^ 2) / (1 + (z - 1 / 2) ^ 2) ^ 2)) (z + 0) := by
          rw [add_zero]
          exact hasDerivAt_clamp z
        exact h1.comp_const_add z 0
      have h' : HasDerivAt (fun t : ℝ => h₂ 0 + clamp (z + t) * (h₁ 0 - h₂ 0))
          (5 / 4 * ((1 - (z - 1 / 2) ^ 2) / (1 + (z - 1 / 2) ^ 2) ^ 2) * (h₁ 0 - h₂ 0)) 0 :=
        (hcl.mul_const _).const_add _
      refine h.unique (h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
      show G _ = _
      rw [(vec3_add_smul_single 0 0 z t).2.2]
      simp [hG]
    rw [preservesAt_thick_iff_of_vertical ((hΨ _).mdifferentiableAt (by simp)) (hGmem _).2 hFd hGd
      hA2, hA0, hA1, hB2]
    have hk := clamp_deriv_pos hz
    have e : (deriv c₁ 0 0 * deriv c₂ 0 1 - deriv c₁ 0 1 * deriv c₂ 0 0) *
        (5 / 4 * ((1 - (z - 1 / 2) ^ 2) / (1 + (z - 1 / 2) ^ 2) ^ 2) * (h₁ 0 - h₂ 0)) =
        5 / 4 * ((1 - (z - 1 / 2) ^ 2) / (1 + (z - 1 / 2) ^ 2) ^ 2) *
          ((deriv c₁ 0 0 * deriv c₂ 0 1 - deriv c₁ 0 1 * deriv c₂ 0 0) * (h₁ 0 - h₂ 0)) := by
      ring
    rw [e]
    exact mul_pos hk hpos
  · simp [hF, hG, g, clamp_one, clamp_zero, h0]

/-- The velocity at `0` of the curve `τ ↦ γ (s + a τ)`. -/
theorem hasDerivAt_comp_affine {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hγ : DifferentiableAt ℝ γ s) (a : ℝ) :
    HasDerivAt (fun τ : ℝ => γ (s + a * τ)) (a • deriv γ s) 0 := by
  have h1 : HasDerivAt γ (deriv γ s) (s + a * 0) := by
    rw [mul_zero, add_zero]
    exact hγ.hasDerivAt
  have h2 : HasDerivAt (fun τ : ℝ => s + a * τ) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_add s
  exact h1.scomp 0 h2

/-- **The rule at a vertex for two branches at constant levels of the thickened plane**: if the
half-branches `τ ↦ γ₁ (s + a τ)` at the level `l₁` and `τ ↦ γ₂ (t + a' τ)` at the level `l₂`
start at the same point of the plane, both levels lie in `[1/4, 3/4]`, and the frame of their
directions is positive exactly when `l₁` is the higher level, then there is a chart of the
thickened plane as in the rule at a vertex: a smooth map from `ℝ³` which sends vertical lines
into vertical segments, preserves orientation along the segment from `(0, 0, 0)` to `(0, 0, 1)`,
and sends the line `(τ, 0, 1)` to the first half-branch and the line `(0, τ, 0)` to the second. -/
theorem exists_crossingChart_level {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ₁ : ContDiff ℝ ∞ γ₁) (hγ₂ : ContDiff ℝ ∞ γ₂) {s t : ℝ} (a a' : ℝ) {l₁ l₂ : unitInterval}
    (hl₁ : (l₁ : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) (hl₂ : (l₂ : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4))
    (hst : γ₁ s = γ₂ t)
    (hpos : 0 < Diagram.planeDet (a • deriv γ₁ s) (a' • deriv γ₂ t) * ((l₁ : ℝ) - l₂)) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × unitInterval,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) ∞
        Ψ ∧
      (∀ q, (Ψ q).1 = (Ψ !₂[q 0, q 1, 0]).1) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1, (Manifold.Orientation.euclidean 3).PreservesAt
        ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.icc 0 1)) Ψ !₂[0, 0, z]) ∧
      ∀ τ, Ψ !₂[τ, 0, 1] = (γ₁ (s + a * τ), l₁) ∧ Ψ !₂[0, τ, 0] = (γ₂ (t + a' * τ), l₂) := by
  have hd₁ := (hasDerivAt_comp_affine (hγ₁.differentiable (by simp) s) a).deriv
  have hd₂ := (hasDerivAt_comp_affine (hγ₂.differentiable (by simp) t) a').deriv
  obtain ⟨Ψ, h1, h2, h3, h4⟩ := exists_crossingChart
    (c₁ := fun τ => γ₁ (s + a * τ)) (c₂ := fun τ => γ₂ (t + a' * τ))
    (h₁ := fun _ => (l₁ : ℝ)) (h₂ := fun _ => (l₂ : ℝ))
    (hγ₁.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
    (hγ₂.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
    contDiff_const contDiff_const (fun _ => hl₁) (fun _ => hl₂) (by simpa using hst)
    (by rw [hd₁, hd₂]; exact hpos)
  refine ⟨Ψ, h1, h2, h3, fun τ => ⟨?_, ?_⟩⟩
  · exact Prod.ext (h4 τ).1 (Subtype.ext (h4 τ).2.1)
  · exact Prod.ext (h4 τ).2.2.1 (Subtype.ext (h4 τ).2.2.2)

/-- **The rule at a vertex decides which branch is higher**: for a chart of the thickened plane
as in the rule at a vertex, whose plane part follows the half-branch `τ ↦ γ₁ (s + a τ)` along the
line `(τ, 0, 1)` and the half-branch `τ ↦ γ₂ (t + a' τ)` along the line `(0, τ, 0)`, the frame of
the directions of the two half-branches is positive exactly when the image of `(0, 0, 1)` is
higher than the image of `(0, 0, 0)`. -/
theorem crossingChart_height_level
    {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × unitInterval}
    (hΨ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) ∞ Ψ)
    (hfib : ∀ q, (Ψ q).1 = (Ψ !₂[q 0, q 1, 0]).1)
    (hor : ∀ z ∈ Set.Icc (0 : ℝ) 1, (Manifold.Orientation.euclidean 3).PreservesAt
      ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.icc 0 1)) Ψ !₂[0, 0, z])
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {s t a a' : ℝ}
    (hγ₁ : DifferentiableAt ℝ γ₁ s) (hγ₂ : DifferentiableAt ℝ γ₂ t)
    (h₁ : ∀ᶠ τ in 𝓝 (0 : ℝ), (Ψ !₂[τ, 0, 1]).1 = γ₁ (s + a * τ))
    (h₂ : ∀ᶠ τ in 𝓝 (0 : ℝ), (Ψ !₂[0, τ, 0]).1 = γ₂ (t + a' * τ))
    (hlow : ((Ψ !₂[0, 0, 0]).2 : ℝ) < 1) :
    0 < Diagram.planeDet (a • deriv γ₁ s) (a' • deriv γ₂ t) *
      (((Ψ !₂[0, 0, 1]).2 : ℝ) - ((Ψ !₂[0, 0, 0]).2 : ℝ)) :=
  crossingChart_height hΨ hfib hor h₁ (hasDerivAt_comp_affine hγ₁ a) h₂
    (hasDerivAt_comp_affine hγ₂ a') hlow

/-! ### Two crossing circles and two stacked annuli -/

/-- Two round circles of radius `1` in the plane, with centres `(0, 0)` and `(1, 1)`: the `i`-th
circle is `t ↦ (i + cos t, i + sin t)`.  They cross at the points `(1, 0)` and `(0, 1)`. -/
def twoCircles (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(i : ℝ) + Real.cos t, (i : ℝ) + Real.sin t]

/-- The first of the two circles is the unit circle. -/
theorem twoCircles_zero (t : ℝ) : twoCircles 0 t = !₂[Real.cos t, Real.sin t] := by
  simp [twoCircles]

/-- The second of the two circles is the circle of radius `1` with centre `(1, 1)`. -/
theorem twoCircles_one (t : ℝ) : twoCircles 1 t = !₂[1 + Real.cos t, 1 + Real.sin t] := by
  simp [twoCircles]

/-- The two circles are smooth curves. -/
theorem contDiff_twoCircles (i : Fin 2) : ContDiff ℝ ∞ (twoCircles i) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact contDiff_const.add Real.contDiff_cos
  · exact contDiff_const.add Real.contDiff_sin

/-- The two circles have period `2π`. -/
theorem periodic_twoCircles (i : Fin 2) : Function.Periodic (twoCircles i) (2 * Real.pi) :=
  fun t => by simp [twoCircles]

/-- The velocity of the two circles. -/
theorem hasDerivAt_twoCircles (i : Fin 2) (t : ℝ) :
    HasDerivAt (twoCircles i) (!₂[-Real.sin t, Real.cos t] : EuclideanSpace ℝ (Fin 2)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · exact (Real.hasDerivAt_cos t).const_add _
  · exact (Real.hasDerivAt_sin t).const_add _

/-- The velocity of the two circles, as a derivative. -/
theorem deriv_twoCircles (i : Fin 2) (t : ℝ) :
    deriv (twoCircles i) t = !₂[-Real.sin t, Real.cos t] :=
  (hasDerivAt_twoCircles i t).deriv

/-- The velocity of the two circles vanishes nowhere. -/
theorem deriv_twoCircles_ne_zero (i : Fin 2) (t : ℝ) : deriv (twoCircles i) t ≠ 0 := by
  rw [deriv_twoCircles]
  intro h
  have e0 := congrFun (congrArg WithLp.ofLp h) 0
  have e1 := congrFun (congrArg WithLp.ofLp h) 1
  simp at e0 e1
  have := Real.sin_sq_add_cos_sq t
  rw [e0, e1] at this
  norm_num at this

/-- Each of the two circles is simple. -/
theorem twoCircles_eq_self {i : Fin 2} {s t : ℝ} (h : twoCircles i s = twoCircles i t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have e0 := congrFun (congrArg WithLp.ofLp h) 0
  have e1 := congrFun (congrArg WithLp.ofLp h) 1
  simp [twoCircles] at e0 e1
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq e0 e1

/-- The two circles cross at the point `(1, 0)`, passed by the first circle at the parameter `0`
and by the second at `-π / 2`, and at the point `(0, 1)`, passed at the parameters `π / 2` and
`π`. -/
theorem twoCircles_zero_eq_one {s t : ℝ} (h : twoCircles 0 s = twoCircles 1 t) :
    (Real.cos s = 1 ∧ Real.sin s = 0 ∧ Real.cos t = 0 ∧ Real.sin t = -1) ∨
      (Real.cos s = 0 ∧ Real.sin s = 1 ∧ Real.cos t = -1 ∧ Real.sin t = 0) := by
  have e0 := congrFun (congrArg WithLp.ofLp h) 0
  have e1 := congrFun (congrArg WithLp.ofLp h) 1
  simp [twoCircles] at e0 e1
  have hs := Real.sin_sq_add_cos_sq s
  have ht := Real.sin_sq_add_cos_sq t
  have hsum : Real.cos t + Real.sin t = -1 := by
    rw [e0, e1] at hs
    nlinarith
  have hprod : Real.cos t * Real.sin t = 0 := by nlinarith
  rcases mul_eq_zero.1 hprod with hc | hc
  · left
    have : Real.sin t = -1 := by linarith
    refine ⟨by rw [e0, hc]; norm_num, by rw [e1, this]; norm_num, hc, this⟩
  · right
    have : Real.cos t = -1 := by linarith
    refine ⟨by rw [e0, this]; norm_num, by rw [e1, hc]; norm_num, this, hc⟩

/-- The velocities of the two circles at a crossing are linearly independent. -/
theorem linearIndependent_deriv_twoCircles {s t : ℝ} (h : twoCircles 0 s = twoCircles 1 t) :
    LinearIndependent ℝ ![deriv (twoCircles 0) s, deriv (twoCircles 1) t] := by
  rw [deriv_twoCircles, deriv_twoCircles]
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have e0 := congrFun (congrArg WithLp.ofLp hab) 0
  have e1 := congrFun (congrArg WithLp.ofLp hab) 1
  simp at e0 e1
  rcases twoCircles_zero_eq_one h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rw [h2, h4] at e0
    rw [h1, h3] at e1
    constructor <;> linarith
  · rw [h2, h4] at e0
    rw [h1, h3] at e1
    constructor <;> linarith

/-- The two circles are in general position: at a common point of two different parameter
points the velocities are linearly independent. -/
theorem twoCircles_transversal (i j : Fin 2) (s t : ℝ) (h : twoCircles i s = twoCircles j t)
    (hne : ¬ Diagram.SameParam i j s t) :
    LinearIndependent ℝ ![deriv (twoCircles i) s, deriv (twoCircles j) t] := by
  fin_cases i <;> fin_cases j
  · exact absurd ⟨rfl, twoCircles_eq_self h⟩ hne
  · exact linearIndependent_deriv_twoCircles h
  · have := linearIndependent_deriv_twoCircles h.symm
    rw [LinearIndependent.pair_iff] at this ⊢
    intro a b hab
    have := this b a (by rw [← hab]; simp [add_comm])
    exact ⟨this.2, this.1⟩
  · exact absurd ⟨rfl, twoCircles_eq_self h⟩ hne

/-- The two circles have no triple point. -/
theorem twoCircles_no_triple (i j k : Fin 2) (s t u : ℝ) (h : twoCircles i s = twoCircles j t)
    (h' : twoCircles j t = twoCircles k u) :
    Diagram.SameParam i j s t ∨ Diagram.SameParam j k t u ∨ Diagram.SameParam i k s u := by
  by_cases hij : i = j
  · subst hij
    exact Or.inl ⟨rfl, twoCircles_eq_self h⟩
  · by_cases hjk : j = k
    · subst hjk
      exact Or.inr (Or.inl ⟨rfl, twoCircles_eq_self h'⟩)
    · have hik : i = k := by omega
      subst hik
      exact Or.inr (Or.inr ⟨rfl, twoCircles_eq_self (h.trans h')⟩)

/-- A translate of the flat annulus at a level `c` strictly between `0` and `1` of the thickened
plane `ℝ² × [0, 1]` is an embedded annulus in the interior. -/
theorem levelAnnulus_add_band (a : EuclideanSpace ℝ (Fin 2)) (c : unitInterval)
    (h0 : 0 < (c : ℝ)) (h1 : (c : ℝ) < 1) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1)) ∞
        (fun x : ℝ × ℝ => (planeAnnulus x + a, c)) ∧
      (∀ s u, (planeAnnulus (s + 2 * Real.pi, u) + a, c) = (planeAnnulus (s, u) + a, c)) ∧
      (∀ s, ∀ u ∈ Set.Icc (-1 : ℝ) 1, Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1))
          (fun x : ℝ × ℝ => (planeAnnulus x + a, c)) (s, u))) ∧
      Set.InjOn (fun x : ℝ × ℝ => (planeAnnulus x + a, c))
        {x | x.1 ∈ Set.Ico 0 (2 * Real.pi) ∧ x.2 ∈ Set.Icc (-1 : ℝ) 1} ∧
      ∀ s u, ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1)).IsInteriorPoint
        (planeAnnulus (s, u) + a, c) := by
  refine prodMk_band (f := fun x => planeAnnulus x + a) (g := fun _ => c)
    (contDiff_planeAnnulus.add contDiff_const) contDiff_const
    (fun s u => ⟨by rw [planeAnnulus_add_two_pi], rfl⟩) (fun s u hu v hv _ => ?_)
    (fun x hx y hy hxy => injOn_planeAnnulus hx hy (add_right_cancel (congrArg Prod.fst hxy)))
    fun _ => ⟨h0, h1⟩
  have h := injective_mfderiv_planeAnnulus s hu
  rw [mfderiv_eq_fderiv] at h
  rw [fderiv_add_const] at hv
  exact h (hv.trans (map_zero _).symm)

/-- A translate of the plane annulus has injective differential on the strip `ℝ × [-1, 1]`. -/
theorem injective_mfderiv_planeAnnulus_add (a : EuclideanSpace ℝ (Fin 2)) (s : ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x => planeAnnulus x + a) (s, u)) := by
  have h := injective_mfderiv_planeAnnulus s hu
  rw [mfderiv_eq_fderiv] at h ⊢
  rw [fderiv_add_const]
  exact h

/-- The levels of the two stacked annuli: `3 / 4` for the first and `1 / 4` for the second. -/
def stackedLevel (i : Fin 2) : unitInterval :=
  ![⟨3 / 4, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩] i

/-- Two flat round annuli in the thickened plane `ℝ² × [0, 1]`, one above the other: the annulus
between the radii `1 / 2` and `3 / 2` around the circle `Skein.twoCircles 0` at the level `3 / 4`,
and the annulus of the same radii around the circle `Skein.twoCircles 1` at the level `1 / 4`. -/
def stackedAnnuli (i : Fin 2) (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) × unitInterval :=
  (planeAnnulus x + !₂[(i : ℝ), (i : ℝ)], stackedLevel i)

/-- The first annulus lies at the level `3 / 4`. -/
theorem stackedLevel_zero : (stackedLevel 0 : ℝ) = 3 / 4 := rfl

/-- The second annulus lies at the level `1 / 4`. -/
theorem stackedLevel_one : (stackedLevel 1 : ℝ) = 1 / 4 := rfl

/-- The levels of the two annuli lie in `[1 / 4, 3 / 4]`. -/
theorem stackedLevel_mem : ∀ i : Fin 2, (stackedLevel i : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) :=
  Fin.forall_fin_two.2 ⟨by rw [stackedLevel_zero]; norm_num, by rw [stackedLevel_one]; norm_num⟩

/-- The two annuli lie at different levels. -/
theorem stackedLevel_injective : Function.Injective stackedLevel := by
  have key : ∀ i j : Fin 2, (stackedLevel i : ℝ) = stackedLevel j → i = j := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h => ?_⟩,
      Fin.forall_fin_two.2 ⟨fun h => ?_, fun _ => rfl⟩⟩
    · rw [stackedLevel_zero, stackedLevel_one] at h
      norm_num at h
    · rw [stackedLevel_zero, stackedLevel_one] at h
      norm_num at h
  exact fun i j h => key i j (congrArg Subtype.val h)

/-- The cores of the two stacked annuli are the two circles, lifted to the levels. -/
theorem stackedAnnuli_core (i : Fin 2) (s : ℝ) :
    stackedAnnuli i (s, 0) = (twoCircles i s, stackedLevel i) := by
  refine Prod.ext ?_ rfl
  ext k
  fin_cases k <;> simp [stackedAnnuli, planeAnnulus, twoCircles, add_comm]

/-- Each of the two stacked annuli is an embedded annulus in the interior of the thickened
plane. -/
theorem stackedAnnuli_band (i : Fin 2) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1)) ∞ (stackedAnnuli i) ∧
      (∀ s u, stackedAnnuli i (s + 2 * Real.pi, u) = stackedAnnuli i (s, u)) ∧
      (∀ s, ∀ u ∈ Set.Icc (-1 : ℝ) 1, Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1))
          (stackedAnnuli i) (s, u))) ∧
      ∀ s u, ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod (𝓡∂ 1)).IsInteriorPoint
        (stackedAnnuli i (s, u)) := by
  have hm := stackedLevel_mem i
  obtain ⟨h1, h2, h3, -, h5⟩ := levelAnnulus_add_band !₂[(i : ℝ), (i : ℝ)] (stackedLevel i)
    (by linarith [hm.1]) (by linarith [hm.2])
  exact ⟨h1, h2, h3, h5⟩

/-- The two stacked annuli are disjoint and each is parametrised injectively by the part
`[0, 2π) × [-1, 1]` of the strip. -/
theorem injOn_stackedAnnuli :
    Set.InjOn (fun x : Fin 2 × ℝ × ℝ => stackedAnnuli x.1 x.2)
      {x | x.2.1 ∈ Set.Ico 0 (2 * Real.pi) ∧ x.2.2 ∈ Set.Icc (-1 : ℝ) 1} := by
  rintro ⟨i, x⟩ hx ⟨j, y⟩ hy h
  obtain rfl : i = j := stackedLevel_injective (congrArg Prod.snd h)
  have hxy : x = y := injOn_planeAnnulus hx hy (add_right_cancel (congrArg Prod.fst h))
  rw [hxy]

/-- The projections of the two stacked annuli to the plane have injective differential on the
strip `ℝ × [-1, 1]`: the annuli are parallel to the plane. -/
theorem injective_mfderiv_fst_stackedAnnuli (i : Fin 2) (s : ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x => (stackedAnnuli i x).1) (s, u)) :=
  injective_mfderiv_planeAnnulus_add _ s hu

/-- A point of the two stacked annuli lies at the level `3 / 4` over the disc of radius `3 / 2`
around the origin, or at the level `1 / 4` over the disc of radius `3 / 2` around `(1, 1)`. -/
theorem stackedAnnuli_mem {q : EuclideanSpace ℝ (Fin 2) × unitInterval}
    (hq : ∃ i s u, |u| ≤ 1 ∧ stackedAnnuli i (s, u) = q) :
    ((q.2 : ℝ) = 3 / 4 ∧ q.1 0 ^ 2 + q.1 1 ^ 2 ≤ 9 / 4) ∨
      ((q.2 : ℝ) = 1 / 4 ∧ (q.1 0 - 1) ^ 2 + (q.1 1 - 1) ^ 2 ≤ 9 / 4) := by
  obtain ⟨i, s, u, hu, rfl⟩ := hq
  have hu' := abs_le.1 hu
  have e : ((1 + u / 2) * Real.cos s) ^ 2 + ((1 + u / 2) * Real.sin s) ^ 2 = (1 + u / 2) ^ 2 := by
    linear_combination (1 + u / 2) ^ 2 * Real.cos_sq_add_sin_sq s
  have hb : (1 + u / 2) ^ 2 ≤ 9 / 4 := by nlinarith [hu'.1, hu'.2]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · left
    refine ⟨rfl, ?_⟩
    simp only [stackedAnnuli, planeAnnulus]
    simp
    rw [e]
    exact hb
  · right
    refine ⟨rfl, ?_⟩
    simp only [stackedAnnuli, planeAnnulus]
    simp
    rw [e]
    exact hb

/-- The height is constant along a path in the union of the two stacked annuli. -/
theorem stackedAnnuli_height_eq {γ : ℝ → EuclideanSpace ℝ (Fin 2) × unitInterval}
    (hγ : Continuous γ) (hmem : ∀ s, ∃ i x u, |u| ≤ 1 ∧ stackedAnnuli i (x, u) = γ s)
    (s s' : ℝ) : ((γ s).2 : ℝ) = ((γ s').2 : ℝ) := by
  have hη : Continuous fun r => ((γ r).2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp hγ)
  have hval : ∀ r, ((γ r).2 : ℝ) = 3 / 4 ∨ ((γ r).2 : ℝ) = 1 / 4 := fun r =>
    (stackedAnnuli_mem (hmem r)).imp And.left And.left
  have key : ∀ a b : ℝ, ((γ a).2 : ℝ) = 1 / 4 → ((γ b).2 : ℝ) = 3 / 4 → False := by
    intro a b ha hb
    have h := intermediate_value_univ a b hη
    have hmid : (1 / 2 : ℝ) ∈ Set.Icc ((γ a).2 : ℝ) ((γ b).2 : ℝ) := by
      rw [ha, hb]
      constructor <;> norm_num
    obtain ⟨r, hr⟩ := h hmid
    rcases hval r with h' | h' <;> · simp only at hr; rw [h'] at hr; norm_num at hr
  rcases hval s with h1 | h1 <;> rcases hval s' with h2 | h2
  · rw [h1, h2]
  · exact (key s' s h2 h1).elim
  · exact (key s s' h1 h2).elim
  · rw [h1, h2]

end Skein

end ThickenedPlane
