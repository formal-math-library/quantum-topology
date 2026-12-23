/-
The powers of the longitude of the torus chart of projective space are the cables of the core.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.CoreBand
import Canon.Lemmas.Skein.ProjectiveSpace.SurfaceBand
import Canon.Lemmas.Skein.ProjectiveSpace.TorusChart
import Canon.Lemmas.Skein.CablePower
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.TorusSlopeBand
import Canon.Lemmas.Skein.TorusThreaded
import Canon.Skein.TorusThreaded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The powers of the longitude in projective space

In the skein algebra of the torus the `k`-th power of the longitude `(1, 0)_T` is the class of
`k` parallel copies of the vertical annulus over the curve `m = 1`, at the heights of
`Skein.parallelStrip k`.  The torus chart `Skein.RP3.torusChart` carries the vertical annulus of
heights `|t| ≤ 1` onto the part `π / 8 ≤ θ ≤ 3 π / 8` of the torus of the points
`[cos θ e^{iπs}, sin θ e^{iπs}]` of projective space, and the band around the circle `w = 0` is
the part `|θ| ≤ π / 8` of the same torus.  Sliding the first band onto the second along the torus
is an isotopy of bands, and it carries the parallel copies onto the cable of the core.

## Main definitions and results

* `Skein.RP3.slideLevel`, `Skein.RP3.slideBands`: the slide, a family of bands on the torus.
* `Skein.RP3.contMDiff_slideBands`, `Skein.RP3.isBandFamily_slideBands`,
  `Skein.RP3.slideBands_zero`, `Skein.RP3.slideBands_one`: it is an isotopy of bands from the band
  of the longitudes to the band of the core.
* `Skein.RP3.map_torusChart_longitude_pow`: the torus chart sends the `k`-th power of the
  longitude to the class of the cable `Skein.RP3.coreCable k`.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RP3

/-! ### Sliding the band of the longitudes onto the band of the core -/

/-- The levels of the slide: at the time `u` the level `t` of a band is sent to the level
`(1 - u) (2 / 3 + 4 arctan t / (3 π)) + u t / 3` of the band of the torus with `c = 3 π / 8`. -/
def slideLevel (u t : ℝ) : ℝ :=
  (1 - u) * (2 / 3 + 4 * Real.arctan t / (3 * Real.pi)) + u * (t / 3)

/-- The slide of the band of the longitudes `m = 1` of the levels `|t| ≤ 1` of the torus chart,
at the time `0`, onto the band around the circle `w = 0`, at the time `1`, along the torus of the
points `[z, w]` with `w / z` real. -/
def slideBands (u : ℝ) : Fin 1 → ℝ × ℝ → Space :=
  fun _ p => surfaceBand (3 * Real.pi / 8) (p.1, slideLevel u p.2)

/-- The level of the slide is smooth in the time and the level together. -/
theorem contDiff_slideLevel : ContDiff ℝ ∞ fun p : ℝ × ℝ => slideLevel p.1 p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.arctan p.2 :=
    Real.contDiff_arctan.comp contDiff_snd
  exact ((contDiff_const.sub contDiff_fst).mul
    (contDiff_const.add ((contDiff_const.mul h).div_const _))).add
    (contDiff_fst.mul (contDiff_snd.div_const _))

/-- The slide is smooth in the time and the point of the strip together. -/
theorem contMDiff_slideBands (i : Fin 1) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ × ℝ => slideBands p.1 i p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, slideLevel p.1 p.2.2) :=
    (contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_slideLevel.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
  exact (contMDiff_surfaceBand _).comp h.contMDiff

/-- The levels of the slide stay in the band of the torus. -/
theorem abs_slideLevel_le {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ht : |t| ≤ 1) :
    |slideLevel u t| ≤ 1 := by
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  have hpi := Real.pi_pos
  have h1 : -(Real.pi / 4) ≤ Real.arctan t := by
    rw [← Real.arctan_one, ← Real.arctan_neg]
    exact Real.arctan_strictMono.monotone ht1
  have h2 : Real.arctan t ≤ Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono.monotone ht2
  have ha1 : 1 / 3 ≤ 2 / 3 + 4 * Real.arctan t / (3 * Real.pi) := by
    have : -(1 / 3) ≤ 4 * Real.arctan t / (3 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  have ha2 : 2 / 3 + 4 * Real.arctan t / (3 * Real.pi) ≤ 1 := by
    have : 4 * Real.arctan t / (3 * Real.pi) ≤ 1 / 3 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  unfold slideLevel
  rw [abs_le]
  constructor <;> nlinarith [hu.1, hu.2]

/-- The derivative of the level of the slide in the level of the band. -/
theorem hasDerivAt_slideLevel (u t : ℝ) :
    HasDerivAt (slideLevel u) ((1 - u) * (4 * (1 / (1 + t ^ 2)) / (3 * Real.pi)) + u * (1 / 3))
      t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 / 3 + 4 * Real.arctan t / (3 * Real.pi))
      (4 * (1 / (1 + t ^ 2)) / (3 * Real.pi)) t :=
    (((Real.hasDerivAt_arctan t).const_mul 4).div_const _).const_add _
  have h2 : HasDerivAt (fun t : ℝ => t / 3) (1 / 3) t := (hasDerivAt_id t).div_const 3
  exact (h1.const_mul (1 - u)).add (h2.const_mul u)

/-- At every time of `[0, 1]` the slide is a family of one band. -/
theorem isBandFamily_slideBands {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsBandFamily (𝓡 3) (slideBands u) := by
  have hpi := Real.pi_pos
  refine (isBandFamily_surfaceBand (c := 3 * Real.pi / 8) (by positivity) (by linarith)).comp_fibre
    (ψ := fun _ p => slideLevel u p.2) (fun _ => ?_) (fun _ _ _ => rfl)
    (fun _ _ t ht => abs_slideLevel_le hu ht) fun _ s t _ => ?_
  · exact contDiff_slideLevel.comp (contDiff_const.prodMk contDiff_snd)
  · have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
      hasFDerivAt_snd
    have h' : HasFDerivAt (fun p : ℝ × ℝ => slideLevel u p.2)
        (((1 - u) * (4 * (1 / (1 + t ^ 2)) / (3 * Real.pi)) + u * (1 / 3)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
      HasDerivAt.comp_hasFDerivAt (f := Prod.snd) (s, t) (hasDerivAt_slideLevel u t) hsnd
    rw [h'.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
      mul_one]
    have h3 : 0 < 4 * (1 / (1 + t ^ 2)) / (3 * Real.pi) := by positivity
    rcases hu.1.eq_or_lt with rfl | hu0
    · simpa using h3
    · have : 0 ≤ (1 - u) * (4 * (1 / (1 + t ^ 2)) / (3 * Real.pi)) :=
        mul_nonneg (by linarith [hu.2]) h3.le
      have : 0 < u * (1 / 3) := by positivity
      linarith

/-- The slide ends at the band around the circle `w = 0`. -/
theorem slideBands_one : slideBands 1 = coreBands := by
  funext _ p
  change point (torusVec (3 * Real.pi / 8 * slideLevel 1 p.2) _ _) =
    point (torusVec (Real.pi / 8 * p.2) _ _)
  have h : 3 * Real.pi / 8 * slideLevel 1 p.2 = Real.pi / 8 * p.2 := by
    unfold slideLevel
    ring
  rw [h]

/-- The slide starts at the band of the longitudes `m = 1` of the torus chart: the point
`(s, t)` of the strip goes to the image of the point `((e^{2πis}, 1), t)` of the thickened
torus. -/
theorem slideBands_zero (i : Fin 1) (s t : ℝ) :
    slideBands 0 i (s, t) = torusChart (Torus.slopeParam 1 0 s, t) := by
  have e : Torus.slopeParam 1 0 s =
      (Circle.exp (Real.pi * s) ^ 2, Circle.exp (Real.pi * s) / Circle.exp (Real.pi * s)) := by
    rw [div_self', pow_two, ← Circle.exp_add]
    unfold Torus.slopeParam
    congr 2
    · push_cast
      ring
    · simp
  rw [e, torusChart_sq_div]
  change point (torusVec (3 * Real.pi / 8 * slideLevel 0 t) _ _) = _
  have h : 3 * Real.pi / 8 * slideLevel 0 t = angle t := by
    unfold slideLevel angle
    field_simp
    ring
  rw [h]

/-! ### The powers of the longitude -/

section T

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- T4. The powers of the longitude are the cables of the framed core. -/
theorem map_torusChart_longitude_pow (k : ℕ) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A torusChart
      (torusThreaded R A (1, 0) ^ k) = SkeinModule.mk modelOrientation R A (coreCable k) := by
  -- the longitude, as a periodic curve
  have hγ := Torus.contMDiff_slopeParam 1 0
  have hγp := Torus.periodic_slopeParam 1 0
  have himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (Torus.slopeParam 1 0) t ≠ 0 :=
    fun t => Torus.mfderiv_slopeParam_ne_zero (Or.inl one_ne_zero) t
  have hinjγ : ∀ t t', Torus.slopeParam 1 0 t = Torus.slopeParam 1 0 t' → ∃ k : ℤ, t' = t + k :=
    fun t t' e => (Torus.slopeParam_eq_iff isCoprime_one_left).1 e
  have hint : ∀ t, ((𝓡 1).prod (𝓡 1)).IsInteriorPoint (Torus.slopeParam 1 0 t) :=
    fun t => BoundarylessManifold.isInteriorPoint
  -- the vertical annulus over the longitude and its parallel copies
  obtain ⟨K, hK⟩ := exists_framedLink_prod_parallelStrip hγ hγp himm hinjγ hint 1
  have hK' : (K : Set ((Circle × Circle) × ℝ)) = range (Torus.slopeParam 1 0) ×ˢ Icc (-1) 1 := by
    rw [hK, parallelStrip_one]
    congr 1
    ext t
    simp only [mem_ofPred_eq, mem_Icc, abs_le]
  obtain ⟨L, hL⟩ := exists_framedLink_prod_parallelStrip hγ hγp himm hinjγ hint k
  have h1 : torusThreaded R A (1, 0) =
      SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A K := by
    rw [torusThreaded_of_isCoprime R A isCoprime_one_left]
    exact curveClass_eq_mk_of_coe_eq _ R A (by rw [hK', range_slopeParam_eq_torusCurve])
  rw [h1, ← mk_prod_parallelStrip_eq_pow Surface.torusOrientation R A hγ hγp himm hinjγ hint hK' k
    L hL, SkeinModule.map_mk contMDiff_torusChart injective_torusChart preserves_torusChart]
  -- the image of the parallel copies is slid onto the cable of the core
  refine SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.BandIsotopic.isotopic
    (FramedLink.bandIsotopic_of_cableBands_family contMDiff_slideBands
      (fun u hu => isBandFamily_slideBands hu) (fun _ => k) _ _ ?_ ?_))
  · rw [FramedLink.coe_map contMDiff_torusChart injective_torusChart preserves_torusChart, hL,
      bandSet_cableBands]
    ext x
    constructor
    · rintro ⟨⟨y, t⟩, ⟨⟨s, rfl⟩, ht⟩, rfl⟩
      exact ⟨0, s, t, ht, slideBands_zero 0 s t⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨(Torus.slopeParam 1 0 s, t), ⟨⟨s, rfl⟩, ht⟩, (slideBands_zero i s t).symm⟩
  · rw [slideBands_one]
    exact coe_cable_eq_bandSet_cableBands isBandFamily_coreBands _

end T

end Skein.RP3
