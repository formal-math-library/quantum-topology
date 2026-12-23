/-
The latitude squeeze of the 3-sphere and the charts of the sphere connected sum.
-/
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumCoord
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# The sphere as the connected sum of two spheres, keeping a cap fixed

Let `σ` be an increasing diffeomorphism of the line with `σ t = t / 4` for `t ≤ 1/4` and `σ t = t`
for `t ≥ 1/2`.  Moving each point of the sphere along its meridian from the latitude `t` to the
latitude `σ t` carries the complement of the pole of latitude `-1` onto the cap `t > -1/4` and
fixes the cap `t ≥ 1/2`.  A chart around the pole is carried, off its centre, onto the band
`|t| < 1/4`, and the inversion in the unit sphere of the chart becomes the change of sign of the
latitude.

## Main definitions

* `Manifold3.TorusKnotSum.squeeze`: the function `σ`, with inverse
  `Manifold3.TorusKnotSum.squeezeInv`.
* `Manifold3.TorusKnotSum.latShift`: the motion along the meridians by a function of the latitude.
* `Manifold3.TorusKnotSum.bandPoint`, `Manifold3.TorusKnotSum.poleChart`: the two parametrizations.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open Metric Manifold3.WeightedAction

noncomputable section

namespace Manifold3.TorusKnotSum

/-! ### The function -/

/-- The increasing function `σ`, linear of slope `1/4` up to `1/4` and the identity from `1/2`. -/
def squeeze (t : ℝ) : ℝ := t * (1 / 4 + 3 / 4 * Real.smoothTransition (4 * t - 1))

/-- The inverse of the squeeze. -/
def squeezeInv : ℝ → ℝ := Function.invFun squeeze

/-- The squeeze is smooth. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze :=
  contDiff_id.mul (contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))))

/-- The squeeze is `t / 4` up to `1 / 4`. -/
theorem squeeze_of_le {t : ℝ} (ht : t ≤ 1 / 4) : squeeze t = t / 4 := by
  rw [squeeze, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The squeeze is the identity from `1 / 2`. -/
theorem squeeze_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : squeeze t = t := by
  rw [squeeze, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The squeeze has positive derivative. -/
theorem deriv_squeeze_pos (t : ℝ) : 0 < deriv squeeze t := by
  set χ : ℝ → ℝ := fun s => Real.smoothTransition (4 * s - 1)
  have hχ : Differentiable ℝ χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
      contDiff_const) : ContDiff ℝ 1 χ).differentiable one_ne_zero
  have hmono : Monotone χ := fun a b hab =>
    Real.smoothTransition.monotone (by linarith)
  have h : HasDerivAt squeeze
      (1 * (1 / 4 + 3 / 4 * χ t) + t * (3 / 4 * deriv χ t)) t :=
    (hasDerivAt_id t).mul (((hχ t).hasDerivAt.const_mul (3 / 4)).const_add (1 / 4))
  rw [h.deriv]
  have h0 : 0 ≤ χ t := Real.smoothTransition.nonneg _
  have h1 : 0 ≤ deriv χ t := hmono.deriv_nonneg
  rcases le_total 0 t with ht | ht
  · nlinarith [mul_nonneg ht h1]
  · have h2 : deriv χ t = 0 := by
      have hev : χ =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (show t < 1 / 8 by linarith)] with s hs
        exact Real.smoothTransition.zero_of_nonpos (by linarith [hs.out])
      rw [hev.deriv_eq, deriv_const]
    rw [h2]
    linarith

/-- The squeeze is strictly increasing. -/
theorem strictMono_squeeze : StrictMono squeeze := strictMono_of_deriv_pos deriv_squeeze_pos

/-- The squeeze is onto. -/
theorem surjective_squeeze : Function.Surjective squeeze := by
  intro y
  rcases le_or_gt y (1 / 16) with hy | hy
  · exact ⟨4 * y, by rw [squeeze_of_le (by linarith)]; ring⟩
  rcases le_or_gt (1 / 2) y with hy' | hy'
  · exact ⟨y, squeeze_of_ge hy'⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num)
    contDiff_squeeze.continuous.continuousOn
    (show y ∈ Icc (squeeze (1 / 4)) (squeeze (1 / 2)) by
      rw [squeeze_of_le le_rfl, squeeze_of_ge le_rfl]
      exact ⟨by linarith, hy'.le⟩)
  exact ⟨t, ht⟩

/-- The inverse undoes the squeeze. -/
theorem squeezeInv_squeeze (t : ℝ) : squeezeInv (squeeze t) = t :=
  Function.leftInverse_invFun strictMono_squeeze.injective t

/-- The squeeze undoes its inverse. -/
theorem squeeze_squeezeInv (t : ℝ) : squeeze (squeezeInv t) = t :=
  Function.rightInverse_invFun surjective_squeeze t

/-- The inverse is the identity from `1 / 2`. -/
theorem squeezeInv_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : squeezeInv t = t := by
  conv_lhs => rw [← squeeze_of_ge ht]
  exact squeezeInv_squeeze t

/-- The inverse is `4 t` up to `1 / 16`. -/
theorem squeezeInv_of_le {t : ℝ} (ht : t ≤ 1 / 16) : squeezeInv t = 4 * t := by
  conv_lhs => rw [show t = squeeze (4 * t) by rw [squeeze_of_le (by linarith)]; ring]
  exact squeezeInv_squeeze _

/-- The inverse of the squeeze is smooth. -/
theorem contDiff_squeezeInv : ContDiff ℝ ∞ squeezeInv := by
  let e : ℝ ≃o ℝ := strictMono_squeeze.orderIsoOfSurjective squeeze surjective_squeeze
  have h : squeezeInv = (e.toHomeomorph.symm : ℝ → ℝ) := funext fun t =>
    strictMono_squeeze.injective ((squeeze_squeezeInv t).trans
      (e.toHomeomorph.apply_symm_apply t).symm)
  rw [h]
  exact e.toHomeomorph.contDiff_symm_deriv (fun x => (deriv_squeeze_pos x).ne')
    (fun x => (contDiff_squeeze.differentiable (by simp) x).hasDerivAt) contDiff_squeeze

/-! ### Latitude and the part orthogonal to it -/

/-- The latitude of a point: its coordinate `x₀`. -/
def lat (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ := (x : EuclideanSpace ℝ (Fin 4)) 0

/-- The part of a point orthogonal to the latitude. -/
def rest (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(x : EuclideanSpace ℝ (Fin 4)) 1, (x : EuclideanSpace ℝ (Fin 4)) 2,
    (x : EuclideanSpace ℝ (Fin 4)) 3]

/-- The point with latitude proportional to `a` and orthogonal part proportional to `v`. -/
def latPoint (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Schoenflies.sphereRetraction 3 !₂[a, v 0, v 1, v 2]

/-- The squares of the latitude and of the norm of the rest sum to `1`. -/
theorem lat_sq_add_norm_rest_sq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : lat x ^ 2 + ‖rest
    x‖ ^ 2 = 1 := by
  have h : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, rest, lat]
  simp only [Real.norm_eq_abs, sq_abs] at h ⊢
  simp
  linarith

/-- The latitude lies between `-1` and `1`. -/
theorem lat_mem_Icc (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : lat x ∈ Icc (-1 : ℝ) 1 := by
  have := lat_sq_add_norm_rest_sq x
  constructor <;> nlinarith [sq_nonneg ‖rest x‖]

/-- A point is determined by its latitude and the rest. -/
theorem ext_lat {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : lat x = lat y) (h' : rest x =
    rest y) : x = y := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact h
  · simpa [rest] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h'
  · simpa [rest] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
  · simpa [rest] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'

/-- The point built from unit data has these data. -/
theorem lat_latPoint {a : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (h : a ^ 2 + ‖v‖ ^ 2 = 1) :
    lat (latPoint a v) = a ∧ rest (latPoint a v) = v := by
  have hn : ‖(!₂[a, v 0, v 1, v 2] : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs] at h ⊢
    simp
    linarith
  have h0 : (!₂[a, v 0, v 1, v 2] : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
    intro h0
    simp [h0] at hn
  constructor
  · rw [lat, latPoint, Schoenflies.coe_sphereRetraction h0, hn]
    simp
  · refine PiLp.ext fun i => ?_
    rw [rest, latPoint, Schoenflies.coe_sphereRetraction h0, hn]
    fin_cases i <;> simp

/-- The latitude is smooth. -/
theorem contMDiff_lat : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ lat := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0).contDiff.contMDiff.comp contMDiff_coe_sphere

/-- The part orthogonal to the latitude is smooth. -/
theorem contMDiff_rest : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ rest := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => (!₂[y 1, y 2, y 3] :
      EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 1).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).contDiff
  exact h.contMDiff.comp contMDiff_coe_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Points built from smooth, not both vanishing data vary smoothly. -/
theorem contMDiffAt_latPoint {a : M → ℝ} {v : M → EuclideanSpace ℝ (Fin 3)} {x : M}
    (ha : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ a x) (hv : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ v x)
    (h : a x ≠ 0 ∨ v x ≠ 0) : ContMDiffAt I (𝓡 3) ∞ (fun y => latPoint (a y) (v y)) x := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) =>
      (!₂[p.1, p.2 0, p.2 1, p.2 2] : EuclideanSpace ℝ (Fin 4)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_fst
    all_goals exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) _).contDiff).comp contDiff_snd
  have h0 : (!₂[a x, v x 0, v x 1, v x 2] : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
    intro h0
    rcases h with h | h
    · exact h (by simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 0) h0)
    · refine h (PiLp.ext fun i => ?_)
      fin_cases i
      · simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 1) h0
      · simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 2) h0
      · simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 3) h0
  exact (Manifold.contMDiffAt_sphereRetraction h0).comp x
    (ContDiffAt.comp_contMDiffAt (f := fun y => (a y, v y)) h1.contDiffAt (ha.prodMk_space hv))

/-! ### The shift along the meridians -/

/-- Move a point along its meridian from the latitude `t` to the latitude `g t`, for `t < 3/4`. -/
def latShift (g : ℝ → ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : sphere (0
    : EuclideanSpace ℝ (Fin 4)) 1 :=
  if lat x < 3 / 4 then
    latPoint (g (lat x)) (Real.sqrt ((1 - g (lat x) ^ 2) / (1 - lat x ^ 2)) • rest x)
  else x

variable {g g' : ℝ → ℝ} {a b : ℝ}

/-- The shift along meridians applies `g` to the latitude and rescales the rest positively. -/
theorem lat_latShift (ha : -1 ≤ a) (hg : ∀ t ∈ Ioo a 1, g t ∈ Ioo (-1 : ℝ) 1)
    (hid : ∀ t, 1 / 2 ≤ t → g t = t) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : a < lat x)
        :
    lat (latShift g x) = g (lat x) ∧ ∃ c : ℝ, 0 < c ∧ rest (latShift g x) = c • rest x := by
  rw [latShift]
  split_ifs with hlt
  · obtain ⟨h1, h2⟩ := hg (lat x) ⟨hx, by linarith⟩
    have hd : 0 < 1 - lat x ^ 2 := by nlinarith
    have hn : 0 < 1 - g (lat x) ^ 2 := by nlinarith
    set c := Real.sqrt ((1 - g (lat x) ^ 2) / (1 - lat x ^ 2))
    have hc : 0 < c := Real.sqrt_pos.2 (div_pos hn hd)
    obtain ⟨e1, e2⟩ := lat_latPoint (a := g (lat x)) (v := c • rest x) (by
      rw [norm_smul, mul_pow, Real.norm_of_nonneg hc.le, Real.sq_sqrt (div_pos hn hd).le,
        show ‖rest x‖ ^ 2 = 1 - lat x ^ 2 by linarith [lat_sq_add_norm_rest_sq x],
        div_mul_cancel₀ _ hd.ne']
      ring)
    exact ⟨e1, c, hc, e2⟩
  · exact ⟨(hid _ (by linarith)).symm, 1, one_pos, (one_smul ℝ _).symm⟩

/-- The shift fixes the cap where the function is the identity. -/
theorem latShift_of_ge (hid : ∀ t, 1 / 2 ≤ t → g t = t) {x : sphere (0 : EuclideanSpace ℝ (Fin 4))
    1} (hx : 1 / 2 ≤ lat x) :
    latShift g x = x := by
  rw [latShift]
  split_ifs with hlt
  · have hd : 0 < 1 - lat x ^ 2 := by nlinarith
    rw [hid _ hx, div_self hd.ne', Real.sqrt_one, one_smul]
    obtain ⟨h1, h2⟩ := lat_latPoint (lat_sq_add_norm_rest_sq x)
    exact ext_lat h1 h2
  · rfl

/-- Shifts by inverse functions are inverse to each other. -/
theorem latShift_latShift (ha : -1 ≤ a) (hb : -1 ≤ b) (hb1 : b < 1)
    (hg : ∀ t ∈ Ioo a 1, g t ∈ Ioo b 1) (hg' : ∀ t ∈ Ioo b 1, g' t ∈ Ioo (-1 : ℝ) 1)
    (hid : ∀ t, 1 / 2 ≤ t → g t = t) (hid' : ∀ t, 1 / 2 ≤ t → g' t = t)
    (hinv : ∀ t, g' (g t) = t) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : a < lat x) :
    latShift g' (latShift g x) = x := by
  have hg₁ : ∀ t ∈ Ioo a 1, g t ∈ Ioo (-1 : ℝ) 1 := fun t ht =>
    ⟨lt_of_le_of_lt hb (hg t ht).1, (hg t ht).2⟩
  obtain ⟨h1, c, hc, h2⟩ := lat_latShift ha hg₁ hid hx
  have hgx : b < lat (latShift g x) := by
    rw [h1]
    by_cases h : lat x < 1
    · exact (hg _ ⟨hx, h⟩).1
    · have h' : lat x = 1 := le_antisymm (lat_mem_Icc x).2 (not_lt.1 h)
      rw [h', hid 1 (by norm_num)]
      exact hb1
  obtain ⟨h3, d, hd, h4⟩ := lat_latShift hb hg' hid' hgx
  have e : lat (latShift g' (latShift g x)) = lat x := by rw [h3, h1, hinv]
  refine ext_lat e ?_
  rw [h4, h2, smul_smul]
  rcases eq_or_ne (rest x) 0 with h0 | h0
  · rw [h0, smul_zero]
  · have hn := lat_sq_add_norm_rest_sq (latShift g' (latShift g x))
    rw [e, h4, h2, smul_smul, norm_smul, Real.norm_of_nonneg (mul_pos hd hc).le, mul_pow] at hn
    have hr : 0 < ‖rest x‖ ^ 2 := by positivity
    have hdc : (d * c) ^ 2 = 1 := by nlinarith [lat_sq_add_norm_rest_sq x]
    rw [show d * c = 1 by nlinarith [mul_pos hd hc], one_smul]

/-- The shift along meridians is smooth above the latitude `a`. -/
theorem contMDiffAt_latShift (ha : -1 ≤ a) (hgs : ContDiff ℝ ∞ g)
    (hg : ∀ t ∈ Ioo a 1, g t ∈ Ioo (-1 : ℝ) 1) (hid : ∀ t, 1 / 2 ≤ t → g t = t) {x : sphere (0
        : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : a < lat x) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (latShift g) x := by
  by_cases hlt : lat x < 3 / 4
  · obtain ⟨h1, h2⟩ := hg (lat x) ⟨hx, by linarith⟩
    have hd : 0 < 1 - lat x ^ 2 := by nlinarith
    have hn : 0 < 1 - g (lat x) ^ 2 := by nlinarith
    have hq : ContDiffAt ℝ ∞ (fun t => Real.sqrt ((1 - g t ^ 2) / (1 - t ^ 2))) (lat x) :=
      ((contDiffAt_const.sub (hgs.contDiffAt.pow 2)).div (contDiffAt_const.sub
        (contDiffAt_id.pow 2)) hd.ne').sqrt (div_pos hn hd).ne'
    have hev : latShift g =ᶠ[𝓝 x] fun y =>
        latPoint (g (lat y)) (Real.sqrt ((1 - g (lat y) ^ 2) / (1 - lat y ^ 2)) • rest y) := by
      filter_upwards [contMDiff_lat.continuous.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds hlt)] with y hy using if_pos hy
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    refine contMDiffAt_latPoint (hgs.contDiffAt.comp_contMDiffAt (contMDiff_lat x))
      ((hq.comp_contMDiffAt (contMDiff_lat x)).smul (contMDiff_rest x)) (Or.inr ?_)
    refine smul_ne_zero (Real.sqrt_pos.2 (div_pos hn hd)).ne' fun h0 => ?_
    have := lat_sq_add_norm_rest_sq x
    rw [h0, norm_zero] at this
    linarith
  · have hev : latShift g =ᶠ[𝓝 x] id := by
      filter_upwards [contMDiff_lat.continuous.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show (1 / 2 : ℝ) < lat x by linarith))] with y hy
      exact latShift_of_ge hid (le_of_lt hy)
    exact contMDiffAt_id.congr_of_eventuallyEq hev

/-- The squeeze maps the open interval below `1` above `-1` into that above `-1/4`. -/
theorem squeeze_mem {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : squeeze t ∈ Ioo (-(1 / 4) : ℝ) 1 := by
  have h1 := strictMono_squeeze ht.1
  have h2 := strictMono_squeeze ht.2
  rw [squeeze_of_le (t := -1) (by norm_num)] at h1
  rw [squeeze_of_ge (t := 1) (by norm_num)] at h2
  exact ⟨by linarith, h2⟩

/-- The inverse squeeze maps back. -/
theorem squeezeInv_mem {t : ℝ} (ht : t ∈ Ioo (-(1 / 4) : ℝ) 1) :
    squeezeInv t ∈ Ioo (-1 : ℝ) 1 := by
  constructor <;> rw [← strictMono_squeeze.lt_iff_lt, squeeze_squeezeInv]
  · rw [squeeze_of_le (by norm_num)]
    linarith [ht.1]
  · rw [squeeze_of_ge (by norm_num)]
    exact ht.2

/-- The squeeze maps `(-1, 1)` into itself. -/
theorem squeeze_mem' {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : squeeze t ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [(squeeze_mem ht).1], (squeeze_mem ht).2⟩

/-- The squeeze of the sphere and its inverse. -/
theorem latShift_squeezeInv_squeeze {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : -1 < lat x)
    :
    latShift squeezeInv (latShift squeeze x) = x :=
  latShift_latShift le_rfl (by norm_num) (by norm_num) (fun _ => squeeze_mem) (fun _ =>
      squeezeInv_mem)
    (fun _ => squeeze_of_ge) (fun _ => squeezeInv_of_ge) squeezeInv_squeeze hx

/-- Shifting by the inverse and then by the squeeze is the identity. -/
theorem latShift_squeeze_squeezeInv {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : -(1 / 4) <
    lat x) :
    latShift squeeze (latShift squeezeInv x) = x :=
  latShift_latShift (by norm_num) le_rfl (by norm_num) (fun _ => squeezeInv_mem) (fun _ =>
      squeeze_mem')
    (fun _ => squeezeInv_of_ge) (fun _ => squeeze_of_ge) squeeze_squeezeInv hx

/-- The squeezed point has the squeezed latitude, above `-1 / 4`. -/
theorem lat_latShift_squeeze {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : -1 < lat x) :
    lat (latShift squeeze x) = squeeze (lat x) ∧ -(1 / 4) < lat (latShift squeeze x) := by
  have h := (lat_latShift le_rfl (fun _ => squeeze_mem') (fun _ => squeeze_of_ge) hx).1
  refine ⟨h, ?_⟩
  have h1 := strictMono_squeeze hx
  rw [squeeze_of_le (by norm_num)] at h1
  rw [h]
  linarith

/-- Shifting by the inverse gives the latitude of the inverse, above `-1`. -/
theorem lat_latShift_squeezeInv {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : -(1 / 4) < lat
    x) :
    lat (latShift squeezeInv x) = squeezeInv (lat x) ∧ -1 < lat (latShift squeezeInv x) := by
  have h := (lat_latShift (by norm_num) (fun _ => squeezeInv_mem) (fun _ => squeezeInv_of_ge) hx).1
  refine ⟨h, ?_⟩
  rw [h, ← strictMono_squeeze.lt_iff_lt, squeeze_squeezeInv, squeeze_of_le (by norm_num)]
  linarith

/-- The squeeze along meridians is smooth away from the pole. -/
theorem contMDiffAt_latShift_squeeze {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : -1 < lat
    x) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (latShift squeeze) x :=
  contMDiffAt_latShift le_rfl contDiff_squeeze (fun _ => squeeze_mem') (fun _ => squeeze_of_ge) hx

/-- The inverse squeeze along meridians is smooth above the latitude `-1 / 4`. -/
theorem contMDiffAt_latShift_squeezeInv {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : -(1 /
    4) < lat x) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (latShift squeezeInv) x :=
  contMDiffAt_latShift (by norm_num) contDiff_squeezeInv (fun _ => squeezeInv_mem)
    (fun _ => squeezeInv_of_ge) hx

/-- The squeeze of the sphere is a local diffeomorphism off the pole. -/
theorem isLocalDiffeomorphAt_latShift_squeeze {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx :
    -1 < lat x) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (latShift squeeze) x := by
  have hU : ∀ᶠ y in 𝓝 x, -1 < lat y :=
    contMDiff_lat.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hx)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (hU.mono fun y hy => contMDiffAt_latShift_squeeze hy) ?_
  exact Manifold.bijective_mfderiv_of_leftInverse
    ((contMDiffAt_latShift_squeeze hx).mdifferentiableAt (by simp))
    ((contMDiffAt_latShift_squeezeInv (lat_latShift_squeeze hx).2).mdifferentiableAt (by simp))
    (hU.mono fun y hy => latShift_squeezeInv_squeeze hy) rfl

/-! ### The band and the chart around the pole -/

/-- The latitude `-(1 - n ^ 2) / (4 (1 + n ^ 2))` of the band point at distance `n`. -/
def bandLat (n : ℝ) : ℝ := -(1 - n ^ 2) / (4 * (1 + n ^ 2))

/-- The parametrization of the band `|t| < 1/4` by the punctured space. -/
def bandPoint (v : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  latPoint (bandLat ‖v‖) ((Real.sqrt (1 - bandLat ‖v‖ ^ 2) / ‖v‖) • v)

/-- The band latitude lies strictly between `-1 / 4` and `1 / 4`. -/
theorem bandLat_mem {n : ℝ} (hn : 0 < n) : bandLat n ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := by
  have h : 0 < 4 * (1 + n ^ 2) := by positivity
  rw [bandLat]
  constructor
  · rw [lt_div_iff₀ h]
    nlinarith
  · rw [div_lt_iff₀ h]
    nlinarith

/-- The latitude and the rest of a band point. -/
theorem lat_bandPoint {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    lat (bandPoint v) = bandLat ‖v‖ ∧
      rest (bandPoint v) = (Real.sqrt (1 - bandLat ‖v‖ ^ 2) / ‖v‖) • v := by
  obtain ⟨h1, h2⟩ := bandLat_mem (norm_pos_iff.2 hv)
  refine lat_latPoint ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv),
    Real.sq_sqrt (by nlinarith)]
  ring

/-- The inverse of the parametrization of the band. -/
def bandCoord (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt ((1 / 4 + lat x) / (1 / 4 - lat x)) / ‖rest x‖) • rest x

/-- The band coordinate undoes the band point. -/
theorem bandCoord_bandPoint {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) : bandCoord (bandPoint v) =
    v := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨h1, h2⟩ := bandLat_mem hn
  obtain ⟨e1, e2⟩ := lat_bandPoint hv
  have hs : 0 < Real.sqrt (1 - bandLat ‖v‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hq : (1 / 4 + bandLat ‖v‖) / (1 / 4 - bandLat ‖v‖) = ‖v‖ ^ 2 := by
    have hd : 0 < 1 / 4 - bandLat ‖v‖ := by linarith
    rw [div_eq_iff hd.ne', bandLat]
    field_simp
    ring
  rw [bandCoord, e1, e2, hq, Real.sqrt_sq hn.le, norm_smul, Real.norm_of_nonneg (by positivity),
    smul_smul, div_mul_cancel₀ _ hn.ne', div_mul_div_comm, mul_comm ‖v‖, div_self (by positivity),
    one_smul]

/-- The band point undoes the band coordinate, which is not `0`. -/
theorem bandPoint_bandCoord {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : |lat x| < 1 / 4) :
    bandPoint (bandCoord x) = x ∧ bandCoord x ≠ 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  have hr : 0 < ‖rest x‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    have := lat_sq_add_norm_rest_sq x
    rw [h0, norm_zero] at this
    nlinarith
  have hq : 0 < (1 / 4 + lat x) / (1 / 4 - lat x) := div_pos (by linarith) (by linarith)
  set n := Real.sqrt ((1 / 4 + lat x) / (1 / 4 - lat x)) with hn_def
  have hn : 0 < n := Real.sqrt_pos.2 hq
  have hnorm : ‖bandCoord x‖ = n := by
    rw [bandCoord, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hr.ne']
  have hb : bandLat n = lat x := by
    rw [bandLat, Real.sq_sqrt hq.le]
    have hd : (1 / 4 - lat x) ≠ 0 := by linarith
    rw [one_add_div hd, one_sub_div hd, show 1 / 4 - lat x + (1 / 4 + lat x) = 1 / 2 by ring,
      show 1 / 4 - lat x - (1 / 4 + lat x) = -(2 * lat x) by ring]
    rw [← mul_div_assoc, ← neg_div, div_div_div_cancel_right₀ hd]
    ring
  have h0 : bandCoord x ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm]
    exact hn.ne'
  obtain ⟨e1, e2⟩ := lat_bandPoint h0
  refine ⟨ext_lat (by rw [e1, hnorm, hb]) ?_, h0⟩
  rw [e2, hnorm, hb, show 1 - lat x ^ 2 = ‖rest x‖ ^ 2 by linarith [lat_sq_add_norm_rest_sq x],
    Real.sqrt_sq hr.le, bandCoord, smul_smul, ← hn_def, div_mul_div_comm, mul_comm n,
    div_self (by positivity), one_smul]

/-- The chart around the pole of latitude `-1`: the stereographic one near the centre, the band
moved back by the squeeze away from it. -/
def poleChart (v : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  if ‖v‖ < 1 then latPoint (-(1 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2)) ((2 / (1 + ‖v‖ ^ 2)) • v)
  else latShift squeezeInv (bandPoint v)

/-- The latitude and the rest of a stereographic point. -/
theorem lat_stereo (v : EuclideanSpace ℝ (Fin 3)) :
    lat (latPoint (-(1 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2)) ((2 / (1 + ‖v‖ ^ 2)) • v)) =
      -(1 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2) ∧
      rest (latPoint (-(1 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2)) ((2 / (1 + ‖v‖ ^ 2)) • v)) =
        (2 / (1 + ‖v‖ ^ 2)) • v := by
  refine lat_latPoint ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp
  ring

/-- The centre of the chart at the pole has latitude `-1`. -/
theorem poleChart_zero : lat (poleChart 0) = -1 := by
  rw [poleChart, if_pos (by simp), (lat_stereo 0).1]
  simp

/-- Off the centre the chart is the band moved back by the squeeze. -/
theorem poleChart_of_ne {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) : poleChart v = latShift
    squeezeInv (bandPoint v) := by
  rw [poleChart]
  split_ifs with hlt
  swap
  · rfl
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨b1, b2⟩ := bandLat_mem hn
  obtain ⟨e1, e2⟩ := lat_bandPoint hv
  have hsq : ‖v‖ ^ 2 < 1 := by nlinarith
  have hX : squeezeInv (bandLat ‖v‖) = -(1 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2) := by
    rw [squeezeInv_of_le (by rw [bandLat, div_le_iff₀ (by positivity)]; nlinarith), bandLat]
    field_simp
  obtain ⟨s1, s2⟩ := lat_stereo v
  have hlo : -(1 / 4) < lat (bandPoint v) := by rw [e1]; exact b1
  have hlt' : lat (bandPoint v) < 3 / 4 := by rw [e1]; linarith
  obtain ⟨t1, -⟩ := lat_latShift_squeezeInv hlo
  refine ext_lat (by rw [s1, t1, e1, hX]) ?_
  have hs : 0 < 1 - bandLat ‖v‖ ^ 2 := by nlinarith
  have hk : ∀ c : ℝ, c = Real.sqrt ((1 - squeezeInv (bandLat ‖v‖) ^ 2) / (1 - bandLat ‖v‖ ^ 2)) →
      c * (Real.sqrt (1 - bandLat ‖v‖ ^ 2) / ‖v‖) = 2 / (1 + ‖v‖ ^ 2) := by
    rintro c rfl
    have h4 : 1 - squeezeInv (bandLat ‖v‖) ^ 2 = (2 * ‖v‖ / (1 + ‖v‖ ^ 2)) ^ 2 := by
      rw [hX]
      field_simp
      ring
    rw [h4, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    field_simp
  have hpt : rest (latShift squeezeInv (bandPoint v)) =
      Real.sqrt ((1 - squeezeInv (bandLat ‖v‖) ^ 2) / (1 - bandLat ‖v‖ ^ 2)) •
        rest (bandPoint v) := by
    rw [latShift, if_pos hlt', e1]
    refine (lat_latPoint ?_).2
    rw [e2, smul_smul, hk _ rfl, hX, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
    ring
  rw [s2, hpt, e2, smul_smul, hk _ rfl]

/-- The squeeze carries the chart at the pole to the band. -/
theorem latShift_squeeze_poleChart {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    latShift squeeze (poleChart v) = bandPoint v := by
  rw [poleChart_of_ne hv]
  refine latShift_squeeze_squeezeInv ?_
  rw [(lat_bandPoint hv).1]
  exact (bandLat_mem (norm_pos_iff.2 hv)).1

/-- The latitude in the chart at the pole away from its centre, which is above `-1`. -/
theorem lat_poleChart_of_ne {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    lat (poleChart v) = squeezeInv (bandLat ‖v‖) ∧ -1 < lat (poleChart v) := by
  rw [poleChart_of_ne hv, ← (lat_bandPoint hv).1]
  refine lat_latShift_squeezeInv ?_
  rw [(lat_bandPoint hv).1]
  exact (bandLat_mem (norm_pos_iff.2 hv)).1

/-- The chart at the pole stays below the latitude `1 / 2`. -/
theorem lat_poleChart_lt (v : EuclideanSpace ℝ (Fin 3)) : lat (poleChart v) < 1 / 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [poleChart_zero]
    norm_num
  · rw [(lat_poleChart_of_ne hv).1, ← strictMono_squeeze.lt_iff_lt, squeeze_squeezeInv,
      squeeze_of_ge le_rfl]
    linarith [(bandLat_mem (norm_pos_iff.2 hv)).2]

/-- The chart at the pole is injective. -/
theorem injective_poleChart : Function.Injective poleChart := by
  intro v w h
  rcases eq_or_ne v 0 with rfl | hv <;> rcases eq_or_ne w 0 with rfl | hw
  · rfl
  · have := (lat_poleChart_of_ne hw).2
    rw [← h, poleChart_zero] at this
    exact absurd this (lt_irrefl _)
  · have := (lat_poleChart_of_ne hv).2
    rw [h, poleChart_zero] at this
    exact absurd this (lt_irrefl _)
  · rw [← bandCoord_bandPoint hv, ← latShift_squeeze_poleChart hv, h,
      latShift_squeeze_poleChart hw, bandCoord_bandPoint hw]

/-- The band point is smooth away from `0`. -/
theorem contMDiffAt_bandPoint {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ bandPoint v := by
  have hn : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => ‖w‖) v := contDiffAt_norm ℝ hv
  have hb : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => bandLat ‖w‖) v :=
    ((contDiffAt_const.sub (hn.pow 2)).neg).div
      (contDiffAt_const.mul (contDiffAt_const.add (hn.pow 2))) (by positivity)
  obtain ⟨h1, h2⟩ := bandLat_mem (norm_pos_iff.2 hv)
  have hs : (0 : ℝ) < 1 - bandLat ‖v‖ ^ 2 := by nlinarith
  refine contMDiffAt_latPoint hb.contMDiffAt
    ((((contDiffAt_const.sub (hb.pow 2)).sqrt hs.ne').div hn (norm_ne_zero_iff.2 hv)).smul
      contDiffAt_id).contMDiffAt (Or.inr ?_)
  exact smul_ne_zero (div_ne_zero (Real.sqrt_pos.2 hs).ne' (norm_ne_zero_iff.2 hv)) hv

/-- The band coordinate is smooth on the band. -/
theorem contMDiffAt_bandCoord {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : |lat x| < 1 / 4) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ bandCoord x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  have hr : rest x ≠ 0 := by
    intro h0
    have := lat_sq_add_norm_rest_sq x
    rw [h0, norm_zero] at this
    nlinarith
  have hd : 1 / 4 - lat x ≠ 0 := by linarith
  have hq : ContDiffAt ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) =>
      (Real.sqrt ((1 / 4 + p.1) / (1 / 4 - p.1)) / ‖p.2‖) • p.2) (lat x, rest x) :=
    ((((contDiffAt_const.add contDiffAt_fst).div (contDiffAt_const.sub contDiffAt_fst) hd).sqrt
      (div_pos (by linarith) (by linarith)).ne').div (contDiffAt_snd.norm ℝ hr)
        (norm_ne_zero_iff.2 hr)).smul contDiffAt_snd
  exact ContDiffAt.comp_contMDiffAt (f := fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (lat
      y, rest y)) hq
    ((contMDiff_lat x).prodMk_space (contMDiff_rest x))

/-- The chart around the pole is a local diffeomorphism. -/
theorem isLocalDiffeomorph_poleChart : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞
    poleChart := by
  have hsm : ∀ v, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ poleChart v := by
    intro v
    by_cases hlt : ‖v‖ < 1
    · have hev : poleChart =ᶠ[𝓝 v] fun w =>
          latPoint (-(1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)) ((2 / (1 + ‖w‖ ^ 2)) • w) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with w hw
          using if_pos hw
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
      have hs : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => ‖w‖ ^ 2) v := (contDiff_norm_sq
          ℝ).contDiffAt
      refine contMDiffAt_latPoint
        ((contDiffAt_const.sub hs).neg.div (contDiffAt_const.add hs) (by positivity)).contMDiffAt
        ((contDiffAt_const.div (contDiffAt_const.add hs) (by positivity)).smul
          contDiffAt_id).contMDiffAt (Or.inl ?_)
      have : ‖v‖ ^ 2 < 1 := by nlinarith [norm_nonneg v]
      refine div_ne_zero ?_ (by positivity)
      linarith
    · have hv : v ≠ 0 := fun h => hlt (by simp [h])
      have hev : poleChart =ᶠ[𝓝 v] fun w => latShift squeezeInv (bandPoint w) := by
        filter_upwards [isOpen_ne.eventually_mem hv] with w hw using poleChart_of_ne hw
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
      refine (contMDiffAt_latShift_squeezeInv ?_).comp v (contMDiffAt_bandPoint hv)
      rw [(lat_bandPoint hv).1]
      exact (bandLat_mem (norm_pos_iff.2 hv)).1
  intro v
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall hsm) ?_
  have hbij : ∀ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3),
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g (poleChart v) →
      (∀ᶠ w in 𝓝 v, g (poleChart w) = w) →
      Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) poleChart v) := fun g hg h =>
    Manifold.bijective_mfderiv_of_leftInverse ((hsm v).mdifferentiableAt (by simp)) hg h rfl
  by_cases hlt : ‖v‖ < 1
  · refine hbij (fun x => (1 / (1 - lat x)) • rest x) ?_ ?_
    · have hne : 1 - lat (poleChart v) ≠ 0 := by linarith [lat_poleChart_lt v]
      exact ((ContDiffAt.comp_contMDiffAt (g := fun t : ℝ => 1 / (1 - t))
        (contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id) hne) (contMDiff_lat _)).smul
          (contMDiff_rest _)).mdifferentiableAt (by simp)
    · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with w hw
      obtain ⟨s1, s2⟩ := lat_stereo w
      rw [poleChart, if_pos (show ‖w‖ < 1 from hw), s1, s2, smul_smul]
      convert one_smul ℝ w
      field_simp
      ring
  · have hv : v ≠ 0 := fun h => hlt (by simp [h])
    refine hbij (fun x => bandCoord (latShift squeeze x)) ?_ ?_
    · refine ((contMDiffAt_bandCoord ?_).comp _
        (contMDiffAt_latShift_squeeze (lat_poleChart_of_ne hv).2)).mdifferentiableAt (by simp)
      rw [latShift_squeeze_poleChart hv, (lat_bandPoint hv).1, abs_lt]
      exact bandLat_mem (norm_pos_iff.2 hv)
    · filter_upwards [isOpen_ne.eventually_mem hv] with w hw
      rw [latShift_squeeze_poleChart hw, bandCoord_bandPoint hw]

/-! ### The half turn and the reflection -/

/-- The linear half turn `(x₀, x₁, x₂, x₃) ↦ (-x₀, -x₁, x₂, x₃)`. -/
def halfTurnPlane : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i => if i.1 < 2 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

/-- The half turn `(a, b) ↦ (-a, b)` of the sphere. -/
def halfTurnSphere (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : sphere (0
    : EuclideanSpace ℝ (Fin 4)) 1 := Manifold.sphereEquiv halfTurnPlane x

/-- The half turn negates the first coordinate and keeps the second. -/
theorem halfTurnSphere_apply (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    fstCoord (halfTurnSphere x) = -fstCoord x ∧ sndCoord (halfTurnSphere x) = sndCoord x := by
  constructor <;> apply Complex.ext <;>
    simp [halfTurnSphere, halfTurnPlane, fstCoord, sndCoord,
      LinearIsometryEquiv.piLpCongrRight_apply, Manifold.coe_sphereEquiv]

/-- The linear half turn has determinant `1`. -/
theorem det_halfTurnPlane : LinearMap.det (halfTurnPlane.toLinearEquiv :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (halfTurnPlane.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      Matrix.diagonal ![-1, -1, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, halfTurnPlane]
  rw [h, Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

/-- The reflection `(v₀, v₁, v₂) ↦ (-v₀, v₁, v₂)`. -/
def reflectFirst : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i => if i.1 = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

/-- The reflection has determinant `-1`. -/
theorem det_reflectFirst : LinearMap.det (reflectFirst.toLinearEquiv : EuclideanSpace ℝ (Fin 3)
    →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3))) = -1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (reflectFirst.toLinearEquiv :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3))) =
      Matrix.diagonal ![-1, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, reflectFirst]
  rw [h, Matrix.det_diagonal]
  simp [Fin.prod_univ_three]

/-- The inversion of the band, read through the half turn: the band point of a vector is the half
turn of the band point of the reflection of its inverse. -/
theorem halfTurnSphere_bandPoint {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    halfTurnSphere (bandPoint (reflectFirst (EuclideanGeometry.inversion 0 1 v))) = bandPoint v :=
        by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hinv : EuclideanGeometry.inversion 0 1 v = (1 / ‖v‖ ^ 2) • v := by
    simp [EuclideanGeometry.inversion, dist_zero_right]
  set w := reflectFirst (EuclideanGeometry.inversion 0 1 v)
  have hwn : ‖w‖ = 1 / ‖v‖ := by
    simp only [w, LinearIsometryEquiv.norm_map, hinv, norm_smul,
      Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / ‖v‖ ^ 2 by positivity)]
    field_simp
  have hw : w ≠ 0 := by
    rw [← norm_ne_zero_iff, hwn]
    positivity
  obtain ⟨e1, e2⟩ := lat_bandPoint hv
  obtain ⟨f1, f2⟩ := lat_bandPoint hw
  have hlat : bandLat ‖w‖ = -bandLat ‖v‖ := by
    rw [hwn, bandLat, bandLat]
    field_simp
    ring
  have hl : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, lat (halfTurnSphere x) = -lat x ∧
      rest (halfTurnSphere x) = reflectFirst (rest x) := by
    intro x
    refine ⟨?_, PiLp.ext fun i => ?_⟩
    · simp [lat, halfTurnSphere, halfTurnPlane, LinearIsometryEquiv.piLpCongrRight_apply,
        Manifold.coe_sphereEquiv]
    · fin_cases i <;>
        simp [rest, halfTurnSphere, halfTurnPlane, reflectFirst,
          LinearIsometryEquiv.piLpCongrRight_apply, Manifold.coe_sphereEquiv]
  have hrr : ∀ y : EuclideanSpace ℝ (Fin 3), reflectFirst (reflectFirst y) = y := fun y => PiLp.ext
      fun i => by
    fin_cases i <;> simp [reflectFirst, LinearIsometryEquiv.piLpCongrRight_apply]
  refine ext_lat (by rw [(hl _).1, f1, hlat, e1, neg_neg]) ?_
  rw [(hl _).2, f2, e2, map_smul, hlat, neg_sq]
  rw [hwn]
  simp only [w, hrr, hinv, smul_smul]
  congr 1
  field_simp

end Manifold3.TorusKnotSum
