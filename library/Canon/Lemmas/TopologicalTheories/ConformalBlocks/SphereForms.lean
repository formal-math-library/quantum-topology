/-
Exact meromorphic forms on the Riemann sphere.
-/
import Canon.TopologicalTheories.ConformalBlocks.Periods
import Canon.Lemmas.Bordism.MarkedSphere
import Canon.Lemmas.ConformalBlock.Coordinates.Expansion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.RoundSphere
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Forms with one pole on the sphere

With `z` the stereographic coordinate at the pole `(1, 0, 0)` a polynomial `P` gives the exact
form `d (P (1 / z))`, holomorphic off that pole and without periods.

## Main results

* `FarTopology.ConformalBlocks.SphereDifferentials.exists_form`: the form with one pole of given
  order in a coordinate `h ∘ z`.
-/

noncomputable section

open AlgebraicTopology BordismB Filter Set Polynomial
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks.SphereDifferentials

attribute [local instance] RoundSphere.fact_finrank RoundSphere.chartedSpace

/-- The unit sphere as a closed oriented surface. -/
abbrev surface : BordismB.ClosedOrientedManifold 2 := BordismB.ClosedOrientedManifold.sphere 2

/-- The charts of the Riemann sphere, read on the closed oriented surface. -/
@[instance_reducible] def sphereChartedSpace : ChartedSpace ℂ surface.carrier :=
  RoundSphere.chartedSpace

attribute [local instance] sphereChartedSpace

/-- The coordinate `z` at the pole `(1, 0, 0)`, as a chart of the surface. -/
def zChart : OpenPartialHomeomorph surface.carrier ℂ :=
  RoundSphere.poleChart RoundSphere.pos

/-- The coordinate `w = 1 / z`, as a chart of the surface. -/
def wChart : OpenPartialHomeomorph surface.carrier ℂ :=
  RoundSphere.poleChart RoundSphere.neg

/-- The pole `z = 0`. -/
def origin : surface.carrier :=
  zChart.symm 0

/-- The coordinate `z` takes every value. -/
theorem zChart_target : zChart.target = univ := rfl

/-- The coordinate `w` takes every value. -/
theorem wChart_target : wChart.target = univ := rfl

/-- The pole lies in the domain of `z`. -/
theorem origin_mem : origin ∈ zChart.source :=
  zChart.map_target (mem_univ 0)

/-- The coordinate `z` vanishes at the pole. -/
theorem zChart_origin : zChart origin = 0 :=
  zChart.right_inv (mem_univ 0)

/-- The domain of `w` is the sphere without the pole. -/
theorem mem_wChart_source {y : surface.carrier} : y ∈ wChart.source ↔ y ≠ origin := by
  have hv : ∀ i, (origin : surface.carrier).1 i = RoundSphere.polePoint RoundSphere.pos 0 i :=
    fun _ => rfl
  have h0 : (origin : surface.carrier).1 0 = 1 := by
    rw [hv]
    simp [RoundSphere.polePoint, RoundSphere.pos]
  have hs := RoundSphere.sum_sq y
  show (1 + ((RoundSphere.neg : RoundSphere.Sign) : ℝ) * y.1 0 ≠ 0) ↔ y ≠ origin
  constructor
  · rintro h rfl
    exact h (by simp [RoundSphere.neg, h0])
  · intro h hy
    have h1 : y.1 0 = 1 := by simp [RoundSphere.neg] at hy; linarith
    refine h (Subtype.ext (PiLp.ext fun i => ?_))
    have h12 : y.1 1 = 0 ∧ y.1 2 = 0 :=
      ⟨by nlinarith [sq_nonneg (y.1 1), sq_nonneg (y.1 2)],
        by nlinarith [sq_nonneg (y.1 1), sq_nonneg (y.1 2)]⟩
    rw [hv]
    fin_cases i <;> simp [RoundSphere.polePoint, RoundSphere.pos, h1, h12.1, h12.2]

/-- Off the pole, where both coordinates are defined, `w = 1 / z`. -/
theorem wChart_eq_inv {y : surface.carrier} (hz : y ∈ zChart.source) (hy : y ≠ origin) :
    wChart y = (zChart y)⁻¹ :=
  eq_inv_of_mul_eq_one_right (RoundSphere.poleCoordinate_mul y hz (mem_wChart_source.2 hy))

/-- The coordinate `z` is non-zero off the pole. -/
theorem zChart_ne_zero {y : surface.carrier} (hz : y ∈ zChart.source) (hy : y ≠ origin) :
    zChart y ≠ 0 :=
  left_ne_zero_of_mul_eq_one (RoundSphere.poleCoordinate_mul y hz (mem_wChart_source.2 hy))

/-- The coordinate `z` is a holomorphic chart. -/
theorem mem_zChart_maximalAtlas : zChart ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω surface.carrier :=
  haveI : IsManifold 𝓘(ℂ) ω surface.carrier := RoundSphere.isManifold
  IsManifold.subset_maximalAtlas ⟨RoundSphere.pos, rfl⟩

/-- The coordinate `w` is a holomorphic chart. -/
theorem mem_wChart_maximalAtlas : wChart ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω surface.carrier :=
  haveI : IsManifold 𝓘(ℂ) ω surface.carrier := RoundSphere.isManifold
  IsManifold.subset_maximalAtlas ⟨RoundSphere.neg, rfl⟩

/-- The coordinate `z` is smooth for the structure of the round sphere. -/
theorem contMDiffOn_zChart : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ zChart zChart.source :=
  RoundSphere.contMDiffOn_poleChart _

/-- The coordinate `w` is smooth for the structure of the round sphere. -/
theorem contMDiffOn_wChart : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ wChart wChart.source :=
  RoundSphere.contMDiffOn_poleChart _

/-- A change from a holomorphic chart to another is complex differentiable. -/
theorem differentiableOn_change {e e' : OpenPartialHomeomorph surface.carrier ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω surface.carrier)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω surface.carrier) :
    DifferentiableOn ℂ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
  have h := IsManifold.compatible_of_mem_maximalAtlas he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at h
  simpa using h.1.differentiableOn (by simp)

/-- Every holomorphic chart is differentiable for the smooth structure of the sphere. -/
theorem mdifferentiableAt_chart {e : OpenPartialHomeomorph surface.carrier ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω surface.carrier) {y : surface.carrier}
    (hy : y ∈ e.source) : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) e y := by
  rcases eq_or_ne y origin with hyo | hyo
  · have hs : y ∈ zChart.source := hyo ▸ origin_mem
    have hd := ((differentiableOn_change mem_zChart_maximalAtlas he).differentiableAt
      ((zChart.symm ≫ₕ e).open_source.mem_nhds
        ⟨zChart.map_source hs, by simpa [zChart.left_inv hs] using hy⟩)).restrictScalars ℝ
    refine ((hd.mdifferentiableAt.comp y
      ((contMDiffOn_zChart.contMDiffAt (zChart.open_source.mem_nhds hs)).mdifferentiableAt
        (by simp)))).congr_of_eventuallyEq ?_
    filter_upwards [zChart.open_source.mem_nhds hs] with x hx
    simp [zChart.left_inv hx]
  · have hs : y ∈ wChart.source := mem_wChart_source.2 hyo
    have hd := ((differentiableOn_change mem_wChart_maximalAtlas he).differentiableAt
      ((wChart.symm ≫ₕ e).open_source.mem_nhds
        ⟨wChart.map_source hs, by simpa [wChart.left_inv hs] using hy⟩)).restrictScalars ℝ
    refine ((hd.mdifferentiableAt.comp y
      ((contMDiffOn_wChart.contMDiffAt (wChart.open_source.mem_nhds hs)).mdifferentiableAt
        (by simp)))).congr_of_eventuallyEq ?_
    filter_upwards [wChart.open_source.mem_nhds hs] with x hx
    simp [wChart.left_inv hx]

/-- The differential of a function which is `g ∘ e` near `y`, with `g` holomorphic, is
`g' (e y) de`. -/
theorem mfderiv_of_eventuallyEq_comp {e : surface.carrier → ℂ} {F : surface.carrier → ℂ} {g : ℂ → ℂ}
    {y : surface.carrier} (he : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) e y)
    (hg : DifferentiableAt ℂ g (e y)) (hF : F =ᶠ[𝓝 y] g ∘ e)
    (v : TangentSpace (𝓡 2) y) :
    coordinateDifferential F y v = deriv g (e y) * coordinateDifferential e y v := by
  unfold coordinateDifferential
  rw [hF.mfderiv_eq, mfderiv_comp y (hg.restrictScalars ℝ).mdifferentiableAt he,
    mfderiv_eq_fderiv]
  show fderiv ℝ g (e y) _ = _
  rw [hg.fderiv_restrictScalars ℝ]
  show fderiv ℂ g (e y) _ = _
  have hl : ∀ w : ℂ, fderiv ℂ g (e y) w = deriv g (e y) * w := fun w => by
    rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  exact hl _

/-- The coordinate `z` has a non-zero differential. -/
theorem exists_coordinateDifferential_ne_zero {u : ℂ} :
    ∃ v, coordinateDifferential zChart (zChart.symm u) v ≠ 0 := by
  by_contra h0
  push Not at h0
  have hc : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) zChart.symm u :=
    ((RoundSphere.contMDiff_poleInverse RoundSphere.pos) u).mdifferentiableAt (by simp)
  have hk := mfderiv_comp_apply u
    (mdifferentiableAt_chart mem_zChart_maximalAtlas (zChart.map_target (mem_univ u))) hc (1 : ℂ)
  have he : (zChart : surface.carrier → ℂ) ∘ zChart.symm = id :=
    funext fun s => zChart.right_inv (mem_univ s)
  rw [he, mfderiv_id] at hk
  exact one_ne_zero (α := ℂ) (hk.trans (h0 _))

/-- The primitive `P (1 / z)`, extended by `P 0` at infinity. -/
def primitive (P : ℂ[X]) (y : surface.carrier) : ℂ :=
  P.eval (wChart y)

/-- The exact form `d (P (1 / z))`. -/
def form (P : ℂ[X]) : CovectorField surface.carrier :=
  fun y => coordinateDifferential (primitive P) y

/-- The primitive `P (1 / z)` is smooth off the pole. -/
theorem contMDiffOn_primitive (P : ℂ[X]) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (primitive P) {origin}ᶜ := by
  have h : ContDiff ℝ ∞ fun z : ℂ => P.eval z :=
    (show ContDiff ℂ ∞ fun z : ℂ => P.eval z from
      P.differentiable.contDiff).restrict_scalars ℝ
  exact h.contMDiff.comp_contMDiffOn
    (contMDiffOn_wChart.mono fun y hy => mem_wChart_source.2 hy)

/-- The exact form `d (P (1 / z))` is holomorphic off the pole. -/
theorem isHolomorphicFormOn_form (P : ℂ[X]) : IsHolomorphicFormOn (form P) {origin}ᶜ := by
  intro e he
  set g : ℂ → ℂ := fun u => P.eval (wChart (e.symm u))
  have hopen : IsOpen (e.source ∩ ({origin}ᶜ : Set surface.carrier)) :=
    e.open_source.inter isOpen_compl_singleton
  have hU : IsOpen (e '' (e.source ∩ {origin}ᶜ)) :=
    e.isOpen_image_of_subset_source hopen inter_subset_left
  have hg : DifferentiableOn ℂ g (e '' (e.source ∩ {origin}ᶜ)) := by
    refine (P.differentiable.comp_differentiableOn
      ((differentiableOn_change he mem_wChart_maximalAtlas).mono ?_))
    rintro u ⟨x, ⟨hx, hxo⟩, rfl⟩
    exact ⟨e.map_source hx, by simpa [e.left_inv hx] using mem_wChart_source.2 hxo⟩
  refine ⟨deriv g, hg.deriv hU, fun x hx v => ?_⟩
  refine mfderiv_of_eventuallyEq_comp (mdifferentiableAt_chart he hx.1)
    (hg.differentiableAt (hU.mem_nhds ⟨x, hx, rfl⟩)) ?_ v
  filter_upwards [e.open_source.mem_nhds hx.1] with y hy
  simp [primitive, g, e.left_inv hy]

/-- An exact form has zero periods against every subgroup. -/
theorem hasZeroPeriods_form (P : ℂ[X])
    (L : Submodule ℤ (singularCohomologyB ℤ surface.carrier ℤ 1)) :
    HasZeroPeriods surface (form P) {origin}ᶜ L := by
  rintro a - γ ⟨hγ, hper, -⟩ hr
  have hmem : ∀ t, γ t ∈ ({origin}ᶜ : Set surface.carrier) := fun t => hr (mem_range_self t)
  have hsm : ContDiff ℝ ∞ (primitive P ∘ γ) := contMDiff_iff_contDiff.1
    ((contMDiffOn_primitive P).comp_contMDiff hγ hmem)
  have hd : ∀ t, form P (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)) =
      deriv (primitive P ∘ γ) t := by
    intro t
    have hp : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (primitive P) (γ t) :=
      ((contMDiffOn_primitive P).contMDiffAt
        (isOpen_compl_singleton.mem_nhds (hmem t))).mdifferentiableAt (by simp)
    have h := mfderiv_comp_apply t hp (hγ.mdifferentiableAt (by simp)) (1 : ℝ)
    rw [mfderiv_eq_fderiv] at h
    rw [← fderiv_apply_one_eq_deriv]
    exact h.symm
  unfold pathIntegral
  simp only [hd]
  rw [intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (hsm.differentiable (by simp)).differentiableAt)
      ((hsm.continuous_deriv (by simp)).intervalIntegrable _ _)]
  simp [show γ 1 = γ 0 by simpa using hper 0]

/-- The coordinate `h ∘ z` at the pole. -/
def coordinate (h : OpenPartialHomeomorph ℂ ℂ) : OpenPartialHomeomorph surface.carrier ℂ :=
  zChart ≫ₕ h

/-- A coordinate `h ∘ z` with `h 0 = 0` vanishes at the pole. -/
theorem coordinate_origin {h : OpenPartialHomeomorph ℂ ℂ} (h0 : h 0 = 0) :
    coordinate h origin = 0 := by
  simp [coordinate, zChart_origin, h0]

/-- The pole lies in the domain of `h ∘ z` when `0` lies in that of `h`. -/
theorem origin_mem_coordinate {h : OpenPartialHomeomorph ℂ ℂ} (h0 : 0 ∈ h.source) :
    origin ∈ (coordinate h).source :=
  ⟨origin_mem, by simpa [zChart_origin] using h0⟩

/-- A holomorphic coordinate `h ∘ z` is differentiable on the sphere. -/
theorem mdifferentiableAt_coordinate {h : OpenPartialHomeomorph ℂ ℂ}
    (hh : DifferentiableOn ℂ h h.source) {y : surface.carrier} (hy : y ∈ (coordinate h).source) :
    MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (coordinate h) y :=
  ((hh.differentiableAt (h.open_source.mem_nhds hy.2)).restrictScalars ℝ).mdifferentiableAt.comp y
    ((contMDiffOn_zChart.contMDiffAt (zChart.open_source.mem_nhds hy.1)).mdifferentiableAt
      (by simp))

/-- A coordinate change `h` with `h ∘ z` a coordinate at the pole. -/
structure IsChange (h : OpenPartialHomeomorph ℂ ℂ) : Prop where
  zero_mem : 0 ∈ h.source
  map_zero : h 0 = 0
  differentiableOn : DifferentiableOn ℂ h h.source
  differentiableOn_symm : DifferentiableOn ℂ h.symm h.target

/-- The inverse of a change of coordinate is analytic at `0`. -/
theorem IsChange.analyticAt_symm {h : OpenPartialHomeomorph ℂ ℂ} (hh : IsChange h) :
    AnalyticAt ℂ h.symm 0 :=
  hh.differentiableOn_symm.analyticAt
    (h.open_target.mem_nhds (hh.map_zero ▸ h.map_source hh.zero_mem))

/-- The inverse of a change of coordinate fixes `0`. -/
theorem IsChange.symm_zero {h : OpenPartialHomeomorph ℂ ℂ} (hh : IsChange h) : h.symm 0 = 0 := by
  simpa [hh.map_zero] using h.left_inv hh.zero_mem

/-- A change of the coordinate `z` gives a holomorphic chart. -/
theorem IsChange.mem_maximalAtlas {h : OpenPartialHomeomorph ℂ ℂ} (hh : IsChange h) :
    coordinate h ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω surface.carrier := by
  have : IsManifold 𝓘(ℂ) ω surface.carrier := RoundSphere.isManifold
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · exact ((hh.differentiableOn.contDiffOn h.open_source).contMDiffOn.comp
      ((contMDiffOn_of_mem_maximalAtlas mem_zChart_maximalAtlas).mono inter_subset_left)
      fun y hy => hy.2)
  · exact ((contMDiffOn_symm_of_mem_maximalAtlas mem_zChart_maximalAtlas).comp
      ((hh.differentiableOn_symm.contDiffOn h.open_target).contMDiffOn.mono inter_subset_left)
      fun u hu => hu.2)

/-- A change of the coordinate `z` gives a holomorphic chart centred at the pole. -/
theorem IsChange.isChartAt {h : OpenPartialHomeomorph ℂ ℂ} (hh : IsChange h) :
    coordinate h ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω surface.carrier ∧ origin ∈ (coordinate h).source ∧
      coordinate h origin = 0 :=
  ⟨hh.mem_maximalAtlas, origin_mem_coordinate hh.zero_mem, coordinate_origin hh.map_zero⟩

/-- If `1 / (h z) ^ (m + 1) = P (1 / z) + R z` then the form `-d P (1 / z) / (m + 1)` is
holomorphic off the pole, has zero periods, and in the coordinate `h ∘ z` is the pole of order
`m + 2` plus the derivative of `R / (m + 1)`. -/
theorem exists_form {h : OpenPartialHomeomorph ℂ ℂ} (hh : IsChange h)
    (L : Submodule ℤ (singularCohomologyB ℤ surface.carrier ℤ 1)) {m : ℕ} {P R : ℂ[X]}
    (hPR : ∀ z ∈ h.source, z ≠ 0 → ((h z)⁻¹) ^ (m + 1) = P.eval z⁻¹ + R.eval z) :
    ∃ (η : CovectorField surface.carrier) (d : LaurentSeries ℂ),
      d.IsExpansionAtZero (deriv fun s => R.eval (h.symm s) / (m + 1)) ∧
      (∀ n : ℤ, n < 0 → d.coeff n = 0) ∧
      IsHolomorphicFormOn η {origin}ᶜ ∧ HasZeroPeriods surface η {origin}ᶜ L ∧
      (∀ n : ℤ, n < 0 → (HahnSeries.single (-((m : ℤ) + 2)) 1 + d).coeff n =
        if n = -((m : ℤ) + 2) then 1 else 0) ∧
      ∃ f : ℂ → ℂ,
        LaurentSeries.IsExpansionAtZero (HahnSeries.single (-((m : ℤ) + 2)) 1 + d) f ∧
        ∀ y ∈ (coordinate h).source \ {origin}, ∀ v : TangentSpace (𝓡 2) y,
          η y v = f (coordinate h y) * coordinateDifferential (coordinate h) y v := by
  set Q : ℂ[X] := Polynomial.C (-((m : ℂ) + 1)⁻¹) * P
  set H : ℂ → ℂ := fun s => R.eval (h.symm s) / (m + 1)
  have hHd : DifferentiableOn ℂ H h.target :=
    (R.differentiable.comp_differentiableOn hh.differentiableOn_symm).div_const _
  have h0t : (0 : ℂ) ∈ h.target := hh.map_zero ▸ h.map_source hh.zero_mem
  obtain ⟨d, hd, hd0⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt
    (hHd.analyticAt (h.open_target.mem_nhds h0t)).deriv
  refine ⟨form Q, d, hd, hd0, isHolomorphicFormOn_form Q, hasZeroPeriods_form Q L, fun n hn => ?_,
    fun s => s ^ (-((m : ℤ) + 2)) + deriv H s, ?_, fun y hy v => ?_⟩
  · rw [HahnSeries.coeff_add, hd0 n hn, add_zero, HahnSeries.coeff_single]
    simp
  · refine ((LaurentSeries.isExpansionAtZero_monomial _ 1).add_series hd).of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    simp [H]
  · obtain ⟨hys, hyo⟩ := hy
    have hyo' : y ≠ origin := hyo
    have hz0 : zChart y ≠ 0 := zChart_ne_zero hys.1 hyo'
    set s := coordinate h y with hs
    have hst : s ∈ h.target := h.map_source hys.2
    have hs0 : s ≠ 0 := fun e => hz0 <| h.injOn hys.2 hh.zero_mem (by
      simpa [hs, coordinate, hh.map_zero] using e)
    have hder : HasDerivAt (fun s => -((m : ℂ) + 1)⁻¹ * (s⁻¹) ^ (m + 1) + H s)
        (s ^ (-((m : ℤ) + 2)) + deriv H s) s := by
      refine HasDerivAt.add ?_ (hHd.differentiableAt (h.open_target.mem_nhds hst)).hasDerivAt
      have e := ((hasDerivAt_inv hs0).pow (m + 1)).const_mul (-((m : ℂ) + 1)⁻¹)
      refine e.congr_deriv ?_
      have hm : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
      rw [zpow_neg, show ((m : ℤ) + 2) = ((m + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      simp only [add_tsub_cancel_right, inv_pow, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    show form Q y v = (s ^ (-((m : ℤ) + 2)) + deriv H s) * _
    rw [← hder.deriv]
    refine mfderiv_of_eventuallyEq_comp (mdifferentiableAt_coordinate hh.differentiableOn hys)
      hder.differentiableAt ?_ v
    filter_upwards [((coordinate h).open_source.inter isOpen_compl_singleton).mem_nhds
      ⟨hys, hyo'⟩] with x hx
    have hxo : x ≠ origin := hx.2
    have he := hPR (zChart x) hx.1.2 (zChart_ne_zero hx.1.1 hxo)
    simp only [primitive, Q, eval_mul, eval_C, wChart_eq_inv hx.1.1 hxo, Function.comp_apply, H,
      coordinate, OpenPartialHomeomorph.trans_apply]
    rw [show h.symm (h (zChart x)) = zChart x from h.left_inv hx.1.2, he]
    ring

end FarTopology.ConformalBlocks.SphereDifferentials

end
