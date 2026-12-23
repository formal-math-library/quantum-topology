/-
The moved modes on the curve of one framed leg.
-/
import Canon.Lemmas.TopologicalVertex.OneLeg.Curve
import Canon.Lemmas.TopologicalVertex.OneLeg.PoleBasis
import Canon.Lemmas.TopologicalRecursion.Local.ModesOfDifferential
import Canon.Lemmas.TopologicalRecursion.CoordinateTest

/-!
# The moved modes on the curve of one framed leg

On the framed curve `κ / dx` has the one pole at the ramification point, so the differentials of
the moved functionals have the expansions of the moved modes.  The one of index `d` is
`(1 - F)^2 (-D)^d dξ d`, hence its functional at the test function of the exponent `m` of `ζ` is
that constant times `m^(d+1)` times the disc factor.

## Main results

* `TopologicalVertex.OneLeg.hasModes_frame`: the expansions.
* `TopologicalVertex.OneLeg.movedTest_pointTest`: the differentials are those of the pole basis.
* `TopologicalVertex.OneLeg.movedTest_coordTest`: the functionals at the exponents of `ζ`.
-/

noncomputable section

namespace TopologicalVertex.OneLeg

open Filter Homfly.TorusKnot TopologicalRecursion TopologicalRecursion.Local
open scoped Topology

variable {F : ℂ} {σ ρ τ : ℂ → ℂ}
  (hτ : IsLocalFrame (framedDx F) framedDy σ (framedBranchPoint F) ρ τ (curveScale F))
  (hτ1 : deriv τ 0 = 1) (hF : F ≠ 0) (hF1 : F ≠ 1)

/-- The leading coefficient of the series is `1`. -/
theorem frameSeries_zero (F : ℂ) : frameSeries F 0 = 1 :=
  (isExpSeries_frameSeries F).zero

/-- Off the ramification point `b s ≠ 1`. -/
theorem mul_ne_one_of_ne {s : ℂ} (hs : s ≠ framedBranchPoint F) : (1 - F) * s ≠ 1 := fun h =>
  hs (by
    rw [framedBranchPoint_eq]
    exact eq_inv_of_mul_eq_one_right h)

include hτ hτ1 hF hF1

/-- **The differentials of the moved functionals have the expansions of the moved modes.** -/
theorem hasModes_frame : HasModes (frameSeries F) τ := by
  obtain ⟨hp0, hp1⟩ := point_ne hF hF1
  have hb : (1 - F) ≠ 0 := sub_ne_zero.2 hF1.symm
  refine hτ.hasModes (frameSeries_zero F)
    (α := -(curveScale F * ((1 - F)⁻¹ * (1 - (1 - F)⁻¹))) / (1 - F))
    (β := -(curveScale F * (1 - 2 * (1 - F)⁻¹)) / (1 - F))
    (γ := curveScale F / (1 - F)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds (framedBranchPoint_ne_zero (f := F) hF1)),
      mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds (framedBranchPoint_ne_one hF hF1))]
      with z (hz : z ≠ framedBranchPoint F) h0 h1
    have h2 : 1 - (1 - F) * z ≠ 0 := sub_ne_zero.2 (mul_ne_one_of_ne hz).symm
    have h3 : 1 - z ≠ 0 := sub_ne_zero.2 h1.symm
    have h4 : z - (1 - F)⁻¹ ≠ 0 := sub_ne_zero.2 (by rwa [← framedBranchPoint_eq])
    have h5 : 1 - (1 - F) * z = -((1 - F) * (z - (1 - F)⁻¹)) := by
      field_simp
      ring
    rw [framedDx_eq_div h0 h1, framedBranchPoint_eq, h5]
    have h6 : z = (1 - F)⁻¹ + (z - (1 - F)⁻¹) := by ring
    generalize (1 - F)⁻¹ = a, z - (1 - F)⁻¹ = x at h4 h6 ⊢
    subst h6
    field_simp
    ring
  · obtain ⟨h, hh, he, hc⟩ := exists_regularPart hτ hτ1 hF hF1
    set N := fun ζ => deriv τ 0 * deriv τ ζ / dslope τ 0 ζ ^ 2 with hN
    have hne : dslope τ 0 0 ≠ 0 := by simp [dslope_same, hτ1]
    have hNa : AnalyticAt ℂ N 0 :=
      (analyticAt_const.fun_mul hτ.analyticAt_inv.deriv).fun_div
        ((analyticAt_dslope_self hτ.analyticAt_inv).fun_pow 2) (pow_ne_zero 2 hne)
    have hid : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id
    have hexp : N =ᶠ[𝓝 0] fun ζ => 1 + ζ * (ζ * h ζ) := by
      have h' : N =ᶠ[𝓝[≠] 0] fun ζ => 1 + ζ * (ζ * h ζ) := by
        filter_upwards [he, self_mem_nhdsWithin, hτ.tendsto_inv_ne self_mem_nhdsWithin]
          with ζ h1 (hζ : ζ ≠ 0) (hζa : τ ζ ≠ framedBranchPoint F)
        rw [framedBranchPoint_eq] at hζa
        have := sub_ne_zero.2 hζa
        simp only [hN, dslope_of_ne _ hζ, slope_def_field, hτ.inv_zero, framedBranchPoint_eq,
          sub_zero]
        field_simp at h1 ⊢
        linear_combination h1
      filter_upwards [eventually_nhdsWithin_iff.1 h'] with ζ h1
      rcases eq_or_ne ζ 0 with rfl | hζ
      · simp [hN, hτ1]
      · exact h1 hζ
    have hT := taylorSeries_congr hexp
    rw [taylorSeries_add analyticAt_const (hid.fun_mul (hid.fun_mul hh)),
      taylorSeries_mul hid (hid.fun_mul hh), taylorSeries_mul hid hh, taylorSeries_id,
      taylorSeries_const, map_one, ← mul_assoc, ← pow_two] at hT
    intro m
    rw [taylorCoeff_zero_eq, hT, map_add, PowerSeries.coeff_one]
    rcases m with _ | k
    · simp [frameSeries_zero, modeNum_zero]
    · rw [show 2 * (k + 1) = 2 * k + 2 by ring, if_neg (by omega), zero_add,
        PowerSeries.coeff_X_pow_mul, ← taylorCoeff_zero_eq, hc,
        show -((k + 1 : ℕ) : ℤ) = -1 - (k : ℤ) by push_cast; ring]

/-- **The differential of the moved functional `d`** is that of the pole basis. -/
theorem movedTest_pointTest (d : ℕ) {p : ℂ} (hp : p ≠ framedBranchPoint F) :
    movedTest (frameSeries F) τ d (pointTest p) =
      (1 - F) ^ 2 * (-curveScale F) ^ d * deriv (poleFun F d) p := by
  have hb : (1 - F) ≠ 0 := sub_ne_zero.2 hF1.symm
  have hm := hasModes_frame hτ hτ1 hF hF1
  induction d generalizing p with
  | zero =>
    have hp' := mul_ne_one_of_ne hp
    have h1 : 1 - (1 - F) * p ≠ 0 := sub_ne_zero.2 hp'.symm
    have h2 : p - (1 - F)⁻¹ ≠ 0 := sub_ne_zero.2 (by rwa [← framedBranchPoint_eq])
    rw [hτ.movedTest_zero_pointTest (frameSeries_zero F) hp, hτ1, framedBranchPoint_eq,
      (hasDerivAt_poleFun 0 hp').deriv]
    simp only [poleNumer, Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    field_simp at h2 ⊢
    push_cast
    ring
  | succ d ih =>
    set a := framedBranchPoint F with ha
    set D := curveScale F with hD
    set c := (1 - F) ^ 2 * (-D) ^ d with hc
    set w := fun s => (1 - F) ^ 2 * (-D) ^ (d + 1) * deriv (poleFun F (d + 1)) s with hw
    set G := fun ζ => c * D * poleFun F (d + 1) (τ ζ) with hG
    set η := pull τ fun s => movedTest (frameSeries F) τ d (pointTest s) with hη
    have hG' : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ),
        HasDerivAt G (-pull τ w ζ) ζ ∧ G ζ = η ζ / ζ := by
      filter_upwards [hτ.tendsto_inv_ne self_mem_nhdsWithin, self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds hτ.analyticAt_inv.eventually_analyticAt,
        mem_nhdsWithin_of_mem_nhds hτ.coord_inv,
        mem_nhdsWithin_of_mem_nhds (hτ.tendsto_inv.eventually hτ.dx_eq),
        mem_nhdsWithin_of_mem_nhds hτ.eventually_deriv_mul,
        mem_nhdsWithin_of_mem_nhds (hτ.tendsto_inv.eventually
          (eventually_ne_nhds (framedBranchPoint_ne_zero (f := F) hF1))),
        mem_nhdsWithin_of_mem_nhds (hτ.tendsto_inv.eventually
          (eventually_ne_nhds (framedBranchPoint_ne_one hF hF1)))]
        with ζ (hζa : τ ζ ≠ a) (hζ : ζ ≠ 0) hd h5 h6 h7 hn0 hn1
      have hb' := mul_ne_one_of_ne hζa
      refine ⟨((((analyticAt_poleFun (d + 1) hb').differentiableAt.hasDerivAt.comp ζ
        hd.differentiableAt.hasDerivAt).const_mul (c * D))).congr_deriv ?_, ?_⟩
      · simp only [pull, hw, hc, pow_succ]
        ring
      · have h1 : 1 - τ ζ ≠ 0 := sub_ne_zero.2 hn1.symm
        have h2 : 1 - (1 - F) * τ ζ ≠ 0 := sub_ne_zero.2 hb'.symm
        rw [framedDx_eq_div hn0 hn1, h5] at h6
        simp only [hG, hη, pull, ih hζa, ← opD_poleFun d hn1 hb', opD, kern_zero_eq hn1]
        field_simp at h6 ⊢
        linear_combination -(c * D * ζ * (1 - τ ζ) * τ ζ * deriv (poleFun F d) (τ ζ)) * h7 -
          (c * deriv τ ζ * deriv (poleFun F d) (τ ζ)) * h6
    have hpull : (fun ζ => -deriv G ζ) =ᶠ[𝓝[≠] 0] pull τ w := by
      filter_upwards [hG'] with ζ h1
      rw [h1.1.deriv, neg_neg]
    have hx : IsExpanded 0 (pull τ w) (modePoly (frameSeries F) (d + 2) ((d : ℤ) + 1)) :=
      ((show IsExpanded (0 + 2) η (modePoly (frameSeries F) (d + 2) d) from
        ⟨hm.even d 2 (d + 2) (by omega), hm.odd d⟩).deriv_div
          (fun ζ hζ => hasDerivAt_modePoly_div _ _ d hζ)
          (hG'.mono fun ζ h => ⟨h.1.differentiableAt, h.2⟩)).congr hpull
    have hwan : ∀ s ∉ ({a} : Finset ℂ), AnalyticAt ℂ w s := fun s hs =>
      analyticAt_const.fun_mul
        (analyticAt_poleFun (d + 1) (mul_ne_one_of_ne (by simpa using hs))).deriv
    have hwm : MeromorphicAt w a :=
      (MeromorphicAt.const _ a).fun_mul (meromorphicAt_poleFun F (d + 1) a).deriv
    have hw0 : Tendsto w (cocompact ℂ) (𝓝 0) := by
      simpa [hw] using (tendsto_deriv_poleFun hF1 (d + 1)).const_mul ((1 - F) ^ 2 * (-D) ^ (d + 1))
    have h := eq_sum_residue_div_sub hwan (fun b hb => by rwa [Finset.mem_singleton.1 hb]) hw0
      (p := p) (by simpa using hp)
    rw [Finset.sum_singleton, show (fun z => w z / (p - z)) = fun z => pointTest p z * w z
      from funext fun z => by rw [pointTest, div_eq_inv_mul]] at h
    refine (h.trans (hτ.residue_mul_of_mode (analyticAt_pointTest hp) hwm hx.2 ?_)).symm
    simpa using hx.1

/-- **The moved functional at an exponent of `ζ`.** -/
theorem movedTest_coordTest (d m : ℕ) (hm0 : 0 < m) :
    movedTest (frameSeries F) τ d (coordTest (zetaCoord F 0) m) =
      (1 - F) ^ 2 * (-curveScale F) ^ d * ((m : ℂ) ^ (d + 1) * discCoeff F m) := by
  classical
  set a := framedBranchPoint F with ha
  set u := fun s => (1 - F) ^ 2 * (-curveScale F) ^ d * deriv (poleFun F d) s with hu
  set e := coordTest (zetaCoord F 0) m with he
  have ha0 : a ≠ 0 := framedBranchPoint_ne_zero hF1
  have hρ := analyticAt_zetaCoord F 0
  have hfm : MeromorphicAt (fun s => (zetaCoord F 0 s ^ m)⁻¹) 0 :=
    (hρ.fun_pow m).meromorphicAt.fun_inv
  have hea : AnalyticAt ℂ e a := analyticAt_coordTest hρ m ha0
  have hum : ∀ s, MeromorphicAt u s := fun s =>
    (MeromorphicAt.const _ s).fun_mul (meromorphicAt_poleFun F d s).deriv
  have huan : ∀ s, s ≠ a → AnalyticAt ℂ u s := fun s hs =>
    analyticAt_const.fun_mul (analyticAt_poleFun d (mul_ne_one_of_ne hs)).deriv
  have hmt : ∀ᶠ z in 𝓝[≠] a, e z * movedTest (frameSeries F) τ d (pointTest z) = e z * u z := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ a)
    rw [movedTest_pointTest hτ hτ1 hF hF1 d hz]
  have hmer : MeromorphicAt (fun z => movedTest (frameSeries F) τ d (pointTest z)) a :=
    (hum a).congr (by
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ a)
      rw [movedTest_pointTest hτ hτ1 hF hF1 d hz])
  rw [← hτ.residue_mul_movedTest (hasModes_frame hτ hτ1 hF hF1) d hea hmer, residue_congr hmt]
  have hcoord : coordCoeff (zetaCoord F 0) u m = residue (fun z => e z * u z) a := by
    obtain ⟨h, hh, hhe⟩ := exists_eq_principalPart_add hfm
    have hP0 : MeromorphicAt (principalPart (fun s => (zetaCoord F 0 s ^ m)⁻¹) 0) 0 := by
      obtain ⟨N, hN⟩ := exists_residue_mul_pow_eq_zero hfm
      rw [funext (principalPart_eq_sum hN)]
      exact MeromorphicAt.fun_sum fun _ _ => (MeromorphicAt.const _ _).div (by fun_prop)
    have hsum := sum_residue_eq_zero
      (f := fun z => principalPart (fun s => (zetaCoord F 0 s ^ m)⁻¹) 0 z * u z) (S := {0, a})
      (fun s hs => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        exact (analyticAt_principalPart hfm hs.1).fun_mul (huan s hs.2))
      (fun s hs => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact hP0.fun_mul (hum 0)
        · exact (analyticAt_principalPart hfm ha0).meromorphicAt.fun_mul (hum _))
      (by
        obtain ⟨N, hN⟩ := exists_residue_mul_pow_eq_zero hfm
        have h1 : Tendsto (fun z => z * principalPart (fun s => (zetaCoord F 0 s ^ m)⁻¹) 0 z)
            (cocompact ℂ) (𝓝 (∑ k ∈ Finset.range N,
              residue (fun s => (zetaCoord F 0 s ^ m)⁻¹ * (s - 0) ^ k) 0 * 0 ^ k)) := by
          have h2 : Tendsto (fun p : ℂ => p⁻¹) (cocompact ℂ) (𝓝 0) := by
            rw [← Metric.cobounded_eq_cocompact]
            exact tendsto_inv₀_cobounded
          refine (tendsto_finsetSum (Finset.range N) fun k _ => (h2.pow k).const_mul _).congr' ?_
          filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact]
            with z (hz : z ≠ 0)
          rw [principalPart_eq_sum hN, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sub_zero, pow_succ, inv_pow]
          field_simp
        have h3 : Tendsto u (cocompact ℂ) (𝓝 0) := by
          simpa [hu] using (tendsto_deriv_poleFun hF1 d).const_mul
            ((1 - F) ^ 2 * (-curveScale F) ^ d)
        simpa [mul_assoc] using h1.mul h3)
    rw [Finset.sum_pair ha0.symm] at hsum
    have h0 : residue (fun z => principalPart (fun s => (zetaCoord F 0 s ^ m)⁻¹) 0 z * u z) 0 =
        coordCoeff (zetaCoord F 0) u m := by
      have hu0 := huan 0 ha0.symm
      have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), u z / zetaCoord F 0 z ^ m =
          principalPart (fun s => (zetaCoord F 0 s ^ m)⁻¹) 0 z * u z + h z * u z := by
        filter_upwards [hhe] with z hz
        rw [← add_mul, ← hz, div_eq_inv_mul]
      rw [coordCoeff, residue_congr hev,
        residue_add (hP0.fun_mul (hum 0)) (hh.fun_mul hu0).meromorphicAt,
        residue_eq_zero_of_analyticAt (hh.fun_mul hu0), add_zero]
    have h1 : residue (fun z => e z * u z) a =
        -residue (fun z => principalPart (fun s => (zetaCoord F 0 s ^ m)⁻¹) 0 z * u z) a := by
      rw [show (fun z => e z * u z) = fun z => (-1) *
          (principalPart (fun s => (zetaCoord F 0 s ^ m)⁻¹) 0 z * u z) from
        funext fun z => by rw [he, coordTest]; ring,
        residue_const_mul ((analyticAt_principalPart hfm ha0).meromorphicAt.fun_mul (hum a))]
      ring
    rw [h1, ← h0]
    linear_combination hsum
  rw [← hcoord, coordCoeff_zetaCoord, hu,
    zetaCoeff_const_mul (meromorphicAt_poleFun F d 0).deriv, zetaCoeff_deriv_poleFun,
    if_pos (by exact_mod_cast hm0), Int.toNat_natCast, Int.cast_natCast]

end TopologicalVertex.OneLeg
