/-
Values of functions along a holomorphic curve that comes to rest.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartFactor
import Canon.Lemmas.SeibergWitten.VortexSurface.LateZeros

/-!
# Values along a curve that comes to rest

In the coordinates of a part of a holomorphic curve, functions on the plane are normal fields, and
the linearised equation takes its values in the conormal spinors. If the part of the curve comes to
rest, then the fields and the values of functions have limits.

## Main definitions

* `SeibergWitten.VortexSurface.restingValue`: the limits of the values.
* `SeibergWitten.VortexSurface.restingFactor`: the limits of the coefficient of the derivative in
  the time.

## Main result

* `SeibergWitten.VortexSurface.IsSurfaceChart.tendsto_value`: **fields and values have limits**.
-/

open Complex Filter Function Manifold Set SeibergWitten.VortexPosition Topology
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The factor of the values of functions at a surface at rest: `v` is the field, and `Θ` consists
of the tangent vectors and the frame of the normal planes. The time is `c` times the second
coordinate of the surface. -/
def restingLead (c : ℝ) (v : ℍ[ℝ]) (Θ : ℂ × ℂ →L[ℝ] ℍ[ℝ]) : ℂ :=
  let h := Θ (1, 0)
  1 + (⟪v * h - ((v * h).re / c) • Θ (I, 0), h⟫ / ‖h‖ ^ 2 : ℝ) * I

/-- The coefficient of the derivative in the time at a surface at rest. -/
def restingFactor (c : ℝ) (v : ℍ[ℝ]) (Θ : ℂ × ℂ →L[ℝ] ℍ[ℝ]) : ℂ :=
  ((v * Θ (1, 0)).re / c : ℝ) / restingLead c v Θ

/-- The values of functions at a surface at rest. The derivative of the section is `D`. -/
def restingValue (c : ℝ) (v : ℍ[ℝ]) (D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (Θ : ℂ × ℂ →L[ℝ] ℍ[ℝ]) : ℂ →L[ℝ] ℍ[ℝ] :=
  (ContinuousLinearMap.mul ℝ ℍ[ℝ] (-((Θ (1, 0))⁻¹ * v))).comp (D.comp ((Θ.comp (.inr ℝ ℂ ℂ)).comp
    (ContinuousLinearMap.mul ℝ ℂ (restingLead c v Θ))))

/-- The values at a section that is turned. -/
theorem restingValue_mul (c : ℝ) (v w : ℍ[ℝ]) (D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (Θ : ℂ × ℂ →L[ℝ] ℍ[ℝ]) (b : ℂ) :
    restingValue c v (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip w).comp D) Θ b =
      restingValue c v D Θ b * w :=
  (mul_assoc _ _ _).symm

private theorem continuousAt_restingValue (c : ℝ)
    {p : ℍ[ℝ] × (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) × (ℂ × ℂ →L[ℝ] ℍ[ℝ])} (hp : p.2.2 (1, 0) ≠ 0) :
    ContinuousAt (fun p : ℍ[ℝ] × (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) × (ℂ × ℂ →L[ℝ] ℍ[ℝ]) =>
      (restingValue c p.1 p.2.1 p.2.2, restingFactor c p.1 p.2.2)) p := by
  have h1 (a : ℂ × ℂ) : ContinuousAt (fun p : ℍ[ℝ] × (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) × (ℂ × ℂ →L[ℝ] ℍ[ℝ]) =>
      p.2.2 a) p := by fun_prop
  have h2 := continuousAt_fst.mul (h1 (1, 0))
  have h3 := (Quaternion.continuous_re.continuousAt.comp h2).div_const c
  have h4 := ((h2.sub (h3.smul (h1 (I, 0)))).inner (h1 (1, 0))).div ((h1 (1, 0)).norm.pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hp))
  have h5 : ContinuousAt (fun p : ℍ[ℝ] × (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) × (ℂ × ℂ →L[ℝ] ℍ[ℝ]) =>
      restingLead c p.1 p.2.2) p :=
    continuousAt_const.add ((continuous_ofReal.continuousAt.comp h4).mul continuousAt_const)
  refine ContinuousAt.prodMk ?_ ((continuous_ofReal.continuousAt.comp h3).div h5 fun h6 => ?_)
  · exact ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).continuous.continuousAt.comp
      (((h1 (1, 0)).inv₀ hp).mul continuousAt_fst).neg).clm_comp (continuousAt_snd.fst.clm_comp
        ((continuousAt_snd.snd.clm_comp continuousAt_const).clm_comp
          ((ContinuousLinearMap.mul ℝ ℂ).continuous.continuousAt.comp h5)))
  · have h7 := congrArg re h6
    rw [restingLead, add_re, re_ofReal_mul, I_re, mul_zero, add_zero, one_re, zero_re] at h7
    exact one_ne_zero h7

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {ρ P B : ℝ → Y → ℍ[ℝ]} {r K c : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {U : Set ℂ} {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' C : ℂ → ℂ →L[ℝ] ℂ}

private theorem IsSurfaceChart.value_eq (hF : IsSurfaceChart he v K U F E A A' C)
    (hS : IsCurveSetting he u v Ω ρ P B r foot R)
    (h0 : ∀ z ∈ U, F z ∈ interior Ω ∧ ρ (F z).1 (F z).2 = 0) {z n n' : ℂ} (hz : z ∈ U)
    (hn : ‖n - 1‖ ≤ 1 / 8) (hA : ∀ b, A z b = n * (I * b)) (hA' : ∀ b, A' z b = -(n * (n' * b)))
    (hc : 0 < c) (hFc : ∀ᶠ w in 𝓝 z, (F w).1 = c * w.im) {k : ℂ →L[ℝ] ℍ[ℝ]}
    (hk : ∀ (b : ℂ) (h : ℍ[ℝ]),
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) h →
        h * k b = -(imQ (v (F z).1 (F z).2) * derivMap e ρ (F z) (E z (n * b)))) :
    restingValue c (imQ (v (F z).1 (F z).2)) (derivMap e ρ (F z)) (surfaceMap he F E z) = k ∧
      restingFactor c (imQ (v (F z).1 (F z).2)) (surfaceMap he F E z) = n' := by
  set h := surfaceMap he F E z (1, 0) with hh
  set h' := surfaceMap he F E z (I, 0) with hh'
  have h1 := hF.mfderiv_eq hz 1
  obtain ⟨h3, h4, h5⟩ := hF.imQ_mul_eq_add hS h0 hz hn hA hA' h1 (hF.mfderiv_eq hz I)
  have hFd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z := by
    obtain ⟨N, G, J, hG, hzN, hN⟩ := hF.exists_isComplexChart z hz
    have hGd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0) :=
      (hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hzN)).mdifferentiableAt (by simp)
    have hev : ∀ᶠ x in 𝓝 z, (x, (0 : ℂ)) ∈ N :=
      (Continuous.prodMk_left (0 : ℂ)).continuousAt.eventually (hG.isOpen.mem_nhds hzN)
    have h2 := (hGd.hasMFDerivAt.comp z (f := fun x : ℂ => (x, (0 : ℂ)))
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℂ) z)).hasMFDerivAt).congr_of_eventuallyEq
        (f₁ := F) (hev.mono fun x hx => (hN x hx).2.1.symm)
    exact h2.mdifferentiableAt
  have h6 (a : ℂ) : (surfaceMap he F E z (a, 0)).re = c * a.im := by
    have h7 := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (F z)).comp z hFd.hasMFDerivAt
    have h8 := ((c • imCLM).hasFDerivAt (x := z)).hasMFDerivAt.congr_of_eventuallyEq
      (f₁ := fun w => (F w).1) hFc
    exact (congrArg Prod.fst (hF.mfderiv_eq hz a)).symm.trans
      ((DFunLike.congr_fun h7.mfderiv a).symm.trans (DFunLike.congr_fun h8.mfderiv a))
  have h7 : h ≠ 0 := (hF.linearIndependent_surfaceMap hz).ne_zero 0
  have h8 : (imQ (v (F z).1 (F z).2) * h).re / c = (n * n').re := by
    have h8 : (imQ (v (F z).1 (F z).2) * h).re = n.im * h.re + (n * n').re * h'.re := by
      rw [h5]
      simp [hh, hh']
    rw [h8, h6 1, h6 I, one_im, I_im, mul_zero, mul_zero, zero_add, mul_one,
      mul_div_cancel_right₀ _ hc.ne']
  have h9 : imQ (v (F z).1 (F z).2) * h - (n * n').re • h' = n.im • h := by
    rw [h5, add_sub_cancel_right]
  have h10 : restingLead c (imQ (v (F z).1 (F z).2)) (surfaceMap he F E z) = n := by
    simp only [restingLead, ← hh, ← hh', h8, h9]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _
      (pow_ne_zero 2 (norm_ne_zero_iff.2 h7))]
    exact Complex.ext (by simp [h3]) (by simp)
  refine ⟨ContinuousLinearMap.ext fun b => ?_, ?_⟩
  · have h11 : surfaceMap he F E z (0, n * b) = E z (n * b) := by
      simp [surfaceMap, ← Prod.zero_eq_mk]
    refine Eq.trans ?_ (inv_mul_eq_iff_eq_mul₀ h7 |>.2 (hk b h h1).symm)
    simp [restingValue, h10, h11, ← hh, mul_assoc]
  · have h11 : n ≠ 0 := fun h11 => by simp [h11] at h3
    rw [restingFactor, h10, ← hh, h8, div_eq_iff h11, mul_comm n']
    exact Complex.ext rfl h4.symm

/-- **The fields and the values of functions at a surface that comes to rest** at the end `ς` of the
time have limits. -/
theorem IsSurfaceChart.tendsto_value
    (hF : IsSurfaceChart he v K U F E A A' C) (hS : IsCurveSetting he u v Ω ρ P B r foot R)
    (hc : 0 < c) {n n' : ℂ → ℂ} {k : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    (hU : ∀ z ∈ U, (F z ∈ interior Ω ∧ ρ (F z).1 (F z).2 = 0) ∧ (F z).1 = c * z.im ∧
      ‖n z - 1‖ ≤ 1 / 8 ∧ (∀ b, A z b = n z * (I * b) ∧ A' z b = -(n z * (n' z * b))) ∧
      ∀ (b : ℂ) (h : ℍ[ℝ]),
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) h →
          h * k z b = -(imQ (v (F z).1 (F z).2) * derivMap e ρ (F z) (E z (n z * b))))
    {ς : ℝ} (hς : |ς| = 1) {s w : Y → ℍ[ℝ]} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (hρ : HasEnd e s fun t => ρ (ς * t)) (hw : Continuous w)
    (hv : HasEnd e w fun t y => imQ (v (ς * t) y)) {l : Filter ℂ} [l.NeBot]
    (hl : Tendsto (fun z => ς * z.im) l atTop) (hlU : ∀ᶠ z in l, z ∈ U) {y : Y}
    {Θ : ℂ × ℂ →L[ℝ] ℍ[ℝ]} (hy : Tendsto (fun z => (F z).2) l (𝓝 y))
    (hΘ : Tendsto (surfaceMap he F E) l (𝓝 Θ)) :
    let D : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := derivMap e (fun _ => s) (0, y)
    Tendsto (fun z => (derivMap e ρ (F z)).comp (E z)) l (𝓝 (D.comp (Θ.comp (.inr ℝ ℂ ℂ)))) ∧
      Tendsto k l (𝓝 (restingValue c (w y) D Θ)) ∧ Tendsto n' l (𝓝 (restingFactor c (w y) Θ)) := by
  intro D
  have h1 : Tendsto (fun p : ℝ × Y => ς * p.1) (map F l) atTop := by
    rw [tendsto_map'_iff]
    refine (hl.const_mul_atTop hc).congr' ?_
    filter_upwards [hlU] with z hz
    rw [comp_apply, (hU z hz).2.1, mul_left_comm]
  have h2 : Tendsto (Prod.snd : ℝ × Y → Y) (map F l) (𝓝 y) := tendsto_map'_iff.2 hy
  have h3 : Tendsto (fun z => derivMap e ρ (F z)) l (𝓝 D) :=
    tendsto_finsetSum _ fun k _ => (((ContinuousLinearMap.smulRightL ℝ ℍ[ℝ] ℍ[ℝ])
      (innerSL ℝ (unit k))).continuous.tendsto _).comp (tendsto_map'_iff.1
        (HasEnd.tendsto_pathDeriv_late (he := he) (σ := ρ) hρ hς h1 h2
          hS.isNormalSection.contMDiff hs tendsto_const_nhds))
  have h4 : Tendsto (fun z => imQ (v (F z).1 (F z).2)) l (𝓝 (w y)) :=
    tendsto_map'_iff.1 (HasEnd.tendsto_late (σ := fun t y => imQ (v t y)) hv hς h1 h2 hw)
  have h5 : Θ (1, 0) ≠ 0 := fun h0 => by
    have h6 : Tendsto (fun z => K * ‖surfaceMap he F E z (1, 0)‖) l (𝓝 (K * ‖Θ (1, 0)‖)) :=
      (((continuous_eval_const ((1 : ℂ), (0 : ℂ))).tendsto Θ).comp hΘ).norm.const_mul K
    have h7 := ge_of_tendsto h6 (b := 1) (hlU.mono fun z hz => by
      have h7 := (hF.norm_le z hz 1 0 _ (hF.mfderiv_eq hz 1)).1
      rwa [map_zero, add_zero, Prod.norm_mk, norm_zero, norm_one, max_eq_left zero_le_one] at h7)
    rw [h0, norm_zero, mul_zero] at h7
    linarith
  refine ⟨?_, ?_⟩
  · refine (((continuous_fst.clm_comp continuous_snd).tendsto _).comp (h3.prodMk_nhds
      ((((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) ℍ[ℝ]).flip (.inr ℝ ℂ ℂ)).continuous.tendsto
        Θ).comp hΘ))).congr fun z => congrArg (derivMap e ρ (F z)).comp
          (ContinuousLinearMap.ext fun b => ?_)
    simp [surfaceMap]
  · have h6 := ((continuousAt_restingValue c (p := (w y, D, Θ)) h5).tendsto.comp
      (h4.prodMk_nhds (h3.prodMk_nhds hΘ))).congr' (f₂ := fun z => (k z, n' z)) (by
        filter_upwards [hlU] with z hz
        obtain ⟨-, -, h7, h8, h9⟩ := hU z hz
        exact Prod.ext_iff.2 (hF.value_eq hS (fun z hz => (hU z hz).1) hz h7 (fun b => (h8 b).1)
          (fun b => (h8 b).2) hc ((hF.isOpen.eventually_mem hz).mono fun z hz => (hU z hz).2.1) h9))
    exact ⟨(continuous_fst.tendsto _).comp h6, (continuous_snd.tendsto _).comp h6⟩

end SeibergWitten.VortexSurface
