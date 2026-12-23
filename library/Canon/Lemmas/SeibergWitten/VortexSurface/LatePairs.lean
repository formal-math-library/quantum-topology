/-
The vortices along a holomorphic curve converge to those along its limit.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.DiracTerm
import Canon.Lemmas.SeibergWitten.VortexSurface.FormDerivative
import Canon.Lemmas.SeibergWitten.VortexSurface.LateZeros

/-!
# Pairs at late times

A pair near the vortices along a holomorphic curve does not move at late times. Then it is near the
vortices along the limit of the curve.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsEnd.isNear`: the pair is near the limit of the curve.
-/

open Filter Manifold FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set Topology
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- The radial part of the connection of a vortex is continuous. -/
private theorem continuous_slope_smul {κ : ℝ} {f : ℂ → ℝ} (hf : IsProfile κ f) (hκ : 0 < κ) {ρ : ℝ}
    (hρ : 0 < ρ) : Continuous fun q : ℍ[ℝ] => slope f (ρ * ‖q‖) • q := by
  obtain ⟨C, δ, hC⟩ := hf.exists_radialBounds hκ
  have h1 (q : ℍ[ℝ]) : |slope f (ρ * ‖q‖)| ≤ C :=
    (le_mul_of_one_le_left (abs_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))).trans
        (hC.mul_slope_le (ρ * ‖q‖) (by positivity))
  refine continuous_iff_continuousAt.2 fun q => ?_
  rcases eq_or_ne q 0 with rfl | hq
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (g := fun q => C * ‖q‖) (fun q => ?_) ?_)
    · dsimp only
      rw [smul_zero, sub_zero, norm_smul]
      exact mul_le_mul_of_nonneg_right (h1 q) (norm_nonneg q)
    · simpa using (continuous_norm.tendsto (0 : ℍ[ℝ])).const_mul C
  · have h2 : ContinuousAt (slope f) (ρ * ‖q‖) := (hasDerivAt_slope hf (by positivity)).continuousAt
    exact (ContinuousAt.comp (f := fun q : ℍ[ℝ] => ρ * ‖q‖) h2 (by fun_prop)).smul continuousAt_id

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d κ ρ : ℝ} {f : ℂ → ℝ} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The connection of the vortex in terms of the derivatives of the section. -/
private theorem IsCurveSetting.vortexForm_eq_add (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hf : IsProfile κ f) (hρ : 0 < ρ) (t : ℝ) (y : Y) : vortexForm he u v f ρ P σ t y =
      P t y + (2 * ρ ^ 2) • (imQ (v t y) * normalVector e σ t y (slope f (ρ * ‖σ t y‖) • σ t y) -
        slope f (ρ * ‖σ t y‖) • σ t y * imQ (direction he u y) *
          star (∑ k, star (unit k) * pathDeriv e σ t y (unit k) + diracTerm he u y (σ t y) -
            (1 / 2 : ℝ) • (star (P t y) * σ t y * imQ (direction he u y)))) := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have hσ := h.isNormalSection
  have h1 (k : Fin 4) := pathDeriv_profile hf hρ hn hn1 h.contMDiff h.dotProduct_self hσ.contMDiff
    hσ.imQ_mul t y (unit k)
  simp only [pathDeriv_norm_sq (hσ.contMDiff.mdifferentiableAt (x := (t, y)) (by simp))] at h1
  have h2 : pathDirac he u P σ t y = ∑ k, star (unit k) * pathDeriv e σ t y (unit k) +
      diracTerm he u y (σ t y) - (1 / 2 : ℝ) • (star (P t y) * σ t y * imQ (direction he u y)) := by
    rw [← pathDirac_eq_sum_add, pathDirac_eq_sub 0 P, Pi.zero_apply, Pi.zero_apply, sub_zero]
  rw [← h2]
  simp only [vortexForm, pathGradient, normalVector, h1, real_inner_smul_right, Fin.sum_univ_four,
    two_mul (_ * _), mul_add, mul_smul_comm, smul_mul_assoc]
  module

/-- The derivatives of a section at late times. -/
private theorem tendsto_pathDeriv [CompactSpace Y] {σ' : ℝ → Y → ℍ[ℝ]} {ς : ℝ} (hς : |ς| = 1)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (h : HasEnd e (σ' 0) fun t => σ (ς * t)) (h' : ∀ t, σ' t = σ' 0)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hσ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ' p.1 p.2) (s : ℝ)
    (y : Y) (w : ℍ[ℝ]) : Tendsto (fun t => pathDeriv e σ (ς * t) y w) atTop
      (𝓝 (pathDeriv e σ' s y w)) := by
  have h1 : ς * ς = 1 := by rw [← abs_mul_abs_self, hς, one_mul]
  have h2 := h.tendsto_pathDeriv_late (he := he) (l := atTop.map fun t => (ς * t, y)) hς
    (tendsto_map'_iff.2 (tendsto_id.congr fun t => by simp [← mul_assoc, h1]))
    (tendsto_map'_iff.2 tendsto_const_nhds) hσ (IsSmoothFunctionFamily.contMDiff hσ' 0)
    (b := fun _ => w) tendsto_const_nhds
  have h3 : pathDeriv e σ' s y w = pathDeriv e (fun _ => σ' 0) 0 y w := by
    rw [funext h']
    simp [pathDeriv]
  rw [h3]
  exact tendsto_map'_iff.1 h2

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Real functions as quaternions. -/
private theorem contMDiff_coe {μ : ℝ → Y → ℝ}
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => μ p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => (μ p.1 p.2 : ℍ[ℝ]) :=
  (algebraMapCLM ℝ ℍ[ℝ]).contDiff.contMDiff.comp hμ

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivatives of a logarithm. -/
private theorem pathDeriv_log {μ : ℝ → Y → ℝ}
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => μ p.1 p.2) {t : ℝ} {y : Y}
    (h0 : μ t y ≠ 0) (w : ℍ[ℝ]) : pathDeriv e (fun s z => Real.log (μ s z)) t y w =
      (μ t y)⁻¹ * (pathDeriv e (fun s z => (μ s z : ℍ[ℝ])) t y w).re := by
  have h1 := pathDeriv_comp (e := e) (g := algebraMapCLM ℝ ℍ[ℝ])
    (hμ.mdifferentiableAt (x := (t, y)) (by simp)) (algebraMapCLM ℝ ℍ[ℝ]).differentiableAt w
  rw [ContinuousLinearMap.fderiv] at h1
  change pathDeriv e (fun s z => (μ s z : ℍ[ℝ])) t y w = ((pathDeriv e μ t y w : ℝ) : ℍ[ℝ]) at h1
  rw [pathDeriv_comp (hμ.mdifferentiableAt (x := (t, y)) (by simp)) (Real.differentiableAt_log h0),
    h1, Quaternion.re_coe, fderiv_eq_smul_deriv, Real.deriv_log, smul_eq_mul, mul_comm]

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] {g : ℕ} {X X' : WideCurve Y g}
  {Z : StripSize g} {ς : ℝ}

/-- **Pairs at late times**: if a pair near the vortices along a curve does not move at late times,
then it is near the vortices along the limit of the curve. -/
theorem WideCurve.IsEnd.isNear (h : X.IsEnd he u Z ς X')
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hς : |ς| = 1)
    (hf : IsProfile κ f) (hκ : 0 < κ) (hρ : 0 < ρ) {δ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {A' φ' : Y → ℍ[ℝ]}
    (hA : X.IsNear he u κ f δ ρ A φ) (hA' : ∀ᶠ t in atTop, A (ς * t) = A' ∧ φ (ς * t) = φ') :
    X'.IsNear he u κ f δ ρ (fun _ => A') fun _ => φ' := by
  have hS := hX.isCurveSetting
  have hS' := h.isWide.isCurveSetting
  have hs := h.isStatic
  obtain ⟨T, hT1, hT2⟩ := hA'.exists
  refine ⟨?_, ?_, fun p hp => ?_⟩
  · rw [← hT1]
    exact (IsSmoothFunctionFamily.contMDiff hA.contMDiff_form _).comp contMDiff_snd
  · rw [← hT2]
    exact (IsSmoothFunctionFamily.contMDiff hA.contMDiff_spinor _).comp contMDiff_snd
  obtain ⟨s, y⟩ := p
  dsimp only
  have e1 : Tendsto (fun t => X.σ (ς * t) y) atTop (𝓝 (X'.σ s y)) := by
    rw [hs.section_eq s]
    exact h.hasEnd_section.tendsto y
  have e2 : Tendsto (fun t => X.P (ς * t) y) atTop (𝓝 (X'.P s y)) := by
    rw [h.connection_eq s]
    exact h.hasEnd_connection.tendsto y
  have e3 : Tendsto (fun t => imQ (X.v (ς * t) y)) atTop (𝓝 (imQ (X'.v s y))) := by
    rw [hs.field_eq s]
    exact h.hasEnd_field.tendsto y
  have e4 : Tendsto (fun t => X.B (ς * t) y) atTop (𝓝 (X'.B s y)) := by
    rw [h.spinor_eq s]
    exact h.hasEnd_spinor.tendsto y
  have e5 : Tendsto (fun t => X.μ (ς * t) y) atTop (𝓝 (X'.μ s y)) := by
    rw [h.strength_eq s]
    exact (Quaternion.continuous_re.tendsto _).comp (h.hasEnd_strength.tendsto y)
  have e6 := tendsto_pathDeriv hς he h.hasEnd_section hs.section_eq hS.isNormalSection.contMDiff
    hS'.isNormalSection.contMDiff s y
  have e7 : Tendsto (fun t => vortexForm he u X.v f ρ X.P X.σ (ς * t) y) atTop
      (𝓝 (vortexForm he u X'.v f ρ X'.P X'.σ s y)) := by
    have e7 : Tendsto (fun t => slope f (ρ * ‖X.σ (ς * t) y‖) • X.σ (ς * t) y) atTop
      (𝓝 (slope f (ρ * ‖X'.σ s y‖) • X'.σ s y)) :=
        ((continuous_slope_smul hf hκ hρ).tendsto _).comp e1
    simp only [hS.vortexForm_eq_add hf hρ, hS'.vortexForm_eq_add hf hρ]
    exact e2.add (((e3.mul (tendsto_finsetSum _ fun k _ =>
      ((e6 (unit k)).inner e7).smul_const _)).sub ((e7.mul_const _).mul
        (((tendsto_finsetSum _ fun k _ => (e6 (unit k)).const_mul _).add
          (((diracTerm he u y).continuous.tendsto _).comp e1)).sub
            (((e2.star.mul e1).mul_const _).const_smul _)).star)).const_smul _)
  have e8 : Tendsto (fun t => strengthForm e X.v X.μ (ς * t) y) atTop
      (𝓝 (strengthForm e X'.v X'.μ s y)) := by
    obtain ⟨m, hm, h1⟩ := hX.exists_le_strength
    obtain ⟨m', hm', h2⟩ := h.isWide.exists_le_strength
    have e8 := tendsto_pathDeriv hς he (σ := fun t y => (X.μ t y : ℍ[ℝ]))
      (σ' := fun t y => (X'.μ t y : ℍ[ℝ])) h.hasEnd_strength (fun t => by rw [h.strength_eq t])
      (contMDiff_coe hX.strength.contMDiff) (contMDiff_coe h.isWide.strength.contMDiff) s y
    refine e3.mul (tendsto_finsetSum _ fun k _ => Tendsto.smul_const ?_ _)
    rw [pathDeriv_log h.isWide.strength.contMDiff (hm'.trans_le (h2 s y)).ne']
    simp only [pathDeriv_log hX.strength.contMDiff (hm.trans_le (h1 _ y)).ne']
    exact (e5.inv₀ (hm'.trans_le (h2 s y)).ne').mul ((Quaternion.continuous_re.tendsto _).comp
      (e8 (unit k)))
  have e9 : Tendsto (fun t => √(X.μ (ς * t) y) • vortexSpinor κ f ρ X.σ X.B (ς * t) y) atTop
      (𝓝 (√(X'.μ s y) • vortexSpinor κ f ρ X'.σ X'.B s y)) := by
    obtain ⟨F, hF, hFc⟩ : ∃ F : ℍ[ℝ] → ℝ, (∀ q, F q = f (ρ * ‖q‖ : ℝ)) ∧ Continuous F :=
      ⟨_, fun _ => rfl, hf.contDiff.continuous.comp (Complex.continuous_ofReal.comp (by fun_prop))⟩
    have h2 : Continuous fun q : (ℍ[ℝ] × ℍ[ℝ]) × ℝ => √q.2 •
        ((ρ ^ 2 * √(2 * κ) * Real.exp (F q.1.1)) • q.1.1 +
          (√(κ / 2) * (1 - (ρ * ‖q.1.1‖ * Real.exp (F q.1.1)) ^ 2) * Real.exp (-F q.1.1)) •
            q.1.2) := by fun_prop
    simp only [hF] at h2
    exact (h2.tendsto ((X'.σ s y, X'.B s y), X'.μ s y)).comp ((e1.prodMk_nhds e4).prodMk_nhds e5)
  have h1 : ∀ᶠ t in atTop, (ς * t, y) ∈ X.Ω := h.eventually_mem y ((h.mem_iff s y).1 hp)
  constructor
  · refine le_of_tendsto ((tendsto_const_nhds (x := A' y)).sub (e7.add e8)).norm ?_
    filter_upwards [h1, hA'] with t h1 h2
    rw [← h2.1]
    exact (hA.norm_sub_le _ h1).1
  · refine le_of_tendsto ((tendsto_const_nhds (x := φ' y)).sub e9).norm ?_
    filter_upwards [h1, hA'] with t h1 h2
    rw [← h2.2]
    exact (hA.norm_sub_le _ h1).2

end SeibergWitten.VortexSurface
