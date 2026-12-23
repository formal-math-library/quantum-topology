/-
The zero modes along a holomorphic curve are smooth.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Conormal
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexEquations

/-!
# Zero modes are smooth

The variations of a vortex along the zeros of a section are smooth, and they vanish where the normal
field or the conormal spinor does.

## Main results

* `SeibergWitten.VortexSurface.isTestField_mode`: the modes of the first type.
* `SeibergWitten.VortexSurface.isTestField_comode`: the modes of the second type.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Smooth functions that vanish where a test field does. -/
theorem IsTestField.of_eq_zero {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {W W' : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] {Ω : Set (ℝ × Y)}
    {f : ℝ → Y → W} {g : ℝ → Y → W'} (hf : IsTestField Ω f)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W') ∞ fun p : ℝ × Y => g p.1 p.2)
    (h : ∀ t y, f t y = 0 → g t y = 0) : IsTestField Ω g := by
  have h1 : Function.support (fun p : ℝ × Y => g p.1 p.2) ⊆
      Function.support fun p : ℝ × Y => f p.1 p.2 := fun p hp h0 => hp (h p.1 p.2 h0)
  exact ⟨hg, hf.2.1.mono h1, (closure_mono h1).trans hf.2.2⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ ρ : ℝ} {g : ℂ → ℝ}
  {Ω : Set (ℝ × Y)} {σ q w : ℝ → Y → ℍ[ℝ]}

/-- Modes of the second type are linear in the spinor. -/
theorem comode_sub_smul (w' : ℝ → Y → ℍ[ℝ]) (s t : ℝ) (y : Y) :
    comode he u κ g ρ σ (fun t y => w t y - s • w' t y) t y =
      comode he u κ g ρ σ w t y - s • comode he u κ g ρ σ w' t y := by
  have h1 (a b : ℍ[ℝ]) : (a - s • b).im = a.im - s • b.im := by ext <;> simp
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp only [comode, modeValue, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_smul_comm,
      smul_mul_assoc, ← Finset.smul_sum, h1, WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.smul_fst,
      Prod.fst_sub, smul_sub]
    simp only [smul_smul]
    ring_nf
  · simp only [comode, modeValue, WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.smul_snd, Prod.snd_sub,
      smul_sub]
    simp only [smul_smul]
    ring_nf

/-- Differences of modes of the second type. -/
theorem comode_sub (w' : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) :
    comode he u κ g ρ σ (fun t y => w t y - w' t y) t y =
      comode he u κ g ρ σ w t y - comode he u κ g ρ σ w' t y := by
  simpa only [one_smul] using comode_sub_smul (he := he) (w := w) w' 1 t y

variable (hg : IsProfile κ g) (hρ : 0 < ρ)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))

include hg hρ hn hn1 hv hv1 hσ hσv

/-- The variations of a vortex along a curve are smooth. -/
theorem contMDiff_modeValue
    (hq : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => q p.1 p.2)
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => w p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      fun p : ℝ × Y => modeValue κ g ρ ‖σ p.1 p.2‖ (q p.1 p.2) (w p.1 p.2) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × Y => Real.exp (g (ρ * ‖σ p.1 p.2‖ : ℝ)) :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_profile hg hn hn1 hv hv1 hσ hσv)
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => ‖σ p.1 p.2‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp_contMDiff hσ
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × Y => ⟪σ p.1 p.2, slope g (ρ * ‖σ p.1 p.2‖) • σ p.1 p.2⟫ :=
    isSmoothFunctionFamily_bilin (f := σ) (g := fun t y => slope g (ρ * ‖σ t y‖) • σ t y)
      (innerSL ℝ) hσ (contMDiff_slope_smul hg hρ hn hn1 hv hv1 hσ hσv)
  have h4 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℍ[ℝ] × ℍ[ℝ] => ρ • WithLp.toLp 2
      (-(√(κ / 2) * (1 - ρ ^ 2 * x.2.1 * x.1 ^ 2)) • x.2.2.2.1,
        (x.1 * (1 + ρ ^ 2 * x.2.2.1)) • x.2.2.2.2) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp (by fun_prop)).const_smul ρ
  refine (h4.comp_contMDiff (h1.prodMk_space (h2.prodMk_space (h3.prodMk_space
    (hq.prodMk_space hw))))).congr fun p => ?_
  simp only [modeValue, real_inner_smul_right, real_inner_self_eq_norm_sq, Function.comp_apply]
  congr 4
  · ring
  · ring

/-- **The modes of the first type** are smooth with compact support. -/
theorem isTestField_mode {η : ℝ → Y → ℍ[ℝ]} (hη : IsTestField Ω η) :
    IsTestField Ω (mode v e κ g ρ σ η) := by
  have h1 : IsSmoothFunctionFamily fun t y => star (normalVector e σ t y (η t y)) * imQ (v t y) :=
    isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ])
      (starQuaternionCLM.contMDiff.comp (contMDiff_normalVector he hσ hη.1))
        (imQCLM.contMDiff.comp hv)
  have h2 := contMDiff_modeValue hg hρ hn hn1 hv hv1 hσ hσv
    (q := fun t y => star (normalVector e σ t y (η t y)) * imQ (v t y)) h1 hη.1
  refine hη.of_eq_zero h2 fun t y h => ?_
  simp [mode, modeValue, normalVector, h]

/-- **The modes of the second type** are smooth with compact support. -/
theorem isTestField_comode (hw : IsTestField Ω w) : IsTestField Ω (comode he u κ g ρ σ w) := by
  have h1 : ContDiff ℝ ∞ fun q : ℍ[ℝ] => -(1 / 2 : ℝ) • q.im := by
    have h2 (q : ℍ[ℝ]) : -(1 / 2 : ℝ) • q.im = -(1 / 4 : ℝ) • (q - starQuaternionCLM q) := by
      ext <;> simp [starQuaternionCLM] <;> ring
    simp only [h2]
    exact (contDiff_id.sub starQuaternionCLM.contDiff).const_smul (-(1 / 4 : ℝ))
  have h2 (k : Fin 4) : IsSmoothFunctionFamily fun t y =>
      unit k * w t y * imQ (direction he u y) * star (pathDeriv e σ t y (unit k)) :=
    isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ])
      (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (f := fun _ _ => unit k) contMDiff_const hw.1)
        (imQCLM.contMDiff.comp (hn.comp contMDiff_snd)))
          (starQuaternionCLM.contMDiff.comp (contMDiff_pathDeriv he hσ (unit k)))
  have h3 := contMDiff_modeValue hg hρ hn hn1 hv hv1 hσ hσv (q := fun t y => -(1 / 2 : ℝ) •
    (∑ k, unit k * w t y * imQ (direction he u y) * star (pathDeriv e σ t y (unit k))).im)
      (h1.comp_contMDiff (ContMDiff.sum fun k _ => h2 k)) hw.1
  refine hw.of_eq_zero h3 fun t y h => ?_
  simp [comode, modeValue, h]

end SeibergWitten.VortexSurface
