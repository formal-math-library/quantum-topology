/-
Families of functions on the flat torus that depend smoothly on time.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.Analysis.ParametricManifoldIntegral
import Canon.Lemmas.Manifold.TorusSmoothPrimitive
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Time-dependent functions on the flat torus

A family `f : ℝ × 𝕋ᵈ → V` is smooth exactly when its pull-back to `ℝ × ℝᵈ` is.  For a smooth
family the mean over the torus is smooth in time and is differentiated under the integral sign,
and the solutions of the scalar linear equation `x' = (h'/h) x + g` by an integrating factor `h`
are smooth families.

## Main definitions

* `Manifold.FlatTorus.timeSolution h a g`: the solution that vanishes at the time `a`.

## Main results

* `Manifold.FlatTorus.contMDiff_prod_iff_contDiff_comp_proj`: smoothness of families.
* `Manifold.FlatTorus.hasDerivAt_integral_family`: the derivative of the mean.
* `Manifold.FlatTorus.contMDiff_timeSolution`, `Manifold.FlatTorus.hasDerivAt_timeSolution`.
* `Manifold.FlatTorus.exists_eq_smul_of_hasDerivAt`: a solution of the homogeneous equation is a
  constant multiple of the integrating factor.
-/

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace FlatTorus

variable {d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A family of functions on the torus is smooth exactly when its pull-back is. -/
theorem contMDiff_prod_iff_contDiff_comp_proj {f : ℝ × FlatTorus d → V} :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, V) ∞ f ↔
      ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin d) => f (p.1, proj p.2) := by
  constructor
  · intro h
    rw [← contMDiff_iff_contDiff]
    exact h.comp (contDiff_fst.contMDiff.prodMk
      ((contMDiff_proj ∞).comp contDiff_snd.contMDiff))
  · intro h
    rintro ⟨t, q⟩
    obtain ⟨z, rfl⟩ := proj_surjective q
    have hz := isLocalDiffeomorph_proj (d := d) ∞ z
    have hd : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, V) ∞
        (fun p : ℝ × FlatTorus d => f (p.1, proj (hz.localInverse p.2))) (t, proj z) :=
      h.contMDiff.contMDiffAt.comp (t, proj z)
        (contMDiffAt_fst.prodMk_space
          (ContMDiffAt.comp (f := Prod.snd) (t, proj z) hz.localInverse_contMDiffAt contMDiffAt_snd))
    refine hd.congr_of_eventuallyEq ?_
    have hn : ∀ᶠ p in 𝓝 ((t, proj z) : ℝ × FlatTorus d), p.2 ∈ hz.localInverse.source :=
      continuous_snd.continuousAt.eventually
        (hz.localInverse.open_source.mem_nhds hz.localInverse_mem_source)
    filter_upwards [hn] with p hp
    rw [hz.localInverse_right_inv hp]

/-- A member of a smooth family is smooth. -/
theorem contMDiff_family_slice {f : ℝ × FlatTorus d → V}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, V) ∞ f) (t : ℝ) :
    ContMDiff (𝓡 d) 𝓘(ℝ, V) ∞ fun y => f (t, y) :=
  hf.comp (contMDiff_const.prodMk contMDiff_id)

/-- A smooth family is smooth in time at each point. -/
theorem contDiff_family_time {f : ℝ × FlatTorus d → V}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, V) ∞ f) (y : FlatTorus d) :
    ContDiff ℝ ∞ fun t => f (t, y) :=
  contMDiff_iff_contDiff.1 (hf.comp (contMDiff_id.prodMk contMDiff_const))

/-- A smooth function of the time is a smooth family. -/
theorem contMDiff_family_of_contDiff {c : ℝ → V} (hc : ContDiff ℝ ∞ c) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, V) ∞ fun p : ℝ × FlatTorus d => c p.1 :=
  hc.contMDiff.comp contMDiff_fst

variable [CompleteSpace V]

/-- The mean of a smooth family is smooth in time. -/
theorem contDiff_integral_family {f : ℝ × FlatTorus d → V}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, V) ∞ f) :
    ContDiff ℝ ∞ fun t => ∫ y, f (t, y) ∂haar d := by
  have h := ParametricManifoldIntegral.contDiffOn_integral (μ := haar d) (w := fun _ => (1 : ℝ))
    isOpen_univ continuous_const hf.contMDiffOn
  simpa [contDiffOn_univ] using h

/-- The derivative in time of the mean is the mean of the derivative. -/
theorem hasDerivAt_integral_family {f : ℝ × FlatTorus d → V}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, V) ∞ f) (t : ℝ) :
    HasDerivAt (fun s => ∫ y, f (s, y) ∂haar d)
      (∫ y, deriv (fun s => f (s, y)) t ∂haar d) t := by
  have hw : Continuous fun _ : FlatTorus d => (1 : ℝ) := continuous_const
  have h := ParametricManifoldIntegral.fderiv_integral_apply (μ := haar d) isOpen_univ hw
    hf.contMDiffOn (mem_univ t) 1
  simp only [one_smul, fderiv_apply_one_eq_deriv] at h
  exact h ▸ ((contDiff_integral_family hf).differentiable (by simp) t).hasDerivAt

omit [CompleteSpace V] in
/-- The solution of `x' = (h'/h) x + g` that vanishes at the time `a`. -/
def timeSolution (h : ℝ → ℝ) (a : ℝ) (g : ℝ × FlatTorus d → V) (t : ℝ) (y : FlatTorus d) : V :=
  h t • ∫ s in a..t, (h s)⁻¹ • g (s, y)

omit [CompleteSpace V] in
/-- That solution is a smooth family. -/
theorem contMDiff_timeSolution {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (h0 : ∀ t, h t ≠ 0) (a : ℝ)
    {g : ℝ × FlatTorus d → V} (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, V) ∞ g) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, V) ∞
      fun p : ℝ × FlatTorus d => timeSolution h a g p.1 p.2 := by
  rw [contMDiff_prod_iff_contDiff_comp_proj] at hg ⊢
  set G : ℝ × EuclideanSpace ℝ (Fin d) → V := fun p => (h p.1)⁻¹ • g (p.1, proj p.2) with hG
  have hGc : ContDiff ℝ ∞ G := ((hh.comp contDiff_fst).inv fun p => h0 p.1).smul hg
  set F : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ → V :=
    fun r => G (a + (r.1.1 - a) * r.2, r.1.2) with hF
  have hFc : ContDiff ℝ ∞ F := hGc.comp
    ((contDiff_const.add (((contDiff_fst.comp contDiff_fst).sub contDiff_const).mul
      contDiff_snd)).prodMk (contDiff_snd.comp contDiff_fst))
  have hI : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      ∫ σ in (0 : ℝ)..1, F (p, σ) :=
    contDiffOn_univ.1 (ParametricInterval.contDiffOn_integral isOpen_univ hFc.contDiffOn)
  have e : (fun p : ℝ × EuclideanSpace ℝ (Fin d) => timeSolution h a g p.1 (proj p.2)) =
      fun p => h p.1 • (p.1 - a) • ∫ σ in (0 : ℝ)..1, F (p, σ) := by
    funext p
    simp only [timeSolution, hF]
    rw [intervalIntegral.smul_integral_comp_add_mul (fun s => G (s, p.2)) (p.1 - a) a]
    simp [hG]
  rw [e]
  exact (hh.comp contDiff_fst).smul ((contDiff_fst.sub contDiff_const).smul hI)

/-- It solves the equation. -/
theorem hasDerivAt_timeSolution {h : ℝ → ℝ} (h0 : ∀ t, h t ≠ 0) (hc : Continuous h) (a : ℝ)
    {g : ℝ × FlatTorus d → V} (hg : Continuous g) {c t : ℝ} (hh : HasDerivAt h (c * h t) t)
    (y : FlatTorus d) :
    HasDerivAt (fun s => timeSolution h a g s y) (c • timeSolution h a g t y + g (t, y)) t := by
  have hi : Continuous fun s => (h s)⁻¹ • g (s, y) :=
    (hc.inv₀ h0).smul (hg.comp (Continuous.prodMk_left y))
  refine (hh.fun_smul (hi.integral_hasStrictDerivAt a t).hasDerivAt).congr_deriv ?_
  rw [smul_smul, mul_inv_cancel₀ (h0 t), one_smul, timeSolution, smul_smul, add_comm]

omit [CompleteSpace V] in
/-- It vanishes as long as the right-hand side has vanished since `a`. -/
theorem timeSolution_eq_zero {h : ℝ → ℝ} {a : ℝ} {g : ℝ × FlatTorus d → V} {t : ℝ}
    (hg : ∀ s ∈ uIcc a t, ∀ y, g (s, y) = 0) (y : FlatTorus d) :
    timeSolution h a g t y = 0 := by
  rw [timeSolution, intervalIntegral.integral_congr (g := fun _ => (0 : V))]
  · simp
  · intro s hs
    simp [hg s hs]

omit [CompleteSpace V] in
/-- Where the right-hand side has stopped it is a multiple of the integrating factor. -/
theorem timeSolution_eq_smul {h : ℝ → ℝ} (h0 : ∀ t, h t ≠ 0) (hc : Continuous h) {a b t : ℝ}
    {g : ℝ × FlatTorus d → V} (hg : Continuous g)
    (hgz : ∀ s ∈ uIcc b t, ∀ y, g (s, y) = 0) (y : FlatTorus d) :
    timeSolution h a g t y = h t • (h b)⁻¹ • timeSolution h a g b y := by
  have hi : Continuous fun s => (h s)⁻¹ • g (s, y) :=
    (hc.inv₀ h0).smul (hg.comp (Continuous.prodMk_left y))
  have h2 : ∫ s in b..t, (h s)⁻¹ • g (s, y) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : V))]
    · simp
    · intro s hs
      simp [hgz s hs]
  rw [timeSolution, timeSolution, inv_smul_smul₀ (h0 b),
    ← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable a b)
      (hi.intervalIntegrable b t), h2, add_zero]

omit [CompleteSpace V] in
/-- A solution of the homogeneous equation is a multiple of the integrating factor. -/
theorem exists_eq_smul_of_hasDerivAt {h f' : ℝ → ℝ} {x : ℝ → V} (h0 : ∀ t, h t ≠ 0)
    (hh : ∀ t, HasDerivAt h (f' t * h t) t) (hx : ∀ t, HasDerivAt x (f' t • x t) t) (t : ℝ) :
    x t = h t • (h 0)⁻¹ • x 0 := by
  have hd : ∀ s, HasDerivAt (fun r => (h r)⁻¹ • x r) 0 s := fun s => by
    refine (((hh s).fun_inv (h0 s)).fun_smul (hx s)).congr_deriv ?_
    rw [smul_smul, ← add_smul,
      show (h s)⁻¹ * f' s + -(f' s * h s) / h s ^ 2 = 0 by field_simp [h0 s]; ring, zero_smul]
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
    t 0
  rw [← hc, smul_inv_smul₀ (h0 t)]

end FlatTorus

end Manifold
