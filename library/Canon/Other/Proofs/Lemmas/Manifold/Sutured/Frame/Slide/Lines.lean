import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Derivatives along the lines of a slide chart

Along a line `re z = c` of a chart the differential of what is constant there vanishes, and that
of a function vanishing on a ray leaning left, translated as in a slide, does not.

## Main results

* `Canon.Sutured.mfderiv_line_eq_zero`, `Canon.Sutured.mfderiv_line_ne_zero`
* `Canon.Sutured.surjective_prodMk_of_apply_eq_zero`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

section Chart

variable {k : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}
  (he : IsLevelChart k e) {p : ℂ × ℝ} (hp : p ∈ e.source)
include he hp

/-- The chain rule in a chart. -/
theorem hasFDerivAt_comp_chart {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W : N → U} (hW : ContMDiff (𝓡 3) 𝓘(ℝ, U) ∞ W) :
    HasFDerivAt (W ∘ e) ((mfderiv (𝓡 3) 𝓘(ℝ, U) W (e p)).comp
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e p) : ℂ × ℝ →L[ℝ] U) p :=
  hasMFDerivAt_iff_hasFDerivAt.1 (((hW (e p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    ((he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt
      (by simp)).hasMFDerivAt)

/-- The differential of a chart is bijective. -/
theorem bijective_mfderiv_chart : Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e p) :=
  (show e.MDifferentiable 𝓘(ℝ, ℂ × ℝ) (𝓡 3) from
    ⟨he.contMDiffOn.mdifferentiableOn (by simp),
      he.contMDiffOn_symm.mdifferentiableOn (by simp)⟩).mfderiv_bijective hp

/-- Where a map vanishes along a line of the chart its differential kills the line. -/
theorem mfderiv_line_eq_zero {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W : N → U} (hW : ContMDiff (𝓡 3) 𝓘(ℝ, U) ∞ W)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), W (e (p + s • ((Complex.I, 0) : ℂ × ℝ))) = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, U) W (e p)
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e p ((Complex.I, 0) : ℂ × ℝ)) = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => p + s • ((Complex.I, 0) : ℂ × ℝ)) (Complex.I, 0) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ((Complex.I, 0) : ℂ × ℝ)).const_add p
  have h2 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasFDerivAt_comp_chart he hp hW) h1
    (by simp)
  exact h2.unique ((hasDerivAt_const (0 : ℝ) (0 : U)).congr_of_eventuallyEq h)

/-- A function that is regular and vanishes on a ray leaning left, translated by
`L x * smoothTransition (2 - im z)`, changes along the lines `re z = const`. -/
theorem mfderiv_line_ne_zero {V : N → ℝ} (hV : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ V)
    (hV0 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) V (e p) ≠ 0) {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) {m : ℝ}
    (hm : 0 < m) (hLp : 0 ≤ L p.2) (hp2 : 0 ≤ p.2)
    (hre : p.1.re = -m * p.1.im + L p.2 * smoothTransition (2 - p.1.im))
    (hzero : ∀ᶠ q in 𝓝 p, 0 ≤ q.2 →
      q.1.re = -m * q.1.im + L q.2 * smoothTransition (2 - q.1.im) → V (e q) = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) V (e p)
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e p ((Complex.I, 0) : ℂ × ℝ)) ≠ 0 := by
  intro hI
  set D : ℂ × ℝ →L[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) V (e p)).comp
    (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e p)
  have hD : HasFDerivAt (V ∘ e) D p := hasFDerivAt_comp_chart he hp hV
  set t := p.1.im
  set x := p.2
  let η : ℝ → ℝ → ℝ := fun s u => -m * s + L u * smoothTransition (2 - s)
  let w : ℝ → ℝ → ℂ × ℝ := fun s u => ((η s u : ℂ) + (s : ℂ) * Complex.I, u)
  have hwp : w t x = p := Prod.ext (Complex.ext (by simp [w, η, hre, t, x]) (by simp [w, t])) rfl
  have hwV : ∀ s u, 0 ≤ u → (0 ≤ (w s u).2 → (w s u).1.re =
      -m * (w s u).1.im + L (w s u).2 * smoothTransition (2 - (w s u).1.im) →
      V (e (w s u)) = 0) → V (e (w s u)) = 0 := fun s u hu h => h hu (by simp [w, η])
  -- along the ray
  set a₁ := -m + L x * (deriv smoothTransition (2 - t) * -1) with ha₁
  have hneg : a₁ < 0 := by
    have := mul_nonneg hLp (smoothTransition.monotone.deriv_nonneg (x := 2 - t))
    rw [ha₁]
    linarith
  have hη₁ : HasDerivAt (fun s => η s x) a₁ t := by
    have h1 := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (2 - t)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => 2 - s) (-1) t := (hasDerivAt_id' t).const_sub 2
    refine (((hasDerivAt_id' t).const_mul (-m)).fun_add
      ((h1.comp t h2).const_mul (L x))).congr_deriv ?_
    rw [ha₁, mul_one]
  have hw₁ : HasDerivAt (fun s => w s x) (((a₁ : ℂ) + ((1 : ℝ) : ℂ) * Complex.I, 0) : ℂ × ℝ) t :=
    (hη₁.ofReal_comp.add ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I)).prodMk
      (hasDerivAt_const t x)
  have hD₁ : D (((a₁ : ℂ) + ((1 : ℝ) : ℂ) * Complex.I, 0) : ℂ × ℝ) = 0 := by
    refine (hD.comp_hasDerivAt_of_eq t hw₁ hwp.symm).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [(show Tendsto (fun s => w s x) (𝓝 t) (𝓝 p) from
      hwp ▸ hw₁.continuousAt).eventually hzero] with s hs
    exact hwV s x hp2 hs
  -- along the height
  obtain ⟨a₂, hη₂⟩ : ∃ a₂, HasDerivAt (fun u => η t u) a₂ x :=
    ⟨_, (((hL.differentiable (by simp) x).hasDerivAt.mul_const _).const_add (-m * t))⟩
  have hw₂ : HasDerivAt (fun u => w t u) (((a₂ : ℂ), 1) : ℂ × ℝ) x :=
    (hη₂.ofReal_comp.add_const _).prodMk (hasDerivAt_id' x)
  have hD₂ : D (((a₂ : ℂ), 1) : ℂ × ℝ) = 0 := by
    refine (uniqueDiffWithinAt_Ici x).eq_deriv _
      (hD.comp_hasDerivAt_of_eq x hw₂ hwp.symm).hasDerivWithinAt
      ((hasDerivWithinAt_const x (Ici x) (0 : ℝ)).congr_of_eventuallyEq ?_ ?_)
    · filter_upwards [((show Tendsto (fun u => w t u) (𝓝 x) (𝓝 p) from
        hwp ▸ hw₂.continuousAt).mono_left nhdsWithin_le_nhds).eventually hzero,
        self_mem_nhdsWithin] with u hu hux
      exact hwV t u (hp2.trans hux) hu
    · show V (e (w t x)) = 0
      rw [hwp]
      exact hzero.self_of_nhds hp2 hre
  have hD₃ : D ((Complex.I, 0) : ℂ × ℝ) = 0 := hI
  have h1 : D ((1, 0) : ℂ × ℝ) = 0 := by
    have : (((a₁ : ℂ) + ((1 : ℝ) : ℂ) * Complex.I, 0) : ℂ × ℝ) =
        a₁ • ((1, 0) : ℂ × ℝ) + (Complex.I, 0) :=
      Prod.ext (by simp [Complex.real_smul]) (by simp)
    rw [this, map_add, map_smul, hD₃, add_zero, smul_eq_mul] at hD₁
    exact (mul_eq_zero.1 hD₁).resolve_left hneg.ne
  have h2 : D ((0, 1) : ℂ × ℝ) = 0 := by
    have : (((a₂ : ℂ), 1) : ℂ × ℝ) = a₂ • ((1, 0) : ℂ × ℝ) + (0, 1) :=
      Prod.ext (by simp [Complex.real_smul]) (by simp)
    rwa [this, map_add, map_smul, h1, smul_zero, zero_add] at hD₂
  have hall : ∀ v, D v = 0 := fun v => by
    have : v = v.1.re • ((1, 0) : ℂ × ℝ) + v.1.im • (Complex.I, 0) + v.2 • (0, 1) :=
      Prod.ext (by simp [Complex.real_smul, Complex.re_add_im]) (by simp)
    rw [this, map_add, map_add, map_smul, map_smul, map_smul, h1, hD₃, h2]
    simp
  refine hV0 (ContinuousLinearMap.ext fun u => ?_)
  obtain ⟨v, hv⟩ := (bijective_mfderiv_chart he hp).surjective u
  rw [← hv]
  exact hall v

end Chart

/-- A function that changes along a vector killed by a submersive map makes with it a submersive
pair. -/
theorem surjective_prodMk_of_apply_eq_zero {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] {G : N → U} {c : N → ℝ} {x : N}
    (hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, U) G x) (hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) c x)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, U) G x)) {v : TangentSpace (𝓡 3) x}
    (hv : mfderiv (𝓡 3) 𝓘(ℝ, U) G x v = 0) (hcv : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) c x v ≠ 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, U × ℝ) (fun y => (G y, c y)) x) := by
  let dG : EuclideanSpace ℝ (Fin 3) →L[ℝ] U := mfderiv (𝓡 3) 𝓘(ℝ, U) G x
  let dc : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) c x
  rw [(show HasMFDerivAt (𝓡 3) 𝓘(ℝ, U × ℝ) (fun y => (G y, c y)) x (dG.prod dc) from
    ⟨hG.hasMFDerivAt.1.prodMk hc.hasMFDerivAt.1,
      hG.hasMFDerivAt.2.prodMk hc.hasMFDerivAt.2⟩).mfderiv]
  intro w
  obtain ⟨u, hu⟩ : ∃ u, dG u = w.1 := hs w.1
  let v' : EuclideanSpace ℝ (Fin 3) := v
  have hv' : dG v' = 0 := hv
  have hcv' : dc v' ≠ 0 := hcv
  refine ⟨u + ((w.2 - dc u) / dc v') • v', Prod.ext ?_ ?_⟩
  · show dG _ = w.1
    simp [map_add, map_smul, hv', hu]
  · show dc _ = w.2
    simp only [map_add, map_smul, smul_eq_mul]
    field_simp
    ring


end Canon.Sutured

end
