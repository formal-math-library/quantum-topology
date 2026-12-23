import Canon.Lemmas.Manifold3.ComplexSphere
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A smooth bijection of the sphere of `ℂ²` that is not a local diffeomorphism

With `h = Re z`, the map `Manifold3.ComplexSphere.cubeMap` of the unit sphere `S³` of `ℂ²` sends
`h` to `h³` and multiplies the other three real coordinates by `c = √(1 + h² + h⁴)`; since
`1 - h⁶ = (1 - h²) c²`, it is a map of the sphere to itself.

## Main statements

* `Manifold3.ComplexSphere.contMDiff_cubeMap`: the map is smooth.
* `Manifold3.ComplexSphere.injective_cubeMap`, `Manifold3.ComplexSphere.surjective_cubeMap`: it is
  a bijection.
* `Manifold3.ComplexSphere.not_isLocalDiffeomorph_cubeMap`: it is not a local diffeomorphism: an
  inverse near the point `(0, 1)` would give a differentiable cube root of the sine at `0`.
-/

open Metric Set Function Filter Topology
open scoped Manifold ContDiff

namespace Manifold3.ComplexSphere

/-- The factor `√(1 + h² + h⁴)` by which the coordinates other than `h = Re z` are multiplied. -/
private noncomputable def cubeFactor (h : ℝ) : ℝ := Real.sqrt (1 + h ^ 2 + h ^ 4)

private theorem cubeFactor_pos (h : ℝ) : 0 < cubeFactor h := Real.sqrt_pos.2 (by positivity)

private theorem cubeFactor_sq (h : ℝ) : cubeFactor h ^ 2 = 1 + h ^ 2 + h ^ 4 :=
  Real.sq_sqrt (by positivity)

/-- The map of `ℂ²` that the cube map restricts. -/
private noncomputable def cubeAmbient (v : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  cubeFactor (v 0).re • v +
    ((v 0).re ^ 3 - cubeFactor (v 0).re * (v 0).re) • EuclideanSpace.single 0 (1 : ℂ)

private theorem cubeAmbient_re (v : EuclideanSpace ℂ (Fin 2)) :
    (cubeAmbient v 0).re = (v 0).re ^ 3 := by
  simp [cubeAmbient, -Complex.ofReal_pow]

private theorem norm_sq_eq_re_im (v : EuclideanSpace ℂ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  ring

private theorem norm_cubeAmbient_sq (v : EuclideanSpace ℂ (Fin 2)) :
    ‖cubeAmbient v‖ ^ 2 =
      (v 0).re ^ 6 + cubeFactor (v 0).re ^ 2 * (‖v‖ ^ 2 - (v 0).re ^ 2) := by
  rw [norm_sq_eq_re_im, norm_sq_eq_re_im v]
  simp [cubeAmbient, -Complex.ofReal_pow]
  ring

private theorem cubeAmbient_mem (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    cubeAmbient (x : EuclideanSpace ℂ (Fin 2)) ∈ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_cubeAmbient_sq,
    cubeFactor_sq, mem_sphere_zero_iff_norm.1 x.2]
  ring

/-- The map of the sphere of `ℂ²` to itself which cubes `h = Re z` and multiplies the other three
real coordinates by `√(1 + h² + h⁴)`. -/
noncomputable def cubeMap :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  fun x => ⟨cubeAmbient (x : EuclideanSpace ℂ (Fin 2)), cubeAmbient_mem x⟩

/-- The real part of the first coordinate is cubed. -/
theorem cubeMap_zero_re (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ((cubeMap x : EuclideanSpace ℂ (Fin 2)) 0).re = ((x : EuclideanSpace ℂ (Fin 2)) 0).re ^ 3 :=
  cubeAmbient_re _

/-- The cube map is injective. -/
theorem injective_cubeMap : Injective cubeMap := by
  intro x y hxy
  have h3 := congrArg (fun u : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
    ((u : EuclideanSpace ℂ (Fin 2)) 0).re) hxy
  simp only [cubeMap_zero_re] at h3
  have hre := (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)).injective h3
  have h : cubeAmbient (x : EuclideanSpace ℂ (Fin 2)) = cubeAmbient (y : EuclideanSpace ℂ (Fin 2)) :=
    congrArg Subtype.val hxy
  rw [cubeAmbient, cubeAmbient, hre] at h
  exact Subtype.ext (smul_right_injective _ (cubeFactor_pos _).ne' (add_right_cancel h))

/-- The cube map is surjective. -/
theorem surjective_cubeMap : Surjective cubeMap := by
  intro y
  set u : EuclideanSpace ℂ (Fin 2) := (y : EuclideanSpace ℂ (Fin 2)) with hu
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h ^ 3 = (u 0).re := by
    have hle : |(u 0).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans ((PiLp.norm_apply_le u 0).trans
        (mem_sphere_zero_iff_norm.1 y.2).le)
    obtain ⟨h, -, hh⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      ((continuous_pow 3).continuousOn (s := Icc (-1 : ℝ) 1))
      (show (u 0).re ∈ Icc ((-1 : ℝ) ^ 3) (1 ^ 3) by
        norm_num
        exact abs_le.1 hle)
    exact ⟨h, hh⟩
  set v : EuclideanSpace ℂ (Fin 2) :=
    (cubeFactor h)⁻¹ • (u - (h ^ 3 - cubeFactor h * h) • EuclideanSpace.single 0 (1 : ℂ)) with hv
  have hc := (cubeFactor_pos h).ne'
  have hre : (v 0).re = h := by
    simp [hv, ← hh, -Complex.ofReal_pow]
    field_simp
  have hFv : cubeAmbient v = u := by
    rw [cubeAmbient, hre, hv, smul_inv_smul₀ hc, sub_add_cancel]
  have hnorm : ‖v‖ ^ 2 = 1 := by
    have h1 := norm_cubeAmbient_sq v
    rw [hFv, hu, mem_sphere_zero_iff_norm.1 y.2, hre, cubeFactor_sq] at h1
    nlinarith [sq_nonneg h, sq_nonneg (h ^ 2)]
  refine ⟨⟨v, mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext hFv⟩
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [hnorm, one_pow])

variable [Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 3 + 1)]

/-- The cube map is smooth. -/
theorem contMDiff_cubeMap {n : ℕ∞ω} : ContMDiff (𝓡 3) (𝓡 3) n cubeMap := by
  have hre : ContDiff ℝ n fun v : EuclideanSpace ℂ (Fin 2) => (v 0).re :=
    Complex.reCLM.contDiff.comp
      ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ : _ →L[ℝ] ℂ).contDiff
  have hc : ContDiff ℝ n fun v : EuclideanSpace ℂ (Fin 2) => cubeFactor (v 0).re :=
    ((contDiff_const.add (hre.pow 2)).add (hre.pow 4)).sqrt fun v => ne_of_gt (by positivity)
  have hF : ContDiff ℝ n cubeAmbient :=
    (hc.smul contDiff_id).add (((hre.pow 3).sub (hc.mul hre)).smul contDiff_const)
  exact (hF.contMDiff.comp (contMDiff_coe_sphere (n := 3))).codRestrict_sphere cubeAmbient_mem

/-- The cube map is not a local diffeomorphism, of any order above zero: a differentiable inverse
near the fixed point `(0, 1)`, composed with the arc `s ↦ (sin s, cos s)`, would give a
differentiable cube root of the sine at `0`. -/
theorem not_isLocalDiffeomorph_cubeMap {n : ℕ∞ω} (hn : n ≠ 0) :
    ¬ IsLocalDiffeomorph (𝓡 3) (𝓡 3) n cubeMap := by
  intro hloc
  let γ : ℝ → EuclideanSpace ℂ (Fin 2) := fun s =>
    Real.sin s • EuclideanSpace.single 0 (1 : ℂ) + Real.cos s • EuclideanSpace.single 1 (1 : ℂ)
  have hγ : ∀ s, γ s ∈ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := fun s => by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_re_im]
    simp [γ, -Complex.ofReal_sin, -Complex.ofReal_cos, Real.sin_sq_add_cos_sq]
  let δ : ℝ → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := Set.codRestrict γ _ hγ
  have hδ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) n δ := by
    refine (ContDiff.contMDiff ?_).codRestrict_sphere hγ
    exact (Real.contDiff_sin.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)
  obtain ⟨x₀, hx₀⟩ := surjective_cubeMap (δ 0)
  obtain ⟨Φ, hΦ, hEq⟩ := hloc x₀
  have htgt : δ 0 ∈ Φ.target := by
    rw [← hx₀, hEq hΦ]
    exact Φ.map_source hΦ
  let k : ℝ → ℝ := fun s => ((Φ.symm (δ s) : EuclideanSpace ℂ (Fin 2)) 0).re
  have hsymm : ContMDiffAt (𝓡 3) (𝓡 3) n Φ.symm (δ 0) :=
    (Φ.contMDiffOn_invFun (δ 0) htgt).contMDiffAt (Φ.open_target.mem_nhds htgt)
  have hL : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) 𝓘(ℝ, ℝ) n
      fun v : EuclideanSpace ℂ (Fin 2) => (v 0).re :=
    (Complex.reCLM.contDiff.comp
      ((EuclideanSpace.proj (0 : Fin 2)).restrictScalars ℝ : _ →L[ℝ] ℂ).contDiff).contMDiff
  have hk : DifferentiableAt ℝ k 0 :=
    (contMDiffAt_iff_contDiffAt.1
      ((hL.comp (contMDiff_coe_sphere (n := 3)) _).comp (0 : ℝ) (hsymm.comp (0 : ℝ) (hδ 0)))).differentiableAt
      hn
  have hev : (fun s => k s ^ 3) =ᶠ[𝓝 0] Real.sin := by
    filter_upwards [hδ.continuous.continuousAt.eventually (Φ.open_target.mem_nhds htgt)] with s hs
    have h1 : cubeMap (Φ.symm (δ s)) = δ s := by
      exact (hEq (Φ.map_target hs)).trans (Φ.right_inv hs)
    have h2 := congrArg (fun u : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
      ((u : EuclideanSpace ℂ (Fin 2)) 0).re) h1
    simp only [cubeMap_zero_re] at h2
    simpa [k, δ, γ, -Complex.ofReal_sin] using h2
  have hk0 : k 0 = 0 := by
    have := hev.eq_of_nhds
    simpa using this
  have h1 : HasDerivAt (fun s => k s ^ 3) 0 0 := by
    simpa [hk0] using hk.hasDerivAt.fun_pow 3
  have h2 : HasDerivAt Real.sin 0 0 := h1.congr_of_eventuallyEq hev.symm
  have := h2.unique (Real.hasDerivAt_sin 0)
  simp at this

end Manifold3.ComplexSphere
