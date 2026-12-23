/-
The interpolation of two complex coordinates through their Beltrami coefficient.
-/
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Coordinates
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Interpolation of complex coordinates

If `D` and `L` are the differentials of two positive coordinates at a point, then
`L = a (D + μ D̄)` for a unique coefficient `μ`, of norm less than `1`.  The map `D + t μ D̄`
interpolates between `D` and a multiple of `L`, and a conjugation of `D` and of `L` conjugates it.
A smooth function of time and point is differentiated at a fixed time through a coordinate.

## Main definitions and results

* `FarTopology.ConformalBlocks.HasCoefficient`, `FarTopology.ConformalBlocks.interpolated`.
* `FarTopology.ConformalBlocks.HasCoefficient.mirror`: conjugate data give conjugate lines.
* `FarTopology.ConformalBlocks.coordinateDifferential_slice`: differentials at a fixed time.
* `FarTopology.ConformalBlocks.interpolationStep`: the time change from `0` to `1`.
-/

noncomputable section

open BordismB Set Filter Manifold Function
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FarTopology.ConformalBlocks

section Algebra

variable {E : Type*}

/-- The map `L` to the plane has the Beltrami coefficient `μ` against `D`. -/
def HasCoefficient (D L : E → ℂ) (μ : ℂ) : Prop :=
  ∃ a : ℂ, a ≠ 0 ∧ ∀ v, L v = a * (D v + μ * conj (D v))

/-- The map `D` sheared by the multiple `t` of `μ`. -/
def interpolated (t : ℝ) (μ : ℂ) (D : E → ℂ) (v : E) : ℂ :=
  D v + t * μ * conj (D v)

variable {D L : E → ℂ} {μ μ' : ℂ}

/-- The coefficient against a surjective map is unique. -/
theorem HasCoefficient.unique (hD : Surjective D) (h : HasCoefficient D L μ)
    (h' : HasCoefficient D L μ') : μ = μ' := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨a', -, h'⟩ := h'
  obtain ⟨v, hv⟩ := hD 1
  obtain ⟨w, hw⟩ := hD Complex.I
  have e1 := (h v).symm.trans (h' v)
  have e2 := (h w).symm.trans (h' w)
  rw [hv, map_one, mul_one, mul_one] at e1
  rw [hw, Complex.conj_I] at e2
  obtain rfl : a = a' := by
    linear_combination e1 / 2 + (-Complex.I / 2) * e2 +
      ((a - a' - a * μ + a' * μ') / 2) * Complex.I_mul_I
  exact add_left_cancel (mul_left_cancel₀ ha e1)

/-- **Conjugate data have conjugate lines**: when `A` carries `D` to a multiple of the conjugate
of `D'` and `L` likewise, it does so with the interpolated maps. -/
theorem HasCoefficient.mirror {E' : Type*} {D' L' : E' → ℂ} {A : E → E'} (hD : Surjective D)
    {α α₁ : ℝ} (hα : α ≠ 0) (hα₁ : α₁ ≠ 0) (hDA : ∀ v, D' (A v) = α * conj (D v))
    (hLA : ∀ v, L' (A v) = α₁ * conj (L v)) (h : HasCoefficient D L μ)
    (h' : HasCoefficient D' L' μ') (t : ℝ) (v : E) :
    interpolated t μ' D' (A v) = α * conj (interpolated t μ D v) := by
  have hα' : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα
  obtain rfl : μ' = conj μ := by
    refine (HasCoefficient.unique (D := D' ∘ A) (L := L' ∘ A) (fun z => ?_) ?_ ?_)
    · obtain ⟨u, hu⟩ := hD (conj (z / α))
      exact ⟨u, by rw [comp_apply, hDA, hu, Complex.conj_conj, mul_div_cancel₀ z hα']⟩
    · obtain ⟨a, ha, he⟩ := h'
      exact ⟨a, ha, fun u => he (A u)⟩
    · obtain ⟨a, ha, he⟩ := h
      refine ⟨α₁ * conj a / α, div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hα₁)
        ((map_ne_zero _).2 ha)) hα', fun u => ?_⟩
      simp only [comp_apply, hDA, hLA, he, map_add, map_mul, Complex.conj_conj,
        Complex.conj_ofReal]
      field_simp
  simp only [interpolated, hDA, map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

/-- For a coefficient in the disc and a multiple at most `1` the sheared map keeps the nonzero
values of `D` nonzero. -/
theorem interpolated_ne_zero {t : ℝ} (ht : |t| ≤ 1) (hμ : ‖μ‖ < 1) {v : E} (hv : D v ≠ 0) :
    interpolated t μ D v ≠ 0 := by
  intro h
  have h1 : ‖D v‖ = |t| * ‖μ‖ * ‖D v‖ := by
    conv_lhs => rw [show D v = -(t * μ * conj (D v)) from eq_neg_of_add_eq_zero_left h]
    simp
  have h2 : |t| * ‖μ‖ < 1 := (mul_le_of_le_one_left (norm_nonneg μ) ht).trans_lt hμ
  nlinarith [norm_pos_iff.2 hv]

end Algebra

/-- A smooth change of time, `0` up to `1 / 4` and `1` from `3 / 4`. -/
def interpolationStep (s : ℝ) : ℝ :=
  Real.smoothTransition (2 * s - 1 / 2)

/-- The change of time is smooth. -/
theorem contDiff_interpolationStep : ContDiff ℝ ∞ interpolationStep :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The change of time stays in the unit interval. -/
theorem abs_interpolationStep_le (s : ℝ) : |interpolationStep s| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith [Real.smoothTransition.nonneg (2 * s - 1 / 2), show interpolationStep s =
    Real.smoothTransition (2 * s - 1 / 2) from rfl], Real.smoothTransition.le_one _⟩

/-- The change of time is `0` up to `1 / 4`. -/
theorem interpolationStep_eq_zero {s : ℝ} (hs : s ≤ 1 / 4) : interpolationStep s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The change of time is `1` from `3 / 4`. -/
theorem interpolationStep_eq_one {s : ℝ} (hs : 3 / 4 ≤ s) : interpolationStep s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

section Slices

variable {S : BordismB.ClosedOrientedManifold 2} {f : ℝ → S.carrier → ℂ}
  {U : Set (ℝ × S.carrier)} {e : OpenPartialHomeomorph S.carrier ℂ}

/-- A smooth function of time and point, read in a coordinate, is smooth. -/
theorem contDiffAt_readInCoordinate (hU : IsOpen U)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × S.carrier => f q.1 q.2) U)
    (hes : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm e.target) {s : ℝ} {y : S.carrier}
    (hy : y ∈ e.source) (hsy : (s, y) ∈ U) :
    ContDiffAt ℝ ∞ (fun a : ℝ × ℂ => f a.1 (e.symm a.2)) (s, e y) := by
  have hg : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun a : ℝ × ℂ => (a.1, e.symm a.2)) (univ ×ˢ e.target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hes.comp contDiff_snd.contMDiff.contMDiffOn fun a ha => ha.2)
  have ho : IsOpen ((univ ×ˢ e.target) ∩ (fun a : ℝ × ℂ => (a.1, e.symm a.2)) ⁻¹' U) :=
    hg.continuousOn.isOpen_inter_preimage (isOpen_univ.prod e.open_target) hU
  refine (contMDiffOn_iff_contDiffOn.1 ((hf.comp (hg.mono inter_subset_left)
    fun a ha => ha.2))).contDiffAt (ho.mem_nhds ⟨⟨mem_univ _, e.map_source hy⟩, ?_⟩)
  show (s, e.symm (e y)) ∈ U
  rwa [e.left_inv hy]

/-- The differential at a fixed time is the partial derivative in a coordinate after the
differential of the coordinate. -/
theorem coordinateDifferential_slice (hU : IsOpen U)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × S.carrier => f q.1 q.2) U)
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hes : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm e.target) {s : ℝ} {y : S.carrier}
    (hy : y ∈ e.source) (hsy : (s, y) ∈ U) (v : TangentSpace (𝓡 2) y) :
    coordinateDifferential (f s) y v =
      fderiv ℝ (fun a : ℝ × ℂ => f a.1 (e.symm a.2)) (s, e y)
        (0, coordinateDifferential e y v) := by
  have h1 := ((contDiffAt_readInCoordinate hU hf hes hy hsy).differentiableAt (by simp))
    |>.hasFDerivAt.comp (e y) (hasFDerivAt_prodMk_right s (e y))
  have hev : f s =ᶠ[𝓝 y] (fun w : ℂ => f s (e.symm w)) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hy] with x hx
    exact congrArg (f s) (e.left_inv hx).symm
  rw [coordinateDifferential, hev.mfderiv_eq]
  exact DFunLike.congr_fun (h1.hasMFDerivAt.comp y
    ((he.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt
      (by simp)).hasMFDerivAt).mfderiv v

end Slices

end FarTopology.ConformalBlocks

end
