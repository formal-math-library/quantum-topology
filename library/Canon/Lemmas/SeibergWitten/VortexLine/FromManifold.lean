/-
Solutions of the Seiberg-Witten equations of a three-manifold in a linear tube.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Kernel
import Canon.Lemmas.SeibergWitten.LargeField.Parts
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields
import Canon.Lemmas.SeibergWitten.VortexLine.TubeGradient
import Canon.Lemmas.SeibergWitten.VortexLine.TubeLetters
import Canon.Lemmas.SeibergWitten.VortexLine.TubeSolution
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Solutions in the letters of a tube

A solution of the Seiberg-Witten equations on a three-manifold, with a large perturbation along a
unit field, is a solution in a linear tube in the sense of `VortexLine.IsTubeSolution`.

## Main result

* `SeibergWitten.VortexLine.LinearTube.IsAdapted.exists_isTubeSolution`: this statement.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open SeibergWitten.LargeField StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexLine

/-- The part `α` of a spinor in a tube, as a complex number. -/
def firstValue : ℍ[ℝ] →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ => ⟨φ.imJ, -φ.imK⟩
      map_add' := fun φ ψ => by apply Complex.ext <;> simp; ring
      map_smul' := fun c φ => by apply Complex.ext <;> simp }

/-- The part `β` of a spinor in a tube, as a complex number. -/
def secondValue : ℍ[ℝ] →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ => ⟨φ.re, φ.imI⟩
      map_add' := fun φ ψ => by apply Complex.ext <;> simp
      map_smul' := fun c φ => by apply Complex.ext <;> simp }

variable {φ : ℍ[ℝ]}

theorem firstValue_apply : firstValue φ = ⟨φ.imJ, -φ.imK⟩ := rfl

theorem secondValue_apply : secondValue φ = ⟨φ.re, φ.imI⟩ := rfl

theorem norm_sq_values : ‖firstValue φ‖ ^ 2 + ‖secondValue φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq φ, Quaternion.inner_def]
  simp [Complex.sq_norm, normSq_apply, firstValue_apply, secondValue_apply]
  ring

theorem norm_values_le : ‖firstValue φ‖ ≤ ‖φ‖ ∧ ‖secondValue φ‖ ≤ ‖φ‖ := by
  have h := norm_sq_values (φ := φ)
  constructor <;> refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  · exact (le_add_of_nonneg_right (sq_nonneg ‖secondValue φ‖)).trans_eq h
  · exact (le_add_of_nonneg_left (sq_nonneg ‖firstValue φ‖)).trans_eq h

theorem values_alphaPart : firstValue (alphaPart ![1, 0, 0] ![-1, 0, 0] φ) = firstValue φ ∧
    secondValue (alphaPart ![1, 0, 0] ![-1, 0, 0] φ) = 0 := by
  constructor <;> apply Complex.ext <;> simp [alphaPart, firstValue_apply, secondValue_apply,
    imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  all_goals ring

theorem values_betaPart : secondValue (betaPart ![1, 0, 0] ![-1, 0, 0] φ) = secondValue φ ∧
    firstValue (betaPart ![1, 0, 0] ![-1, 0, 0] φ) = 0 := by
  constructor <;> apply Complex.ext <;> simp [betaPart, firstValue_apply, secondValue_apply,
    imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  all_goals ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

variable {T : LinearTube e} {p : ℝ × ℂ} {κ ρ t : ℝ} {z : ℂ} {x : MonopoleFloer.Field Y}

/-- The letters of a smooth field are smooth. -/
theorem LinearTube.contDiffOn_letters (hx : IsSmoothField x) (hρ : 0 < ρ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => T.lineForm x ρ p.1 p.2) {p | ‖p.2‖ < T.radius * ρ} ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => T.planeForm x ρ p.1 p.2) {p | ‖p.2‖ < T.radius * ρ} ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => T.firstSection x ρ p.1 p.2) {p | ‖p.2‖ < T.radius * ρ} ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => T.secondSection x ρ p.1 p.2) {p | ‖p.2‖ < T.radius * ρ} := by
  have key {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Y → V}
      (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => f (T (p.1, p.2 / ρ)))
        {p | ‖p.2‖ < T.radius * ρ} := by
    intro p hp
    have h1 : ‖p.2 / ρ‖ < T.radius := by
      rwa [norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_lt_iff₀ hρ]
    have h2 := (hf.contMDiffAt.comp (p.1, p.2 / (ρ : ℂ)) (contMDiffAt h1)).contDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => (p.1, p.2 / (ρ : ℂ))) p :=
      contDiffAt_fst.prodMk (contDiffAt_snd.div_const _)
    exact (h2.comp p h3).contDiffWithinAt
  have h1 (k : Fin 3) := contDiffOn_pi.1 (key hx.1) k
  have h2 (k : Fin 3) := ofRealCLM.contDiff.comp_contDiffOn (h1 k)
  have h3 := T.contDiff_rotation.comp_contDiffOn
    (contDiffOn_fst (s := {p : ℝ × ℂ | ‖p.2‖ < T.radius * ρ}))
  exact ⟨(((h1 0).add h3).div_const 2).neg,
    (((h2 1).add (contDiffOn_const.mul (h2 2))).div_const _).neg,
    firstValue.contDiff.comp_contDiffOn (key hx.2),
    contDiffOn_const.mul (secondValue.contDiff.comp_contDiffOn (key hx.2))⟩

/-- A field in the letters of the tube, as the trivial vortex plus a pair `(x, y)`. -/
theorem LinearTube.extendedSection_eq (hκ : 0 < κ) (hρ : 0 < ρ) (p : ℝ × ℂ) :
    extendedSection (0, x.1, (ρ * √(2 * κ)) • x.2) (T p) =
      vortexSection κ (fun _ => 0) (fun _ => 1) ρ (T.rotation p.1) (T.shear p.1) p.2 +
        (ρ * √(2 * κ)) • pairValue
          !₂[T.planeForm x ρ p.1 (ρ * p.2) / √(2 * κ), T.firstSection x ρ p.1 (ρ * p.2) - 1]
          !₂[I * T.lineForm x ρ p.1 (ρ * p.2) / (ρ * √(2 * κ)),
            T.secondSection x ρ p.1 (ρ * p.2) / ρ] := by
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hk : √(2 * κ) ≠ 0 := by positivity
  rw [vortexSection, ← pairEquiv_apply (_, _), ← pairEquiv_apply (_, _), ← map_smul, ← map_add,
    Prod.smul_mk, Prod.mk_add_mk, pairEquiv_apply]
  generalize √(2 * κ) = k at hk
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hz : (p.1, (ρ : ℂ) * p.2 / ρ) = p := Prod.ext rfl (mul_div_cancel_left₀ _ hρ')
  have h1 : (ρ * k) • (!₂[T.planeForm x ρ p.1 (ρ * p.2) / k,
      T.firstSection x ρ p.1 (ρ * p.2) - 1] : EuclideanSpace ℂ (Fin 2)) =
        !₂[-((x.1 (T p) 1 + I * x.1 (T p) 2) / 2), ρ * k * (firstValue (x.2 (T p)) - 1)] := by
    ext i
    fin_cases i <;> simp [planeForm, firstSection, hz, firstValue_apply]
    field_simp
  have h2 : (ρ * k) • (!₂[I * T.lineForm x ρ p.1 (ρ * p.2) / (ρ * k),
      T.secondSection x ρ p.1 (ρ * p.2) / ρ] : EuclideanSpace ℂ (Fin 2)) =
        !₂[-(I * (x.1 (T p) 0 + T.rotation p.1) / 2), ρ * k * secondValue (x.2 (T p))] := by
    ext i
    fin_cases i
    · simp [lineForm, hz]
      field_simp
    · simp [secondSection, mul_div_cancel_left₀ _ hρ', secondValue_apply]
  rw [h1, h2]
  refine pair_ext ?_ ?_
  · ext <;> simp [extendedSection_apply, pairValue_components, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    all_goals ring
  · ext <;> simp [extendedSection_apply, pairValue_components, firstValue_apply, secondValue_apply]
    all_goals ring

/-- The equations of `VortexLine.Basic` at the trivial vortex plus a pair `(x, y)`. -/
theorem line_one_eq {ν : ℝ → ℝ} {μ : ℝ → ℂ} {s : ℝ → ℂ → ℝ} {q α b : ℝ → ℂ → ℂ} (hκ : 0 < κ)
    (hρ : 0 < ρ) (hs : DifferentiableAt ℝ (fun p : ℝ × ℂ => s p.1 p.2) (t, z))
    (hq : DifferentiableAt ℝ (fun p : ℝ × ℂ => q p.1 p.2) (t, z))
    (hα : DifferentiableAt ℝ (fun p : ℝ × ℂ => α p.1 p.2) (t, z))
    (hb : DifferentiableAt ℝ (fun p : ℝ × ℂ => b p.1 p.2) (t, z)) :
    lineFirst κ (fun _ => 0) (fun _ => 1) ρ ν μ (fun t z => !₂[q t z / √(2 * κ), α t z - 1])
        (fun t z => !₂[I * s t z / (ρ * √(2 * κ)), b t z / ρ]) t z =
      !₂[I / √(2 * κ) * (deriv (fun t' => q t' z) t + fderiv ℝ (q t) z (flow (ν t) (μ t) z) -
          I * ν t * q t z + μ t * conj (q t z) - 2 * wirtingerBar (fun w => (s t w : ℂ)) z +
            2 * κ * conj (α t z) * b t z),
        I * (deriv (fun t' => α t' z) t + fderiv ℝ (α t) z (flow (ν t) (μ t) z) -
          I * s t z * α t z) - del (q t) (b t) z] ∧
    (lineSecond κ (fun _ => 0) (fun _ => 1) ρ ν μ (fun t z => !₂[q t z / √(2 * κ), α t z - 1])
        (fun t z => !₂[I * s t z / (ρ * √(2 * κ)), b t z / ρ]) t z 0).im = ρ / √(2 * κ) *
          (2 * (wirtinger (q t) z).im - κ * (1 - ‖α t z‖ ^ 2 + ‖b t z‖ ^ 2 / ρ ^ 2)) ∧
    lineSecond κ (fun _ => 0) (fun _ => 1) ρ ν μ (fun t z => !₂[q t z / √(2 * κ), α t z - 1])
        (fun t z => !₂[I * s t z / (ρ * √(2 * κ)), b t z / ρ]) t z 1 = (ρ ^ 2 * dbar (q t) (α t) z -
          I * (deriv (fun t' => b t' z) t + fderiv ℝ (b t) z (flow (ν t) (μ t) z) -
            I * (s t z + ν t) * b t z)) / ρ := by
  have g1 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℂ → V}
      (hf : DifferentiableAt ℝ f (t, z)) :
      DifferentiableAt ℝ (fun t' => f (t', z)) t ∧ DifferentiableAt ℝ (fun w => f (t, w)) z :=
    ⟨hf.comp t (f := fun t' => (t', z)) (by fun_prop),
      hf.comp z (f := fun w => (t, w)) (by fun_prop)⟩
  have g2 {f : ℂ → ℂ} (hf : DifferentiableAt ℝ f z) (c v : ℂ) :
      fderiv ℝ (fun w => f w / c) z v = fderiv ℝ f z v / c := by
    simp only [div_eq_mul_inv]
    rw [fderiv_mul_const hf]
    simp [mul_comm]
  have hs' := ofRealCLM.hasFDerivAt.comp z (g1 hs).2.hasFDerivAt
  have g3 (v : ℂ) : fderiv ℝ (fun w => (s t w : ℂ)) z v = (fderiv ℝ (s t) z v : ℝ) :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hs'.fderiv
  have g4 (c v : ℂ) : fderiv ℝ (fun w => I * (s t w : ℂ) / c) z v =
      I * (fderiv ℝ (s t) z v : ℝ) / c := by
    have h : DifferentiableAt ℝ (fun w => (s t w : ℂ)) z := hs'.differentiableAt
    rw [g2 (h.const_mul I), fderiv_const_mul h, ← g3]
    rfl
  have hk2 : √(2 * κ) ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
  have hk : (√(2 * κ) : ℂ) ^ 2 = 2 * κ := by exact_mod_cast hk2
  have hk3 : √(2 * κ) ≠ 0 := by positivity
  have hk' : (√(2 * κ) : ℂ) ≠ 0 := by exact_mod_cast hk3
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  simp only [lineFirst, lineSecond, transport, cotransport, linearised, adjointLinearised,
    bracketFirst, bracketSecond, translationMode, along_eq, del, dbar, wirtinger, wirtingerBar]
  generalize √(2 * κ) = k at hk hk' hk2 hk3
  have h1 : deriv (fun t' => (!₂[q t' z / k, α t' z - 1] : EuclideanSpace ℂ (Fin 2))) t =
      !₂[deriv (fun t' => q t' z) t / k, deriv (fun t' => α t' z) t] := by
    have h2 := (g1 hq).1.hasDerivAt.div_const (k : ℂ)
    have h3 := (g1 hα).1.hasDerivAt.sub_const 1
    refine ((fderiv_vec h2.differentiableAt h3.differentiableAt).2 1).trans ?_
    rw [fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv, h2.deriv, h3.deriv]
  have h4 : deriv (fun t' => (!₂[I * s t' z / (ρ * k), b t' z / ρ] : EuclideanSpace ℂ (Fin 2))) t =
      !₂[I * deriv (fun t' => s t' z) t / (ρ * k), deriv (fun t' => b t' z) t / ρ] := by
    have h2 := ((g1 hs).1.hasDerivAt.ofReal_comp.const_mul I).div_const (ρ * k : ℂ)
    have h3 := (g1 hb).1.hasDerivAt.div_const (ρ : ℂ)
    refine ((fderiv_vec h2.differentiableAt h3.differentiableAt).2 1).trans ?_
    rw [fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv, h2.deriv, h3.deriv]
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp [h1, g2 (g1 hq).2, g3, g4]
      field_simp
      linear_combination conj (α t z) * b t z * hk
    · simp [h1, g2 (g1 hb).2, fderiv_sub_const]
      field_simp
      ring
  · have h3 (r : ℝ) : (I * r / (ρ * k)).re = 0 := by
      rw [← ofReal_mul, div_ofReal_re]
      simp
    simp [h4, g2 (g1 hq).2, g4, h3, Complex.sq_norm, normSq_apply]
    field_simp
    linear_combination (ρ ^ 2 * ((α t z).re ^ 2 + (α t z).im ^ 2 - 1) -
      ((b t z).re ^ 2 + (b t z).im ^ 2)) * hk2
  · simp [h4, g2 (g1 hb).2, fderiv_sub_const]
    field_simp
    ring

variable [IsManifold (𝓡 3) ∞ Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ}

theorem eq_zero_of_pairValue {a c : ℝ} (ha : a ≠ 0) {X Y : EuclideanSpace ℂ (Fin 2)}
    (h : pairValue 0 !₂[(c : ℂ), 0] = a • pairValue X Y) : X = 0 ∧ (Y 0).im = 0 ∧ Y 1 = 0 := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (pairEquiv.injective (a₁ := (0, !₂[(c : ℂ), 0]))
    (h.trans (map_smul pairEquiv a (X, Y)).symm))
  refine ⟨(smul_eq_zero.1 h1.symm).resolve_left ha, ?_, ?_⟩
  · simpa [ha, eq_comm] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) => (v 0).im) h2
  · simpa [ha, eq_comm] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) h2

/-- The trivial vortex. -/
theorem isVortex_one (κ : ℝ) : IsVortex κ (fun _ => 0) fun _ => 1 where
  contDiff_connection := contDiff_const
  contDiff_section := contDiff_const
  dbar_eq_zero z := by simp [dbar, wirtingerBar]
  curvature_eq z := by simp [wirtinger]
  norm_le_one z := by simp
  integrable := by simp

namespace LinearTube.IsAdapted

variable (hT : T.IsAdapted he u v b)
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
include hT hdir

/-- The equations in the letters of the tube. -/
theorem equations (hκ : 0 < κ) (hρ : 0 < ρ) (hx : IsPath he u v b (2 * κ * ρ ^ 2) fun _ => x)
    (hz : ‖z‖ < T.radius * ρ) :
    deriv (fun t' => T.planeForm x ρ t' z) t +
        fderiv ℝ (T.planeForm x ρ t) z (flow (T.rotation t) (T.shear t) z) -
          I * T.rotation t * T.planeForm x ρ t z + T.shear t * conj (T.planeForm x ρ t z) -
        2 * wirtingerBar (fun w => (T.lineForm x ρ t w : ℂ)) z =
      -(2 * κ * conj (T.firstSection x ρ t z) * T.secondSection x ρ t z) ∧
    I * (deriv (fun t' => T.firstSection x ρ t' z) t +
        fderiv ℝ (T.firstSection x ρ t) z (flow (T.rotation t) (T.shear t) z) -
          I * T.lineForm x ρ t z * T.firstSection x ρ t z) =
      del (T.planeForm x ρ t) (T.secondSection x ρ t) z ∧
    2 * (wirtinger (T.planeForm x ρ t) z).im =
      κ * (1 - ‖T.firstSection x ρ t z‖ ^ 2 + ‖T.secondSection x ρ t z‖ ^ 2 / ρ ^ 2) ∧
    I * (deriv (fun t' => T.secondSection x ρ t' z) t +
        fderiv ℝ (T.secondSection x ρ t) z (flow (T.rotation t) (T.shear t) z) -
          I * (T.lineForm x ρ t z + T.rotation t) * T.secondSection x ρ t z) =
      ρ ^ 2 * dbar (T.planeForm x ρ t) (T.firstSection x ρ t) z := by
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hk : ρ * √(2 * κ) ≠ 0 := by positivity
  have hr' : √(2 * κ * ρ ^ 2) = ρ * √(2 * κ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hρ.le, mul_comm]
  obtain ⟨h1, h2⟩ := (isPath_const_iff_gradient (by positivity)).1 hx
  rw [hr'] at h2
  have hp : ‖((t, z / ρ) : ℝ × ℂ).2‖ < T.radius := by
    rwa [norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_lt_iff₀ hρ]
  obtain ⟨c, hc⟩ := hT.exists_gradient_eq (isVortex_one κ) hκ hρ hdir
    (w := (0, x.1, (ρ * √(2 * κ)) • x.2)) ⟨contMDiff_const, h1.1,
      ((ρ * √(2 * κ)) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp h1.2⟩
    (x := fun t z => !₂[T.planeForm x ρ t z / √(2 * κ), T.firstSection x ρ t z - 1])
    (y := fun t z => !₂[I * T.lineForm x ρ t z / (ρ * √(2 * κ)), T.secondSection x ρ t z / ρ])
    (fun p _ => extendedSection_eq hκ hρ p) hp
  have h3 : extendedSection (fun _ => c, (0 : MonopoleFloer.Field Y)) (T (t, z / ρ)) =
      pairValue 0 !₂[((-c : ℝ) : ℂ), 0] :=
    pair_ext (by ext <;> simp [extendedSection_apply, pairValue_components, imQ_re, imQ_imI,
      imQ_imJ, imQ_imK]) (by ext <;> simp [extendedSection_apply, pairValue_components])
  have hS : {p : ℝ × ℂ | ‖p.2‖ < T.radius * ρ} ∈ 𝓝 (t, z) :=
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hz
  obtain ⟨ds, dq, dα, db⟩ := contDiffOn_letters (T := T) h1 hρ
  obtain ⟨e1, e2, e3⟩ := line_one_eq (ν := T.rotation) (μ := T.shear) hκ hρ
    ((ds.contDiffAt hS).differentiableAt (by simp)) ((dq.contDiffAt hS).differentiableAt (by simp))
    ((dα.contDiffAt hS).differentiableAt (by simp)) ((db.contDiffAt hS).differentiableAt (by simp))
  rw [h2, orbitDirection_zero, add_zero, h3] at hc
  simp only [mul_div_cancel₀ z hρ'] at hc
  obtain ⟨h4, h5, h6⟩ := eq_zero_of_pairValue hk hc
  have h7 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) (e1.symm.trans h4)
  have h8 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) (e1.symm.trans h4)
  have hk' : √(2 * κ) ≠ 0 := by positivity
  have hk'' : (√(2 * κ) : ℂ) ≠ 0 := by exact_mod_cast hk'
  refine ⟨?_, sub_eq_zero.1 h8, ?_, ?_⟩
  · exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.1 h7).resolve_left (div_ne_zero I_ne_zero hk''))
  · exact sub_eq_zero.1 ((mul_eq_zero.1 (e2.symm.trans h5)).resolve_left (div_ne_zero hρ.ne' hk'))
  · exact (sub_eq_zero.1 ((div_eq_zero_iff.1 (e3.symm.trans h6)).resolve_right hρ')).symm

/-- The covariant derivative of spinors in a tube. -/
theorem spinorDeriv_eq (hp : ‖p.2‖ < T.radius) (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ])
    (k : Fin 3) :
    (secondValue ψ = 0 → firstValue (spinorDeriv he u (T p) a ψ dψ k) = firstValue (dψ k) +
      I * ((a k + ![T.rotation p.1, 0, 0] k) / 2 : ℝ) * firstValue ψ) ∧
    (firstValue ψ = 0 → secondValue (spinorDeriv he u (T p) a ψ dψ k) = secondValue (dψ k) +
      I * ((a k - ![T.rotation p.1, 0, 0] k) / 2 : ℝ) * secondValue ψ) := by
  have h1 := frameDeriv_eq_zero (f := fun y => imQ (direction he u y))
    ((imQCLM.contMDiff.comp hdir).mdifferentiableAt (by simp))
    (fun p hp => congrArg imQ (hT.direction_eq p hp)) hp
  have h2 (k : Fin 3) : (spinCoeff he k (T p)).re = 0 ∧
      (spinCoeff he k (T p)).imI = frameLeviCivitaCoeff he k 1 2 (T p) ∧
      (spinCoeff he k (T p)).imJ = frameLeviCivitaCoeff he k 2 0 (T p) ∧
      (spinCoeff he k (T p)).imK = frameLeviCivitaCoeff he k 0 1 (T p) := ⟨rfl, rfl, rfl, rfl⟩
  constructor
  · intro h
    obtain ⟨h3, h4⟩ : ψ.re = 0 ∧ ψ.imI = 0 := Complex.ext_iff.1 h
    fin_cases k <;> apply Complex.ext <;> simp [spinorDeriv, firstValue_apply, h1, h2, h3, h4,
      frameLeviCivitaCoeff, structureFunction_apply hp, hT.direction_eq p hp, imQ_re, imQ_imI,
      imQ_imJ, imQ_imK, flow]
    all_goals ring
  · intro h
    obtain ⟨h3, h4⟩ : ψ.imJ = 0 ∧ -ψ.imK = 0 := Complex.ext_iff.1 h
    rw [neg_eq_zero] at h4
    fin_cases k <;> apply Complex.ext <;> simp [spinorDeriv, secondValue_apply, h1, h2, h3, h4,
      frameLeviCivitaCoeff, structureFunction_apply hp, hT.direction_eq p hp, imQ_re, imQ_imI,
      imQ_imJ, imQ_imK, flow]
    all_goals ring

/-- The covariant derivatives of the parts of a spinor in a tube. -/
theorem covariantPath_eq (hx : IsSmoothField x) (hp : ‖p.2‖ < T.radius) (k : Fin 3) :
    firstValue (covariantPath he u (fun _ => x.1) (some k) (alphaPath he u v fun _ => x) 0 (T p)) =
      fderiv ℝ (fun p => firstValue (x.2 (T p))) p (T.field k p) +
        I * ((x.1 (T p) k + ![T.rotation p.1, 0, 0] k) / 2 : ℝ) * firstValue (x.2 (T p)) ∧
    secondValue (covariantPath he u (fun _ => x.1) (some k) (betaPath he u v fun _ => x) 0 (T p)) =
      fderiv ℝ (fun p => secondValue (x.2 (T p))) p (T.field k p) +
        I * ((x.1 (T p) k - ![T.rotation p.1, 0, 0] k) / 2 : ℝ) * secondValue (x.2 (T p)) := by
  have key (A : Y → ℍ[ℝ]) {L : ℍ[ℝ] → ℍ[ℝ]} (hL : ContDiff ℝ ∞ L) {l : ℍ[ℝ] →L[ℝ] ℂ}
      (hl : ∀ φ, l (L φ) = l φ)
      (hA : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → A (T p) = L (x.2 (T p))) :
      l (frameDeriv e k A (T p)) = fderiv ℝ (fun p => l (x.2 (T p))) p (T.field k p) := by
    have h1 := (hx.2.contMDiffAt.comp p (contMDiffAt hp)).contDiffAt
    have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A (T p) := by
      refine contMDiffAt_of_comp he hp ((hL.contDiffAt.comp p h1).congr_of_eventuallyEq ?_)
      filter_upwards [eventually_lt hp] with p' hp' using hA p' hp'
    have h3 := h2.mdifferentiableAt (by simp)
    have h4 : (fun p => l (A (T p))) =ᶠ[𝓝 p] fun p => l (x.2 (T p)) := by
      filter_upwards [eventually_lt hp] with p' hp'
      rw [hA p' hp', hl]
    rw [← frameDeriv_clm_apply e k l h3, frameDeriv_apply _ hp, h4.fderiv_eq]
    exact l.differentiableAt.mdifferentiableAt.comp _ h3
  have hα (p : ℝ × ℂ) (hp : ‖p.2‖ < T.radius) : alphaPath he u v (fun _ => x) 0 (T p) =
      alphaPart ![1, 0, 0] ![-1, 0, 0] (x.2 (T p)) := by
    rw [alphaPath, hT.field_eq p hp, hT.direction_eq p hp]
  have hβ (p : ℝ × ℂ) (hp : ‖p.2‖ < T.radius) : betaPath he u v (fun _ => x) 0 (T p) =
      betaPart ![1, 0, 0] ![-1, 0, 0] (x.2 (T p)) := by
    rw [betaPath, hT.field_eq p hp, hT.direction_eq p hp]
  constructor
  · rw [covariantPath_some, (hT.spinorDeriv_eq hdir hp _ _ _ k).1, hα p hp, values_alphaPart.1,
      key _ _ (fun _ => values_alphaPart.1) hα]
    · unfold alphaPart
      fun_prop
    · rw [hα p hp, values_alphaPart.2]
  · rw [covariantPath_some, (hT.spinorDeriv_eq hdir hp _ _ _ k).2, hβ p hp, values_betaPart.1,
      key _ _ (fun _ => values_betaPart.1) hβ]
    · unfold betaPart
      fun_prop
    · rw [hβ p hp, values_betaPart.2]

/-- The covariant derivatives in the letters of the tube. -/
theorem letters_eq (hx : IsSmoothField x) (hρ : 0 < ρ) (hz : ‖z‖ < T.radius * ρ) :
    ∃ c d : Fin 3 → ℂ,
      (∀ k, ‖c k‖ ≤ gradientNorm he u (fun _ => x.1) (alphaPath he u v fun _ => x) 0
        (T (t, z / ρ))) ∧
      (∀ k, ‖d k‖ ≤ gradientNorm he u (fun _ => x.1) (betaPath he u v fun _ => x) 0
        (T (t, z / ρ))) ∧
      ρ * del (T.planeForm x ρ t) (T.firstSection x ρ t) z = c 1 - I * c 2 ∧
      del (T.planeForm x ρ t) (T.secondSection x ρ t) z = d 1 - I * d 2 ∧
      dbar (T.planeForm x ρ t) (T.secondSection x ρ t) z = d 1 + I * d 2 ∧
      deriv (fun t' => T.secondSection x ρ t' z) t +
        fderiv ℝ (T.secondSection x ρ t) z (flow (T.rotation t) (T.shear t) z) -
          I * (T.lineForm x ρ t z + T.rotation t) * T.secondSection x ρ t z = ρ * d 0 := by
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hp : ‖((t, z / ρ) : ℝ × ℂ).2‖ < T.radius := by
    rwa [norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_lt_iff₀ hρ]
  have h1 (k : Fin 3) := hT.covariantPath_eq hdir hx hp k
  have h2 (l : ℍ[ℝ] →L[ℝ] ℂ) : DifferentiableAt ℝ (fun w => l (x.2 (T (t, w / ρ)))) z ∧
      ∀ (s : ℝ) (w : ℂ), fderiv ℝ (fun p => l (x.2 (T p))) (t, z / ρ) (s, w) =
        s • deriv (fun t' => l (x.2 (T (t', z / ρ)))) t +
          ρ • fderiv ℝ (fun w => l (x.2 (T (t, w / ρ)))) z w := by
    have h3 := l.contDiff.contDiffAt.comp _
      (hx.2.contMDiffAt.comp ((t, z / ρ) : ℝ × ℂ) (contMDiffAt hp)).contDiffAt
    have h4 := fderiv_scaled (f := fun t w => l (x.2 (T (t, w / ρ)))) (p := (t, z / ρ)) hρ.ne'
      (by simp only [mul_div_cancel_left₀ _ hρ']; exact h3.differentiableAt (by simp))
    simpa only [mul_div_cancel_left₀ _ hρ', mul_div_cancel₀ _ hρ'] using h4
  have h3 (w : ℂ) : fderiv ℝ (T.secondSection x ρ t) z w =
      ρ * fderiv ℝ (fun w => secondValue (x.2 (T (t, w / ρ)))) z w := by
    change fderiv ℝ (fun w => (ρ : ℂ) * secondValue (x.2 (T (t, w / ρ)))) z w = _
    rw [fderiv_const_mul (h2 _).1]
    rfl
  have h4 : deriv (fun t' => T.secondSection x ρ t' z) t =
      ρ * deriv (fun t' => secondValue (x.2 (T (t', z / ρ)))) t := deriv_const_mul_field _
  have h5 (t : ℝ) (z : ℂ) : T.firstSection x ρ t z = firstValue (x.2 (T (t, z / ρ))) := rfl
  have h6 (t : ℝ) (z : ℂ) : T.secondSection x ρ t z = ρ * secondValue (x.2 (T (t, z / ρ))) := rfl
  have h7 : ρ * fderiv ℝ (fun w => secondValue (x.2 (T (t, w / ρ)))) z
      (flow (T.rotation t) (T.shear t) (z / ρ)) =
        fderiv ℝ (fun w => secondValue (x.2 (T (t, w / ρ)))) z
          (flow (T.rotation t) (T.shear t) z) := by
    rw [← real_smul, ← map_smul, ← flow_ofReal_mul, mul_div_cancel₀ _ hρ']
  refine ⟨_, _, fun k => norm_values_le.1.trans (norm_covariantPath_le (some k) 0 _),
    fun k => norm_values_le.2.trans (norm_covariantPath_le (some k) 0 _), ?_, ?_, ?_, ?_⟩
  · rw [(h1 1).1, (h1 2).1]
    simp [field, (h2 _).2, del, wirtinger, planeForm, ← h5, Complex.conj_ofNat]
    field_simp
    ring
  · rw [(h1 1).2, (h1 2).2]
    simp [field, (h2 _).2, del, wirtinger, planeForm, h3, h6, Complex.conj_ofNat]
    field_simp
    ring
  · rw [(h1 1).2, (h1 2).2]
    simp [field, (h2 _).2, dbar, wirtingerBar, planeForm, h3, h6]
    field_simp
    ring
  · rw [h4, (h1 0).2]
    simp [field, (h2 _).2, h3, h6, h7, lineForm]
    ring

omit hdir in
/-- The lengths of the parts of a spinor in the letters of the tube. -/
theorem norm_letters (hρ : 0 < ρ) (hz : ‖z‖ < T.radius * ρ) :
    ‖alphaPath he u v (fun _ => x) 0 (T (t, z / ρ))‖ = ‖T.firstSection x ρ t z‖ ∧
      ρ * ‖betaPath he u v (fun _ => x) 0 (T (t, z / ρ))‖ = ‖T.secondSection x ρ t z‖ := by
  have hp : ‖((t, z / ρ) : ℝ × ℂ).2‖ < T.radius := by
    rwa [norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_lt_iff₀ hρ]
  have h1 := norm_sq_values (φ := alphaPart ![1, 0, 0] ![-1, 0, 0] (x.2 (T (t, z / ρ))))
  have h2 := norm_sq_values (φ := betaPart ![1, 0, 0] ![-1, 0, 0] (x.2 (T (t, z / ρ))))
  rw [values_alphaPart.1, values_alphaPart.2, norm_zero, zero_pow two_ne_zero, add_zero,
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h1
  rw [values_betaPart.1, values_betaPart.2, norm_zero, zero_pow two_ne_zero, zero_add,
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h2
  rw [alphaPath, betaPath, hT.field_eq _ hp, hT.direction_eq _ hp, ← h1, ← h2, secondSection,
    norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
  exact ⟨rfl, rfl⟩

end LinearTube.IsAdapted

/-- **Solutions in a tube**: a solution on the manifold gives one in the letters of the tube. -/
theorem LinearTube.IsAdapted.exists_isTubeSolution {T : LinearTube e} (hT : T.IsAdapted he u v b)
    (hκ : 0 < κ) (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (K : ℝ) :
    ∃ K' : ℝ, ∀ ρ r : ℝ, 1 ≤ ρ → r = 2 * κ * ρ ^ 2 → ∀ x : MonopoleFloer.Field Y,
      IsPath he u v b r (fun _ => x) →
      (∀ y, ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 ≤ 1 + K / r) →
      (∀ y, r * ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2 ≤
        K * (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 + K / r)) →
      (∀ y, gradientNorm he u (fun _ => x.1) (alphaPath he u v fun _ => x) 0 y ^ 2 ≤
        K * r * (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 + K / r)) →
      (∀ y, gradientNorm he u (fun _ => x.1) (betaPath he u v fun _ => x) 0 y ≤ K) →
      IsTubeSolution κ K' ρ (T.radius * ρ) T.rotation T.shear (T.lineForm x ρ) (T.planeForm x ρ)
        (T.firstSection x ρ) (T.secondSection x ρ) := by
  set C := |K| * (2 + 8 * κ + 1 / (2 * κ)) with hC
  refine ⟨C, ?_⟩
  rintro ρ _ hρ1 rfl x hx h1 h2 h3 h4
  have hρ : 0 < ρ := by linarith
  have hC1 : |K| * 2 ≤ C ∧ |K| * (8 * κ) ≤ C ∧ |K| / (2 * κ) ≤ C := by
    have e1 : 0 ≤ |K| * (8 * κ) := by positivity
    have e2 : 0 ≤ |K| / (2 * κ) := by positivity
    have e3 : C = |K| * 2 + |K| * (8 * κ) + |K| / (2 * κ) := by
      rw [hC]
      ring
    have e4 := abs_nonneg K
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hC0 : 0 ≤ C := by positivity
  have hK : K / (2 * κ * ρ ^ 2) ≤ C / ρ ^ 2 := by
    rw [← div_div]
    have h5 : K / (2 * κ) ≤ |K| / (2 * κ) := by
      gcongr
      exact le_abs_self K
    gcongr
    exact h5.trans hC1.2.2
  obtain ⟨ds, dq, dα, db⟩ := contDiffOn_letters (T := T) ((isPath_const_iff).1 hx).1 hρ
  have n1 (t : ℝ) (z : ℂ) (hz : ‖z‖ < T.radius * ρ) := hT.norm_letters (x := x) (t := t) hρ hz
  have hA (t : ℝ) (z : ℂ) (hz : ‖z‖ < T.radius * ρ) {D a : ℝ} (hD : |D| ≤ C)
      (ha : a ≤ D * (1 - ‖T.firstSection x ρ t z‖ ^ 2 + K / (2 * κ * ρ ^ 2))) :
      a ≤ C * (1 - ‖T.firstSection x ρ t z‖ ^ 2 + C / ρ ^ 2) := by
    have h5 := h1 (T (t, z / ρ))
    rw [(n1 t z hz).1] at h5
    refine ha.trans ((mul_le_mul_of_nonneg_right ((le_abs_self D).trans hD) (by linarith)).trans ?_)
    gcongr
  exact
    { contDiffOn_line := ds
      contDiffOn_connection := dq
      contDiffOn_first := dα
      contDiffOn_second := db
      curvature_line := fun t z hz => (hT.equations hdir hκ hρ hx hz).1
      deriv_first := fun t z hz => (hT.equations hdir hκ hρ hx hz).2.1
      curvature_plane := fun t z hz => (hT.equations hdir hκ hρ hx hz).2.2.1
      deriv_second := fun t z hz => (hT.equations hdir hκ hρ hx hz).2.2.2
      norm_first_sq_le := fun t z hz => by
        rw [← (n1 t z hz).1]
        exact (h1 _).trans (by linarith)
      norm_second_sq_le := fun t z hz => by
        refine hA t z hz (D := K / (2 * κ)) ?_ ?_
        · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * κ)]
          exact hC1.2.2
        · have h5 := h2 (T (t, z / ρ))
          rw [(n1 t z hz).1] at h5
          rw [← (n1 t z hz).2, mul_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          linarith
      norm_del_first_sq_le := fun t z hz => by
        refine hA t z hz (D := K * (8 * κ)) ?_ ?_
        · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * κ)]
          exact hC1.2.1
        · obtain ⟨c, d, hc, hd, e1, e2, e3, e4⟩ :=
            hT.letters_eq hdir ((isPath_const_iff).1 hx).1 hρ hz (t := t)
          have h5 := h3 (T (t, z / ρ))
          rw [(n1 t z hz).1] at h5
          have h6 := norm_sub_le (c 1) (I * c 2)
          rw [norm_mul, norm_I, one_mul, ← e1, norm_mul, norm_real, Real.norm_of_nonneg hρ.le] at h6
          have h7 := pow_le_pow_left₀ (by positivity) (h6.trans (add_le_add (hc 1) (hc 2))) 2
          refine le_of_mul_le_mul_left (a := ρ ^ 2) ?_ (by positivity)
          linarith
      norm_dbar_first_le := fun t z hz => by
        obtain ⟨c, d, hc, hd, e1, e2, e3, e4⟩ :=
          hT.letters_eq hdir ((isPath_const_iff).1 hx).1 hρ hz (t := t)
        have h5 := (hT.equations hdir hκ hρ hx hz (t := t)).2.2.2
        rw [e4] at h5
        have h6 := congrArg norm h5
        rw [norm_mul, norm_I, one_mul, norm_mul, norm_mul, norm_pow, norm_real,
          Real.norm_of_nonneg hρ.le] at h6
        have h7 := (hd 0).trans ((h4 _).trans (le_abs_self K))
        rw [le_div_iff₀ hρ]
        refine le_of_mul_le_mul_left (a := ρ) ?_ hρ
        nlinarith [hC1.1, abs_nonneg K]
      norm_second_deriv_le := fun t z hz => by
        obtain ⟨c, d, hc, hd, e1, e2, e3, e4⟩ :=
          hT.letters_eq hdir ((isPath_const_iff).1 hx).1 hρ hz (t := t)
        have h5 (k : Fin 3) : ‖d k‖ ≤ |K| := (hd k).trans ((h4 _).trans (le_abs_self K))
        have h6 := norm_sub_le (d 1) (I * d 2)
        have h7 := norm_add_le (d 1) (I * d 2)
        rw [norm_mul, norm_I, one_mul] at h6 h7
        rw [e2, e3]
        constructor <;> linarith [h5 1, h5 2, hC1.1] }

end SeibergWitten.VortexLine
