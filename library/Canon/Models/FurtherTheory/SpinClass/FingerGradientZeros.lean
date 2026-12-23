/-
The zeros of the gradient-like field on the product of the two-sphere and the circle.
-/
import Canon.HeegaardFloer.SpinClass
import Canon.Models.FurtherTheory.SpinClass.FingerGradientField

/-!
# The zeros are standard

Over the pole `σ e₂` and the point `ν = ±1` of the circle the stereographic coordinates of the
sphere and the half-angle tangent of the circle read the field as the linear field with the
factors `-σ, -σ, ν σ`.

## Main results

* `FurtherTheory.FingerGradient.hasStandardZero`: the zero at a point over a pole.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Real Module
open HeegaardFloer
open HeegaardFloer.SphereCircleModel (Space)

noncomputable section

namespace FurtherTheory.FingerGradient

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

variable {σ ν : ℝ}

/-- The coordinates about the zero over `σ e₂` and `ν`. -/
def zeroCoord (σ ν : ℝ) (v : E3 × ℂ) : E3 :=
  !₂[v.1 0 / (1 + σ * v.1 2), v.1 1 / (1 + σ * v.1 2), v.2.im / (1 + ν * v.2.re)]

/-- The square of the radius in the first two coordinates. -/
def radiusSq (u : E3) : ℝ := u 0 ^ 2 + u 1 ^ 2

/-- The point of the sphere with given coordinates. -/
def zeroInvSphere (σ : ℝ) (u : E3) : E3 :=
  !₂[2 * u 0 / (1 + radiusSq u), 2 * u 1 / (1 + radiusSq u),
    σ * (1 - radiusSq u) / (1 + radiusSq u)]

/-- The point of the circle with a given coordinate. -/
def zeroInvCircle (ν : ℝ) (u : E3) : ℂ :=
  (ν * (1 - u 2 ^ 2) / (1 + u 2 ^ 2) : ℝ) + (2 * u 2 / (1 + u 2 ^ 2) : ℝ) * Complex.I

theorem zeroInvSphere_mem (hσ : σ = 1 ∨ σ = -1) (u : E3) :
    zeroInvSphere σ u ∈ sphere (0 : E3) 1 := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hd : 0 < 1 + radiusSq u := by unfold radiusSq; positivity
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, sqrt_eq_one]
  simp [zeroInvSphere, Fin.sum_univ_three]
  field_simp
  unfold radiusSq at *
  linear_combination (1 - (u 0 ^ 2 + u 1 ^ 2)) ^ 2 * hσ2

theorem zeroInvCircle_mem (hν : ν = 1 ∨ ν = -1) (u : E3) :
    zeroInvCircle ν u ∈ sphere (0 : ℂ) 1 := by
  have hν2 : ν ^ 2 = 1 := by rcases hν with rfl | rfl <;> norm_num
  rw [mem_sphere_zero_iff_norm, zeroInvCircle, Complex.norm_add_mul_I, sqrt_eq_one]
  field_simp
  linear_combination (1 - u 2 ^ 2) ^ 2 * hν2

/-- The point of the product with given coordinates. -/
def zeroInv (hσ : σ = 1 ∨ σ = -1) (hν : ν = 1 ∨ ν = -1) (u : E3) : Space :=
  (⟨zeroInvSphere σ u, zeroInvSphere_mem hσ u⟩,
    ⟨zeroInvCircle ν u, zeroInvCircle_mem hν u⟩)

theorem contMDiff_zeroInv (hσ : σ = 1 ∨ σ = -1) (hν : ν = 1 ∨ ν = -1) :
    ContMDiff 𝓘(ℝ, E3) (𝓡 3) ∞ (zeroInv hσ hν) := by
  have := Fact.mk Complex.finrank_real_complex
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hu : ∀ i, ContDiff ℝ ∞ fun u : E3 => u i :=
    fun i => (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff
  have hr : ContDiff ℝ ∞ radiusSq := ((hu 0).pow 2).add ((hu 1).pow 2)
  have hd : ∀ u : E3, 1 + radiusSq u ≠ 0 := fun u => by unfold radiusSq; positivity
  have h1 : ContDiff ℝ ∞ (zeroInvSphere σ) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [(contDiff_const.mul (hu 0)).div (contDiff_const.add hr) hd,
      (contDiff_const.mul (hu 1)).div (contDiff_const.add hr) hd,
      (contDiff_const.mul (contDiff_const.sub hr)).div (contDiff_const.add hr) hd]
  have h2 : ContDiff ℝ ∞ (zeroInvCircle ν) := by
    have hq : ∀ u : E3, 1 + u 2 ^ 2 ≠ 0 := fun u => by positivity
    exact (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (contDiff_const.sub
      ((hu 2).pow 2))).div (contDiff_const.add ((hu 2).pow 2)) hq)).add
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (hu 2)).div
        (contDiff_const.add ((hu 2).pow 2)) hq)).mul contDiff_const)
  exact SphereCircleModel.contMDiff_ofProd.comp
    ((h1.contMDiff.codRestrict_sphere fun u => zeroInvSphere_mem hσ u).prodMk
      (h2.contMDiff.codRestrict_sphere fun u => zeroInvCircle_mem hν u))

/-- The domain of the coordinates. -/
def zeroDomain (σ ν : ℝ) : Set Space :=
  {p | 3 / 4 < σ * (incl p).1 2 ∧ 0 < ν * (incl p).2.re}

theorem isOpen_zeroDomain (σ ν : ℝ) : IsOpen (zeroDomain σ ν) := by
  have hc := contMDiff_incl.continuous
  exact (isOpen_lt continuous_const
    (by fun_prop : Continuous fun p : Space => σ * (incl p).1 2)).inter
      (isOpen_lt continuous_const (by fun_prop : Continuous fun p : Space => ν * (incl p).2.re))

theorem contDiffAt_zeroCoord {v : E3 × ℂ} (h1 : 1 + σ * v.1 2 ≠ 0) (h2 : 1 + ν * v.2.re ≠ 0) :
    ContDiffAt ℝ ∞ (zeroCoord σ ν) v := by
  have hx : ∀ i, ContDiff ℝ ∞ fun v : E3 × ℂ => v.1 i :=
    fun i => (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have hre : ContDiff ℝ ∞ fun v : E3 × ℂ => v.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun v : E3 × ℂ => v.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  exacts [(hx 0).contDiffAt.div (contDiff_const.add (contDiff_const.mul (hx 2))).contDiffAt h1,
    (hx 1).contDiffAt.div (contDiff_const.add (contDiff_const.mul (hx 2))).contDiffAt h1,
    him.contDiffAt.div (contDiff_const.add (contDiff_const.mul hre)).contDiffAt h2]

theorem angleSpeed_eq (hσ : σ = 1 ∨ σ = -1) {p : Space} (hp : 3 / 4 < σ * (incl p).1 2) :
    angleSpeed (incl p) = σ * (incl p).2.im := by
  rcases hσ with rfl | rfl
  · rw [angleSpeed, cut_eq_one (by linarith), turnSpeed_eq_zero (Or.inr (by linarith))]
    ring
  · rw [angleSpeed, cut_eq_neg_one (by linarith), turnSpeed_eq_zero (Or.inl (by linarith))]
    ring

/-- The derivative of the coordinates along the field. -/
theorem fderiv_zeroCoord (hσ : σ = 1 ∨ σ = -1) (hν : ν = 1 ∨ ν = -1) {p : Space}
    (hp : p ∈ zeroDomain σ ν) (i : Fin 3) :
    fderiv ℝ (zeroCoord σ ν) (incl p) (velocity (incl p)) i =
      (![-σ, -σ, ν * σ] : Fin 3 → ℝ) i * zeroCoord σ ν (incl p) i := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hν2 : ν ^ 2 = 1 := by rcases hν with rfl | rfl <;> norm_num
  have hA := angleSpeed_eq hσ hp.1
  have hs := sum_sq_circle p
  set v := incl p
  have hd1 : 1 + σ * v.1 2 ≠ 0 := by linarith [hp.1]
  have hd2 : 1 + ν * v.2.re ≠ 0 := by linarith [hp.2]
  -- the line through `v` in the direction of the velocity
  have hl : HasDerivAt (fun t : ℝ => v + t • velocity v) (velocity v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (velocity v)).const_add v
  have hd := ((contDiffAt_zeroCoord hd1 hd2).differentiableAt (by simp)).hasFDerivAt
  have hline := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := zeroCoord σ ν) (by simpa using hd) hl
  have hcoord := (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have hx : ∀ j, HasDerivAt (fun t : ℝ => (v + t • velocity v).1 j) (climb v.1 j) 0 := fun j => by
    simpa [velocity] using (hasDerivAt_mul_const (climb v.1 j)).const_add (v.1 j)
  have hre : HasDerivAt (fun t : ℝ => (v + t • velocity v).2.re) (-(σ * v.2.im * v.2.im)) 0 := by
    simpa [velocity, hA] using (hasDerivAt_mul_const (-(σ * v.2.im * v.2.im))).const_add v.2.re
  have him : HasDerivAt (fun t : ℝ => (v + t • velocity v).2.im) (σ * v.2.im * v.2.re) 0 := by
    simpa [velocity, hA] using (hasDerivAt_mul_const (σ * v.2.im * v.2.re)).const_add v.2.im
  fin_cases i
  · refine (hcoord.unique ((hx 0).div (((hx 2).const_mul σ).const_add 1)
      (by simpa using hd1))).trans ?_
    simp [zeroCoord, climb]
    rcases hσ with rfl | rfl <;> simp [← sub_eq_add_neg] at hd1 ⊢ <;> field_simp <;> ring
  · refine (hcoord.unique ((hx 1).div (((hx 2).const_mul σ).const_add 1)
      (by simpa using hd1))).trans ?_
    simp [zeroCoord, climb]
    rcases hσ with rfl | rfl <;> simp [← sub_eq_add_neg] at hd1 ⊢ <;> field_simp <;> ring
  · refine (hcoord.unique (him.div ((hre.const_mul ν).const_add 1)
      (by simpa using hd2))).trans ?_
    simp [zeroCoord]
    rcases hν with rfl | rfl <;> simp [← sub_eq_add_neg] at hd2 ⊢ <;> field_simp
    · linear_combination σ * v.2.im * hs
    · linear_combination -(σ * v.2.im) * hs

/-- **The zero over a pole is standard.** -/
theorem hasStandardZero (hσ : σ = 1 ∨ σ = -1) (hν : ν = 1 ∨ ν = -1) {p : Space}
    (hp : incl p = (EuclideanSpace.single 2 σ, (ν : ℂ))) {k : ℕ} (ρ : Equiv.Perm (Fin 3))
    (hk : ∀ i : Fin 3, (if (i : ℕ) < k then (-1 : ℝ) else 1) =
      (![-σ, -σ, ν * σ] : Fin 3 → ℝ) (ρ i)) :
    IsGeneratorSpinClass.HasStandardZero field p k := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hν2 : ν * ν = 1 := by rcases hν with rfl | rfl <;> norm_num
  let ρ₁ : E3 → E3 := fun z => WithLp.toLp 2 fun i => z (ρ i)
  let ρ₂ : E3 → E3 := fun z => WithLp.toLp 2 fun i => z (ρ.symm i)
  have hρ₁ : ContDiff ℝ ∞ ρ₁ := contDiff_piLp' 2 fun i => contDiff_piLp_apply 2
  have hρ₂ : ContDiff ℝ ∞ ρ₂ := contDiff_piLp' 2 fun i => contDiff_piLp_apply 2
  have hfwd : ∀ q ∈ zeroDomain σ ν, ContDiffAt ℝ ∞ (fun v => ρ₁ (zeroCoord σ ν v)) (incl q) :=
    fun q hq => hρ₁.contDiffAt.comp _ (contDiffAt_zeroCoord (by linarith [hq.1])
      (by linarith [hq.2]))
  let e : OpenPartialHomeomorph Space E3 :=
    { toFun := fun q => ρ₁ (zeroCoord σ ν (incl q))
      invFun := fun u => zeroInv hσ hν (ρ₂ u)
      source := zeroDomain σ ν
      target := {u | radiusSq (ρ₂ u) < 1 / 7 ∧ ρ₂ u 2 ^ 2 < 1}
      map_source' := fun q hq => by
        have h1 : 0 < 1 + σ * (incl q).1 2 := by linarith [hq.1]
        have h2 : 0 < 1 + ν * (incl q).2.re := by linarith [hq.2]
        have hs := sum_sq q
        have hc := sum_sq_circle q
        have e21 : ρ₂ (ρ₁ (zeroCoord σ ν (incl q))) = zeroCoord σ ν (incl q) := by
          ext i; simp [ρ₁, ρ₂]
        rw [mem_ofPred_eq, e21]
        simp only [radiusSq, zeroCoord, div_pow, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        refine ⟨?_, ?_⟩
        · rw [← add_div, div_lt_iff₀ (by positivity)]
          nlinarith [hq.1]
        · rw [div_lt_one (by positivity)]
          nlinarith [hq.2]
      map_target' := fun u hu => by
        have hr : 0 ≤ radiusSq (ρ₂ u) := by unfold radiusSq; positivity
        refine ⟨?_, ?_⟩
        · show 3 / 4 < σ * zeroInvSphere σ (ρ₂ u) 2
          simp only [zeroInvSphere, Matrix.cons_val]
          rw [show σ * (σ * (1 - radiusSq (ρ₂ u)) / (1 + radiusSq (ρ₂ u))) =
            σ * σ * (1 - radiusSq (ρ₂ u)) / (1 + radiusSq (ρ₂ u)) by ring, hσ2, one_mul,
            lt_div_iff₀ (by linarith)]
          linarith [hu.1]
        · show 0 < ν * (zeroInvCircle ν (ρ₂ u)).re
          simp only [zeroInvCircle, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
          rw [← mul_div_assoc, ← mul_assoc, hν2, one_mul]
          exact div_pos (by linarith [hu.2]) (by positivity)
      left_inv' := fun q hq => by
        have h1 : 0 < 1 + σ * (incl q).1 2 := by linarith [hq.1]
        have h2 : 0 < 1 + ν * (incl q).2.re := by linarith [hq.2]
        have hs := sum_sq q
        have hc := sum_sq_circle q
        have e21 : ρ₂ (ρ₁ (zeroCoord σ ν (incl q))) = zeroCoord σ ν (incl q) := by
          ext i; simp [ρ₁, ρ₂]
        show zeroInv hσ hν (ρ₂ (ρ₁ _)) = q
        rw [e21]
        have hr : radiusSq (zeroCoord σ ν (incl q)) =
            (1 - σ * (incl q).1 2) / (1 + σ * (incl q).1 2) := by
          simp only [radiusSq, zeroCoord, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow]
          rw [← add_div, div_eq_div_iff (by positivity) h1.ne']
          linear_combination (1 + σ * (incl q).1 2) * (hs + (incl q).1 2 ^ 2 * hσ2)
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show zeroInvSphere σ _ = (incl q).1
          ext i
          simp only [zeroInvSphere, hr]
          fin_cases i
          · simp [zeroCoord]
            field_simp
            ring
          · simp [zeroCoord]
            field_simp
            ring
          · simp
            field_simp
            linear_combination 2 * (incl q).1 2 * hσ2
        · show zeroInvCircle ν _ = (incl q).2
          have ht : zeroCoord σ ν (incl q) 2 = (incl q).2.im / (1 + ν * (incl q).2.re) := by
            simp [zeroCoord]
          have ht2 : (zeroCoord σ ν (incl q) 2) ^ 2 =
              (1 - ν * (incl q).2.re) / (1 + ν * (incl q).2.re) := by
            rw [ht, div_pow, div_eq_div_iff (by positivity) h2.ne']
            linear_combination (1 + ν * (incl q).2.re) * (hc + (incl q).2.re ^ 2 * hν2)
          refine Complex.ext ?_ ?_
          · simp only [zeroInvCircle, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
              add_zero, ht2]
            field_simp
            linear_combination 2 * (incl q).2.re * hν2
          · simp only [zeroInvCircle, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add,
              add_zero, ht2]
            rw [ht]
            field_simp
            ring
      right_inv' := fun u _ => by
        have hd : 0 < 1 + radiusSq (ρ₂ u) := by unfold radiusSq; positivity
        have hq : (0 : ℝ) < 1 + ρ₂ u 2 ^ 2 := by positivity
        show ρ₁ (zeroCoord σ ν (zeroInvSphere σ (ρ₂ u), zeroInvCircle ν (ρ₂ u))) = u
        have hz : zeroCoord σ ν (zeroInvSphere σ (ρ₂ u), zeroInvCircle ν (ρ₂ u)) = ρ₂ u := by
          have e1 : 1 + σ * (σ * (1 - radiusSq (ρ₂ u)) / (1 + radiusSq (ρ₂ u))) =
              2 / (1 + radiusSq (ρ₂ u)) := by
            field_simp
            linear_combination (1 - radiusSq (ρ₂ u)) * hσ2
          have e2 : 1 + ν * (ν * (1 - ρ₂ u 2 ^ 2) / (1 + ρ₂ u 2 ^ 2)) =
              2 / (1 + ρ₂ u 2 ^ 2) := by
            field_simp
            linear_combination (1 - ρ₂ u 2 ^ 2) * hν2
          ext i
          fin_cases i
          · simp [zeroCoord, zeroInvSphere, zeroInvCircle, e1]
            field_simp
          · simp [zeroCoord, zeroInvSphere, zeroInvCircle, e1]
            field_simp
          · simp [zeroCoord, zeroInvSphere, zeroInvCircle, -Complex.ofReal_div, e2]
            field_simp
        rw [hz]
        ext i
        simp [ρ₁, ρ₂]
      open_source := isOpen_zeroDomain σ ν
      open_target := by
        have := hρ₂.continuous
        exact (isOpen_lt (f := fun u => ρ₂ u 0 ^ 2 + ρ₂ u 1 ^ 2) (by fun_prop)
          continuous_const).inter (isOpen_lt (f := fun u => ρ₂ u 2 ^ 2) (by fun_prop)
            continuous_const)
      continuousOn_toFun := fun q hq =>
        ((hfwd q hq).continuousAt.comp contMDiff_incl.continuous.continuousAt).continuousWithinAt
      continuousOn_invFun :=
        ((contMDiff_zeroInv hσ hν).continuous.comp hρ₂.continuous).continuousOn }
  have hmem : p ∈ zeroDomain σ ν := by
    rw [zeroDomain, mem_ofPred_eq, hp]
    simp [hσ2, hν2]
    norm_num
  refine ⟨e, e.mem_maximalAtlas_of_contMDiffOn
    (fun q hq => ((hfwd q hq).contMDiffAt.comp q (contMDiff_incl q)).contMDiffWithinAt)
    ((contMDiff_zeroInv hσ hν).comp hρ₂.contMDiff).contMDiffOn, hmem, ?_, fun q hq => ?_⟩
  · show ρ₁ (zeroCoord σ ν (incl p)) = 0
    rw [hp]
    ext i
    generalize ρ i = j at *
    simp only [ρ₁]
    generalize ρ i = j
    fin_cases j <;> simp [zeroCoord]
  · have hd := ((hfwd q hq).differentiableAt (by simp)).hasFDerivAt
    rw [show (e : Space → E3) = (fun v => ρ₁ (zeroCoord σ ν v)) ∘ incl from rfl,
      (hd.hasMFDerivAt.comp q (contMDiff_incl.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
    show fderiv ℝ (fun v => ρ₁ (zeroCoord σ ν v)) (incl q)
      (show E3 × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, E3 × ℂ) incl q (field q)) = _
    rw [mfderiv_incl_field]
    have hF := ((contDiffAt_zeroCoord (σ := σ) (ν := ν) (v := incl q) (by linarith [hq.1])
      (by linarith [hq.2])).differentiableAt (by simp)).hasFDerivAt
    ext i
    have hi : HasFDerivAt (fun v => ρ₁ (zeroCoord σ ν v) i)
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) (ρ i)).comp (fderiv ℝ (zeroCoord σ ν) (incl q)))
        (incl q) := by
      exact (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (ρ i)).hasFDerivAt.comp _ hF
    have hh := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp _ hd
    have h1 := congrArg (fun T : E3 × ℂ →L[ℝ] ℝ => T (velocity (incl q))) (hh.unique hi)
    simp only [ContinuousLinearMap.comp_apply] at h1
    refine Eq.trans h1 ?_
    simpa [hk i, ρ₁] using fderiv_zeroCoord hσ hν hq (ρ i)

end FurtherTheory.FingerGradient

end
