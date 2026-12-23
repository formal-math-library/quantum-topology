/-
The vortex monopoles on the twisted solid torus and the classification.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.GaugeClass
import Canon.Lemmas.SeibergWitten.Spinor
import Canon.Lemmas.SeibergWitten.SolidTorus.VortexRegularity

/-!
# The monopoles on the twisted solid torus

For every degree `k ≥ 0` the radial vortex gives a smooth monopole, and up to gauge there is no
other one.  In particular there is none of negative degree.

## Main definitions

* `SeibergWitten.SolidTorus.vortexSpinor`, `SeibergWitten.SolidTorus.vortexGauge`: the solution.

## Main results

* `SeibergWitten.SolidTorus.exists_torusMonopole_family`: **one gauge class for every degree
  `k ≥ 0`, and no other monopole.**
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold Filter Topology

noncomputable section

namespace SeibergWitten.SolidTorus

/-- The part `α` as a spinor. -/
def alphaSpinor : ℂ →L[ℝ] ℍ[ℝ] :=
  Complex.reCLM.smulRight (1 : ℍ[ℝ]) + Complex.imCLM.smulRight (imQ (Pi.single 0 1))

@[simp] theorem alphaSpinor_re (z : ℂ) : (alphaSpinor z).re = z.re := by
  show (z.re • (1 : ℍ[ℝ]) + z.im • imQ (Pi.single 0 1)).re = _
  simp [imQ_re]

@[simp] theorem alphaSpinor_imI (z : ℂ) : (alphaSpinor z).imI = z.im := by
  show (z.re • (1 : ℍ[ℝ]) + z.im • imQ (Pi.single 0 1)).imI = _
  simp [imQ_imI]

@[simp] theorem alphaSpinor_imJ (z : ℂ) : (alphaSpinor z).imJ = 0 := by
  show (z.re • (1 : ℍ[ℝ]) + z.im • imQ (Pi.single 0 1)).imJ = _
  simp [imQ_imJ]

@[simp] theorem alphaSpinor_imK (z : ℂ) : (alphaSpinor z).imK = 0 := by
  show (z.re • (1 : ℍ[ℝ]) + z.im • imQ (Pi.single 0 1)).imK = _
  simp [imQ_imK]

/-- The coordinate `y 1 - i y 2` of the disc, in which `α` is holomorphic. -/
def discCoord : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj 1) -
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj 2)

/-- The spinor of a vortex. -/
def vortexSpinor (r : ℝ) (k : ℕ) (v : ℝ → ℝ) (y : Fin 3 → ℝ) : ℍ[ℝ] :=
  alphaSpinor
    (((2 * Real.sqrt r * Real.exp (v (coreDistSq y) / 2) : ℝ) : ℂ) * discCoord y ^ k)

/-- The gauge field of a vortex, in the frame. -/
def vortexGauge (q : ℝ → ℝ) (s : ℝ) (k : ℕ) (u : ℝ → ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  spinScalar q s y + ![2 * k * s, -(2 * scale q y * y 2 * u (coreDistSq y)),
    2 * scale q y * y 1 * u (coreDistSq y)]

variable {q : ℝ → ℝ} {s ℓ r : ℝ}
  {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}

/-- The square of the norm of `α` for a vortex. -/
theorem alphaSq_vortexSpinor (hr : 0 ≤ r) (k : ℕ) (v : ℝ → ℝ) (y : Fin 3 → ℝ) :
    Cylinder.alphaSq (vortexSpinor r k v y) =
      4 * r * coreDistSq y ^ k * Real.exp (v (coreDistSq y)) := by
  have h1 : ∀ z : ℂ, Cylinder.alphaSq (alphaSpinor z) = Complex.normSq z := fun z => by
    simp [Cylinder.alphaSq, Complex.normSq_apply]
    ring
  have h2 : Complex.normSq (discCoord y) = coreDistSq y := by
    simp [discCoord, Complex.normSq_apply, coreDistSq]
    ring
  rw [vortexSpinor, h1, map_mul, map_pow, h2, Complex.normSq_ofReal,
    show Real.exp (v (coreDistSq y)) =
      Real.exp (v (coreDistSq y) / 2) * Real.exp (v (coreDistSq y) / 2) by
        rw [← Real.exp_add]; ring_nf]
  linear_combination (4 * Real.exp (v (coreDistSq y) / 2) ^ 2 * coreDistSq y ^ k) *
    Real.mul_self_sqrt hr

/-- The derivative of a function on `σ ≥ 0` read on three-space. -/
theorem hasFDerivAt_comp_coreDistSq {f : ℝ → ℝ} {f' : ℝ} {y : Fin 3 → ℝ}
    (hf : HasDerivWithinAt f f' (Ici 0) (coreDistSq y)) :
    HasFDerivAt (fun z => f (coreDistSq z))
      (f' • ((2 * y 1) • (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        (2 * y 2) • ContinuousLinearMap.proj 2)) y :=
  hasFDerivWithinAt_univ.1 (hf.comp_hasFDerivWithinAt y
    (hasFDerivAt_coreDistSq y).hasFDerivWithinAt fun z _ => coreDistSq_nonneg z)

variable (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)

/-- **Vortices are monopoles.** -/
theorem isTorusMonopole_vortex (hℓ : 0 < ℓ) (hr : 0 < r)
    (hη : ∀ y k, η y ![torusFrame q s (k + 1) y, torusFrame q s (k + 2) y] =
      (r + gaussCurvature q (coreDistSq y)) * (Pi.single 0 1 : Fin 3 → ℝ) k)
    {k : ℕ} {v u : ℝ → ℝ} (hv : ContDiffOn ℝ ∞ v (Ici 0)) (hu : ContDiffOn ℝ ∞ u (Ici 0))
    (hvu : ∀ σ, 0 ≤ σ → HasDerivWithinAt v (u σ) (Ici 0) σ)
    (hode : ∀ σ, 0 ≤ σ →
      u σ + σ * derivWithin u (Ici 0) σ = q σ * (r / 4) * (σ ^ k * Real.exp (v σ) - 1))
    (hone : Tendsto (fun σ => σ ^ k * Real.exp (v σ)) atTop (𝓝 1)) :
    IsTorusMonopole hqs hq s ℓ r η (vortexSpinor r k v) (vortexGauge q s k u) ∧
      ContDiff ℝ ∞ (vortexSpinor r k v) ∧ ContDiff ℝ ∞ (vortexGauge q s k u) := by
  have hvσ : ContDiff ℝ ∞ fun y => v (coreDistSq y) :=
    hv.comp_contDiff contDiff_coreDistSq fun y => coreDistSq_nonneg y
  have huσ : ContDiff ℝ ∞ fun y => u (coreDistSq y) :=
    hu.comp_contDiff contDiff_coreDistSq fun y => coreDistSq_nonneg y
  have hψ : ContDiff ℝ ∞ (vortexSpinor r k v) :=
    alphaSpinor.contDiff.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (hvσ.div_const 2).exp)).mul (discCoord.contDiff.pow k))
  have hg : ContDiff ℝ ∞ (scale q) := contDiff_scale hqs hq
  have ha : ContDiff ℝ ∞ (vortexGauge q s k u) := contDiff_pi.2 fun j => by
    have h1 := contDiff_scaleDeriv hqs hq 1
    have h2 := contDiff_scaleDeriv hqs hq 2
    fin_cases j
    · exact contDiff_const.add contDiff_const
    · exact h2.add (((contDiff_const.mul hg).mul (contDiff_apply ℝ ℝ 2)).mul huσ).neg
    · exact h1.neg.add (((contDiff_const.mul hg).mul (contDiff_apply ℝ ℝ 1)).mul huσ)
  refine ⟨⟨hψ.of_le (WithTop.coe_le_coe.2 le_top), ha.of_le (WithTop.coe_le_coe.2 le_top),
    hℓ, fun y => ?_, fun y => ?_, hη, fun y => ?_,
    fun ε hε => ⟨0, fun y _ => ?_⟩, fun ε hε => ?_⟩, hψ, ha⟩
  · simp [vortexSpinor, coreDistSq, discCoord]
  · simp [vortexGauge, spinScalar, scaleDeriv, scale, coreDistSq]
  · -- the equations
    set σ := coreDistSq y
    have hσ : 0 ≤ σ := coreDistSq_nonneg y
    set g := scale q y
    set E : ℝ := 2 * Real.sqrt r * Real.exp (v σ / 2)
    set z : ℂ := discCoord y
    set zd : ℂ := (k : ℂ) * z ^ (k - 1)
    have hzk : zd * z = (k : ℂ) * z ^ k := by
      rcases k with _ | m
      · simp [zd]
      · simp [zd, pow_succ]
        ring
    have hd : ∀ w : Fin 3 → ℝ, fderiv ℝ (vortexSpinor r k v) y w = alphaSpinor
        ((E : ℂ) * (zd * discCoord w + ((u σ * (y 1 * w 1 + y 2 * w 2) : ℝ) : ℂ) * z ^ k)) :=
        fun w => by
      have h1 := (((hasFDerivAt_comp_coreDistSq (hvu σ hσ)).mul_const (2⁻¹ : ℝ)).exp.const_mul
        (2 * Real.sqrt r))
      have h2 : HasFDerivAt (fun z => discCoord z ^ k) (zd • discCoord) y := by
        refine ((discCoord.hasFDerivAt (x := y)).pow k).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun x => ?_
        simp [zd, z]
      have h3 : HasFDerivAt (vortexSpinor r k v) _ y :=
        (alphaSpinor.hasFDerivAt.comp y ((Complex.ofRealCLM.hasFDerivAt.comp y h1).mul h2)
          ).congr_of_eventuallyEq (.of_forall fun x => by
            simp [vortexSpinor, div_eq_mul_inv])
      rw [h3.fderiv]
      simp [E, σ, z, div_eq_mul_inv]
      ring_nf
      simp [map_add, add_assoc]
    have hD : ∀ i, frameD q s i (vortexSpinor r k v) y =
        alphaSpinor (![Complex.I * ((k : ℂ) * s) * ((E : ℂ) * z ^ k),
          (g : ℂ) * ((E : ℂ) * (zd + ((u σ * y 1 : ℝ) : ℂ) * z ^ k)),
          (g : ℂ) * ((E : ℂ) * (-(Complex.I * zd) + ((u σ * y 2 : ℝ) : ℂ) * z ^ k))] i) := by
      intro i
      rw [frameD, hd]
      congr 1
      fin_cases i
      · have e : discCoord (frameField q s 0 y) = Complex.I * (s : ℂ) * z := by
          apply Complex.ext <;> simp [discCoord, frameField, z]
        rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, e]
        simp [frameField]
        linear_combination (E : ℂ) * Complex.I * (s : ℂ) * hzk
      · simp [discCoord, frameField, g]
        ring
      · simp [discCoord, frameField, g]
        ring
    have hval : vortexSpinor r k v y = alphaSpinor ((E : ℂ) * z ^ k) := rfl
    refine (seibergWittenAt_torus_eq_zero_iff hqs hq y (hη y) _ _ _ _).2 ⟨?_, ?_, ?_, ?_⟩
    · have hre := congrArg Complex.re hzk
      have him := congrArg Complex.im hzk
      simp [z, discCoord] at hre him
      rw [hval]
      ext <;> simp [diracSum, hD, vortexGauge, spinScalar, g, σ] <;> ring
    all_goals
      have hsq := alphaSq_vortexSpinor hr.le k v y
      unfold Cylinder.alphaSq at hsq
      have hfa : ∀ l j, frameD q s l (vortexGauge q s k u) y j =
          frameD q s l (fun x => vortexGauge q s k u x j) y := fun l j => by
        rw [frameD, frameD, fderiv_pi fun i => ((contDiff_pi.1 ha) i).differentiable (by simp) y]
        rfl
      have hs1 := ((contDiff_scaleDeriv hqs hq 1).differentiable (by simp) y).hasFDerivAt
      have hs2 := ((contDiff_scaleDeriv hqs hq 2).differentiable (by simp) y).hasFDerivAt
      have hgd := (hg.differentiable (by simp) y).hasFDerivAt
      have hud := hasFDerivAt_comp_coreDistSq
        ((hu.differentiableOn (by simp)) _ (coreDistSq_nonneg y)).hasDerivWithinAt
      have hb0 : HasFDerivAt (fun x => vortexGauge q s k u x 0) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) y :=
        (hasFDerivAt_const (s + 2 * k * s) y).congr_of_eventuallyEq (.of_forall fun x => by
          simp [vortexGauge, spinScalar])
      have hb1 : HasFDerivAt (fun x => vortexGauge q s k u x 1) _ y :=
        (hs2.sub (((hgd.const_mul 2).mul (hasFDerivAt_apply 2 y)).mul hud)).congr_of_eventuallyEq
          (.of_forall fun x => by simp [vortexGauge, spinScalar]; ring)
      have hb2 : HasFDerivAt (fun x => vortexGauge q s k u x 2) _ y :=
        (hs1.neg.add
          (((hgd.const_mul 2).mul (hasFDerivAt_apply 1 y)).mul hud)).congr_of_eventuallyEq
          (.of_forall fun x => by simp [vortexGauge, spinScalar])
      obtain ⟨G01, G02, GK⟩ := fderiv_scaleDeriv_frameField (s := s) hqs hq y
      simp only [frameD] at G01 G02 GK hfa ⊢
      simp only [hfa, hb0.fderiv, hb1.fderiv, hb2.fderiv]
      simp [fderiv_scale hqs hq, vortexGauge, spinScalar, scaleDeriv, frameField,
        show (vortexSpinor r k v y).imJ = 0 by simp [vortexSpinor],
        show (vortexSpinor r k v y).imK = 0 by simp [vortexSpinor]] at G01 G02 GK ⊢
    · have hq1 := scale_sq hq y
      have ho := hode _ (coreDistSq_nonneg y)
      rw [hsq]
      simp only [coreDistSq] at ho hq1 GK ⊢
      linear_combination -GK + 4 * scale q y ^ 2 * ho +
        (r * (y 1 ^ 2 + y 2 ^ 2) ^ k * Real.exp (v (y 1 ^ 2 + y 2 ^ 2)) - r) * hq1
    · linear_combination G01
    · linear_combination G02
  · simp [Cylinder.betaSq, vortexSpinor]
    exact hε.le
  · have := (hone.const_mul (4 * r))
    rw [mul_one] at this
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 this ε hε
    refine ⟨T, fun y hy => ?_⟩
    rw [alphaSq_vortexSpinor hr.le]
    have h := hT _ hy
    rw [Real.dist_eq] at h
    rw [mul_assoc]
    exact h.le

/-- Radial vortices with equal `σ ^ k exp v` have one degree. -/
theorem IsRadialVortex.degree_eq {j k : ℕ} {v w v' w' : ℝ → ℝ} {q q' : ℝ → ℝ}
    (h : IsRadialVortex q j v w) (h' : IsRadialVortex q' k v' w')
    (he : ∀ σ, 0 ≤ σ → σ ^ j * Real.exp (v σ) = σ ^ k * Real.exp (v' σ)) : j = k := by
  have key : ∀ i l : ℕ, i < l → ∀ a b : ℝ → ℝ, ContinuousWithinAt a (Ici 0) 0 →
      ContinuousWithinAt b (Ici 0) 0 → (∀ σ, 0 ≤ σ → σ ^ i * Real.exp (a σ) =
        σ ^ l * Real.exp (b σ)) → False := fun i l hil a b ha hb he => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hil
    have hc : ∀ {c : ℝ → ℝ}, ContinuousWithinAt c (Ici 0) 0 →
        Tendsto (fun σ => Real.exp (c σ)) (𝓝[>] 0) (𝓝 (Real.exp (c 0))) := fun hc =>
      (Real.continuous_exp.tendsto _).comp ((hc.mono Ioi_subset_Ici_self).tendsto)
    have hp : Tendsto (fun σ : ℝ => σ ^ (m + 1)) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_pow (m + 1)).tendsto' (0 : ℝ) 0 (by simp)).mono_left nhdsWithin_le_nhds
    have h2 := hp.mul (hc hb)
    rw [zero_mul] at h2
    refine (Real.exp_pos (a 0)).ne' (tendsto_nhds_unique (hc ha) (h2.congr' ?_))
    refine eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) => ?_
    refine mul_left_cancel₀ (pow_ne_zero i hσ.ne') ?_
    rw [he σ hσ.le, ← mul_assoc, ← pow_add, add_assoc]
  by_contra hne
  rcases Ne.lt_or_gt hne with hlt | hlt
  · exact key j k hlt v v' h.continuousWithinAt h'.continuousWithinAt he
  · exact key k j hlt v' v h'.continuousWithinAt h.continuousWithinAt fun σ h0 => (he σ h0).symm

/-- **The monopoles on the solid torus**: for a bounded metric factor of infinite integral with
`r / 2 + K > 0` and an irrational twist, there are smooth monopoles `Ψ k`, one for every degree
`k ≥ 0`, with `|α|² ≤ 4 r`; every monopole is gauge equivalent to exactly one of them. -/
theorem exists_torusMonopole_family (hℓ : 0 < ℓ) (hs : Irrational (s * ℓ / (2 * Real.pi)))
    (hr : 0 < r)
    (hK : ∀ σ, 0 ≤ σ → 0 < r / 2 + gaussCurvature q σ) {L : ℝ} (hL : ∀ σ, 0 ≤ σ → q σ ≤ L)
    (hdiv : Tendsto (fun T => ∫ τ in (0 : ℝ)..T, q τ) atTop atTop)
    (hη : ∀ y k, η y ![torusFrame q s (k + 1) y, torusFrame q s (k + 2) y] =
      (r + gaussCurvature q (coreDistSq y)) * (Pi.single 0 1 : Fin 3 → ℝ) k) :
    ∃ v u : ℕ → ℝ → ℝ,
      (∀ k, IsRadialVortex (fun σ => q σ * (r / 4)) k (v k) (fun σ => σ * u k σ) ∧
        (∀ σ, 0 ≤ σ → σ ^ k * Real.exp (v k σ) ≤ 1) ∧
        IsTorusMonopole hqs hq s ℓ r η (vortexSpinor r k (v k)) (vortexGauge q s k (u k)) ∧
        ContDiff ℝ ∞ (vortexSpinor r k (v k)) ∧ ContDiff ℝ ∞ (vortexGauge q s k (u k))) ∧
      ∀ ψ a, IsTorusMonopole hqs hq s ℓ r η ψ a → ∃! k : ℕ, TorusGaugeEquivalent q s ℓ
        (vortexSpinor r k (v k)) (vortexGauge q s k (u k)) ψ a := by
  have hq' : ∀ σ, 0 ≤ σ → 0 ≤ q σ * (r / 4) := fun σ hσ =>
    mul_nonneg (hq σ hσ).le (by linarith)
  choose v u hv hu hvor hle hvu hode using fun k => exists_smooth_radialVortex
    (hqs.mul contDiff_const) hq' (L := L * (r / 4))
    (fun σ hσ => mul_le_mul_of_nonneg_right (hL σ hσ) (by linarith))
    (by simpa [intervalIntegral.integral_mul_const] using
      hdiv.atTop_mul_const (by linarith : 0 < r / 4)) k
  have hmon := fun k => isTorusMonopole_vortex (ℓ := ℓ) hqs hq hℓ hr hη (hv k) (hu k) (hvu k)
    (hode k) (hvor k).tendsto_one
  refine ⟨v, u, fun k => ⟨hvor k, hle k, hmon k⟩, fun ψ a h => ?_⟩
  obtain ⟨k, v', w', hvor', hF⟩ := h.exists_isRadialVortex_alphaSq hK hs hr
  have heq : ∀ y, Cylinder.alphaSq (ψ y) = Cylinder.alphaSq (vortexSpinor r k (v k) y) :=
      fun y => by
    rw [hF, alphaSq_vortexSpinor hr.le, hvor'.eq hq' (hvor k) (coreDistSq_nonneg y)]
  refine ⟨k, (hmon k).1.gaugeEquivalent_of_alphaSq_eq h hK hs hr heq, fun j hj => ?_⟩
  obtain ⟨θ, -, -, hθ, -⟩ := hj
  have hgauge : ∀ (t : ℝ) (p : ℍ[ℝ]), Cylinder.alphaSq
      (spinorSMul (Pi.single 0 1) (Complex.exp ((t : ℂ) * Complex.I))⁻¹ p) =
      Cylinder.alphaSq p := fun t p => by
    have hi : (Complex.exp ((t : ℂ) * Complex.I))⁻¹ =
        Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_neg]
      push_cast
      ring_nf
    rw [hi]
    simp [Cylinder.alphaSq, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK, Complex.exp_re,
      Complex.exp_im]
    linear_combination (p.re ^ 2 + p.imI ^ 2) * Real.cos_sq_add_sin_sq t
  refine (hvor j).degree_eq (hvor k) fun σ hσ => ?_
  have e := heq (radialPoint σ)
  rw [hθ, hgauge, alphaSq_vortexSpinor hr.le, alphaSq_vortexSpinor hr.le,
    coreDistSq_radialPoint hσ] at e
  exact mul_left_cancel₀ (by linarith : (4 * r) ≠ 0) (by linear_combination e)

end SeibergWitten.SolidTorus

end
