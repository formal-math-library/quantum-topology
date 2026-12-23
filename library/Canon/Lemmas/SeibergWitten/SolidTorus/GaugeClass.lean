/-
Monopoles on the twisted solid torus with the same degree are gauge equivalent.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.Degree
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Gauge classes on the twisted solid torus

A gauge transformation of the lifted configurations is `exp (i θ)` with `θ` periodic up to
`2 π ℤ`.  For two monopoles with the same `|α|²` half the difference of the gauge fields is
closed; the ratio of the spinors turned by a primitive is then constant off the core.

## Main definitions

* `SeibergWitten.SolidTorus.TorusGaugeEquivalent`: gauge equivalence.

## Main results

* `SeibergWitten.SolidTorus.IsTorusMonopole.gaugeEquivalent_of_alphaSq_eq`: the statement.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Quaternion Manifold Filter Topology

noncomputable section

namespace SeibergWitten.SolidTorus

/-- The configuration `(ψ', a')` is the image of `(ψ, a)` under a gauge transformation
`exp (i θ)` of the solid torus. -/
def TorusGaugeEquivalent (q : ℝ → ℝ) (s ℓ : ℝ) (ψ : (Fin 3 → ℝ) → ℍ[ℝ])
    (a : (Fin 3 → ℝ) → Fin 3 → ℝ) (ψ' : (Fin 3 → ℝ) → ℍ[ℝ]) (a' : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    Prop :=
  ∃ θ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ 2 θ ∧
    (∃ m : ℤ, ∀ y, θ (y + Pi.single 0 ℓ) = θ y + 2 * Real.pi * m) ∧
    (∀ y, ψ' y = spinorSMul (Pi.single 0 1) (Complex.exp ((θ y : ℂ) * Complex.I))⁻¹ (ψ y)) ∧
    ∀ y k, a' y k = a y k + 2 * frameD q s k θ y

/-- The part `α` as a complex number. -/
def alphaComplex (p : ℍ[ℝ]) : ℂ := ⟨p.re, p.imI⟩

theorem spinorSMul_exp_eq (t : ℝ) {p p' : ℍ[ℝ]} (hp : p.imJ = 0 ∧ p.imK = 0)
    (hp' : p'.imJ = 0 ∧ p'.imK = 0)
    (h : alphaComplex p' = Complex.exp ((t : ℂ) * Complex.I) * alphaComplex p) :
    p' = spinorSMul (Pi.single 0 1) (Complex.exp ((t : ℂ) * Complex.I))⁻¹ p := by
  have q₀ : ∀ v, (imQ v).re = 0 := fun _ => rfl
  have q₁ : ∀ v, (imQ v).imI = v 0 := fun _ => rfl
  have q₂ : ∀ v, (imQ v).imJ = v 1 := fun _ => rfl
  have q₃ : ∀ v, (imQ v).imK = v 2 := fun _ => rfl
  have hi : (Complex.exp ((t : ℂ) * Complex.I))⁻¹ = Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_neg]
    push_cast
    ring_nf
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [alphaComplex, Complex.exp_re, Complex.exp_im] at h1 h2
  rw [hi]
  ext <;> simp [spinorSMul, q₀, q₁, q₂, q₃, hp.1, hp.2, hp'.1, hp'.2, h1, h2, Complex.exp_re,
    Complex.exp_im] <;> ring

/-- Every vector is a combination of the three fields. -/
theorem exists_eq_sum_smul_frameField {q : ℝ → ℝ} (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (s : ℝ)
    (y v : Fin 3 → ℝ) : ∃ c : Fin 3 → ℝ, v = ∑ k, c k • frameField q s k y := by
  refine ⟨![v 0, (v 1 - v 0 * (s * y 2)) / scale q y, (v 2 + v 0 * (s * y 1)) / scale q y], ?_⟩
  rw [sum_smul_frameField]
  have hg := (scale_pos hq y).ne'
  funext i
  fin_cases i <;> simp [hg]

/-- A closed one-form on three-space given on the frame has a primitive. -/
theorem exists_primitive_frame {q : ℝ → ℝ} {s : ℝ} (hqs : ContDiff ℝ ∞ q)
    (hq : ∀ σ, 0 ≤ σ → 0 < q σ) {B : (Fin 3 → ℝ) → Fin 3 → ℝ} (hB : ContDiff ℝ 1 B)
    (h01 : ∀ y, frameD q s 0 B y 1 - frameD q s 1 B y 0 = s * B y 2)
    (h20 : ∀ y, frameD q s 2 B y 0 - frameD q s 0 B y 2 = s * B y 1)
    (h12 : ∀ y, frameD q s 1 B y 2 - frameD q s 2 B y 1 =
      scaleDeriv q 1 y * B y 2 - scaleDeriv q 2 y * B y 1) :
    ∃ θ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ 2 θ ∧ ∀ y k, frameD q s k θ y = B y k := by
  let p : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun j => ContinuousLinearMap.proj j
  set form : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ := fun y => B y 0 • p 0 +
    ((B y 1 / scale q y) • (p 1 - (s * y 2) • p 0) +
      (B y 2 / scale q y) • (p 2 + (s * y 1) • p 0)) with hform
  have hforme : ∀ y k, form y (frameField q s k y) = B y k := fun y k => by
    have := (scale_pos hq y).ne'
    fin_cases k <;> simp [hform, p, frameField] <;> field_simp
  have hBk : ∀ k, ContDiff ℝ 1 fun y => B y k := fun k => (contDiff_pi.1 hB) k
  have hg : ContDiff ℝ 1 (scale q) := (contDiff_scale hqs hq).of_le (by simp)
  have hωc : ContDiff ℝ 1 form :=
    ((hBk 0).smul contDiff_const).add
      ((((hBk 1).div hg fun y => (scale_pos hq y).ne').smul
          (contDiff_const.sub
            ((contDiff_const.mul (contDiff_apply ℝ ℝ 2)).smul contDiff_const))).add
        (((hBk 2).div hg fun y => (scale_pos hq y).ne').smul
          (contDiff_const.add ((contDiff_const.mul (contDiff_apply ℝ ℝ 1)).smul contDiff_const))))
  have hformd := hωc.differentiable (by norm_num)
  set D := fderiv ℝ form
  have hij : ∀ y i j, D y (frameField q s i y) (frameField q s j y) = frameD q s i B y j -
      form y (fderiv ℝ (frameField q s j) y (frameField q s i y)) := fun y i j => by
    have h1 :=
      ((hformd y).hasFDerivAt.clm_apply (hasFDerivAt_frameField (s := s) hqs hq j y)).unique
      (((hBk j).differentiable (by norm_num) y).hasFDerivAt.congr_of_eventuallyEq
        (.of_forall fun z => hforme z j))
    have h2 := DFunLike.congr_fun h1 (frameField q s i y)
    simp at h2
    rw [frameD, fderiv_pi fun k => (hBk k).differentiable (by norm_num) y]
    simp only [ContinuousLinearMap.pi_apply]
    linarith
  have hsymm : ∀ y u v, D y u v = D y v u := fun y => by
    have hbr : ∀ i j, form y (fderiv ℝ (frameField q s j) y (frameField q s i y)) -
        form y (fderiv ℝ (frameField q s i) y (frameField q s j y)) =
        (![![![0, 0, 0], ![0, 0, s], ![0, -s, 0]],
          ![![0, 0, -s], ![0, 0, 0], ![0, -scaleDeriv q 2 y, scaleDeriv q 1 y]],
          ![![0, s, 0], ![0, scaleDeriv q 2 y, -scaleDeriv q 1 y], ![0, 0, 0]]] i j) ⬝ᵥ B y :=
        fun i j => by
      have := (scale_pos hq y).ne'
      simp only [fderiv_frameField hqs hq]
      fin_cases i <;> fin_cases j <;>
        simp [hform, p, frameField, scaleDeriv, dotProduct, Fin.sum_univ_three] <;> field_simp <;>
        ring
    have hb : ∀ i j, D y (frameField q s i y) (frameField q s j y) =
        D y (frameField q s j y) (frameField q s i y) := fun i j => by
      have e01 := h01 y
      have e20 := h20 y
      have e12 := h12 y
      have hb' := hbr i j
      rw [hij, hij]
      fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three] at hb' ⊢ <;> linarith
    intro u v
    obtain ⟨c, rfl⟩ := exists_eq_sum_smul_frameField hq s y u
    obtain ⟨d, rfl⟩ := exists_eq_sum_smul_frameField hq s y v
    simp only [map_smul, smul_apply, Fin.sum_univ_three, smul_eq_mul,
      map_add, add_apply]
    rw [hb 1 0, hb 2 0, hb 2 1]
    ring
  obtain ⟨θ, hθ⟩ := convex_univ.exists_forall_hasFDerivWithinAt_of_hasFDerivWithinAt_symmetric
    (fun y _ => (hformd y).hasFDerivAt.hasFDerivWithinAt) fun y _ u _ v _ => hsymm y u v
  have hθ' : ∀ y, HasFDerivAt θ (form y) y := fun y => hasFDerivWithinAt_univ.1 (hθ y (mem_univ y))
  refine ⟨θ, ?_, fun y k => by rw [frameD, (hθ' y).fderiv, hforme]⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  exact ⟨fun y => (hθ' y).differentiableAt, by simp,
    by rw [show fderiv ℝ θ = form from funext fun y => (hθ' y).fderiv]; exact hωc⟩

variable {q : ℝ → ℝ} {s ℓ r : ℝ} {hqs : ContDiff ℝ ∞ q} {hq : ∀ σ, 0 ≤ σ → 0 < q σ}
  {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
  {ψ ψ' : (Fin 3 → ℝ) → ℍ[ℝ]} {a a' : (Fin 3 → ℝ) → Fin 3 → ℝ}

/-- The complex number `α` has the derivatives of the spinor. -/
theorem hasFDerivAt_alphaComplex {ψ : (Fin 3 → ℝ) → ℍ[ℝ]} (hψ : ContDiff ℝ 2 ψ) (y : Fin 3 → ℝ) :
    HasFDerivAt (fun z => alphaComplex (ψ z))
      (Complex.ofRealCLM ∘L coordCLM 0 ∘L fderiv ℝ ψ y +
        Complex.I • (Complex.ofRealCLM ∘L coordCLM 1 ∘L fderiv ℝ ψ y)) y := by
  have hd := (hψ.differentiable (by norm_num) y).hasFDerivAt
  have h := ((Complex.ofRealCLM.comp (coordCLM 0)).hasFDerivAt.comp y hd).add
    (((Complex.ofRealCLM.comp (coordCLM 1)).hasFDerivAt.comp y hd).const_smul Complex.I)
  refine h.congr_of_eventuallyEq (.of_forall fun z => ?_)
  apply Complex.ext <;> simp [alphaComplex]

/-- `(∇ α) ᾱ` is determined by `|α|²`. -/
theorem IsTorusMonopole.deriv_alphaComplex_mul_conj (h : IsTorusMonopole hqs hq s ℓ r η ψ a)
    (hK : ∀ σ, 0 ≤ σ → 0 < r / 2 + gaussCurvature q σ) (y : Fin 3 → ℝ) (k : Fin 3) :
    (Complex.ofReal (frameD q s k ψ y).re + Complex.I * (frameD q s k ψ y).imI) *
        conj (alphaComplex (ψ y)) =
      (frameD q s k (fun z => Cylinder.alphaSq (ψ z)) y / 2 : ℝ) +
        Complex.I * ((![0, frameD q s 2 (fun z => Cylinder.alphaSq (ψ z)) y,
          -frameD q s 1 (fun z => Cylinder.alphaSq (ψ z)) y] k / 2 +
          (a y k - spinScalar q s y k) / 2 * Cylinder.alphaSq (ψ y) : ℝ) : ℂ) := by
  obtain ⟨e0, e1, e2, e3⟩ := h.alpha_equations hK y
  simp at e0 e1 e2 e3
  have hd : ∀ j, frameD q s j (fun z => Cylinder.alphaSq (ψ z)) y =
      2 * ((ψ y).re * (frameD q s j ψ y).re + (ψ y).imI * (frameD q s j ψ y).imI) := fun j =>
    (frameD_sq_add_sq hqs hq h.contDiff_spinor (coordCLM 0) (coordCLM 1) y j).1
  simp only [hd]
  apply Complex.ext
  · simp [alphaComplex]
    ring
  · fin_cases k <;> simp [alphaComplex, Cylinder.alphaSq, sq]
    · linear_combination (ψ y).re * e1 - (ψ y).imI * e0
    · linear_combination (ψ y).re * e3 - (ψ y).imI * e2
    · linear_combination (ψ y).re * e2 + (ψ y).imI * e3

/-- **Monopoles with the same `|α|²` are gauge equivalent.** -/
theorem IsTorusMonopole.gaugeEquivalent_of_alphaSq_eq (h : IsTorusMonopole hqs hq s ℓ r η ψ a)
    (h' : IsTorusMonopole hqs hq s ℓ r η ψ' a')
    (hK : ∀ σ, 0 ≤ σ → 0 < r / 2 + gaussCurvature q σ) (hs : Irrational (s * ℓ / (2 * Real.pi)))
    (hr : 0 < r) (heq : ∀ y, Cylinder.alphaSq (ψ' y) = Cylinder.alphaSq (ψ y)) :
    TorusGaugeEquivalent q s ℓ ψ a ψ' a' := by
  set F := fun z => Cylinder.alphaSq (ψ z)
  have hFeq : (fun z => Cylinder.alphaSq (ψ' z)) = F := funext heq
  set B : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y k => (a' y k - a y k) / 2
  have hak : ∀ {b : (Fin 3 → ℝ) → Fin 3 → ℝ}, ContDiff ℝ 1 b → ∀ k, ContDiff ℝ 1 fun y => b y k :=
    fun hb k => (contDiff_pi.1 hb) k
  have hBk : ∀ k, ContDiff ℝ 1 fun y => B y k := fun k =>
    ((hak h'.contDiff_gauge k).sub (hak h.contDiff_gauge k)).div_const 2
  have hBd : ∀ l k y, frameD q s l B y k = (frameD q s l a' y k - frameD q s l a y k) / 2 :=
      fun l k y => by
    have hd := fun {b : (Fin 3 → ℝ) → Fin 3 → ℝ} (hb : ContDiff ℝ 1 b) (j : Fin 3) =>
      (hak hb j).differentiable (by norm_num) y
    rw [frameD, frameD, frameD, fderiv_pi fun j => (hBk j).differentiable (by norm_num) y,
      fderiv_pi fun j => hd h'.contDiff_gauge j, fderiv_pi fun j => hd h.contDiff_gauge j]
    have := ((hd h'.contDiff_gauge k).hasFDerivAt.sub
      (hd h.contDiff_gauge k).hasFDerivAt).mul_const (2⁻¹ : ℝ)
    have h2 : HasFDerivAt (fun z => B z k) _ y :=
      this.congr_of_eventuallyEq (.of_forall fun z => by simp [B, div_eq_mul_inv])
    simp [h2.fderiv]
    ring
  have hJK := fun y => h.beta_zero hK y
  have hJK' := fun y => h'.beta_zero hK y
  have hFy : ∀ y, (ψ' y).re ^ 2 + (ψ' y).imI ^ 2 = (ψ y).re ^ 2 + (ψ y).imI ^ 2 := heq
  have hpt : ∀ y, _ := fun y => (h.pointwise y).2
  have hpt' : ∀ y, _ := fun y => (h'.pointwise y).2
  simp only [(hJK _).1, (hJK _).2.1] at hpt
  simp only [(hJK' _).1, (hJK' _).2.1, hFy] at hpt'
  obtain ⟨θ, hθc, hθ⟩ := exists_primitive_frame hqs hq (contDiff_pi.2 hBk)
    (fun y => by
      rw [hBd, hBd]
      simp only [B]
      linarith [(hpt y).2.2, (hpt' y).2.2])
    (fun y => by
      rw [hBd, hBd]
      simp only [B]
      linarith [(hpt y).2.1, (hpt' y).2.1])
    (fun y => by
      rw [hBd, hBd]
      simp only [B]
      linarith [(hpt y).1, (hpt' y).1])
  -- the ratio
  set z := fun y => alphaComplex (ψ y)
  set z' := fun y => alphaComplex (ψ' y)
  set R : (Fin 3 → ℝ) → ℂ := fun y =>
    z' y * conj (z y) * Complex.exp (-(θ y : ℂ) * Complex.I) * ((F y)⁻¹ : ℝ)
  have hpos : ∀ y, 0 < coreDistSq y → 0 < F y := fun y hy => by
    simp only [F]
    rw [h.alphaSq_eq_profile hK hs y]
    exact h.profile_pos hK hs hr hy
  have hR : ∀ y, 0 < coreDistSq y → HasFDerivAt R (0 : (Fin 3 → ℝ) →L[ℝ] ℂ) y := fun y hy => by
    have hz := hasFDerivAt_alphaComplex h.contDiff_spinor y
    have hz' := hasFDerivAt_alphaComplex h'.contDiff_spinor y
    have he := ((Complex.ofRealCLM.hasFDerivAt.comp y
      (hθc.differentiable (by norm_num) y).hasFDerivAt).neg.mul_const Complex.I).cexp
    have hFi := Complex.ofRealCLM.hasFDerivAt.comp y
      ((hasDerivAt_inv (hpos y hy).ne').comp_hasFDerivAt y
        (((contDiff_alphaSq h.contDiff_spinor).differentiable (by norm_num) y).hasFDerivAt))
    have hall :=
      ((hz'.mul (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp y hz)).mul he).mul hFi
    have hRd : HasFDerivAt R _ y := hall.congr_of_eventuallyEq (.of_forall fun w => by
      simp [R, z, z', F])
    refine hRd.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨c, rfl⟩ := exists_eq_sum_smul_frameField hq s y v
    rw [map_sum, zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, smul_eq_zero]
    right
    have e := h.deriv_alphaComplex_mul_conj hK y k
    have e' := h'.deriv_alphaComplex_mul_conj hK y k
    rw [hFeq, heq y] at e'
    have ec := congrArg conj e
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj] at ec
    have hθk : fderiv ℝ θ y (frameField q s k y) = (a' y k - a y k) / 2 := hθ y k
    have hFk : fderiv ℝ F y (frameField q s k y) = frameD q s k F y := rfl
    have hFne : (F y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hpos y hy).ne'
    have hzz : z y * conj (z y) = (F y : ℂ) := by
      rw [Complex.mul_conj]
      simp [z, F, alphaComplex, Complex.normSq, Cylinder.alphaSq]
      ring
    have hzz' : z' y * conj (z' y) = (F y : ℂ) := by
      rw [show F y = Cylinder.alphaSq (ψ' y) from (heq y).symm, Complex.mul_conj]
      simp [z', alphaComplex, Complex.normSq, Cylinder.alphaSq]
      ring
    simp only [z, z'] at hzz hzz'
    simp only [frameD] at e' ec
    simp [Function.comp_def, hθk]
    simp only [F] at e' ec hFne hzz hzz' ⊢
    set U := alphaComplex (ψ y)
    set U' := alphaComplex (ψ' y)
    set dF := fderiv ℝ (fun z => Cylinder.alphaSq (ψ z)) y (frameField q s k y)
    set Fy := Cylinder.alphaSq (ψ y)
    set Db : ℂ := ((fderiv ℝ ψ y) (frameField q s k y)).re -
      Complex.I * ((fderiv ℝ ψ y) (frameField q s k y)).imI
    set Dp : ℂ := ((fderiv ℝ ψ' y) (frameField q s k y)).re +
      Complex.I * ((fderiv ℝ ψ' y) (frameField q s k y)).imI
    push_cast at e' ec
    have key : -(U' * conj U * dF) + (Fy : ℂ) * (-(U' * conj U *
        (Complex.I * (((a' y k : ℂ) - (a y k : ℂ)) / 2))) + U' * Db + conj U * Dp) = 0 := by
      linear_combination U' * conj U * (ec + e') - U' * Db * hzz - conj U * Dp * hzz'
    field_simp
    linear_combination 2 * Complex.exp (-((θ y : ℂ) * Complex.I)) * key
  -- the ratio is constant off the core
  let Φ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun p => ![p 0, p 1 * Real.cos (p 2), p 1 * Real.sin (p 2)]
  have hΦ : ∀ p, coreDistSq (Φ p) = p 1 ^ 2 := fun p => by
    simp [Φ, coreDistSq]
    linear_combination p 1 ^ 2 * Real.cos_sq_add_sin_sq (p 2)
  have hΦd : Differentiable ℝ Φ := differentiable_pi.2 fun i => by
    fin_cases i <;> simp [Φ] <;> fun_prop
  have hconv : Convex ℝ {p : Fin 3 → ℝ | 0 < p 1} :=
    convex_halfSpace_gt (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).isLinear 0
  have hconst : ∀ y, 0 < coreDistSq y → R y = R ![0, 1, 0] := fun y hy => by
    set w : ℂ := ⟨y 1, y 2⟩
    have hw : (![y 0, ‖w‖, w.arg] : Fin 3 → ℝ) ∈ {p : Fin 3 → ℝ | 0 < p 1} := by
      show 0 < ‖w‖
      rw [norm_pos_iff]
      intro e
      have e1 := congrArg Complex.re e
      have e2 := congrArg Complex.im e
      simp [w] at e1 e2
      simp [coreDistSq, e1, e2] at hy
    have := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun p => R (Φ p))
      (f' := fun _ => 0) (C := 0)
      (fun p (hp : 0 < p 1) => ((hR (Φ p) (by rw [hΦ]; positivity)).comp p
        (hΦd p).hasFDerivAt).congr_fderiv (by simp) |>.hasFDerivWithinAt)
      (fun p _ => by simp) (show (![0, 1, 0] : Fin 3 → ℝ) ∈ {p : Fin 3 → ℝ | 0 < p 1} by simp) hw
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    have h1 : Φ ![y 0, ‖w‖, w.arg] = y := by
      funext i
      fin_cases i <;> simp [Φ, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, w]
    have h2 : Φ ![0, 1, 0] = ![0, 1, 0] := by
      funext i
      fin_cases i <;> simp [Φ]
    rwa [h1, h2] at this
  have hzn : ∀ {χ : (Fin 3 → ℝ) → ℍ[ℝ]} y,
      ‖alphaComplex (χ y)‖ = Real.sqrt (Cylinder.alphaSq (χ y)) := fun y => by
    rw [Complex.norm_def]
    congr 1
    simp [alphaComplex, Complex.normSq, Cylinder.alphaSq]
    ring
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, Complex.exp ((φ : ℂ) * Complex.I) = R ![0, 1, 0] := by
    refine (Complex.norm_eq_one_iff _).1 ?_
    have hp := hpos ![0, 1, 0] (by simp [coreDistSq])
    simp only [R, z, z', norm_mul, Complex.norm_conj, hzn, heq, Complex.norm_real,
      Real.norm_eq_abs, abs_inv, abs_of_pos hp, Complex.norm_exp]
    rw [Real.mul_self_sqrt hp.le]
    simp [hp.ne']
  set θ' := fun y => θ y + φ
  have hθ'k : ∀ y k, frameD q s k θ' y = frameD q s k θ y := fun y k => by
    simp [θ', frameD, fderiv_add_const]
  have hrel : ∀ y, 0 < coreDistSq y → z' y = Complex.exp ((θ' y : ℂ) * Complex.I) * z y :=
      fun y hy => by
    have hne : (F y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hpos y hy).ne'
    have hzz : z y * conj (z y) = (F y : ℂ) := by
      rw [Complex.mul_conj]
      simp [z, F, alphaComplex, Complex.normSq, Cylinder.alphaSq]
      ring
    have hRy := hconst y hy
    rw [← hφ] at hRy
    simp only [R] at hRy
    push_cast at hRy
    simp only [θ', Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [← hRy, neg_mul, Complex.exp_neg]
    have he := Complex.exp_ne_zero ((θ y : ℂ) * Complex.I)
    field_simp
    linear_combination -(z' y) * hzz
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun y =>
    (hasFDerivAt_alphaComplex h.contDiff_spinor y).continuousAt
  have hzc' : Continuous z' := continuous_iff_continuousAt.2 fun y =>
    (hasFDerivAt_alphaComplex h'.contDiff_spinor y).continuousAt
  have hθ'c : ContDiff ℝ 2 θ' := hθc.add contDiff_const
  have hall : ∀ y, z' y = Complex.exp ((θ' y : ℂ) * Complex.I) * z y := fun y => by
    by_cases hy : 0 < coreDistSq y
    · exact hrel y hy
    have h12 : y 1 = 0 := by
      unfold coreDistSq at hy
      nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
    set c : ℝ → Fin 3 → ℝ := fun t => y + t • Pi.single 1 1
    have hc : Tendsto c (𝓝[>] 0) (𝓝 y) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 y
        (by simp)).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (((hzc'.tendsto y).comp hc).congr'
      (eventually_nhdsWithin_of_forall fun t ht => hrel (c t) ?_))
      ((((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hθ'c.continuous).mul
        continuous_const)).mul hzc).tendsto y).comp hc)
    have ht0 : 0 < t := ht
    simp [c, coreDistSq, h12]
    positivity
  refine ⟨θ', hθ'c, ?_, fun y => spinorSMul_exp_eq _ ⟨(hJK y).1, (hJK y).2.1⟩
    ⟨(hJK' y).1, (hJK' y).2.1⟩ (hall y), fun y k => ?_⟩
  · -- periodicity up to a multiple of `2 π`
    have hper : ∀ y, frameField q s (0 : Fin 3) (y + Pi.single 0 ℓ) = frameField q s 0 y :=
      fun y => frameField_add 0 y 1
    set δ := fun y => θ' (y + Pi.single 0 ℓ) - θ' y
    have hδd : ∀ y, HasFDerivAt δ (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) y := fun y => by
      refine ((((hθ'c.differentiable (by norm_num) _).hasFDerivAt).comp y
        ((hasFDerivAt_id y).add_const (Pi.single 0 ℓ))).sub
          (hθ'c.differentiable (by norm_num) y).hasFDerivAt).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨c, rfl⟩ := exists_eq_sum_smul_frameField hq s y v
      rw [map_sum, zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_smul, smul_eq_zero]
      right
      have e1 : fderiv ℝ θ' (y + Pi.single 0 ℓ) (frameField q s k y) = B (y + Pi.single 0 ℓ) k := by
        rw [← frameField_add k y 1]
        exact (hθ'k _ k).trans (hθ _ k)
      have e2 : fderiv ℝ θ' y (frameField q s k y) = B y k := (hθ'k _ k).trans (hθ _ k)
      simp [e1, e2, B, h.periodic_gauge y, h'.periodic_gauge y]
    have hδ : ∀ y, δ y = δ ![0, 1, 0] := fun y => by
      exact is_const_of_fderiv_eq_zero (fun y => (hδd y).differentiableAt)
        (fun y => (hδd y).fderiv) y _
    have hz0 : z ![0, 1, 0] ≠ 0 := fun e => by
      have := hpos ![0, 1, 0] (by simp [coreDistSq])
      have hn := hzn (χ := ψ) ![0, 1, 0]
      simp only [z] at e
      rw [e, norm_zero] at hn
      exact absurd hn.symm (Real.sqrt_pos.2 this).ne'
    have e1 := hall (![0, 1, 0] + Pi.single 0 ℓ)
    have e2 := hall ![0, 1, 0]
    simp only [z, z', h.periodic_spinor, h'.periodic_spinor] at e1 e2
    rw [e2] at e1
    have hexp := mul_right_cancel₀ hz0 e1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp.symm
    refine ⟨n, fun y => ?_⟩
    have hn' := congrArg Complex.im hn
    have := hδ y
    simp only [δ] at this
    generalize θ' (![0, 1, 0] + Pi.single 0 ℓ) = A, θ' ![0, 1, 0] = B' at hn' this
    simp at hn'
    linarith
  · rw [hθ'k, hθ]
    simp [B]
    ring

end SeibergWitten.SolidTorus

end
