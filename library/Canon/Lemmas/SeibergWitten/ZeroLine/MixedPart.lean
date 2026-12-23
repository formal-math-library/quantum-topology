/-
The equations for what keeps a solution from being holomorphic near a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.Solution

/-!
# The mixed part of a solution near a line of zeros

Near a line of zeros the derivatives which keep a solution of the Seiberg-Witten equations from
being holomorphic solve equations of the first order themselves. So the sum of their squares and of
the square of `ᾱ β - w` is a divergence, up to terms with `w`.

## Main results

* `SeibergWitten.ZeroLine.IsSolutionOn.mixedDensity_eq_of_fst`: where `α` has no zeros.
* `SeibergWitten.ZeroLine.IsSolutionOn.mixedDensity_eq_of_snd`: where `β` has no zeros.
* `SeibergWitten.ZeroLine.IsSolutionOn.mixedDensity_eq`: everywhere, up to a multiple of `w`.
-/

open Complex EmbeddedContact Filter Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

section Rules

variable {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {η f u v : ℂ × ℂ → ℂ} {p : ℂ × ℂ}

/-- The derivative of a combination of sections. -/
theorem covariantDeriv_add_const_mul (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p)
    (s : ℂ) (x : ℂ × ℂ) : covariantDeriv A (fun q => u q + s * v q) p x =
      covariantDeriv A u p x + s * covariantDeriv A v p x := by
  have h : HasFDerivAt (fun q => u q + s * v q) _ p :=
    hu.hasFDerivAt.add (hv.hasFDerivAt.const_mul s)
  rw [covariantDeriv, h.fderiv]
  simp [covariantDeriv]
  ring

/-- The derivative of the derivative of a section along `y`. -/
theorem hasFDerivAt_covariantDeriv (hA : ContDiffAt ℝ ∞ A p) (hη : ContDiffAt ℝ ∞ η p)
    (y : ℂ × ℂ) : ∃ L : ℂ × ℂ →L[ℝ] ℂ, HasFDerivAt (fun q => covariantDeriv A η q y) L p ∧
      ∀ x, L x = fderiv ℝ (fderiv ℝ η) p x y +
        I * (fderiv ℝ A p x y * η p + A p y * fderiv ℝ η p x) := by
  have h1 := ((hη.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const y p)
  have h2 := ofRealCLM.hasFDerivAt.comp p
    ((hA.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const y p))
  refine ⟨_, h1.add ((h2.const_mul I).mul (hη.differentiableAt (by simp)).hasFDerivAt), fun x => ?_⟩
  simp
  ring

/-- The derivatives of a section commute up to the curvature. -/
theorem covariantDeriv_covariantDeriv_sub (hA : ContDiffAt ℝ ∞ A p) (hη : ContDiffAt ℝ ∞ η p)
    (x y : ℂ × ℂ) : covariantDeriv A (fun q => covariantDeriv A η q y) p x -
      covariantDeriv A (fun q => covariantDeriv A η q x) p y =
        I * connectionCurvature A p x y * η p := by
  obtain ⟨L, hL, hLx⟩ := hasFDerivAt_covariantDeriv hA hη y
  obtain ⟨L', hL', hLy⟩ := hasFDerivAt_covariantDeriv hA hη x
  have hs : fderiv ℝ (fderiv ℝ η) p x y = fderiv ℝ (fderiv ℝ η) p y x := by
    refine hη.isSymmSndFDerivAt ?_ _ _
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  simp only [covariantDeriv.eq_def A (fun q => covariantDeriv A η q _), hL.fderiv, hL'.fderiv, hLx,
    hLy, hs]
  simp only [covariantDeriv, connectionCurvature, ofReal_sub]
  ring

/-- The derivatives `D x + i D (i x)` of a section commute up to the curvature. -/
theorem dbarAlong_dbarAlong_sub (hA : ContDiffAt ℝ ∞ A p) (hη : ContDiffAt ℝ ∞ η p)
    (x y : ℂ × ℂ) : dbarAlong A (dbarAlong A η y) x p - dbarAlong A (dbarAlong A η x) y p =
      (I * (connectionCurvature A p x y - connectionCurvature A p (I • x) (I • y)) -
        (connectionCurvature A p x (I • y) + connectionCurvature A p (I • x) y)) * η p := by
  have hd := fun z => (hasFDerivAt_covariantDeriv hA hη z).choose_spec.1.differentiableAt
  have h := covariantDeriv_covariantDeriv_sub hA hη
  have h1 : ∀ z x, covariantDeriv A (dbarAlong A η z) p x = _ := fun z =>
    covariantDeriv_add_const_mul (hd z) (hd (I • z)) I
  simp only [dbarAlong.eq_def A (dbarAlong A η _), h1]
  linear_combination h x y + I * h x (I • y) + I * h (I • x) y - h (I • x) (I • y) +
    (covariantDeriv A (fun q => covariantDeriv A η q (I • y)) p (I • x) -
      covariantDeriv A (fun q => covariantDeriv A η q (I • x)) p (I • y) +
      (connectionCurvature A p x (I • y) + connectionCurvature A p (I • x) y) * η p) * I_sq

/-- The derivatives `D x - i D (i x)` of a section commute up to the curvature. -/
theorem delAlong_delAlong_sub (hA : ContDiffAt ℝ ∞ A p) (hη : ContDiffAt ℝ ∞ η p)
    (x y : ℂ × ℂ) : delAlong A (delAlong A η y) x p - delAlong A (delAlong A η x) y p =
      (I * (connectionCurvature A p x y - connectionCurvature A p (I • x) (I • y)) +
        (connectionCurvature A p x (I • y) + connectionCurvature A p (I • x) y)) * η p := by
  have hd := fun z => (hasFDerivAt_covariantDeriv hA hη z).choose_spec.1.differentiableAt
  have h := covariantDeriv_covariantDeriv_sub hA hη
  have h0 : ∀ z, delAlong A η z = fun q =>
      covariantDeriv A η q z + -I * covariantDeriv A η q (I • z) :=
    fun z => funext fun q => by rw [delAlong, sub_eq_add_neg, neg_mul]
  have h1 : ∀ z x, covariantDeriv A (delAlong A η z) p x = _ := fun z x => by
    rw [h0, covariantDeriv_add_const_mul (hd z) (hd (I • z))]
  simp only [delAlong.eq_def A (delAlong A η _), h1]
  linear_combination h x y - I * h x (I • y) - I * h (I • x) y - h (I • x) (I • y) +
    (covariantDeriv A (fun q => covariantDeriv A η q (I • y)) p (I • x) -
      covariantDeriv A (fun q => covariantDeriv A η q (I • x)) p (I • y) -
      (connectionCurvature A p x (I • y) + connectionCurvature A p (I • x) y) * η p) * I_sq

private theorem hasFDerivAt_conj (hf : DifferentiableAt ℝ f p) :
    HasFDerivAt (fun q => conj (f q)) ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f p)) p :=
  conjCLE.hasFDerivAt.comp p hf.hasFDerivAt

section Products

variable (hf : DifferentiableAt ℝ f p) (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p)
  (x : ℂ × ℂ)

include hu hv

/-- The product of a section and the conjugate of another one. -/
theorem dbarAlong_mul_conj : dbarAlong 0 (fun q => u q * conj (v q)) x p =
    dbarAlong A u x p * conj (v p) + u p * conj (delAlong A v x p) := by
  have h : HasFDerivAt (fun q => u q * conj (v q)) _ p := hu.hasFDerivAt.mul (hasFDerivAt_conj hv)
  simp only [dbarAlong, delAlong, covariantDeriv, h.fderiv]
  simp
  ring

include hf

/-- The difference of the product of the conjugate of a section and another one, and a function. -/
theorem delAlong_conj_mul_sub : delAlong 0 (fun q => conj (u q) * v q - f q) x p =
    conj (dbarAlong A u x p) * v p + conj (u p) * delAlong A v x p - delAlong 0 f x p := by
  have h : HasFDerivAt (fun q => conj (u q) * v q - f q) _ p :=
    ((hasFDerivAt_conj hu).mul hv.hasFDerivAt).sub hf.hasFDerivAt
  simp only [dbarAlong, delAlong, covariantDeriv, h.fderiv]
  simp
  ring

/-- The quotient of two sections, times the conjugate of a function. -/
theorem dbarAlong_conj_mul_div (h0 : v p ≠ 0) :
    dbarAlong 0 (fun q => conj (f q) * u q / v q) x p = conj (delAlong 0 f x p) * (u p / v p) +
      conj (f p) * (dbarAlong A u x p / v p - u p * dbarAlong A v x p / v p ^ 2) := by
  have h : HasFDerivAt (fun q => conj (f q) * u q * (v q)⁻¹) _ p :=
    ((hasFDerivAt_conj hf).mul hu.hasFDerivAt).mul ((hasFDerivAt_inv' h0).comp p hv.hasFDerivAt)
  simp only [div_eq_mul_inv, dbarAlong, delAlong, covariantDeriv, h.fderiv]
  simp
  field_simp
  ring

/-- The conjugate of the quotient of two sections, times the conjugate of a function. -/
theorem dbarAlong_conj_mul_conj_div (h0 : v p ≠ 0) :
    dbarAlong 0 (fun q => conj (f q) * conj (u q / v q)) x p = conj (delAlong 0 f x p *
      (u p / v p) + f p * (delAlong A u x p / v p - u p * delAlong A v x p / v p ^ 2)) := by
  have h1 : HasFDerivAt (fun q => u q * (v q)⁻¹) _ p :=
    hu.hasFDerivAt.mul ((hasFDerivAt_inv' h0).comp p hv.hasFDerivAt)
  have h : HasFDerivAt (fun q => conj (f q) * conj (u q * (v q)⁻¹)) _ p :=
    (hasFDerivAt_conj hf).mul (hasFDerivAt_conj h1.differentiableAt)
  have h0' : conj (v p) ≠ 0 := (map_ne_zero _).2 h0
  simp only [div_eq_mul_inv, dbarAlong, delAlong, covariantDeriv, h.fderiv, h1.fderiv]
  simp
  field_simp
  ring

end Products

/-- The operator depends only on the section near the point. -/
theorem dbarAlong_congr (h : u =ᶠ[𝓝 p] v) (x : ℂ × ℂ) : dbarAlong A u x p = dbarAlong A v x p := by
  simp only [dbarAlong, covariantDeriv, h.fderiv_eq, h.eq_of_nhds]

/-- The operator of the negative of a section. -/
theorem dbarAlong_neg (x : ℂ × ℂ) : dbarAlong A (fun q => -u q) x p = -dbarAlong A u x p := by
  simp only [dbarAlong, covariantDeriv, fderiv_fun_neg, neg_apply]
  ring

end Rules

variable {κ : ℝ} {c : ℂ × ℂ → ℝ} {w : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
  {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ} {p : ℂ × ℂ}

namespace IsSolutionOn

variable (h : IsSolutionOn κ c w U A α β)
include h

/-- The first part of a solution is differentiable. -/
theorem differentiableAt_fst (hU' : U ∈ 𝓝 p) : DifferentiableAt ℝ α p :=
  (h.contDiffOn_first.contDiffAt hU').differentiableAt (by simp)

/-- The second part of a solution is differentiable. -/
theorem differentiableAt_snd (hU' : U ∈ 𝓝 p) : DifferentiableAt ℝ β p :=
  (h.contDiffOn_second.contDiffAt hU').differentiableAt (by simp)

/-- The parts of the derivative of `β` are differentiable. -/
theorem differentiableAt_delAlong (hU' : U ∈ 𝓝 p) (x : ℂ × ℂ) :
    DifferentiableAt ℝ (delAlong A β x) p := by
  have hd := fun z => (hasFDerivAt_covariantDeriv (h.contDiffOn_form.contDiffAt hU')
    (h.contDiffOn_second.contDiffAt hU') z).choose_spec.1.differentiableAt
  exact (hd x).sub ((hd (I • x)).const_mul I)

variable (hU : IsOpen U) (hp : p ∈ U)
include hU hp

/-- The first equation for the mixed part. -/
theorem dbarAlong_delAlong_add :
    dbarAlong A (delAlong A β (1, 0)) (1, 0) p + dbarAlong A (delAlong A β (0, 1)) (0, 1) p =
      2 * κ * (conj (α p) * β p - w p) * α p := by
  have hU' := hU.mem_nhds hp
  have h1 : delAlong A β (1, 0) =ᶠ[𝓝 p] fun q => -dbarAlong A α (0, 1) q := by
    filter_upwards [hU'] with q hq
    rw [h.dbarAlong_snd q hq, neg_neg]
  have h2 : delAlong A β (0, 1) =ᶠ[𝓝 p] dbarAlong A α (1, 0) := by
    filter_upwards [hU'] with q hq
    rw [h.dbarAlong_fst q hq]
  rw [dbarAlong_congr h1, dbarAlong_congr h2, dbarAlong_neg]
  have h3 := dbarAlong_dbarAlong_sub (h.contDiffOn_form.contDiffAt hU')
    (h.contDiffOn_first.contDiffAt hU') (1, 0) (0, 1)
  have h4 := h.curvature_eq p hp
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] at h3
  linear_combination -h3 - I * α p * h4 + α p * (connectionCurvature A p (1, 0) (0, I) +
    connectionCurvature A p (I, 0) (0, 1) - 2 * κ * (conj (α p) * β p - w p)) * I_sq

/-- The second equation for the mixed part. -/
theorem delAlong_delAlong_sub :
    delAlong A (delAlong A β (0, 1)) (1, 0) p - delAlong A (delAlong A β (1, 0)) (0, 1) p =
      2 * κ * conj (conj (α p) * β p - w p) * β p := by
  have hU' := hU.mem_nhds hp
  have h3 := ZeroLine.delAlong_delAlong_sub (h.contDiffOn_form.contDiffAt hU')
    (h.contDiffOn_second.contDiffAt hU') (1, 0) (0, 1)
  have h4 := congrArg conj (h.curvature_eq p hp)
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] at h3
  simp only [map_add, map_sub, map_mul, conj_I, conj_ofReal, map_ofNat, conj_conj] at h4 ⊢
  linear_combination h3 + I * β p * h4 + β p * (connectionCurvature A p (1, 0) (0, I) +
    connectionCurvature A p (I, 0) (0, 1) - 2 * κ * (α p * conj (β p) - conj (w p))) * I_sq

/-- The derivative of the product of the parts of the spinor, less `w`. -/
theorem delAlong_product (hw : ContDiffOn ℝ ∞ w U) :
    delAlong 0 (fun q => conj (α q) * β q - w q) (1, 0) p =
        conj (delAlong A β (0, 1) p) * β p + conj (α p) * delAlong A β (1, 0) p -
          delAlong 0 w (1, 0) p ∧
      delAlong 0 (fun q => conj (α q) * β q - w q) (0, 1) p =
        -conj (delAlong A β (1, 0) p) * β p + conj (α p) * delAlong A β (0, 1) p -
          delAlong 0 w (0, 1) p := by
  have hU' := hU.mem_nhds hp
  have h1 := delAlong_conj_mul_sub (A := A) ((hw.contDiffAt hU').differentiableAt (by simp))
    (h.differentiableAt_fst hU') (h.differentiableAt_snd hU')
  rw [h1, h1, h.dbarAlong_fst p hp, h.dbarAlong_snd p hp, map_neg]
  exact ⟨rfl, rfl⟩

end IsSolutionOn

/-- The mixed density as a complex number. -/
theorem ofReal_mixedDensity : (mixedDensity κ w A α β p : ℂ) =
    conj (delAlong A β (1, 0) p) * delAlong A β (1, 0) p +
      conj (delAlong A β (0, 1) p) * delAlong A β (0, 1) p +
        2 * κ * (conj (conj (α p) * β p - w p) * (conj (α p) * β p - w p)) := by
  simp only [conj_mul', mixedDensity]
  push_cast
  rfl

/-- **The mixed density is a divergence** where `α` has no zero. -/
theorem IsSolutionOn.mixedDensity_eq_of_fst (h : IsSolutionOn κ c w U A α β) (hU : IsOpen U)
    (hw : ContDiffOn ℝ ∞ w U) (hp : p ∈ U) (hα : α p ≠ 0) : (mixedDensity κ w A α β p : ℂ) =
      dbarAlong 0 (fun q => conj (conj (α q) * β q - w q) * delAlong A β (1, 0) q / α q) (1, 0) p +
      dbarAlong 0 (fun q => conj (conj (α q) * β q - w q) * delAlong A β (0, 1) q / α q) (0, 1) p +
        (delAlong A β (1, 0) p * conj (delAlong 0 w (1, 0) p) +
          delAlong A β (0, 1) p * conj (delAlong 0 w (0, 1) p)) / α p := by
  have hU' := hU.mem_nhds hp
  have hαd := h.differentiableAt_fst hU'
  have hβd := h.differentiableAt_snd hU'
  have hQ : DifferentiableAt ℝ (fun q => conj (α q) * β q - w q) p :=
    ((hasFDerivAt_conj hαd).differentiableAt.mul hβd).sub
      ((hw.contDiffAt hU').differentiableAt (by simp))
  obtain ⟨h1, h2⟩ := h.delAlong_product hU hp hw
  rw [dbarAlong_conj_mul_div (A := A) hQ (h.differentiableAt_delAlong hU' _) hαd _ hα,
    dbarAlong_conj_mul_div (A := A) hQ (h.differentiableAt_delAlong hU' _) hαd _ hα, h1, h2,
    h.dbarAlong_fst p hp, h.dbarAlong_snd p hp, ofReal_mixedDensity]
  have h3 := h.dbarAlong_delAlong_add hU hp
  simp only [map_add, map_sub, map_mul, map_neg, conj_conj]
  field_simp
  linear_combination -α p * (α p * conj (β p) - conj (w p)) * h3

/-- **The mixed density is a divergence** where `β` has no zero. -/
theorem IsSolutionOn.mixedDensity_eq_of_snd (h : IsSolutionOn κ c w U A α β) (hU : IsOpen U)
    (hw : ContDiffOn ℝ ∞ w U) (hp : p ∈ U) (hβ : β p ≠ 0) : (mixedDensity κ w A α β p : ℂ) =
      dbarAlong 0 (fun q => conj (conj (α q) * β q - w q) * conj (delAlong A β (0, 1) q / β q))
          (1, 0) p -
      dbarAlong 0 (fun q => conj (conj (α q) * β q - w q) * conj (delAlong A β (1, 0) q / β q))
          (0, 1) p +
        conj ((delAlong A β (0, 1) p * delAlong 0 w (1, 0) p -
          delAlong A β (1, 0) p * delAlong 0 w (0, 1) p) / β p) := by
  have hU' := hU.mem_nhds hp
  have hαd := h.differentiableAt_fst hU'
  have hβd := h.differentiableAt_snd hU'
  have hQ : DifferentiableAt ℝ (fun q => conj (α q) * β q - w q) p :=
    ((hasFDerivAt_conj hαd).differentiableAt.mul hβd).sub
      ((hw.contDiffAt hU').differentiableAt (by simp))
  obtain ⟨h1, h2⟩ := h.delAlong_product hU hp hw
  rw [dbarAlong_conj_mul_conj_div (A := A) hQ (h.differentiableAt_delAlong hU' _) hβd _ hβ,
    dbarAlong_conj_mul_conj_div (A := A) hQ (h.differentiableAt_delAlong hU' _) hβd _ hβ, h1, h2,
    ← map_sub, ← map_add, ← conj_ofReal, ofReal_mixedDensity]
  have h3 := h.delAlong_delAlong_sub hU hp
  congr 1
  simp only [map_sub, map_mul, conj_conj] at h3 ⊢
  field_simp
  linear_combination -β p * (conj (α p) * β p - w p) * h3

/-- **The mixed density is a divergence**, up to a multiple of the product of the spinor's parts. -/
theorem IsSolutionOn.mixedDensity_eq (h : IsSolutionOn κ c w U A α β) (hU : IsOpen U) (hp : p ∈ U) :
    (mixedDensity κ w A α β p : ℂ) =
      dbarAlong 0 (fun q => delAlong A β (1, 0) q * conj (β q)) (1, 0) p +
      dbarAlong 0 (fun q => delAlong A β (0, 1) q * conj (β q)) (0, 1) p -
        2 * κ * (conj (α p) * β p - w p) * conj (w p) := by
  have hU' := hU.mem_nhds hp
  have hβd := h.differentiableAt_snd hU'
  rw [dbarAlong_mul_conj (A := A) (h.differentiableAt_delAlong hU' _) hβd,
    dbarAlong_mul_conj (A := A) (h.differentiableAt_delAlong hU' _) hβd, ofReal_mixedDensity]
  have h3 := h.dbarAlong_delAlong_add hU hp
  simp only [map_sub, map_mul, conj_conj]
  linear_combination -conj (β p) * h3

end SeibergWitten.ZeroLine
