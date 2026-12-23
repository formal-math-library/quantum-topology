/-
One-forms that change a field along a line.
-/
import Canon.Lemmas.Manifold.AngularVelocity
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PathSize
import Canon.Lemmas.SeibergWitten.VortexSurface.FrameState

/-!
# Fields that are changed along a line

A field without divergence on a three-manifold has length one along one of its lines, to second
order. We add the derivative of a one-form, so that the field has given values of length one on the
line, and its length is one to second order again. The one-form depends smoothly on parameters.

## Main definition

* `SeibergWitten.VortexSurface.gradientIn`: the derivatives of a function along a frame.

## Main result

* `SeibergWitten.VortexSurface.exists_correction`
-/

open Filter Manifold Matrix Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- The derivatives of a function along a frame. -/
def gradientIn (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (f : M → ℝ) (y : M) (k : Fin 3) :
    ℝ :=
  frameDeriv e k f y

/-- The one-form `∑ i, f i • d (x i)`. -/
private def coordForm (x f : Fin 3 → M → ℝ) : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ :=
  (fun y => f 0 y • differential (𝓡 3) (x 0) y) + (fun y => f 1 y • differential (𝓡 3) (x 1) y) +
    fun y => f 2 y • differential (𝓡 3) (x 2) y

section Static

variable {x f : Fin 3 → M → ℝ} (hx : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (x i))
  (hf : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f i))
include hx hf

private theorem isSmoothForm_coordForm : IsSmoothForm (𝓡 3) (coordForm x f) :=
  (((isSmoothForm_differential (hx 0)).fun_smul (hf 0)).add
    ((isSmoothForm_differential (hx 1)).fun_smul (hf 1))).add
      ((isSmoothForm_differential (hx 2)).fun_smul (hf 2))

omit hf in
private theorem formField_coordForm (y : M) :
    formField e (coordForm x f) y = ∑ i, f i y • gradientIn e (x i) y := by
  have h1 (i k : Fin 3) : differential (𝓡 3) (x i) y (fun _ => e k y) = gradientIn e (x i) y k :=
    (congrArg (differential (𝓡 3) (x i) y) (Matrix.vec_single_eq_const _).symm).trans
      (differential_apply ((hx i).mdifferentiableAt (by simp)) (e k y))
  funext k
  rw [Fin.sum_univ_three]
  change f 0 y * differential (𝓡 3) (x 0) y (fun _ => e k y) +
    f 1 y * differential (𝓡 3) (x 1) y (fun _ => e k y) +
      f 2 y * differential (𝓡 3) (x 2) y (fun _ => e k y) = _
  rw [h1, h1, h1]
  rfl

private theorem curlField_coordForm (y : M) : curlField e (coordForm x f) y =
    ∑ i, gradientIn e (f i) y ⨯₃ gradientIn e (x i) y := by
  have h1 {g : M → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (k : Fin 3) :
      differential (𝓡 3) g y ![e k y] = gradientIn e g y k :=
    differential_apply (hg.mdifferentiableAt (by simp)) (e k y)
  have h2 (i j k : Fin 3) : extDeriv (𝓡 3) (fun y => f i y • differential (𝓡 3) (x i) y) y
      ![e j y, e k y] = gradientIn e (f i) y j * gradientIn e (x i) y k -
        gradientIn e (f i) y k * gradientIn e (x i) y j := by
    have h3 : extDeriv (𝓡 3) (differential (𝓡 3) (x i)) = 0 :=
      extDeriv_extDeriv (isSmoothForm_functionForm (hx i))
    rw [extDeriv_fun_smul (hf i) (isSmoothForm_differential (hx i)), h3, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, wedgeOne_apply_one, h1 (hf i), h1 (hf i), h1 (hx i),
      h1 (hx i)]
    simp
  have h4 (i : Fin 3) := (isSmoothForm_differential (hx i)).fun_smul (hf i)
  funext k
  rw [curlField, coordForm, extDeriv_add ((h4 0).add (h4 1)) (h4 2), extDeriv_add (h4 0) (h4 1),
    Fin.sum_univ_three]
  have h5 (i : Fin 3) := h2 i (k + 1) (k + 2)
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h5 0) (h5 1)) (h5 2)).trans ?_
  fin_cases k <;> simp [cross_apply]

end Static

section Gradient

variable {f g : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
include hf hg

omit [IsManifold (𝓡 3) ∞ M] in
private theorem gradientIn_mul (y : M) : gradientIn e (fun y => f y * g y) y =
    f y • gradientIn e g y + g y • gradientIn e f y := by
  funext k
  refine (frameDeriv_fun_mul e k (hf.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))).trans ?_
  exact congrArg (f y * frameDeriv e k g y + ·) (mul_comm _ _)

omit [IsManifold (𝓡 3) ∞ M] in
private theorem gradientIn_sub (y : M) : gradientIn e (fun y => f y - g y) y =
    gradientIn e f y - gradientIn e g y := by
  funext k
  have h := ((hf.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt.sub
    (hg.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt).mfderiv
  exact congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℝ => L (e k y)) h

end Gradient

private theorem contMDiff_gradientIn (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (gradientIn e f) :=
  contMDiff_pi_space.2 fun k => (contMDiff_frameDeriv_family he k (W := ℝ) (F := fun _ => f)
    (hf.comp contMDiff_snd)).comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

/-- Coefficients of a one-form whose derivative is given along the line `x 0 = x 1 = 0`. -/
private def firstCoeff (x B : Fin 3 → M → ℝ) : Fin 3 → M → ℝ :=
  ![fun _ => 0, fun y => B 2 y * x 0 y, fun y => B 0 y * x 1 y - B 1 y * x 0 y]

/-- Coefficients of a one-form whose derivative is given to second order along the line
`x 0 = x 1 = 0`. -/
private def secondCoeff (x : Fin 3 → M → ℝ) (C : Fin 2 → M → ℝ) : Fin 3 → M → ℝ :=
  ![fun y => -(x 1 y * (x 1 y * C 1 y)), fun y => x 0 y * (x 0 y * C 0 y), fun _ => 0]

section Static

variable {x B : Fin 3 → M → ℝ} {C : Fin 2 → M → ℝ} (hx : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (x i))

omit [IsManifold (𝓡 3) ∞ M] in
include hx in
private theorem contMDiff_firstCoeff (hB : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (B i)) (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (firstCoeff x B i) := by
  fin_cases i
  exacts [contMDiff_const, (hB 2).mul (hx 0), ((hB 0).mul (hx 1)).sub ((hB 1).mul (hx 0))]

omit [IsManifold (𝓡 3) ∞ M] in
include hx in
private theorem contMDiff_secondCoeff (hC : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (C i)) (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (secondCoeff x C i) := by
  fin_cases i
  exacts [((hx 1).mul ((hx 1).mul (hC 1))).neg, (hx 0).mul ((hx 0).mul (hC 0)), contMDiff_const]

include hx in
private theorem curlField_firstCoeff (hB : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (B i)) {y : M}
    (h0 : x 0 y = 0) (h1 : x 1 y = 0) : curlField e (coordForm x (firstCoeff x B)) y =
      B 0 y • (gradientIn e (x 1) y ⨯₃ gradientIn e (x 2) y) +
        B 1 y • (gradientIn e (x 2) y ⨯₃ gradientIn e (x 0) y) +
          B 2 y • (gradientIn e (x 0) y ⨯₃ gradientIn e (x 1) y) := by
  rw [curlField_coordForm hx (contMDiff_firstCoeff hx hB), Fin.sum_univ_three]
  have e0 : gradientIn e (firstCoeff x B 0) y = 0 := funext fun k => frameDeriv_fun_const e k _ y
  have e1 : gradientIn e (firstCoeff x B 1) y = B 2 y • gradientIn e (x 0) y := by
    refine (gradientIn_mul (hB 2) (hx 0) y).trans ?_
    rw [h0, zero_smul, add_zero]
  have e2 : gradientIn e (firstCoeff x B 2) y =
      B 0 y • gradientIn e (x 1) y - B 1 y • gradientIn e (x 0) y := by
    refine (gradientIn_sub (f := fun y => B 0 y * x 1 y) (g := fun y => B 1 y * x 0 y)
      ((hB 0).mul (hx 1)) ((hB 1).mul (hx 0)) y).trans ?_
    rw [gradientIn_mul (hB 0) (hx 1), gradientIn_mul (hB 1) (hx 0), h0, h1, zero_smul,
      zero_smul, add_zero, add_zero]
  rw [e0, e1, e2]
  ext k
  fin_cases k <;> simp [cross_apply] <;> ring

include hx in
private theorem curlField_secondCoeff
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hC : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (C i)) {y : M} (h0 : x 0 y = 0)
    (h1 : x 1 y = 0) : curlField e (coordForm x (secondCoeff x C)) y = 0 ∧
      ∀ k, frameDeriv e k (curlField e (coordForm x (secondCoeff x C))) y =
        (2 * (C 0 y * frameDeriv e k (x 0) y + C 1 y * frameDeriv e k (x 1) y)) •
          (gradientIn e (x 0) y ⨯₃ gradientIn e (x 1) y) := by
  let r (i : Fin 2) (j : Fin 3) (z : M) : Fin 3 → ℝ :=
    gradientIn e (fun z => x j z * C i z) z + C i z • gradientIn e (x j) z
  have hr (i : Fin 2) (j : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (r i j) :=
    (contMDiff_gradientIn he ((hx j).mul (hC i))).add
      ((hC i).smul (contMDiff_gradientIn he (hx j)))
  have h2 (i : Fin 2) (j : Fin 3) (z : M) :
      gradientIn e (fun z => x j z * (x j z * C i z)) z = x j z • r i j z := by
    refine (gradientIn_mul (hx j) ((hx j).mul (hC i)) z).trans ?_
    rw [smul_add, smul_smul]
    rfl
  have h3 : curlField e (coordForm x (secondCoeff x C)) = fun z =>
      x 0 z • (r 0 0 z ⨯₃ gradientIn e (x 1) z) + x 1 z • (gradientIn e (x 0) z ⨯₃ r 1 1 z) := by
    funext z
    rw [curlField_coordForm hx (contMDiff_secondCoeff hx hC), Fin.sum_univ_three]
    have e0 : gradientIn e (secondCoeff x C 0) z = -(x 1 z • r 1 1 z) := by
      rw [← h2]
      funext k
      exact frameDeriv_clm_apply e k (-ContinuousLinearMap.id ℝ ℝ)
        (((hx 1).mul ((hx 1).mul (hC 1))).mdifferentiableAt (x := z) (by simp))
    have e1 : gradientIn e (secondCoeff x C 1) z = x 0 z • r 0 0 z := h2 0 0 z
    have e2 : gradientIn e (secondCoeff x C 2) z = 0 :=
      funext fun k => frameDeriv_fun_const e k _ z
    rw [e0, e1, e2]
    ext k
    fin_cases k <;> simp [cross_apply] <;> ring
  have h4 {a : M → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) {j : Fin 3}
      (hj : x j y = 0) (k : Fin 3) :
      frameDeriv e k (fun z => x j z • a z) y = frameDeriv e k (x j) y • a y := by
    rw [frameDeriv_fun_smul e k ((hx j).mdifferentiableAt (by simp))
      (ha.mdifferentiableAt (by simp)), hj, zero_smul, zero_add]
  have h5 := contMDiff_cross (hr 0 0) (contMDiff_gradientIn he (hx 1))
  have h6 := contMDiff_cross (contMDiff_gradientIn he (hx 0)) (hr 1 1)
  have h7 (i : Fin 2) (j : Fin 3) (hj : x j y = 0) :
      r i j y = (2 * C i y) • gradientIn e (x j) y := by
    change gradientIn e (fun z => x j z * C i z) y + C i y • gradientIn e (x j) y = _
    rw [gradientIn_mul (hx j) (hC i), hj, zero_smul, zero_add, ← add_smul, ← two_mul]
  refine ⟨by rw [h3]; simp [h0, h1], fun k => ?_⟩
  rw [h3]
  refine (frameDeriv_fun_add e k (((hx 0).smul h5).mdifferentiableAt (by simp))
    (((hx 1).smul h6).mdifferentiableAt (by simp))).trans ?_
  refine (congrArg₂ (· + ·) (h4 h5 h0 k) (h4 h6 h1 k)).trans ?_
  rw [h7 0 0 h0, h7 1 1 h1]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, ← add_smul]
  ring_nf

end Static

section Family

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivatives along a frame of a smooth family are a smooth family. -/
theorem isSmoothFunctionFamily_gradientIn
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f : W → M → ℝ}
    (hf : IsSmoothFunctionFamily f) : IsSmoothFunctionFamily fun p => gradientIn e (f p) :=
  contMDiff_pi_space.2 (hf.frameDeriv he)

section

variable {x f : W → Fin 3 → M → ℝ} (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (hx : ∀ i, IsSmoothFunctionFamily fun p => x p i)
  (hf : ∀ i, IsSmoothFunctionFamily fun p => f p i)
include he hx hf

private theorem isSmoothFunctionFamily_formField :
    IsSmoothFunctionFamily fun p => formField e (coordForm (x p) (f p)) := by
  have h (i : Fin 3) : IsSmoothFunctionFamily fun p y => f p i y • gradientIn e (x p i) y :=
    ContMDiff.smul (hf i) (isSmoothFunctionFamily_gradientIn he (hx i))
  refine ((((h 0).add (h 1)).add (h 2)) : ContMDiff _ _ _ _).congr fun q => ?_
  exact (formField_coordForm (fun i => (hx i).contMDiff q.1) q.2).trans (Fin.sum_univ_three _)

private theorem isSmoothFunctionFamily_curlField :
    IsSmoothFunctionFamily fun p => curlField e (coordForm (x p) (f p)) := by
  have h (i : Fin 3) :
      IsSmoothFunctionFamily fun p y => gradientIn e (f p i) y ⨯₃ gradientIn e (x p i) y :=
    contMDiff_cross (isSmoothFunctionFamily_gradientIn he (hf i))
      (isSmoothFunctionFamily_gradientIn he (hx i))
  refine ((((h 0).add (h 1)).add (h 2)) : ContMDiff _ _ _ _).congr fun q => ?_
  exact (curlField_coordForm (fun i => (hx i).contMDiff q.1) (fun i => (hf i).contMDiff q.1)
    q.2).trans (Fin.sum_univ_three _)

end

section Algebra

variable {a b c : Fin 3 → ℝ} {R : ℝ} (hR : R * (a ⬝ᵥ (b ⨯₃ c)) = 1)
include hR

/-- A vector from its products with those of a basis. -/
private theorem eq_sum_cross (x : Fin 3 → ℝ) : x = (R * (x ⬝ᵥ a)) • (b ⨯₃ c) +
    (R * (x ⬝ᵥ b)) • (c ⨯₃ a) + (R * (x ⬝ᵥ c)) • (a ⨯₃ b) := by
  have h : (a ⬝ᵥ (b ⨯₃ c)) • x = (x ⬝ᵥ a) • (b ⨯₃ c) + (x ⬝ᵥ b) • (c ⨯₃ a) +
      (x ⬝ᵥ c) • (a ⨯₃ b) := by
    ext i
    fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  simp only [mul_smul, ← smul_add]
  rw [← h, smul_smul, hR, one_smul]

/-- A vector from its products with two others of a basis. -/
private theorem eq_sum_smul (x : Fin 3 → ℝ) : x = (R * (x ⬝ᵥ (b ⨯₃ c))) • a +
    (R * (x ⬝ᵥ (c ⨯₃ a))) • b + (R * (x ⬝ᵥ (a ⨯₃ b))) • c := by
  have h : (a ⬝ᵥ (b ⨯₃ c)) • x = (x ⬝ᵥ (b ⨯₃ c)) • a + (x ⬝ᵥ (c ⨯₃ a)) • b +
      (x ⬝ᵥ (a ⨯₃ b)) • c := by
    ext i
    fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  simp only [mul_smul, ← smul_add]
  rw [← h, smul_smul, hR, one_smul]

/-- The correction of second order. -/
private theorem second_order {v q w : Fin 3 → ℝ} {m τ : ℝ} (ha : v ⬝ᵥ a = 0) (hb : v ⬝ᵥ b = 0)
    (hq : v ⬝ᵥ q = 0) (hτ : τ * (w ⬝ᵥ v) = 1) (hm : m = -1 / 4 * (τ * (R * (v ⬝ᵥ c)))) (i : Fin 3) :
    q i + 2 * (w ⬝ᵥ ((2 * (m * (R * (q ⬝ᵥ (b ⨯₃ c))) * a i + m * (R * (q ⬝ᵥ (c ⨯₃ a))) * b i)) •
      (a ⨯₃ b))) = 0 := by
  have h1 := eq_sum_cross hR v
  rw [ha, hb, mul_zero, zero_smul, zero_smul, zero_add, zero_add] at h1
  have h2 : q ⬝ᵥ (a ⨯₃ b) = 0 := by
    have h3 : R * (v ⬝ᵥ c) ≠ 0 := fun h => by
      rw [h1, h, zero_smul, dotProduct_zero, mul_zero] at hτ
      exact zero_ne_one hτ
    rw [h1, smul_dotProduct, smul_eq_mul] at hq
    rw [dotProduct_comm]
    exact (mul_eq_zero.1 hq).resolve_left h3
  have h3 := congrFun (eq_sum_smul hR q) i
  rw [h2, mul_zero, zero_smul, add_zero] at h3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h3
  have h4 : 4 * m * (w ⬝ᵥ (a ⨯₃ b)) = -1 := by
    have h5 : w ⬝ᵥ v = R * (v ⬝ᵥ c) * (w ⬝ᵥ (a ⨯₃ b)) := by
      conv_lhs => rw [h1]
      rw [dotProduct_smul, smul_eq_mul]
    rw [h5] at hτ
    rw [hm]
    linear_combination -hτ
  rw [dotProduct_smul, smul_eq_mul]
  linear_combination h3 + (R * (q ⬝ᵥ (b ⨯₃ c)) * a i + R * (q ⬝ᵥ (c ⨯₃ a)) * b i) * h4

end Algebra

/-- **One-forms that change a field along lines.** The derivative of `β p` is `u p` on the line
`x p 0 = x p 1 = 0`. If the line belongs to the field `v p` and if `v p + u p` has the length of
`v p` there, the length stays the same to second order. The one-form is zero where `u p` is zero
nearby. -/
theorem exists_correction (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {x : W → Fin 3 → M → ℝ} (hx : ∀ i, IsSmoothFunctionFamily fun p => x p i) {R τ : W → M → ℝ}
    (hR : IsSmoothFunctionFamily R) (hτ : IsSmoothFunctionFamily τ) {v u : W → M → Fin 3 → ℝ}
    (hv : IsSmoothFunctionFamily v) (hu : IsSmoothFunctionFamily u)
    (hRu : ∀ p y, R p y * (gradientIn e (x p 0) y ⬝ᵥ
      (gradientIn e (x p 1) y ⨯₃ gradientIn e (x p 2) y)) = 1 ∨ ∀ᶠ z in 𝓝 y, u p z = 0) :
    ∃ β : W → (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ, (∀ p, IsSmoothForm (𝓡 3) (β p)) ∧
      (IsSmoothFunctionFamily fun p => formField e (β p)) ∧
      (∀ p y, (∀ᶠ z in 𝓝 y, u p z = 0) → β p y = 0) ∧
      (∀ p y, x p 0 y = 0 → x p 1 y = 0 → curlField e (β p) y = u p y) ∧
      ∀ (p : W) (c : ℝ → M) (t k : ℝ), MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c t →
        (∀ᶠ s in 𝓝 t, x p 0 (c s) = 0 ∧ x p 1 (c s) = 0 ∧
          (v p (c s) + u p (c s)) ⬝ᵥ (v p (c s) + u p (c s)) = v p (c s) ⬝ᵥ v p (c s)) →
        ∑ i, v p (c t) i • e i (c t) = k • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ) →
        τ p (c t) * ((v p (c t) + u p (c t)) ⬝ᵥ v p (c t)) = 1 →
        ∀ i, frameDeriv e i (fun y => (v p y + curlField e (β p) y) ⬝ᵥ
            (v p y + curlField e (β p) y)) (c t) =
          frameDeriv e i (fun y => v p y ⬝ᵥ v p y) (c t) := by
  let A (i : Fin 3) (p : W) : M → Fin 3 → ℝ := gradientIn e (x p i)
  have hA (i : Fin 3) : IsSmoothFunctionFamily (A i) := isSmoothFunctionFamily_gradientIn he (hx i)
  let B (p : W) (i : Fin 3) (y : M) : ℝ := R p y * (u p y ⬝ᵥ A i p y)
  have hB (i : Fin 3) : IsSmoothFunctionFamily fun p => B p i :=
    ContMDiff.mul hR (contMDiff_dotProduct hu (hA i))
  have hB' (i : Fin 3) : IsSmoothFunctionFamily fun p => firstCoeff (x p) (B p) i := by
    fin_cases i
    exacts [contMDiff_const, ContMDiff.mul (hB 2) (hx 0),
      ContMDiff.sub (ContMDiff.mul (hB 0) (hx 1)) (ContMDiff.mul (hB 1) (hx 0))]
  let D (p : W) : M → Fin 3 → ℝ := curlField e (coordForm (x p) (firstCoeff (x p) (B p)))
  have hD : IsSmoothFunctionFamily D := isSmoothFunctionFamily_curlField he hx hB'
  let g (p : W) (y : M) : ℝ := (v p y + D p y) ⬝ᵥ (v p y + D p y) - v p y ⬝ᵥ v p y
  have hvD : IsSmoothFunctionFamily fun p y => v p y + D p y := ContMDiff.add hv hD
  have hg : IsSmoothFunctionFamily g :=
    ContMDiff.sub (contMDiff_dotProduct hvD hvD) (contMDiff_dotProduct hv hv)
  have hq := isSmoothFunctionFamily_gradientIn he hg
  let m (p : W) (y : M) : ℝ := -1 / 4 * (τ p y * (R p y * (v p y ⬝ᵥ A 2 p y)))
  have hm : IsSmoothFunctionFamily m := ContMDiff.mul contMDiff_const
    (ContMDiff.mul hτ (ContMDiff.mul hR (contMDiff_dotProduct hv (hA 2))))
  let C (p : W) : Fin 2 → M → ℝ :=
    ![fun y => m p y * (R p y * (gradientIn e (g p) y ⬝ᵥ (A 1 p y ⨯₃ A 2 p y))),
      fun y => m p y * (R p y * (gradientIn e (g p) y ⬝ᵥ (A 2 p y ⨯₃ A 0 p y)))]
  have hC0 (i j : Fin 3) : IsSmoothFunctionFamily fun p y =>
      m p y * (R p y * (gradientIn e (g p) y ⬝ᵥ (A i p y ⨯₃ A j p y))) :=
    ContMDiff.mul hm (ContMDiff.mul hR (contMDiff_dotProduct hq (contMDiff_cross (hA i) (hA j))))
  have hC (i : Fin 2) : IsSmoothFunctionFamily fun p => C p i := by
    fin_cases i
    exacts [hC0 1 2, hC0 2 0]
  have hC' (i : Fin 3) : IsSmoothFunctionFamily fun p => secondCoeff (x p) (C p) i := by
    fin_cases i
    exacts [ContMDiff.neg (ContMDiff.mul (hx 1) (ContMDiff.mul (hx 1) (hC 1))),
      ContMDiff.mul (hx 0) (ContMDiff.mul (hx 0) (hC 0)), contMDiff_const]
  have hx' (p : W) (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (x p i) := (hx i).contMDiff p
  have hBs (p : W) := isSmoothForm_coordForm (hx' p) fun i => (hB' i).contMDiff p
  have hCs (p : W) := isSmoothForm_coordForm (hx' p) fun i => (hC' i).contMDiff p
  let β (p : W) : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ :=
    coordForm (x p) (firstCoeff (x p) (B p)) + coordForm (x p) (secondCoeff (x p) (C p))
  have hcurl (p : W) (y : M) : curlField e (β p) y = D p y +
      curlField e (coordForm (x p) (secondCoeff (x p) (C p))) y := by
    funext k
    exact congrArg (fun η => η y ![e (k + 1) y, e (k + 2) y]) (extDeriv_add (hBs p) (hCs p))
  -- where nothing changes
  have hz (p : W) (y : M) (h : ∀ᶠ z in 𝓝 y, u p z = 0) : β p y = 0 := by
    have h1 : ∀ᶠ z in 𝓝 y, ∀ i, firstCoeff (x p) (B p) i z = 0 := by
      filter_upwards [h] with z hz i
      have h2 (i : Fin 3) : B p i z = 0 := by simp [B, hz]
      fin_cases i <;> simp [firstCoeff, h2]
    have h3 {f : M → ℝ} {z : M} (hf : ∀ᶠ z in 𝓝 z, f z = 0) : gradientIn e f z = 0 := by
      funext k
      have h4 : f =ᶠ[𝓝 z] fun _ => 0 := hf
      exact (congrArg (fun L : TangentSpace (𝓡 3) z →L[ℝ] ℝ => L (e k z)) h4.mfderiv_eq).trans
        (frameDeriv_fun_const e k (0 : ℝ) z)
    have h4 : ∀ᶠ z in 𝓝 y, g p z = 0 := by
      filter_upwards [h1.eventually_nhds] with z hz
      have h5 : D p z = 0 := by
        refine (curlField_coordForm (hx' p) (fun i => (hB' i).contMDiff p) z).trans ?_
        exact Finset.sum_eq_zero fun i _ => by rw [h3 (hz.mono fun z hz => hz i)]; simp
      simp [g, h5]
    have h5 (i : Fin 2) : C p i y = 0 := by fin_cases i <;> simp [C, h3 h4]
    have h6 (i : Fin 3) : secondCoeff (x p) (C p) i y = 0 := by
      fin_cases i <;> simp [secondCoeff, h5]
    have h7 (f : Fin 3 → M → ℝ) (hf : ∀ i, f i y = 0) : coordForm (x p) f y = 0 := by
      change f 0 y • differential (𝓡 3) (x p 0) y + f 1 y • differential (𝓡 3) (x p 1) y +
        f 2 y • differential (𝓡 3) (x p 2) y = 0
      rw [hf, hf, hf, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
    exact (congrArg₂ (· + ·) (h7 _ h1.self_of_nhds) (h7 _ h6)).trans (add_zero _)
  -- the values along the line
  have hD0 (p : W) (y : M) (h0 : x p 0 y = 0) (h1 : x p 1 y = 0) : D p y = u p y := by
    refine (curlField_firstCoeff (hx' p) (fun i => (hB i).contMDiff p) h0 h1).trans ?_
    rcases hRu p y with h | h
    · exact (eq_sum_cross h (u p y)).symm
    · simp [B, h.self_of_nhds]
  refine ⟨β, fun p => (hBs p).add (hCs p), ?_, hz, fun p y h0 h1 => ?_,
    fun p c t k hc h hk hτ0 i => ?_⟩
  · have h1 : ContMDiff _ _ _ _ := isSmoothFunctionFamily_formField he hx hB'
    refine (h1.add (isSmoothFunctionFamily_formField he hx hC')).congr fun q => ?_
    rfl
  · rw [hcurl, hD0 p y h0 h1,
      (curlField_secondCoeff (hx' p) he (fun i => (hC i).contMDiff p) h0 h1).1, add_zero]
  · obtain ⟨h0, h1, -⟩ := h.self_of_nhds
    rcases hRu p (c t) with hR1 | hu0
    · -- the derivatives along the line
      have hline {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hfc : ∀ᶠ s in 𝓝 t, f (c s) = 0) :
          v p (c t) ⬝ᵥ gradientIn e f (c t) = 0 := by
        let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (c t)
        let w : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ)
        have e1 : L w = 0 := by
          have e2 := ((hf.mdifferentiableAt (x := c t) (by simp)).hasMFDerivAt.comp t
            hc.hasMFDerivAt).mfderiv
          have e3 : f ∘ c =ᶠ[𝓝 t] fun _ => (0 : ℝ) := hfc
          have e4 := e3.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
          exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) e2).symm.trans
            ((congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) e4).trans
              (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (mfderiv_const)))
        have e2 : L (∑ i, v p (c t) i • e i (c t)) = 0 := by
          refine (congrArg L hk).trans ?_
          exact (map_smul L k w).trans (by rw [e1, smul_zero])
        exact ((map_sum L _ _).trans (Finset.sum_congr rfl fun i _ => map_smul L _ _)).symm.trans e2
      have hvx (i : Fin 3) (hi : ∀ᶠ s in 𝓝 t, x p i (c s) = 0) :
          v p (c t) ⬝ᵥ A i p (c t) = 0 := hline (hx' p i) hi
      have hgc : v p (c t) ⬝ᵥ gradientIn e (g p) (c t) = 0 := by
        refine hline (hg.contMDiff p) (h.mono fun s hs => ?_)
        change (v p (c s) + D p (c s)) ⬝ᵥ (v p (c s) + D p (c s)) - v p (c s) ⬝ᵥ v p (c s) = 0
        rw [hD0 p _ hs.1 hs.2.1, hs.2.2, sub_self]
      -- the derivative of the square
      let S : M → Fin 3 → ℝ := curlField e (coordForm (x p) (secondCoeff (x p) (C p)))
      obtain ⟨hS0, hS1⟩ :=
        curlField_secondCoeff (e := e) (hx' p) he (fun i => (hC i).contMDiff p) h0 h1
      have hS : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) S (c t) :=
        ((isSmoothFunctionFamily_curlField he hx hC').contMDiff p).mdifferentiableAt (by simp)
      let V (z : M) : Fin 3 → ℝ := v p z + D p z
      have hV : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) V (c t) :=
        (hvD.contMDiff p).mdifferentiableAt (by simp)
      have h2 : (fun y => (v p y + curlField e (β p) y) ⬝ᵥ (v p y + curlField e (β p) y)) =
          fun z => (V z + S z) ⬝ᵥ (V z + S z) := by
        funext z
        rw [hcurl, ← add_assoc]
      have h3 : frameDeriv e i (fun z => V z ⬝ᵥ V z) (c t) =
          2 * (V (c t) ⬝ᵥ frameDeriv e i V (c t)) := by
        rw [frameDeriv_fun_dotProduct e i hV hV, dotProduct_comm (frameDeriv e i V (c t)), two_mul]
      have h4 : gradientIn e (g p) (c t) i = frameDeriv e i (fun z => V z ⬝ᵥ V z) (c t) -
          frameDeriv e i (fun y => v p y ⬝ᵥ v p y) (c t) :=
        congrFun (gradientIn_sub (e := e) (contMDiff_dotProduct (hvD.contMDiff p) (hvD.contMDiff p))
          (contMDiff_dotProduct (hv.contMDiff p) (hv.contMDiff p)) (c t)) i
      have h5 := second_order hR1 (hvx 0 (h.mono fun s hs => hs.1))
        (hvx 1 (h.mono fun s hs => hs.2.1)) hgc hτ0 rfl i
      have h6 : frameDeriv e i (fun z => V z + S z) (c t) =
          frameDeriv e i V (c t) + frameDeriv e i S (c t) := frameDeriv_fun_add e i hV hS
      have h7 : V (c t) = v p (c t) + u p (c t) := congrArg (v p (c t) + ·) (hD0 p _ h0 h1)
      have h8 : S (c t) = 0 := hS0
      have h9 : frameDeriv e i S (c t) = _ := hS1 i
      rw [h2]
      refine (frameDeriv_fun_dotProduct e i (a := fun z => V z + S z) (b := fun z => V z + S z)
        (hV.add hS) (hV.add hS)).trans ?_
      rw [dotProduct_comm (frameDeriv e i (fun z => V z + S z) (c t)), h6, h8, add_zero,
        dotProduct_add, h9, h7]
      rw [h7] at h3
      change _ + 2 * ((v p (c t) + u p (c t)) ⬝ᵥ ((2 * (C p 0 (c t) * frameDeriv e i (x p 0) (c t) +
        C p 1 (c t) * frameDeriv e i (x p 1) (c t))) • _)) = 0 at h5
      linarith
    · have h2 : ∀ᶠ z in 𝓝 (c t), curlField e (β p) z = 0 := by
        filter_upwards [(hu0.eventually_nhds.mono (hz p)).eventually_nhds] with z hz'
        have h3 := extDeriv_congr_of_eventuallyEq (I := 𝓡 3) (η' := 0) hz'
        have h4 : extDeriv (𝓡 3)
            (0 : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) = 0 := by
          simpa using extDeriv_smul (I := 𝓡 3) (0 : ℝ)
            (0 : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ)
        funext k
        exact congrArg (fun η => η ![e (k + 1) z, e (k + 2) z]) (h3.trans (congrFun h4 z))
      have h3 := Filter.EventuallyEq.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (h2.mono fun z hz' =>
        show (v p z + curlField e (β p) z) ⬝ᵥ (v p z + curlField e (β p) z) = v p z ⬝ᵥ v p z by
          rw [hz', add_zero])
      exact congrArg (fun L : TangentSpace (𝓡 3) (c t) →L[ℝ] ℝ => L (e i (c t))) h3

end Family

end SeibergWitten.VortexSurface
