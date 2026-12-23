/-
The growth of functions of the time and of the number of the line near the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinesInBalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PositiveGrowth

/-!
# Functions of the time near the pages

Off a small set an aligned field is the field of the plug, which has length one, and the gradient of
the time is this field. So we know the growth of functions of the time and of the number of the line
in a flat ball.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.fderiv_time_eq`: the derivative of the time.
* `SeibergWitten.HeegaardPlug.AlignedField.gradient_eq_of_notMem_interior`: functions of the time
  and of the number of the line.
-/

open Complex Filter HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {φ : OpenPartialHomeomorph (ℂ × ℝ) M} {τ : ℂ × ℝ → ℝ} {q : ℂ × ℝ}

/-- **The gradient of the time** is the field of the plug, off the handles. -/
theorem PlugField.fderiv_time_eq (F : PlugField o ι a b c thin T L) (hT : 0 < T)
    (hφ : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) φ) (hq : q ∈ φ.source) (hqF : φ q ∉ F.handles)
    (hτ : DifferentiableAt ℝ τ q)
    (hτF : ∀ᶠ p in 𝓝 q, F.winding (φ p) = exp (2 * π / T * (τ p * I))) {v : ℂ × ℝ}
    {u : Fin 3 → ℝ} (hv : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) φ q v = F.vector u (φ q)) :
    fderiv ℝ τ q v = F.field (φ q) ⬝ᵥ u := by
  have h1 := (F.contMDiff_winding.mdifferentiableAt (by simp)).hasMFDerivAt.comp q
    (hφ.mdifferentiable.mdifferentiableAt hq).hasMFDerivAt
  have h2 : HasFDerivAt (fun p : ℂ × ℝ => exp (2 * π / T * (τ p * I))) _ q :=
    (((ofRealCLM.hasFDerivAt.comp q hτ.hasFDerivAt).mul_const I).const_mul (2 * π / T : ℂ)).cexp
  have h3 := hasMFDerivAt_unique h1 (h2.hasMFDerivAt.congr_of_eventuallyEq hτF)
  have h4 (v : ℂ × ℝ) : (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding (φ q)
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) φ q v)) = 2 * π / T * fderiv ℝ τ q v * I * F.winding (φ q) := by
    refine (congrArg (fun L : ℂ × ℝ →L[ℝ] ℂ => L v) h3).trans ?_
    rw [hτF.self_of_nhds]
    simp
    ring
  obtain ⟨v', hv'⟩ := hφ.mdifferentiable.mfderiv_surjective hq
    (F.vector (F.field (φ q) ⨯₃ u) (φ q))
  have h5 := F.mfderiv_winding (φ q) hqF u
  rw [← hv', ← hv, h4] at h5
  replace h5 := (h4 v').symm.trans h5
  have h6 : F.winding (φ q) ≠ 0 := by
    rw [hτF.self_of_nhds]
    exact exp_ne_zero _
  have h7 : (2 * π / T : ℂ) ≠ 0 := by
    have := Real.pi_pos.ne'
    simp [hT.ne', this]
  have h8 : (fderiv ℝ τ q v' * I : ℂ) = -fderiv ℝ τ q v + F.field (φ q) ⬝ᵥ u := by
    refine mul_left_cancel₀ h7 (mul_right_cancel₀ h6 ?_)
    linear_combination h5 + 2 * π / T * fderiv ℝ τ q v * F.winding (φ q) * I_mul_I
  have h9 := congrArg re h8
  simp at h9
  linarith

/-- Up to the border of the set `A` an aligned field is the field of the plug. -/
theorem AlignedField.field_eq_of_notMem_interior (N : AlignedField F A H P ν ε δ μ B)
    (hA : IsClosed A) (hB : H.radius 0 < B) {x : M} (hx : x ∉ interior A) :
    (N.field x = F.field x ∧ F.field x ⬝ᵥ F.field x = 1) ∧
      ∀ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → N.gradient f x = F.gradient f x := by
  replace hx : x ∈ closure Aᶜ := by rwa [closure_compl]
  have h1 := N.contMDiff.continuous
  have h2 := F.contMDiff.continuous
  exact ⟨closure_minimal (fun y hy => N.field_eq_of_notMem hA hB hy)
    ((isClosed_eq h1 h2).inter (isClosed_eq (by fun_prop) continuous_const)) hx,
    fun f hf => closure_minimal (fun y hy => funext fun k => congrArg
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y) (N.frame_eq y hy k))
      (isClosed_eq (ExactField.continuous_gradient hf) (ExactField.continuous_gradient hf)) hx⟩

/-- **Functions of the time and of the number of the line** in a flat ball, up to the border of the
set `A`. -/
theorem AlignedField.gradient_eq_of_notMem_interior (N : AlignedField F A H P ν ε δ μ B)
    (hA : IsClosed A) (hFA : F.handles ⊆ interior A) (hB : H.radius 0 < B) (hT : 0 < T)
    {F₀ : ExactField o} (hF₀ : F₀.form = F.form) {j : Fin g ⊕ Fin g} {ρ : ℝ}
    (hφ : F₀.IsFlatZero (zeroSign j) ρ φ) (hρ : 0 < ρ) (hq : q ∈ φ.source)
    (hqA : φ q ∉ interior A) (hτ : DifferentiableAt ℝ τ q)
    (hτF : ∀ᶠ p in 𝓝 q, F.winding (φ p) = exp (2 * π / T * (τ p * I))) {y f : M → ℝ}
    (hy : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ y)
    (hyφ : ∀ᶠ p in 𝓝 q, y (φ p) = flatArea (zeroSign j) ρ w p)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {u : ℂ × ℝ → ℝ} (hu : DifferentiableAt ℝ u q)
    (hfu : ∀ᶠ p in 𝓝 q, f (φ p) = -zeroSign j * u p) {α β : ℝ}
    (huv : ∀ v, fderiv ℝ u q v = -zeroSign j * α * fderiv ℝ τ q v +
      β * fderiv ℝ (flatArea (zeroSign j) ρ w) q v) :
    let x := φ q
    N.field x ⬝ᵥ N.field x = 1 ∧ N.gradient f x ⬝ᵥ N.field x = α ∧
      N.gradient f x ⬝ᵥ N.gradient f x =
        α ^ 2 + β ^ 2 * (F.gradient y x ⬝ᵥ F.gradient y x) := by
  intro x
  have hσ : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  obtain ⟨⟨h1, h2⟩, h3⟩ := N.field_eq_of_notMem_interior hA hB hqA
  have hx : x ∉ F.handles := fun h => hqA (hFA h)
  -- the derivative of a function of the coordinates
  have h4 {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {u : ℂ × ℝ → ℝ}
      (hu : DifferentiableAt ℝ u q) (hfu : ∀ᶠ p in 𝓝 q, f (φ p) = u p) {v : ℂ × ℝ} {n : Fin 3 → ℝ}
      (hv : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) φ q v = F.vector n x) :
      F.gradient f x ⬝ᵥ n = fderiv ℝ u q v := by
    have h5 := hasMFDerivAt_unique ((hf.mdifferentiable (by simp) x).hasMFDerivAt.comp q
      (hφ.isSmoothChart.mdifferentiable.mdifferentiableAt hq).hasMFDerivAt)
      (hu.hasFDerivAt.hasMFDerivAt.congr_of_eventuallyEq hfu)
    rw [← ExactField.dirDeriv_eq_dotProduct, ExactField.dirDeriv, ← hv]
    exact congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L v) h5
  have hQ := (contDiff_flatArea (zeroSign j) ρ w).differentiable (by simp) q
  have h5 : F.gradient f x = α • F.field x - (zeroSign j * β) • F.gradient y x := by
    refine dotProduct_eq _ _ fun n => ?_
    obtain ⟨v, hv⟩ : ∃ v : ℂ × ℝ, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) φ q v = F.vector n x :=
      hφ.isSmoothChart.mdifferentiable.mfderiv_surjective hq (F.vector n x)
    have h5 := F.fderiv_time_eq hT hφ.isSmoothChart hq hx hτ hτF hv
    have h6 : fderiv ℝ (fun p => -zeroSign j * u p) q v = -zeroSign j * fderiv ℝ u q v :=
      congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L v) (hu.hasFDerivAt.const_mul (-zeroSign j)).fderiv
    rw [h4 hf (hu.const_mul (-zeroSign j)) hfu hv, h6, huv, h5, sub_dotProduct, smul_dotProduct,
      smul_dotProduct, h4 hy hQ hyφ hv, smul_eq_mul, smul_eq_mul]
    linear_combination α * (F.field x ⬝ᵥ n) * hσ
  have h6 : F.gradient y x ⬝ᵥ F.field x = 0 := by
    obtain ⟨k, -, h6⟩ := ExactField.exists_vector_eq_smul_vector (F := F₀) (N := F.toExactField)
      (x := x) (by rw [hF₀])
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l * (2 * ρ) = k * zeroSign j :=
      ⟨k * zeroSign j / (2 * ρ), div_mul_cancel₀ _ (by positivity)⟩
    have h7 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) φ q (l • (q.1, -2 * q.2)) = F.vector (F.field x) x := by
      rw [h6, hφ.mfderiv_apply q hq, hφ.field_apply q hq, ← F₀.coord_symm_apply,
        ← F₀.coord_symm_apply, ← map_smul]
      refine congrArg _ (funext fun i => ?_)
      fin_cases i <;> simp
      · linear_combination q.1.re / 2 * hl
      · linear_combination q.1.im / 2 * hl
      · linear_combination q.2 * hl
    rw [h4 hy hQ hyφ h7, map_smul, fderiv_flatArea_apply, smul_zero]
  rw [h3 f hf, h1, h5]
  change F.field x ⬝ᵥ F.field x = 1 at h2
  refine ⟨h2, ?_, ?_⟩
  · rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, h2, h6]
    simp
  · simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, h2, h6,
      dotProduct_comm (F.field x), smul_eq_mul]
    linear_combination β ^ 2 * (F.gradient y x ⬝ᵥ F.gradient y x) * hσ

end SeibergWitten.HeegaardPlug
