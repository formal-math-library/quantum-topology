/-
Paths between exact fields.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ApplyFields
import Canon.Lemmas.Manifold.FrameIdentification.LocalPullback
import Canon.Lemmas.Manifold.OneFormBracket
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Coordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExactField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Growing
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Growth
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedFrames
import Canon.Lemmas.SeibergWitten.Reduction.PolarFrame
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Paths between exact fields

An exact field is given by its frame and its one-form. If the frames of two fields are joined and
their one-forms grow from the first to the second one, the segment between the one-forms is a
growing path of exact fields.

## Main results

* `SeibergWitten.HeegaardPlug.exists_isGrowing`: these paths.
-/

open Filter Manifold Matrix MeasureTheory Module Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {x : M} {m : ℝ}

namespace ExactField

/-- The two-form of an exact field. -/
theorem extDeriv_form_apply (F : ExactField o) (x : M) (u v : TangentSpace (𝓡 3) x) :
    extDeriv (𝓡 3) F.form x ![u, v] = F.field x ⬝ᵥ (F.coord x u ⨯₃ F.coord x v) := by
  rw [← F.extDeriv_apply]
  exact congrArg₂ (fun u v => extDeriv (𝓡 3) F.form x ![u, v]) (F.vector_coord x u).symm
    (F.vector_coord x v).symm

/-- The value of the primitive on the field, with the argument written as a vector. -/
theorem density_eq (F : ExactField o) (x : M) :
    F.density x = F.form x ![F.vector (F.field x) x] := by
  rw [density]
  congr 1
  funext i
  fin_cases i
  rfl

/-- The growth of the one-form on an exact field of the segment. -/
theorem density_of_isGrowthAt (F : ExactField o) (hα : IsSmoothForm (𝓡 3) α)
    (hβ : IsSmoothForm (𝓡 3) β) (h : IsGrowthAt (𝓡 3) α β m x) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hF : F.form = (1 - s) • α + s • β) :
    let w := F.vector (F.field x) x
    F.density x ≠ 0 ∧ (β x ![w] - α x ![w]) * F.density x ∈ Icc 0 (m * F.density x ^ 2) := by
  have h1 (u v) : (1 - s) * extDeriv (𝓡 3) α x ![u, v] + s * extDeriv (𝓡 3) β x ![u, v] =
      F.field x ⬝ᵥ (F.coord x u ⨯₃ F.coord x v) := by
    rw [← F.extDeriv_form_apply, hF, extDeriv_add (hα.const_smul _) (hβ.const_smul _),
      Manifold.extDeriv_smul, Manifold.extDeriv_smul]
    rfl
  have h2 (v) : (1 - s) * α x ![v] + s * β x ![v] = F.form x ![v] := by
    rw [hF]
    rfl
  have h3 : F.field x ≠ 0 := by
    intro h3
    let l : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
      ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) x) ℝ (0 : Fin 1)).symm
        (F.form x)).toLinearMap
    obtain ⟨w, hw, hw0⟩ := (LinearMap.ker l).exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (by simp))
    refine (h s hs w hw0 fun v => (h1 w v).trans (by rw [h3, zero_dotProduct])).1 ?_
    refine (h2 w).trans (Eq.trans ?_ hw)
    exact congrArg (F.form x) (funext fun i => by fin_cases i; rfl)
  have h4 := h s hs (F.vector (F.field x) x) (fun h4 => h3 ?_) fun v => by
    rw [h1, F.coord_vector, dot_self_cross]
  · simp only [h2, ← F.density_eq] at h4
    exact h4
  · rw [← F.coord_vector x (F.field x), h4, map_zero]

/-- A one-form that stays the same does not grow. -/
theorem isGrowthAt_self (F : ExactField o) (hx : F.density x ≠ 0) (hm : 0 ≤ m) :
    IsGrowthAt (𝓡 3) F.form F.form m x := by
  have h0 (k : ℝ) : F.form x ![k • F.vector (F.field x) x] = k * F.density x := by
    have h := (F.form x).map_update_smul ![0] 0 k (F.vector (F.field x) x)
    rw [show Function.update ![(0 : TangentSpace (𝓡 3) x)] 0 (k • F.vector (F.field x) x) =
      ![k • F.vector (F.field x) x] by ext i; fin_cases i; simp] at h
    rw [h, smul_eq_mul, F.density_eq]
    congr 2
    ext i
    fin_cases i
    simp
  have hv : F.field x ≠ 0 := fun h => hx <| by
    have h1 := h0 0
    rw [zero_smul, zero_mul] at h1
    rw [F.density_eq, h, ← F.coord_symm_apply, map_zero, h1]
  intro s _ w hw hk
  have hk' (v) : extDeriv (𝓡 3) F.form x ![w, v] = 0 := by
    have h := hk v
    rwa [← add_mul, sub_add_cancel, one_mul] at h
  obtain ⟨k, rfl⟩ := F.exists_eq_smul hv hk'
  have hk0 : k ≠ 0 := fun h => hw (by rw [h, zero_smul])
  refine ⟨?_, ?_⟩
  · rw [← add_mul, sub_add_cancel, one_mul, h0]
    exact mul_ne_zero hk0 hx
  · rw [sub_self, zero_mul]
    exact ⟨le_rfl, mul_nonneg hm (sq_nonneg _)⟩

/-- The value of the one-form on the field depends continuously on a parameter. -/
theorem continuous_density_path {F : ℝ → ExactField o} {f : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 3)}
    {η : ℝ → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ}
    {ζ : ℝ → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ} (hf : Continuous f) (hη : Continuous η)
    (hζ : Continuous ζ) (h1 : ∀ s i, (F s).frame i x = f s i) (h2 : ∀ s, (F s).form x = η s)
    (h3 : ∀ s, extDeriv (𝓡 3) (F s).form x = ζ s) : Continuous fun s => (F s).density x := by
  have h4 (s) : (F s).density x =
      η s fun _ => ∑ k, ζ s ![f s (k + 1), f s (k + 2)] • f s k := by
    have h5 (k) : (F s).field x k = ζ s ![f s (k + 1), f s (k + 2)] := by
      rw [(F s).field_apply, h1, h1, h3]
      rfl
    have h6 : (F s).vector ((F s).field x) x = ∑ k, ζ s ![f s (k + 1), f s (k + 2)] • f s k :=
      Finset.sum_congr rfl fun k _ =>
        congrArg₂ (fun (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) => a • v) (h5 k) (h1 s k)
    rw [density, h2, h6]
    rfl
  simp only [h4]
  fun_prop

end ExactField

/-- **Paths between exact fields.** If the frames of two fields are joined and their one-forms grow,
the segment between the one-forms gives a growing path. -/
theorem exists_isGrowing {F₀ F₁ : ExactField o} (h0 : F₀.HasMildZeros)
    (he : JoinedFrames {x | F₀.field x = 0} F₀.frame F₁.frame)
    (hz : ∀ x, F₀.field x = 0 → ∀ᶠ y in 𝓝 x, F₁.form y = F₀.form y)
    (hg : ∀ x, F₀.field x ≠ 0 → IsGrowthAt (𝓡 3) F₀.form F₁.form m x) :
    ∃ F m', IsGrowing F m' ∧ F 0 = F₀ ∧ F 1 = F₁ ∧ ∫ s in 0..1, m' s = m := by
  obtain ⟨A, hA, hA1, hA0, hAe, hAZ⟩ := he
  let φ : ℝ → ℝ := Real.smoothTransition
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff
  have hφ0 : φ 0 = 0 := Real.smoothTransition.zero
  have hφ1 : φ 1 = 1 := Real.smoothTransition.one
  have hφ01 (s : ℝ) : φ s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hAs (s : ℝ) (i j) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => A (φ s, x) i j :=
    (hA i j).comp (contMDiff_const.prodMk contMDiff_id)
  choose F hFe hFα using fun s : ℝ => exists_exactField
    (F₀.isPositiveFrame.sum_smul (hAs s) fun x => hA1 (φ s, x))
    ((F₀.isSmoothForm.const_smul (1 - φ s)).add (F₁.isSmoothForm.const_smul (φ s)))
  have hF0 : F 0 = F₀ := ExactField.eq_of_form_eq
    (by rw [hFe]; simp only [hφ0, hA0]; simp [Matrix.one_apply])
    (by rw [hFα, hφ0, sub_zero, one_smul, zero_smul, add_zero])
  have hF1 : F 1 = F₁ := ExactField.eq_of_form_eq
    (by rw [hFe]; simp only [hφ1, ← hAe])
    (by rw [hFα, hφ1, sub_self, one_smul, zero_smul, zero_add])
  have hform (s : ℝ) (x : M) (v : TangentSpace (𝓡 3) x) :
      ((F s).form x fun _ => v) = (1 - φ s) * F₀.form x ![v] + φ s * F₁.form x ![v] := by
    rw [hFα]
    exact congrArg (((1 - φ s) • F₀.form + φ s • F₁.form) x) (funext fun i => by fin_cases i; rfl)
  have heq {x : M} (hx : F₀.field x = 0) : ∀ᶠ y in 𝓝 x, ∀ s, (F s).form y = F₀.form y := by
    filter_upwards [hz x hx] with y hy s
    rw [hFα]
    change (1 - φ s) • F₀.form y + φ s • F₁.form y = _
    rw [hy, ← add_smul, sub_add_cancel, one_smul]
  have hgrow {x : M} (hx : F₀.field x ≠ 0) (s : ℝ) := (F s).density_of_isGrowthAt F₀.isSmoothForm
    F₁.isSmoothForm (hg x hx) (hφ01 s) (hFα s)
  have hpos (s : ℝ) {x : M} (hx : F₀.field x ≠ 0) : 0 < (F s).density x := by
    let e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := F₀.frame i x
    let η (F : ExactField o) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ := F.form x
    let ζ (F : ExactField o) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := extDeriv (𝓡 3) F.form x
    have hc (i j) : Continuous fun s => A (φ s, x) i j :=
      (hA i j).continuous.comp (hφ.continuous.prodMk continuous_const)
    have h1 : Continuous fun s => (F s).density x :=
      ExactField.continuous_density_path (f := fun s i => ∑ j, A (φ s, x) i j • e j)
        (η := fun s => (1 - φ s) • η F₀ + φ s • η F₁) (ζ := fun s => (1 - φ s) • ζ F₀ + φ s • ζ F₁)
        (continuous_pi fun i => continuous_finsetSum _ fun j _ => (hc i j).smul continuous_const)
        (by fun_prop) (by fun_prop) (fun s i => by rw [hFe]; rfl)
        (fun s => by rw [hFα]; rfl) fun s => by
          rw [hFα, extDeriv_add (F₀.isSmoothForm.const_smul _) (F₁.isSmoothForm.const_smul _),
            Manifold.extDeriv_smul, Manifold.extDeriv_smul]
          rfl
    by_contra! h
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge h1 ⟨s, h⟩ ⟨0, by
      rw [hF0]
      exact (h0.density_pos x hx).le⟩
    exact (hgrow hx t).1 ht
  refine ⟨F, fun s => m * deriv φ s, ⟨fun i j => ?_, fun i => ?_, hF0 ▸ h0, fun x hx => ?_,
    fun s x hx => hpos s (hF0 ▸ hx), ?_, fun s x => ?_⟩, hF0, hF1, ?_⟩
  · refine ((hA i j).comp ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).congr
      fun p => ?_
    refine congrFun₂ (frameMatrix_eq_of_forall_eq_sum_smul (F 0).isFrame fun i => ?_) i j
    rw [hFe, hF0]
    rfl
  · have h1 {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 3) α) :
        ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × M => α p.2 ![(F 0).frame i p.2] :=
      (hα.contMDiff_apply_vectorField
        (contMDiffOn_univ.1 ((F 0).isFrame.contMDiffOn i))).comp contMDiff_snd
    have h2 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × M => φ p.1 :=
      hφ.contMDiff.comp contMDiff_fst
    simp only [hform]
    exact ((contMDiff_const.sub h2).mul (h1 F₀.isSmoothForm)).add (h2.mul (h1 F₁.isSmoothForm))
  · rw [hF0] at hx ⊢
    obtain ⟨c, hc, h⟩ := hAZ x hx
    refine ⟨fun s => c (φ s), ?_⟩
    filter_upwards [h, heq hx] with y hy hy' s
    refine ⟨hy' s, fun i => ?_⟩
    rw [hFe]
    simp [hy, Matrix.one_apply]
  · exact continuous_const.mul (hφ.continuous_deriv (by simp))
  · have h1 : HasDerivAt (fun t => (F t).form x fun _ => (F s).vector ((F s).field x) x)
        (deriv φ s * (F₁.form x ![(F s).vector ((F s).field x) x] -
          F₀.form x ![(F s).vector ((F s).field x) x])) s := by
      simp only [hform]
      have h2 := (hφ.differentiable (by simp) s).hasDerivAt
      refine (((h2.const_sub 1).mul_const _).add (h2.mul_const _)).congr_deriv ?_
      ring
    rw [h1.deriv]
    have h2 : 0 ≤ deriv φ s := Real.smoothTransition.monotone.deriv_nonneg
    by_cases hx : F₀.field x = 0
    · have h3 : (F s).field x = 0 := by
        funext k
        rw [(F s).field_apply, extDeriv_congr_of_eventuallyEq ((heq hx).mono fun y h => h s),
          F₀.extDeriv_form_apply, hx, zero_dotProduct]
        rfl
      have h4 : (F s).density x = 0 := by
        rw [ExactField.density, h3, ← (F s).coord_symm_apply, map_zero]
        exact ((F s).form x).map_zero
      rw [(hz x hx).self_of_nhds, sub_self, mul_zero, h4, mul_zero, Icc_self]
      rfl
    · obtain ⟨-, h4, h5⟩ := hgrow hx s
      have h6 := hpos s hx
      rw [pow_two, ← mul_assoc] at h5
      refine ⟨mul_nonneg h2 (nonneg_of_mul_nonneg_left h4 h6), ?_⟩
      rw [mul_right_comm, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right h5 h6) h2
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub]
    · rw [hφ0, hφ1, sub_zero, mul_one]
    · exact fun s _ => hφ.differentiable (by simp) s
    · exact (hφ.continuous_deriv (by simp)).intervalIntegrable _ _

end SeibergWitten.HeegaardPlug
