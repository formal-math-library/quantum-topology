/-
A symplectic form extended to the space of an embedding.
-/
import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Canon.Lemmas.Symplectic.GromovCompactness.Setting
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Extension of a two-form along an immersion

Along an immersion `e` of a compact manifold in a finite dimensional space a continuous field of
two-forms on the tangent spaces is the restriction of a continuous field of alternating bilinear
forms on the ambient space: locally by composing with a continuous left inverse of the
derivative, globally by a partition of unity, the admissible forms at a point being convex.

## Main results

* `Symplectic.GromovCompactness.exists_form_extension`: the extension of a symplectic form.
-/

open Set Function Filter FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A symplectic form on two vectors is its coordinate expression on their coordinates. -/
theorem symplectic_apply_eq_chart [IsManifold 𝓘(ℝ, E) ∞ M] (σ : SymplecticForm 𝓘(ℝ, E) M)
    {x₀ x : M} (hx : x ∈ (chartAt E x₀).source) (ξ η : TangentSpace 𝓘(ℝ, E) x) :
    σ.toFun x ![ξ, η] = Manifold.localTwoForm 𝓘(ℝ, E) M σ.toFun x₀ (chartAt E x₀ x)
      ![(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀) x ξ : E),
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀) x η] := by
  set φ := chartAt E x₀
  have hsy : ((extChartAt 𝓘(ℝ, E) x₀).symm : E → M) = φ.symm := by
    simp [extChartAt, OpenPartialHomeomorph.extend, φ]
  have key : ∀ z : M, z = x → ∀ a b : E, a = ξ → b = η →
      σ.toFun z ![a, b] = σ.toFun x ![ξ, η] := by
    rintro z rfl a b rfl rfl
    rfl
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := IsManifold.chart_mem_maximalAtlas x₀
  refine (Eq.trans ?_ (key _ (φ.left_inv hx) _ _ (mfderiv_symm_apply_mfderiv hφ hx ξ)
    (mfderiv_symm_apply_mfderiv hφ hx η))).symm
  simp only [Manifold.localTwoForm, modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
  show σ.toFun (φ.symm (φ x)) (_ ∘ _) = _
  congr 1
  funext i
  fin_cases i <;> rfl

variable [FiniteDimensional ℝ W]

/-- A symplectic form is the restriction of a continuous alternating field along an immersion. -/
theorem exists_form_extension [T2Space M] [CompactSpace M] (σ : SymplecticForm 𝓘(ℝ, E) M)
    {e : M → W} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) e x)) :
    ∃ Ω : M → W →L[ℝ] W →L[ℝ] ℝ, Continuous Ω ∧ (∀ x w, Ω x w w = 0) ∧
      ∀ (x : M) (ξ η : TangentSpace 𝓘(ℝ, E) x),
        Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η] := by
  set t : M → Set (W →L[ℝ] W →L[ℝ] ℝ) := fun x => {B | (∀ w, B w w = 0) ∧
    ∀ ξ η : TangentSpace 𝓘(ℝ, E) x,
      B (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η]}
  suffices h : ∃ Ω : C(M, W →L[ℝ] W →L[ℝ] ℝ), ∀ x, Ω x ∈ t x by
    obtain ⟨Ω, hΩ⟩ := h
    exact ⟨Ω, Ω.continuous, fun x => (hΩ x).1, fun x => (hΩ x).2⟩
  refine exists_continuous_forall_mem_convex_of_local (fun x => ?_) fun x₀ => ?_
  · rintro B₁ ⟨h₁, h₁'⟩ B₂ ⟨h₂, h₂'⟩ a b - - hab
    refine ⟨fun w => by simp [h₁ w, h₂ w], fun ξ η => ?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul, h₁' ξ η, h₂' ξ η]
    rw [← add_mul, hab, one_mul]
  set φ := chartAt E x₀
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := IsManifold.chart_mem_maximalAtlas x₀
  have hx₀ : x₀ ∈ φ.source := mem_chart_source E x₀
  set y₀ := φ x₀
  set A : E → E →L[ℝ] W := fderiv ℝ (e ∘ φ.symm)
  have hde : ∀ x ∈ φ.source, ∀ ξ : TangentSpace 𝓘(ℝ, E) x,
      pushTangent e x ξ = A (φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x ξ) := fun x hx ξ => by
    have h1 : A (φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x ξ) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) e (φ.symm (φ x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x ξ)) := by
      simp only [A]
      rw [← mfderiv_eq_fderiv, mfderiv_comp (φ x) (he.mdifferentiableAt (by simp))
        ((mdifferentiable_of_mem_maximalAtlas hφ).mdifferentiableAt_symm (φ.map_source hx))]
      rfl
    rw [h1]
    have key : ∀ z : M, z = x → ∀ a : E, a = ξ →
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) e z a = pushTangent e x ξ := by
      rintro z rfl a rfl
      rfl
    exact (key _ (φ.left_inv hx) _ (mfderiv_symm_apply_mfderiv hφ hx ξ)).symm
  have hA0 : Injective (A y₀) := by
    intro a b hab
    obtain ⟨a', ha⟩ : ∃ a', mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x₀ a' = a :=
      (mdifferentiable_of_mem_maximalAtlas hφ).mfderiv_surjective hx₀ a
    obtain ⟨b', hb⟩ : ∃ b', mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x₀ b' = b :=
      (mdifferentiable_of_mem_maximalAtlas hφ).mfderiv_surjective hx₀ b
    rw [← ha, ← hb]
    refine congrArg _ (hinj x₀ ?_)
    rw [← ha, ← hb] at hab
    exact (hde x₀ hx₀ a').trans (hab.trans (hde x₀ hx₀ b').symm)
  obtain ⟨B₀, hB₀⟩ := LinearMap.exists_leftInverse_of_injective (A y₀ : E →ₗ[ℝ] W)
    (LinearMap.ker_eq_bot.2 hA0)
  set C : E → E →L[ℝ] E := fun y => (LinearMap.toContinuousLinearMap B₀).comp (A y)
  have hC0 : C y₀ = 1 := ContinuousLinearMap.ext fun v => LinearMap.congr_fun hB₀ v
  have hAc : ContinuousOn A φ.target :=
    (contDiffOn_comp_symm hφ he).continuousOn_fderiv_of_isOpen φ.open_target (by simp)
  have hCc : ContinuousOn C φ.target := continuousOn_const.clm_comp hAc
  set f := Manifold.localTwoForm 𝓘(ℝ, E) M σ.toFun x₀
  have hf : ∀ᶠ y in 𝓝 y₀, ContinuousAt f y := by
    have h : ContDiffAt ℝ ∞ f y₀ := by
      have := σ.contDiffWithinAt x₀
      simpa [f, y₀, φ, extChartAt, OpenPartialHomeomorph.extend, contDiffWithinAt_univ] using this
    exact ((h.of_le (show ((0 : ℕ∞) : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun y hy => hy.continuousAt
  have hunit : ∀ᶠ y in 𝓝 y₀, IsUnit (C y) :=
    (hCc.continuousAt (φ.open_target.mem_nhds (φ.map_source hx₀))).eventually_mem
      (Units.isOpen.mem_nhds (hC0 ▸ isUnit_one))
  obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1
    ((hf.and hunit).and (φ.open_target.eventually_mem (φ.map_source hx₀)))
  set Binv : E → W →L[ℝ] E := fun y =>
    (Ring.inverse (C y)).comp (LinearMap.toContinuousLinearMap B₀)
  have hBA : ∀ y ∈ U, ∀ v : E, Binv y (A y v) = v := fun y hy v =>
    ContinuousLinearMap.ext_iff.1 (Ring.inverse_mul_cancel _ (hU y hy).1.2) v
  have hBc : ContinuousOn Binv U := fun y hy => by
    have h1 : ContinuousWithinAt C U y := (hCc y (hU y hy).2).mono fun z hz => (hU z hz).2
    obtain ⟨u, hu⟩ := (hU y hy).1.2
    have h2 : ContinuousAt Ring.inverse (C y) := hu ▸ NormedRing.inverse_continuousAt u
    exact (ContinuousAt.comp_continuousWithinAt (g := Ring.inverse) h2 h1).clm_comp
      continuousWithinAt_const
  set G : E → W →ₗ[ℝ] W →ₗ[ℝ] ℝ := fun y => LinearMap.mk₂ ℝ
    (fun w w' => f y ![Binv y w, Binv y w'])
    (fun a b w => by
      rw [map_add]
      exact (f y).toAlternatingMap.map_vecCons_add ![Binv y w] _ _)
    (fun c a w => by
      rw [map_smul]
      exact (f y).toAlternatingMap.map_vecCons_smul ![Binv y w] c _)
    (fun a b b' => by
      have := (f y).map_update_add ![Binv y a, 0] 1 (Binv y b) (Binv y b')
      have he : ∀ v, Function.update ![Binv y a, 0] 1 v = ![Binv y a, v] := fun v => by
        funext k; fin_cases k <;> rfl
      rw [he, he, he] at this
      rw [map_add]
      exact this)
    (fun c a b => by
      have := (f y).map_update_smul ![Binv y a, 0] 1 c (Binv y b)
      have he : ∀ v, Function.update ![Binv y a, 0] 1 v = ![Binv y a, v] := fun v => by
        funext k; fin_cases k <;> rfl
      rw [he, he] at this
      rw [map_smul]
      exact this)
  refine ⟨φ.source ∩ φ ⁻¹' U, (φ.isOpen_inter_preimage hUo).mem_nhds ⟨hx₀, hyU⟩,
    fun x => LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap : (W →ₗ[ℝ] ℝ) ≃ₗ[ℝ] W →L[ℝ] ℝ).toLinearMap.comp
        (G (φ x))), ?_, fun x hx => ⟨fun w => ?_, fun ξ η => ?_⟩⟩
  · have hφc : ContinuousOn φ (φ.source ∩ φ ⁻¹' U) := φ.continuousOn.mono inter_subset_left
    have hfc : ContinuousOn f U := fun y hy => (hU y hy).1.1.continuousWithinAt
    refine continuousOn_clm_apply.2 fun w => continuousOn_clm_apply.2 fun w' => ?_
    refine ContinuousOn.comp (g := fun y => f y ![Binv y w, Binv y w']) ?_ hφc fun x hx => hx.2
    have h1 : ContinuousOn (fun y => ![Binv y w, Binv y w']) U := by
      refine continuousOn_pi.2 fun k => ?_
      fin_cases k
      · exact hBc.clm_apply continuousOn_const
      · exact hBc.clm_apply continuousOn_const
    exact hfc.eval h1
  · exact (f (φ x)).map_eq_zero_of_eq _ (show (![Binv (φ x) w, Binv (φ x) w]) 0 =
      (![Binv (φ x) w, Binv (φ x) w]) 1 from rfl) (by decide)
  · show f (φ x) ![Binv (φ x) (pushTangent e x ξ), Binv (φ x) (pushTangent e x η)] = _
    rw [hde x hx.1, hde x hx.1]
    erw [hBA _ hx.2, hBA _ hx.2]
    exact (symplectic_apply_eq_chart σ hx.1 ξ η).symm

end Symplectic.GromovCompactness
