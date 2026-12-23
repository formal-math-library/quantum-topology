import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Manifold.GluedManifold
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Vector fields normalised by a function

Auxiliary facts on vector fields used to straighten a function without critical points.

* `Manifold.contMDiff_halfLineField`: the unit field of the half-line factor of a product
  `[0, ∞) × X` is smooth.
* `Manifold.mfderiv_apply_mfderiv_collar`: a function that is an affine function of slope `σ` of
  the half-line coordinate along a collar has derivative `σ` along the image of that field.
* `Manifold.contMDiffOn_mfderiv_apply_field`: the derivative of a smooth function along a smooth
  vector field is smooth.
* `Manifold.exists_local_field_mfderiv_eq_one`: near a point where the differential of a smooth
  function does not vanish there is a smooth field along which the derivative is `1`.
* `Manifold.eq_add_of_hasDerivAt_comp`: a solution of `u' = χ ∘ u` moves at unit speed while it
  stays where the cut-off `χ` is `1`.
* `Manifold.hasDerivAt_comp_of_hasMFDerivAt`: the derivative of a function along a curve.
-/

open scoped Manifold ContDiff Topology Bundle
open Set Function Manifold Bundle

noncomputable section

namespace Manifold

section HalfLineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold J 1 X]

/-- A constant vector field on a model space is smooth. -/
theorem contMDiff_modelSpace_constField {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) (v : E₁) :
    ContMDiff I₁ I₁.tangent ∞ (fun q : H₁ => (⟨q, v⟩ : TangentBundle I₁ H₁)) := by
  have h0 : ContMDiff I₁ (I₁.prod 𝓘(ℝ, E₁)) ∞ (fun q : H₁ => (q, v)) :=
    contMDiff_id.prodMk contMDiff_const
  have key : (fun q : H₁ => (⟨q, v⟩ : TangentBundle I₁ H₁)) =
      (tangentBundleModelSpaceHomeomorph I₁).symm ∘ (fun q : H₁ => (q, v)) := rfl
  rw [key]
  refine ContMDiff.comp (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := I₁)) ?_
  convert h0 using 1
  · rfl
  · rfl
  · exact (chartedSpaceSelf_prod (H := H₁) (H' := E₁)).symm

/-- The unit vector field of the half-line factor of a product `[0, ∞) × X`, pointing towards
increasing values of the coordinate, is smooth. -/
theorem contMDiff_halfLineField :
    ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J).tangent ∞
      (fun p : EuclideanHalfSpace 1 × X =>
        (⟨p, ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), (0 : E))⟩ :
          TangentBundle ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × X))) := by
  have h1 : ContMDiff ((𝓡∂ 1).prod J) (𝓡∂ 1).tangent ∞
      (fun p : EuclideanHalfSpace 1 × X =>
        (⟨p.1, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))⟩ :
          TangentBundle (𝓡∂ 1) (EuclideanHalfSpace 1))) :=
    (contMDiff_modelSpace_constField (𝓡∂ 1) _).comp contMDiff_fst
  have h2 : ContMDiff ((𝓡∂ 1).prod J) J.tangent ∞
      (fun p : EuclideanHalfSpace 1 × X => zeroSection E (TangentSpace J) p.2) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace J)).comp contMDiff_snd
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 1) (M := EuclideanHalfSpace 1)
    (I' := J) (M' := X)).comp (h1.prodMk h2)

end HalfLineField

section Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} {A : Type*} [TopologicalSpace A] [ChartedSpace H' A]

/-- The differential of an affine function of the half-line coordinate of a product
`[0, ∞) × X`, applied to the unit vector of the half-line factor, is the slope. -/
theorem mfderiv_affine_halfLineCoord_apply (κ σ : ℝ) (p : EuclideanHalfSpace 1 × X) :
    mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ)
      (fun q : EuclideanHalfSpace 1 × X => κ + σ * halfLineCoord q.1) p
      ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), (0 : E)) = σ := by
  have h1 : HasMFDerivAt ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ)
      (fun q : EuclideanHalfSpace 1 × X => halfLineCoord q.1) p
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) E)) :=
    HasMFDerivAt.comp p (hasMFDerivAt_halfLineCoord p.1) (hasMFDerivAt_fst p)
  have hg : HasFDerivAt (fun t : ℝ => κ + σ * t) (σ • ContinuousLinearMap.id ℝ ℝ)
      (halfLineCoord p.1) := by
    have h := ((hasFDerivAt_id (𝕜 := ℝ) (halfLineCoord p.1)).const_mul σ).const_add κ
    exact h
  have h2 : HasMFDerivAt ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ)
      ((fun t : ℝ => κ + σ * t) ∘ fun q : EuclideanHalfSpace 1 × X => halfLineCoord q.1) p
      ((σ • ContinuousLinearMap.id ℝ ℝ).comp
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) E))) :=
    HasMFDerivAt.comp p hg.hasMFDerivAt h1
  have e1 : (fun q : EuclideanHalfSpace 1 × X => κ + σ * halfLineCoord q.1) =
      (fun t : ℝ => κ + σ * t) ∘ fun q : EuclideanHalfSpace 1 × X => halfLineCoord q.1 := rfl
  rw [e1, h2.mfderiv]
  show σ • ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0) = σ
  simp

/-- If a real function `f` is an affine function of slope `σ` of the half-line coordinate along
a collar `c`, then its differential takes the value `σ` on the image under `c` of the unit
vector of the half-line factor. -/
theorem mfderiv_apply_mfderiv_collar {c : EuclideanHalfSpace 1 × X → A} {f : A → ℝ}
    {p : EuclideanHalfSpace 1 × X} {κ σ : ℝ}
    (hc : MDifferentiableAt ((𝓡∂ 1).prod J) I c p) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (c p))
    (h : ∀ᶠ q in 𝓝 p, f (c q) = κ + σ * halfLineCoord q.1) :
    mfderiv I 𝓘(ℝ, ℝ) f (c p) (mfderiv ((𝓡∂ 1).prod J) I c p
      ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), (0 : E))) = σ := by
  have h1 : mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) (f ∘ c) p =
      (mfderiv I 𝓘(ℝ, ℝ) f (c p)).comp (mfderiv ((𝓡∂ 1).prod J) I c p) :=
    mfderiv_comp p hf hc
  have h2 : mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) (f ∘ c) p =
      mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ)
        (fun q : EuclideanHalfSpace 1 × X => κ + σ * halfLineCoord q.1) p :=
    Filter.EventuallyEq.mfderiv_eq h
  have h3 := mfderiv_affine_halfLineCoord_apply (J := J) κ σ p
  rw [← h2, h1] at h3
  exact h3

end Collar

section Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A]

/-- The derivative of a smooth real function along a smooth vector field is smooth. -/
theorem contMDiffOn_mfderiv_apply_field {f : A → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {Z : (x : A) → TangentSpace I x} {U : Set A}
    (hZ : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle I A)) U) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => mfderiv I 𝓘(ℝ, ℝ) f y (Z y)) U := by
  have h1 : ContMDiff I.tangent 𝓘(ℝ, ℝ).tangent ∞ (tangentMap I 𝓘(ℝ, ℝ) f) :=
    hf.contMDiff_tangentMap le_rfl
  have h2 : ContMDiffOn I 𝓘(ℝ, ℝ).tangent ∞
      (fun x => tangentMap I 𝓘(ℝ, ℝ) f (⟨x, Z x⟩ : TangentBundle I A)) U :=
    h1.comp_contMDiffOn hZ
  intro y hy
  have h3 := (contMDiffWithinAt_totalSpace.1 (h2 y hy)).2
  refine h3.congr (fun z _ => ?_) ?_
  · rw [trivializationAt_model_space_apply]
    rfl
  · rw [trivializationAt_model_space_apply]
    rfl

variable [FiniteDimensional ℝ E]

/-- Near a point where the differential of a smooth real function does not vanish there is a
smooth vector field on which the differential takes the value `1`. -/
theorem exists_local_field_mfderiv_eq_one {f : A → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x₀ : A}
    (h0 : mfderiv I 𝓘(ℝ, ℝ) f x₀ ≠ 0) :
    ∃ U ∈ 𝓝 x₀, ∃ Z : (x : A) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle I A)) U ∧
      ∀ y ∈ U, mfderiv I 𝓘(ℝ, ℝ) f y (Z y) = 1 := by
  set e := trivializationAt E (TangentSpace I) x₀ with he
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  set b := Module.finBasis ℝ E with hb
  -- some vector of the frame is not killed by the differential
  have hex : ∃ i, mfderiv I 𝓘(ℝ, ℝ) f x₀ (e.localFrame b i x₀) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply h0
    have h1 : (mfderiv I 𝓘(ℝ, ℝ) f x₀ : TangentSpace I x₀ →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℝ) (f x₀)) =
        0 := by
      refine (e.basisAt b hx₀).ext fun i => ?_
      have h2 := hc i
      rw [e.localFrame_apply_of_mem_baseSet b hx₀] at h2
      simpa using h2
    ext v
    have := congrArg (fun L : TangentSpace I x₀ →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℝ) (f x₀) => L v) h1
    simpa using this
  obtain ⟨i, hi⟩ := hex
  have hZ : ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, e.localFrame b i x⟩ : TangentBundle I A)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet (I := I) ∞ b i
  set g : A → ℝ := fun y => mfderiv I 𝓘(ℝ, ℝ) f y (e.localFrame b i y) with hg'
  have hg : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ g e.baseSet :=
    contMDiffOn_mfderiv_apply_field hf hZ
  have hcont : ContinuousAt g x₀ :=
    (hg.continuousOn x₀ hx₀).continuousAt (e.open_baseSet.mem_nhds hx₀)
  set U : Set A := e.baseSet ∩ {y | g y ≠ 0} with hU
  have hUn : U ∈ 𝓝 x₀ :=
    Filter.inter_mem (e.open_baseSet.mem_nhds hx₀) (hcont.eventually_ne hi)
  refine ⟨U, hUn, fun y => (g y)⁻¹ • e.localFrame b i y, ?_, ?_⟩
  · have hinv : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => (g y)⁻¹) U :=
      (hg.mono inter_subset_left).inv₀ fun y hy => hy.2
    exact hinv.smul_section (hZ.mono inter_subset_left)
  · intro y hy
    rw [map_smul]
    exact inv_mul_cancel₀ hy.2

end Field

section Level

/-- A real function `u` with `u' = χ ∘ u`, where `0 ≤ χ ≤ 1` and `χ = 1` on `[c, d]`, moves at
unit speed as long as it stays in `[c, d]`. -/
theorem eq_add_of_hasDerivAt_comp {u χ : ℝ → ℝ} {c d : ℝ}
    (hu : ∀ t, HasDerivAt u (χ (u t)) t) (h0 : ∀ y, 0 ≤ χ y) (h1 : ∀ y, χ y ≤ 1)
    (hχ : ∀ y ∈ Icc c d, χ y = 1) {r : ℝ} (hu0 : u 0 ∈ Icc c d) (hur : u 0 + r ∈ Icc c d) :
    u r = u 0 + r := by
  have hmono : Monotone u := by
    refine monotone_of_deriv_nonneg (fun t => (hu t).differentiableAt) fun t => ?_
    rw [(hu t).deriv]
    exact h0 _
  have hv : ∀ t, HasDerivAt (fun t => u t - t) (χ (u t) - 1) t := fun t =>
    (hu t).sub (hasDerivAt_id t)
  have hanti : Antitone fun t => u t - t := by
    refine antitone_of_deriv_nonpos (fun t => (hv t).differentiableAt) fun t => ?_
    rw [(hv t).deriv]
    linarith [h1 (u t)]
  have hcont : Continuous fun t => u t - t :=
    continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  rcases le_total 0 r with hr | hr
  · have key : ∀ t ∈ Ico 0 r, HasDerivWithinAt (fun t => u t - t) 0 (Ici t) t := by
      intro t ht
      have h2 : u 0 ≤ u t := hmono ht.1
      have h3 : u t - t ≤ u 0 - 0 := hanti ht.1
      have h4 : χ (u t) = 1 := hχ _ ⟨hu0.1.trans h2, by linarith [hur.2, ht.2]⟩
      have h5 := (hv t).hasDerivWithinAt (s := Ici t)
      rwa [h4, sub_self] at h5
    have := constant_of_has_deriv_right_zero hcont.continuousOn key r ⟨hr, le_rfl⟩
    simp only [sub_zero] at this
    linarith
  · have key : ∀ t ∈ Ico r 0, HasDerivWithinAt (fun t => u t - t) 0 (Ici t) t := by
      intro t ht
      have h2 : u t ≤ u 0 := hmono ht.2.le
      have h3 : u 0 - 0 ≤ u t - t := hanti ht.2.le
      have h4 : χ (u t) = 1 := hχ _ ⟨by linarith [hur.1, ht.1], h2.trans hu0.2⟩
      have h5 := (hv t).hasDerivWithinAt (s := Ici t)
      rwa [h4, sub_self] at h5
    have := constant_of_has_deriv_right_zero hcont.continuousOn key 0 ⟨hr, le_rfl⟩
    simp only [sub_zero] at this
    linarith

end Level

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} {A : Type*} [TopologicalSpace A] [ChartedSpace H' A]

/-- The derivative of a real function along a curve with velocity `v`. -/
theorem hasDerivAt_comp_of_hasMFDerivAt {f : A → ℝ} {γ : ℝ → A} {t : ℝ}
    {v : TangentSpace I (γ t)} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ t))
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    HasDerivAt (fun t => f (γ t)) (mfderiv I 𝓘(ℝ, ℝ) f (γ t) v) t := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ γ) t
      ((mfderiv I 𝓘(ℝ, ℝ) f (γ t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :=
    HasMFDerivAt.comp t hf.hasMFDerivAt hγ
  have h2 := HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℝ) (hasMFDerivAt_iff_hasFDerivAt.1 h1)
  have h3 : HasDerivAt (f ∘ γ) (mfderiv I 𝓘(ℝ, ℝ) f (γ t) ((1 : ℝ) • v)) t := h2
  rw [one_smul] at h3
  exact h3

end Curve

end Manifold
