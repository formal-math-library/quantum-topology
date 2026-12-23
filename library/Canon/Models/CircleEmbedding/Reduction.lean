import Canon.Models.CircleEmbedding.StepTwo
import Canon.Models.CircleEmbedding.StepThree

namespace KnotEmbedding

open Function Set Real Topology Manifold
open scoped ContDiff Manifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Step 1 follows from its open half: the easy half is proved. -/
theorem liftSmoothIff_of (h1 : ContMDiffOfLift) : LiftSmoothIff :=
  fun f => ⟨contDiff_lift_of_contMDiff, h1 f⟩

/-- The converse half, as a reduction to step 3: a smooth embedding `S¹ → ℝ³` carries the
fields of a knot. -/
theorem isKnotMap_of_isSmoothEmbedding_of (h3 : ImmersionInjective) {f : Circle → ℝ³}
    (he : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℝ³) ∞ f) : IsKnotMap f := by
  have hs := he.contMDiff
  refine ⟨he.isEmbedding.injective, contDiff_lift_of_contMDiff hs, fun t h0 => ?_⟩
  rw [← mfderivExpEq f hs t] at h0
  have hz := h3 f he.isImmersion _
    (h0.trans (map_zero (mfderiv (𝓡 1) 𝓘(ℝ, ℝ³) f (Circle.exp t))).symm)
  have := (mfderivExpBijective t).1 (hz.trans (map_zero (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t)).symm)
  exact (one_ne_zero : (1 : ℝ) ≠ 0) this

/-- The converse half, proved: a smooth embedding `S¹ → ℝ³` carries the fields of a knot. -/
theorem isKnotMap_of_isSmoothEmbedding {f : Circle → ℝ³}
    (he : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℝ³) ∞ f) : IsKnotMap f :=
  isKnotMap_of_isSmoothEmbedding_of immersionInjective he

/-- The direct half, as a reduction to the two named steps, proved in `StepOne` and `Assembly`: the
fields of a knot give a smooth embedding `S¹ → ℝ³`. -/
theorem isSmoothEmbedding_of_isKnotMap_of (h1 : ContMDiffOfLift) (h4 : InjectiveImmersion)
    {f : Circle → ℝ³} (hk : IsKnotMap f) : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℝ³) ∞ f := by
  have hs := h1 f hk.2.1
  refine ⟨h4 f hs fun z => ?_, isEmbedding_of_isKnotMap hk⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have key : ∀ c : ℝ, mfderiv (𝓡 1) 𝓘(ℝ, ℝ³) f (Circle.exp t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t c) = c • deriv (fun t => f (Circle.exp t)) t := by
    intro c
    let one : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)
    have hc : (c : TangentSpace 𝓘(ℝ, ℝ) t) = c • one := (mul_one c).symm
    have := congrArg (fun v => mfderiv (𝓡 1) 𝓘(ℝ, ℝ³) f (Circle.exp t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t v)) hc
    simp only [map_smul] at this
    rw [← mfderivExpEq f hs t]
    exact this
  intro v w hvw
  obtain ⟨a, rfl⟩ := (mfderivExpBijective t).2 v
  obtain ⟨b, rfl⟩ := (mfderivExpBijective t).2 w
  have hab := (key a).symm.trans (hvw.trans (key b))
  exact congrArg _ (smul_left_injective ℝ (hk.2.2 t) hab)

/-- The knot target follows from the two named steps, proved in `StepOne` and `Assembly`. -/
theorem knotIffSmoothEmbedding_of (h1 : ContMDiffOfLift) (h4 : InjectiveImmersion) :
    KnotIffSmoothEmbedding :=
  fun _ => ⟨isSmoothEmbedding_of_isKnotMap_of h1 h4, isKnotMap_of_isSmoothEmbedding⟩

/-- The converse half for links, proved: a smooth link embedding carries the fields of a
link, component by component. -/
theorem isLinkMap_of_isSmoothLinkEmbedding {n : ℕ} {g : Fin n × Circle → ℝ³}
    (h : IsSmoothLinkEmbedding g) : IsLinkMap g := by
  have comp : ∀ i, IsKnotMap fun z => g (i, z) := fun i =>
    isKnotMap_of_isSmoothEmbedding ⟨h.2 i, h.1.comp (isEmbedding_prodMkRight i)⟩
  exact ⟨h.1.injective, fun i => (comp i).2.1, fun i => (comp i).2.2⟩

/-- The direct half for links, as a reduction to the two named steps, proved in `StepOne` and
`Assembly`. -/
theorem isSmoothLinkEmbedding_of_isLinkMap_of (h1 : ContMDiffOfLift) (h4 : InjectiveImmersion)
    {n : ℕ} {g : Fin n × Circle → ℝ³} (h : IsLinkMap g) : IsSmoothLinkEmbedding g := by
  obtain ⟨hi, hc, hd⟩ := h
  have comp : ∀ i, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℝ³) ∞ fun z => g (i, z) := fun i =>
    isSmoothEmbedding_of_isKnotMap_of h1 h4 ⟨hi.comp (Prod.mk_right_injective i), hc i, hd i⟩
  refine ⟨(Continuous.isClosedEmbedding ?_ hi).isEmbedding, fun i => (comp i).isImmersion⟩
  exact continuous_prod_of_discrete_left.2 fun i => (comp i).isEmbedding.continuous

/-- The link target, for every number of components, follows from the two named steps, proved in
`StepOne` and `Assembly`. -/
theorem linkIffSmoothEmbedding_of (h1 : ContMDiffOfLift) (h4 : InjectiveImmersion) (n : ℕ) :
    LinkIffSmoothEmbedding n :=
  fun _ => ⟨isSmoothLinkEmbedding_of_isLinkMap_of h1 h4, isLinkMap_of_isSmoothLinkEmbedding⟩

end KnotEmbedding
