/-
Basic properties of the Sobolev spaces of sections.
-/
import Canon.Geometry.Manifold.DifferentialOperator.SobolevSection
import Canon.Lemmas.Manifold.DifferentialOperator.Basic
import Canon.Lemmas.Manifold.DifferentialOperator.Trivial
import Canon.Lemmas.Manifold.DifferentialOperator.VolumePositive

/-!
# Basic properties of Sobolev spaces of sections

* `Manifold.completeSpace_sobolevSections`, `Manifold.denseRange_toSobolevSections`.
* `Manifold.sobolevPairing_toSobolevSections`: on smooth sections the pairing is the `L²` product.
* `Manifold.toSobolevSections_injective`: smooth sections embed.
* `Manifold.exists_sobolevExtension`: an operator of order at most `m` extends to `Hᵏ⁺ᵐ → Hᵏ`;
  with `D = id` this gives the inclusions `Hᵏ' → Hᵏ` for `k ≤ k'`.
-/

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

section Space

variable [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  [∀ x, Module ℝ (W x)] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W (𝓡 n)]

/-- The Sobolev spaces are complete. -/
theorem completeSpace_sobolevSections (k : ℕ) : CompleteSpace (sobolevSections g 𝕜 F V k) :=
  (Submodule.isClosed_topologicalClosure
    (LinearMap.range (sobolevJet g 𝕜 F V k))).completeSpace_coe

/-- The value of a smooth section at a test operator is the function `P s` in `L²`. -/
theorem toSobolevSections_apply (k : ℕ) (s : contMDiffSections (𝓡 n) 𝕜 F V)
    (P : {P : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) //
      IsDifferentialOperator k P}) :
    (toSobolevSections g k s).1 P = smoothFunToL2 g (P.1 s) :=
  rfl

/-- The smooth sections are dense in every Sobolev space. -/
theorem denseRange_toSobolevSections (k : ℕ) :
    DenseRange (toSobolevSections (𝕜 := 𝕜) (F := F) (V := V) g k) := by
  intro u
  refine closure_subtype.2 ?_
  have hu : u.1 ∈ closure (Set.range (sobolevJet g 𝕜 F V k)) := by
    rw [← LinearMap.coe_range, ← Submodule.topologicalClosure_coe]
    exact u.2
  refine closure_mono ?_ hu
  rintro _ ⟨s, rfl⟩
  exact ⟨_, ⟨s, rfl⟩, rfl⟩

/-- A differential operator of order at most `m` extends to a continuous linear map of Sobolev
spaces `Hᵏ⁺ᵐ → Hᵏ`. -/
theorem exists_sobolevExtension {m : ℕ}
    {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    (hD : IsDifferentialOperator m D) (k : ℕ) :
    ∃ Dk : sobolevSections g 𝕜 F V (k + m) →L[𝕜] sobolevSections g 𝕜 F' W k,
      ∀ s, Dk (toSobolevSections g (k + m) s) = toSobolevSections g k (D s) := by
  let A : ({P : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) //
        IsDifferentialOperator (k + m) P} → Lp 𝕜 2 (Riemannian.volumeMeasure g)) →L[𝕜]
      ({P : contMDiffSections (𝓡 n) 𝕜 F' W →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) //
        IsDifferentialOperator k P} → Lp 𝕜 2 (Riemannian.volumeMeasure g)) :=
    ContinuousLinearMap.pi fun P => ContinuousLinearMap.proj ⟨P.1 ∘ₗ D, P.2.comp hD⟩
  have hA : ∀ u ∈ sobolevSections g 𝕜 F V (k + m), A u ∈ sobolevSections g 𝕜 F' W k := by
    intro u hu
    have hu' : u ∈ closure (Set.range (sobolevJet g 𝕜 F V (k + m))) := by
      rw [← LinearMap.coe_range, ← Submodule.topologicalClosure_coe]
      exact hu
    show A u ∈ ((LinearMap.range (sobolevJet g 𝕜 F' W k)).topologicalClosure : Set _)
    rw [Submodule.topologicalClosure_coe, LinearMap.coe_range]
    refine map_mem_closure A.continuous hu' ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨D s, rfl⟩
  exact ⟨(A.comp (sobolevSections g 𝕜 F V (k + m)).subtypeL).codRestrict _ fun u => hA _ u.2,
    fun s => rfl⟩

end Space

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V]

/-- A smooth section of `L²` norm zero vanishes. -/
theorem eq_zero_of_sectionInner_self (s : contMDiffSections (𝓡 n) 𝕜 F V)
    (h : sectionInner g s s = 0) : s = 0 := by
  have := Riemannian.volumeMeasure_isFiniteMeasure g
  have := Riemannian.volumeMeasure_isOpenPosMeasure g
  have hsm := (IsSmoothHermitianBundle.contMDiff_inner s s).continuous
  have hc : Continuous fun x => RCLike.re ⟪s.1 x, s.1 x⟫_𝕜 := RCLike.continuous_re.comp hsm
  have hint : Integrable (fun x => ⟪s.1 x, s.1 x⟫_𝕜) (Riemannian.volumeMeasure g) :=
    hsm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0 : ∫ x, RCLike.re ⟪s.1 x, s.1 x⟫_𝕜 ∂Riemannian.volumeMeasure g = 0 := by
    rw [integral_re hint]
    exact (congrArg RCLike.re h).trans (map_zero _)
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => inner_self_nonneg) hint.re).1 h0
  have h2 := (hc.ae_eq_iff_eq (Riemannian.volumeMeasure g) continuous_const).1 h1
  refine Subtype.ext (funext fun x => ?_)
  have h3 : RCLike.re ⟪s.1 x, s.1 x⟫_𝕜 = 0 := congrFun h2 x
  rwa [← norm_sq_eq_re_inner, sq_eq_zero_iff, norm_eq_zero] at h3

variable [FiniteDimensional 𝕜 F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- On smooth sections the extended pairing is the `L²` product. -/
theorem sobolevPairing_toSobolevSections (k : ℕ) (t s : contMDiffSections (𝓡 n) 𝕜 F V) :
    sobolevPairing g k t (toSobolevSections g k s) = sectionInner g t s := by
  have := Riemannian.volumeMeasure_isFiniteMeasure g
  change ⟪Lp.const 2 (Riemannian.volumeMeasure g) (1 : 𝕜),
    smoothFunToL2 g (innerWith t s)⟫_𝕜 = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const (p := 2) (μ := Riemannian.volumeMeasure g) (c := (1 : 𝕜)),
    ContinuousMap.coeFn_toLp (p := 2) (μ := Riemannian.volumeMeasure g) (𝕜 := 𝕜)
      (⟨(innerWith t s).1, continuous_contMDiffSections_trivial _⟩ : C(M, 𝕜))] with x hx hy
  rw [hx]
  refine (RCLike.inner_apply _ _).trans ?_
  rw [Function.const_apply, map_one, mul_one]
  exact hy

/-- The smooth sections embed in every Sobolev space. -/
theorem toSobolevSections_injective (k : ℕ) :
    Function.Injective (toSobolevSections (𝕜 := 𝕜) (F := F) (V := V) g k) := by
  refine (injective_iff_map_eq_zero _).2 fun s hs => eq_zero_of_sectionInner_self g s ?_
  rw [← sobolevPairing_toSobolevSections g k s s, hs, map_zero]

end Manifold
