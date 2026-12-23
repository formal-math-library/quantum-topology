/-
The index of extensions of elliptic operators along homotopies of symbols.
-/
import Canon.Lemmas.Manifold.DifferentialOperator.AdjointExists
import Canon.Lemmas.Manifold.EllipticGlobal.ExtensionFredholm
import Canon.Lemmas.Manifold.SobolevSection.IndexHomotopy

/-!
# The index of an elliptic operator

Extensions of elliptic operators of one positive order have the same index, in any two orders of
Sobolev spaces, when their symbols are joined by a continuous family of elliptic symbols.

## Main results

* `Manifold.IsEllipticOperator.index_sobolevExtension_eq`: invariance of the index.
-/

open Bundle EllipticPatch
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace 𝕜 (W x)] [∀ x, Module ℝ (W x)] [∀ x, IsScalarTower ℝ 𝕜 (W x)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)] [IsSmoothHermitianBundle (𝓡 n) 𝕜 F' W]

omit [∀ x, IsScalarTower ℝ 𝕜 (V x)] in
/-- The index of an extension of an elliptic operator depends neither on the order of the
Sobolev spaces nor on the representative of the homotopy class of its symbol. -/
theorem IsEllipticOperator.index_sobolevExtension_eq
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    {m : ℕ} (hm : 1 ≤ m)
    {D D₁ : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    (hD : IsEllipticOperator m D) (hD₁ : IsDifferentialOperator m D₁)
    {σ : unitInterval → ∀ x : M, (TangentSpace (𝓡 n) x →L[ℝ] ℝ) → (V x →ₗ[𝕜] W x)}
    (hσ : IsContinuousSymbolFamily (F := F) (F' := F') m σ) (hell : ∀ t, IsEllipticSymbol (σ t))
    (hσ₀ : IsPrincipalSymbol m D (σ 0)) (hσ₁ : IsPrincipalSymbol m D₁ (σ 1)) (k l : ℕ) :
    (sobolevExtension g k hD.1).toLinearMap.index =
      (sobolevExtension g l hD₁).toLinearMap.index := by
  obtain ⟨D', hD', hadj⟩ := hD.exists_isFormalAdjoint (g := g)
  have hD₁e : IsEllipticOperator m D₁ := ⟨hD₁, σ 1, hσ₁, hell 1⟩
  obtain ⟨D₁', -, hadj₁⟩ := hD₁e.exists_isFormalAdjoint (g := g)
  rw [(hD.sobolevExtension_properties hm hadj k).2.2.2,
    (hD₁e.sobolevExtension_properties hm hadj₁ l).2.2.2,
    ← (hD.sobolevExtension_properties hm hadj 0).2.2.2,
    ← (hD₁e.sobolevExtension_properties hm hadj₁ 0).2.2.2]
  obtain ⟨A, h, -⟩ := exists_atlas_isAdapted g hm hD hD'
  obtain ⟨N, Q, hQ⟩ :=
    (Atlas.measuresSobolev (𝕜 := 𝕜) (V₀ := V) g h.fits (0 + m)).exists_dominatingFamily
  obtain ⟨N', Q', hQ'⟩ :=
    (Atlas.measuresSobolev (𝕜 := 𝕜) (V₀ := W) g h.fits' 0).exists_dominatingFamily
  refine index_sobolevExtension_eq_of_symbolFamily g Q hQ Q' hQ' (fun E hE hEe => ?_) hD.1 hD₁ hσ
    hell hσ₀ hσ₁
  obtain ⟨E', -, hadjE⟩ := hEe.exists_isFormalAdjoint (g := g)
  exact (hEe.sobolevExtension_properties hm hadjE 0).1

end Manifold
