/-
The data the global elliptic estimates rest on.
-/
import Canon.Lemmas.Analysis.EllipticTorus.Estimate
import Canon.Lemmas.Manifold.DifferentialOperator.Basic
import Canon.Lemmas.Manifold.EllipticPatch.Atlas

/-!
# Local data of an elliptic operator

The global estimates for an elliptic operator use an atlas in each patch of which the operator
acts on coefficient families as a nearly elliptic system, and use that differential operators are
bounded for the sizes of the atlas.

## Main definitions

* `EllipticPatch.Patch.IsFrozen`: the operator is a nearly elliptic system in the patch.
* `EllipticPatch.Atlas.CutoffBounded`: cut-offs in a patch are bounded by the size.
* `EllipticPatch.Atlas.OperatorBounded`: differential operators lose at most their order.
* `EllipticPatch.Atlas.IsAdapted`: the three together.
-/

open Bundle Set Function EllipticTorus Manifold
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace EllipticPatch

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [CompactSpace M] [T2Space M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, TopologicalSpace (W x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, Module ℝ (W x)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)]

/-- The operator acts on the coefficients of sections supported in the patch as the nearly
elliptic system `Q`. -/
def Patch.IsFrozen (P : Patch n M) (eV : Trivialization F (π F V))
    (eW : Trivialization F' (π F' W))
    (D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W)
    (Q : NearlyElliptic (Fin n) (CoordSpace 𝕜 F) (CoordSpace 𝕜 F')) : Prop :=
  ∀ s : contMDiffSections (𝓡 n) 𝕜 F V, P.SupportedIn s.1 →
    Q.apply (P.coeffs 𝕜 eV s.1) = P.coeffs 𝕜 eW (D s).1

variable (𝕜) in
/-- A cut-off inside a patch is bounded by the size, in every natural order. -/
def Atlas.CutoffBounded (A : Atlas n M) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]
    (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, Module ℝ (V x)]
    [FiberBundle F V] [VectorBundle 𝕜 F V] : Prop :=
  ∀ (i : Fin A.card) (θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯), tsupport θ ⊆ (A.patch i).chart.source →
    ∀ k : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s : contMDiffSections (𝓡 n) 𝕜 F V,
      sobNorm k ((A.patch i).coeffs 𝕜 (trivializationAt F V (A.center i))
        (contMDiffSections.smulFun θ s).1) ≤ C * A.size k s

variable (𝕜) in
/-- Differential operators lose at most their order in the sizes. -/
def Atlas.OperatorBounded (A : Atlas n M) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]
    (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, Module ℝ (V x)]
    [FiberBundle F V] [VectorBundle 𝕜 F V]
    (F' : Type*) [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
    [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional 𝕜 F']
    (W : M → Type*) [TopologicalSpace (TotalSpace F' W)] [∀ x, TopologicalSpace (W x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, Module ℝ (W x)]
    [FiberBundle F' W] [VectorBundle 𝕜 F' W] : Prop :=
  ∀ (j : ℕ) (E : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W),
    IsDifferentialOperator j E →
      ∀ k : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s, A.size k (E s) ≤ C * A.size ((k + j : ℕ) : ℤ) s

/-- The atlas is adapted to the operator `D` of order `m`. -/
structure Atlas.IsAdapted (A : Atlas n M) (m : ℕ)
    (D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W) : Prop where
  /-- The operator has order `m`. -/
  isDifferentialOperator : IsDifferentialOperator m D
  /-- The preferred trivialisations of the source bundle cover the patches. -/
  fits : A.Fits F V
  /-- The preferred trivialisations of the target bundle cover the patches. -/
  fits' : A.Fits F' W
  /-- In every patch the operator is a nearly elliptic system of order `m`. -/
  frozen : ∀ i, ∃ Q : NearlyElliptic (Fin n) (CoordSpace 𝕜 F) (CoordSpace 𝕜 F'),
    Q.order = m ∧ (A.patch i).IsFrozen (trivializationAt F V (A.center i))
      (trivializationAt F' W (A.center i)) D Q
  /-- Cut-offs of sections of the source bundle are bounded. -/
  cutoff : A.CutoffBounded 𝕜 F V
  /-- Cut-offs of sections of the target bundle are bounded. -/
  cutoff' : A.CutoffBounded 𝕜 F' W
  /-- Operators between the bundles are bounded. -/
  bounded : A.OperatorBounded 𝕜 F V F' W

end EllipticPatch
