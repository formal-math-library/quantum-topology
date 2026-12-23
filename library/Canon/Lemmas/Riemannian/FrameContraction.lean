/-
The contraction of a bilinear expression over orthonormal bases, and its smoothness.
-/
import Canon.Lemmas.Riemannian.OrthonormalLocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Contraction over an orthonormal frame

For a bilinear map `B` on a real inner product space the sum `∑ i, B (e i) (e i)` is the same for
all orthonormal bases `e` (`InnerProductSpace.sum_apply₂_orthonormalBasis_eq`).  On a Riemannian
manifold it follows that the contraction `x ↦ ∑ i, B x (e i) (θ x (e i))` of a smooth one-form `θ`
with values in a bundle, by a family `B` which carries smooth fields and sections to smooth
sections, is a smooth section (`Manifold.contMDiff_frameContraction`).
-/

open Bundle Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [AddCommGroup W] [Module ℝ W] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The contraction `∑ i, B (e i) (e i)` of a bilinear map does not depend on the orthonormal
basis `e`. -/
theorem sum_apply₂_orthonormalBasis_eq (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (e : OrthonormalBasis ι ℝ V)
    (f : OrthonormalBasis κ ℝ V) : ∑ i, B (e i) (e i) = ∑ j, B (f j) (f j) := by
  calc ∑ i, B (e i) (e i)
      = ∑ i, ∑ j, inner ℝ (f j) (e i) • B (e i) (f j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => arg 2; rw [← f.sum_repr' (e i)]
        simp
    _ = ∑ j, B (f j) (f j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_rhs => arg 1; arg 2; rw [← e.sum_repr' (f j)]
        simp [real_inner_comm]

end InnerProductSpace

namespace Manifold

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]

/-- The contraction of a smooth bundle-valued one-form by a family of bilinear maps which carries
smooth fields and sections to smooth sections is smooth. -/
theorem contMDiff_frameContraction
    (B : ∀ x, TangentSpace I x →ₗ[ℝ] V x →ₗ[ℝ] W x)
    (hB : ∀ (x : M) (Y : ∀ y, TangentSpace I y) (ψ : ∀ y, V y),
      CMDiffAt ∞ (T% Y) x → CMDiffAt ∞ (T% ψ) x → CMDiffAt ∞ (T% fun y => B y (Y y) (ψ y)) x)
    {θ : ∀ x, TangentSpace I x →L[ℝ] V x}
    (hθ : CMDiff ∞ (fun x => TotalSpace.mk' (EM →L[ℝ] F)
      (E := fun y : M => TangentSpace I y →L[ℝ] V y) x (θ x))) :
    haveI (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
      inferInstanceAs (FiniteDimensional ℝ EM)
    CMDiff ∞ (T% fun x => ∑ i, B x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
      (θ x (stdOrthonormalBasis ℝ (TangentSpace I x) i))) := by
  intro x₀
  let τ := trivializationAt EM (TangentSpace I : M → Type _) x₀
  let b := Module.finBasis ℝ EM
  have h0 : IsLocalFrameOn I EM ∞ (τ.localFrame b) τ.baseSet :=
    τ.isLocalFrameOn_localFrame_baseSet I ∞ b
  obtain ⟨hf, hon⟩ := IsLocalFrameOn.gramSchmidtNormed (F := EM)
    (V := fun x : M => TangentSpace I x) (by exact h0)
  set f := fun i x => InnerProductSpace.gramSchmidtNormed ℝ (fun j => τ.localFrame b j x) i
  have hU : τ.baseSet ∈ 𝓝 x₀ :=
    τ.open_baseSet.mem_nhds (mem_baseSet_trivializationAt EM (TangentSpace I : M → Type _) x₀)
  refine (ContMDiffAt.sum_section (s := Finset.univ) (t := fun i y => B y (f i y) (θ y (f i y)))
    fun i _ =>
    hB x₀ (f i) (fun y => θ y (f i y)) ((hf.contMDiffOn i).contMDiffAt hU)
      (((hθ x₀).clm_bundle_apply ((hf.contMDiffOn i).contMDiffAt hU)))).congr_of_eventuallyEq ?_
  filter_upwards [hU] with x hx
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ EM)
  congr 1
  let e : OrthonormalBasis (Fin (Module.finrank ℝ EM)) ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk (hon x hx) (hf.generating hx)
  have := InnerProductSpace.sum_apply₂_orthonormalBasis_eq
    ((B x).compl₂ (θ x).toLinearMap) (stdOrthonormalBasis ℝ (TangentSpace I x)) e
  simpa [e] using this

end Manifold
