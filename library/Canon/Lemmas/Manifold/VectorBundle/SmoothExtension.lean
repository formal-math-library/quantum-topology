/-
Smooth global sections of a vector bundle through a given vector.
-/
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Smooth sections through a given vector

On a Hausdorff finite-dimensional manifold every vector of a smooth vector bundle is the value of
a smooth global section (`FiberBundle.exists_contMDiff_section_eq`), and every tangent vector is
the value of a smooth vector field (`exists_contMDiff_vectorField_eq`).  The section is a local
constant section in a trivialisation, cut off by a smooth bump function.  In the same way a
section which is smooth on an open set agrees near each of its points with a smooth global
section (`FiberBundle.exists_contMDiff_section_eventuallyEq`).
-/

open Bundle Set
open scoped Manifold ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Smooth sections through a vector.**  On a Hausdorff finite-dimensional manifold, every
vector `v` of the fibre at `x` of a smooth vector bundle is the value at `x` of a smooth global
section. -/
theorem FiberBundle.exists_contMDiff_section_eq (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] {x : M} (v : V x) :
    ∃ σ : (y : M) → V y, CMDiff ∞ (T% σ) ∧ σ x = v := by
  obtain ⟨s, hs, hsσ⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I F v
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (interior_mem_nhds.2 hs)
  refine ⟨(f : M → ℝ) • FiberBundle.extend F v, ?_, ?_⟩
  · exact ContMDiffOn.smul_section_of_tsupport f.contMDiff.contMDiffOn isOpen_interior hf
      (hsσ.mono interior_subset)
  · simp

/-- **Smooth extension of a local section.**  On a Hausdorff finite-dimensional manifold, a
section which is smooth on an open set `U` agrees, near each point of `U`, with a smooth global
section. -/
theorem FiberBundle.exists_contMDiff_section_eventuallyEq (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] {U : Set M} (hU : IsOpen U) {σ : (y : M) → V y}
    (hσ : CMDiff[U] ∞ (T% σ)) {x : M} (hx : x ∈ U) :
    ∃ σ' : (y : M) → V y, CMDiff ∞ (T% σ') ∧ ∀ᶠ y in 𝓝 x, σ' y = σ y := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (hU.mem_nhds hx)
  refine ⟨(f : M → ℝ) • σ, ?_, ?_⟩
  · exact ContMDiffOn.smul_section_of_tsupport f.contMDiff.contMDiffOn hU hf hσ
  · filter_upwards [f.eventuallyEq_one] with y hy
    simp [hy]

/-- **Smooth vector fields through a tangent vector.**  On a Hausdorff finite-dimensional
manifold every tangent vector at `x` is the value at `x` of a smooth vector field. -/
theorem exists_contMDiff_vectorField_eq {x : M} (v : TangentSpace I x) :
    ∃ X : (y : M) → TangentSpace I y, CMDiff ∞ (T% X) ∧ X x = v :=
  FiberBundle.exists_contMDiff_section_eq I E v
