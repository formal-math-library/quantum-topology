/-
Products of complex-valued functions and sections of a complex vector bundle over a real
manifold.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Notation
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Complex multiples of sections of a complex vector bundle

For a complex vector bundle over a real manifold, the product `f • σ` of a complex-valued
function `f` and a section `σ` is differentiable where `f` and `σ` are
(`MDifferentiableAt.complex_smul_section`).  Mathlib's `MDifferentiableAt.smul_section` is the
case where the functions take their values in the base field of the manifold.
-/

open Bundle
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℂ F V]

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
/-- Multiplication of the vectors of a complex normed space by complex numbers is smooth over the
real numbers. -/
theorem contMDiff_complex_smul [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] {n : WithTop ℕ∞} :
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) n (fun p : ℂ × F => p.1 • p.2) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := F) (n := n)).contMDiff

/-- The product of a differentiable complex-valued function and a differentiable section of a
complex vector bundle over a real manifold is differentiable. -/
theorem MDifferentiableAt.complex_smul_section {f : M → ℂ} {σ : (x : M) → V x} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (hσ : MDiffAt (T% σ) x) :
    MDiffAt (T% (f • σ)) x := by
  rw [mdifferentiableAt_section] at hσ ⊢
  set e := trivializationAt F V x
  have hsm := (contMDiff_complex_smul (F := F) (n := 1)).mdifferentiableAt one_ne_zero
    (x := (f x, (e (σ x)).2))
  have h1 := hsm.comp x (hf.prodMk hσ)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x)] with y hy
  exact (e.linear ℂ hy).2 (f y) (σ y)
