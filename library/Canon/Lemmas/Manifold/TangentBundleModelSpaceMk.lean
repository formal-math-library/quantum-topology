import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Smooth maps to the tangent bundle of a normed space

The tangent bundle of a real normed space `F` is the product `F × F`: a map to it, given by a
point of `F` and a vector of `F`, is of class `C^n` exactly when its two entries are.
-/

namespace Manifold

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {V : Type*} [TopologicalSpace V] [ChartedSpace H V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map to the tangent bundle of a normed space `F`, with point `a x` and vector `b x`, is
of class `C^n` on a set exactly when `a` and `b` are. -/
theorem contMDiffOn_tangentBundle_modelSpace_mk_iff {n : WithTop ℕ∞} {a b : V → F} {U : Set V} :
    ContMDiffOn I 𝓘(ℝ, F).tangent n (fun x => (⟨a x, b x⟩ : TangentBundle 𝓘(ℝ, F) F)) U ↔
      ContMDiffOn I 𝓘(ℝ, F) n a U ∧ ContMDiffOn I 𝓘(ℝ, F) n b U := by
  constructor
  · intro h
    have h1 := (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, F))
      (n := n)).comp_contMDiffOn h
    have h2 : ContMDiffOn I (𝓘(ℝ, F).prod 𝓘(ℝ, F)) n (fun x => (a x, b x)) U := by
      rw [chartedSpaceSelf_prod]
      exact h1
    exact (contMDiffOn_prod_iff _).1 h2
  · rintro ⟨ha, hb⟩
    have h2 : ContMDiffOn I (𝓘(ℝ, F).prod 𝓘(ℝ, F)) n (fun x => (a x, b x)) U := ha.prodMk hb
    rw [chartedSpaceSelf_prod] at h2
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, F))
      (n := n)).comp_contMDiffOn h2

end Manifold
