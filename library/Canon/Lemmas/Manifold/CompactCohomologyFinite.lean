/-
The first integral cohomology of a compact manifold is finitely generated.
-/
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.SingularCohomology.KroneckerOne
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The first cohomology of a compact manifold is finitely generated

The integral singular homology of a compact Hausdorff space with an atlas of charts is finitely
generated in every degree.  The Kronecker pairing embeds the first integral cohomology into the
group of homomorphisms from the first homology to `ℤ`, which is then finitely generated, and a
subgroup of a finitely generated abelian group is finitely generated.

## Main results

* `AlgebraicTopology.finite_singularCohomologyB_one_of_compactSpace`: the first integral singular
  cohomology of a compact Hausdorff charted space is a finitely generated abelian group.
* `AlgebraicTopology.finiteDimensional_tensorProduct_singularCohomologyB_one`: its base change to
  the real numbers is a real vector space of finite dimension.
-/

open Set Topology AlgebraicTopology TensorProduct

namespace AlgebraicTopology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- **The first integral cohomology of a compact manifold is finitely generated.**  Let `M` be a
compact Hausdorff space with an atlas of charts in a model with corners on a real normed space.
Then `H¹(M; ℤ)` is a finitely generated abelian group. -/
theorem finite_singularCohomologyB_one_of_compactSpace (I : ModelWithCorners ℝ E H) (M : Type)
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] :
    Module.Finite ℤ (singularCohomologyB ℤ M ℤ 1) := by
  obtain ⟨n, hn⟩ := exists_isHomologyFinite_of_compactSpace I M
  have h1 := hn.1 1
  exact Module.Finite.of_injective (singularCohomologyB.kronecker ℤ M ℤ 1)
    (singularCohomologyB.kronecker_one_injective ℤ M ℤ)

/-- The base change to the real numbers of the first integral cohomology of a compact Hausdorff
charted space is a real vector space of finite dimension. -/
theorem finiteDimensional_tensorProduct_singularCohomologyB_one (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] :
    FiniteDimensional ℝ (ℝ ⊗[ℤ] singularCohomologyB ℤ M ℤ 1) := by
  have := finite_singularCohomologyB_one_of_compactSpace I M
  infer_instance

end AlgebraicTopology
