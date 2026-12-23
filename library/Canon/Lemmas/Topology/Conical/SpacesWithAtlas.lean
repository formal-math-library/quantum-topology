/-
Conically smooth stratified spaces are C⁰ stratified spaces with a maximal atlas of basics.
-/
import Canon.Lemmas.Topology.Conical.AtlasOfBasics

/-!
# Conically smooth stratified spaces and maximal atlases of basics

The conically smooth stratified spaces of the library are the `C⁰` stratified spaces with a maximal
atlas of basics in the sense of Ayala, Francis and Tanaka.

## Main results

* `Topology.ConicallySmoothStratifiedSpace.exists_equiv_maximalAtlas`.

## See more

* D. Ayala, J. Francis, H. L. Tanaka, *Factorization homology of stratified spaces*, section 1.1
-/

namespace Topology

open ConicallySmoothStratifiedSpace

/-- **Conically smooth stratified spaces correspond exactly to maximal atlases of basics**: such a
space is a `C⁰` stratified space `X` with a collection of basics `ℝⁱ × C(Z)`, openly
embedded in `X`, which is maximal with the following properties.

1. The images form a basis of the topology.
2. Every inclusion `f : ℝⁱ × C(Y) → ℝʲ × C(Z)` of basics over `X` is conically smooth. Away from the
  cone-locus the embedding `f_ψ` lies in the atlas of the target for every chart `ψ` of `Y`. Along
  the cone-locus the limits (1.1.1) that define the derivative `D f : T ℝⁱ × C(Y) → T ℝʲ × C(Z)`
  exist, as limits of maps, to all orders, for `f` and for its inverse on the image. -/
theorem ConicallySmoothStratifiedSpace.exists_equiv_maximalAtlas :
    ∃ e : ConicallySmoothStratifiedSpace ≃
        {p : Σ X : StratifiedSpace.{0}, Set (BasicChart ConicallySmoothStructure X) //
          IsCZeroStratified p.1 ∧ Maximal (IsAtlasOfBasics p.1) p.2},
      ∀ M, (e M).1 = ⟨M.toStratifiedSpace, M.charts⟩ := by
  refine ⟨Equiv.ofBijective (fun M => ⟨⟨M.toStratifiedSpace, M.charts⟩,
    existsUnique_charts_eq_iff.1 ⟨M.str, rfl, fun b hb =>
      ConicallySmoothStructure.charts_injective hb⟩⟩) ⟨?_, ?_⟩, fun M => rfl⟩
  · rintro ⟨X, a⟩ ⟨Y, b⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (congrArg Subtype.val h)
    exact congrArg _ (ConicallySmoothStructure.charts_injective (eq_of_heq h))
  · rintro ⟨⟨X, A⟩, h⟩
    obtain ⟨a, ha, -⟩ := existsUnique_charts_eq_iff.2 h
    exact ⟨⟨X, a⟩, Subtype.ext (Sigma.ext rfl (heq_of_eq ha))⟩

end Topology
