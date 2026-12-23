import Canon.Bridge.Proofs.Manifold.FirstHomology
import Canon.Manifold3.KnotDiagram

/-!
# Null-homologous knots: the two definitions agree

A knot in a manifold is null-homologous in the sense of `Knot.Link.IsNullHomologous` exactly when
the loop that runs once round it is null-homologous in the sense of `Canon.IsNullHomologous`.  In a
path-connected manifold both say that the class of this loop in singular homology vanishes.

## Main results

* `SharedLemmasB.NullHomologous.isNullHomologous_iff`: the two definitions agree.
* `SharedLemmasB.NullHomologous.isNullHomologous_iff_loopClass_eq_zero`: the condition on a knot, in
  singular homology.
-/

universe u

namespace SharedLemmasB.NullHomologous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- **A knot is null-homologous exactly when its loop is.** -/
theorem isNullHomologous_iff (K : Knot.Link I M 1) :
    K.IsNullHomologous ↔
      Canon.IsNullHomologous (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk K.loop)) :=
  ofMul_eq_zero.symm

/-- A knot in a path-connected manifold is null-homologous exactly when the class of its loop in
singular homology vanishes, for every infinite cyclic group of coefficients. -/
theorem isNullHomologous_iff_loopClass_eq_zero [PathConnectedSpace M] (K : Knot.Link I M 1)
    {B : ModuleCat.{u} ℤ} (ψ : B ≃ₗ[ℤ] ℤ) :
    K.IsNullHomologous ↔ Hurewicz.loopClass ψ (K 0 0)
      (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk K.loop))) = 0 :=
  (isNullHomologous_iff K).trans (Canon.isNullHomologous_iff_loopClass_eq_zero ψ _)

end SharedLemmasB.NullHomologous
