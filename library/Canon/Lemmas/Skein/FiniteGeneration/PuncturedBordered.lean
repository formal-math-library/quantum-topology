/-
The skein algebra of a punctured bordered surface without boundary is finitely generated.
-/
import Canon.Lemmas.Skein.FiniteGeneration.Final
import Canon.Lemmas.Surface.PuncturedBorderedType

/-!
# Finite generation for punctured bordered surfaces without boundary

A punctured bordered surface without boundary is a surface of finite type, so its skein algebra
is finitely generated over every commutative ring.

## Main results

* `Skein.SkeinAlgebra.finiteType_of_isPuncturedBordered`: the skein algebra of a punctured
  bordered surface without boundary is finitely generated.
-/

open scoped Manifold ContDiff

universe u

namespace Skein

/-- **The skein algebra of a punctured bordered surface without boundary is finitely
generated.**  For a punctured bordered surface `S` without boundary, with orientation `o`, the
Kauffman bracket skein algebra of the thickened surface is a finitely generated algebra over
every commutative ring `R`, for every invertible parameter `A`. -/
theorem SkeinAlgebra.finiteType_of_isPuncturedBordered {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (hS : Surface.IsPuncturedBordered o)
    (hS' : (𝓡∂ 2).boundary S = ∅) (R : Type*) [CommRing R] (A : Rˣ) :
    Algebra.FiniteType R (SkeinModule (thickenedOrientation o) R A) :=
  SkeinAlgebra.finiteType_of_forall_isOfType o R A
    (fun V _ _ hV => SkeinAlgebra.finiteType_of_isOfType (o.restrictOpens V) hV R A)
    (hS.isFiniteType_interior hS')

end Skein
