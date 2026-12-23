import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.DerivedHomSystem

/-!
# The sheaves `Ext^j(K, L)` on a quotient stack are the cohomology sheaves of `RHom(K, L)`

## Main results

* `WebsterWilliamson.Weil.nonempty_derivedHomSystem_homology_iso`: the sheaves `Ext^j(K, L)` of two
  complexes of Weil sheaves are the cohomology sheaves of the complex `RHom(K, L)`, naturally in `K`
  and `L`.
-/

open CategoryTheory Functor

namespace WebsterWilliamson.Weil

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

/-- The sheaves `Ext^j(K, L)` of two complexes of Weil sheaves on a quotient stack are the
cohomology sheaves of the complex `RHom(K, L)`, naturally in `K` and `L`. -/
theorem nonempty_derivedHomSystem_homology_iso (j : ℤ) :
    Nonempty (derivedHomSystem S F R ⋙ DerivedCategory.homologyFunctor _ j ≅
      uncurry.obj (extSystem S F R j)) :=
  nonempty_homology_extSystem_iso (derivedBifunctorUnit (homSystem S F R)) j

end WebsterWilliamson.Weil
