/-
The chain words of the twists of one and two handles.
-/
import Canon.Casson.Morita.Proofs.Core.ChainRelations
import Canon.Published3.Surface.ChainProduct

/-!
# The chain words of handle twists

`FiniteTypeFoundations.MoritaCore.handleLetters` lists the letters of the words of the chain
relation for two and for four curves.  The product of any elements along these letters is the
official product of that relation.

## Main results

* `Published3.Links.ChainProduct.prod_handleLetters`.
-/

namespace Published3.Links.ChainProduct

open FiniteTypeFoundations.MoritaCore (handleLetters)

/-- The product along a repeated word is a power. -/
theorem prod_map_flatten_replicate {α M : Type*} [Monoid M] (t : α → M) (n : ℕ) (l : List α) :
    ((List.replicate n l).flatten.map t).prod = (l.map t).prod ^ n := by
  rw [List.map_flatten, List.prod_flatten, List.map_replicate, List.map_replicate,
    List.prod_replicate]

/-- **The words of the handle twists** are the products of the chain relation for two and for four
elements. -/
theorem prod_handleLetters {M : Type*} [Monoid M] (t : Fin 7 → M) :
    ((handleLetters 0).map t).prod = chainProduct ![t 1, t 2] ∧
      ((handleLetters 1).map t).prod = chainProduct ![t 1, t 2, t 3, t 4] :=
  ⟨prod_map_flatten_replicate t 6 [1, 2], prod_map_flatten_replicate t 10 [1, 2, 3, 4]⟩

end Published3.Links.ChainProduct
