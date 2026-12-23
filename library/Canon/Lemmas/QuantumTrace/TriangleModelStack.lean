/-
Products of corner arcs of the model triangle as stacks of arcs.
-/
import Canon.Lemmas.QuantumTrace.TriangleModelRelations
import Canon.Lemmas.QuantumTrace.TriangleCornerTensor
import Canon.Lemmas.Skein.BigonTriangleStack

/-!
# Words of upper and lower corner arcs of the model triangle are stacks

In the model triangle, the strip `[0, 1] × ℝ` without the point `(1, 1/2)` of its right edge,
the corner arc `α_1(ε, ε')` is the upper arc and the corner arc `α_2(ε, ε')` is the lower arc.
A product of upper arcs followed by lower arcs is the class of the stack
`Skein.BigonTriangle.stackTangle` of the upper arcs above the lower arcs.  So every algebra map
from Lê's presented algebra of the triangle that sends the generators to the corner arcs sends
the monomials of this shape, which span the presented algebra, to classes of stacks.

## Main statements

* `Skein.BigonTriangle.mk_stackTangle`: the class of a stack as a product of corner arcs.
* `Skein.BigonTriangle.apply_wordProd_eq_mk_stackTangle`,
  `Skein.BigonTriangle.apply_cornerAlgHom_mul_eq_mk_stackTangle`: the image of a word of upper
  arcs followed by lower arcs, and of a product of the images of two words of `O_{q²}(SL(2))`
  in the two corner subalgebras, under an algebra map that sends the generators to the corner
  arcs.
-/

open scoped Manifold ContDiff
open Set QuantumGroup

noncomputable section

namespace Skein

namespace BigonTriangle

variable (R : Type*) [CommRing R] (r : Rˣ) {n m : ℕ}

/-- **The class of a stack as a product of corner arcs.**  The class of the stack of upper arcs
above lower arcs is the product of the corner arcs `α_1(ηU i, μU i)`, the higher ones first,
followed by the corner arcs `α_2(μD j, ηD j)`, the higher ones first. -/
theorem mk_stackTangle (ηD μD : Fin n → ℤˣ) (ηU μU : Fin m → ℤˣ) :
    StatedSkein.mk orientation R r (stackTangle ηD μD ηU μU) =
      (List.ofFn fun i => cornerArc R r (1, ηU i, μU i)).reverse.prod *
        (List.ofFn fun j => cornerArc R r (2, μD j, ηD j)).reverse.prod := by
  have e : (fun k => StatedSkein.mk orientation R r (arcTangle (stackLevel n m k)
      (Bigon.endLabels (Fin.append ηD ηU) (Fin.append μD μU) k))) =
      Fin.append (fun j => cornerArc R r (2, μD j, ηD j))
        (fun i => cornerArc R r (1, ηU i, μU i)) := by
    funext k
    induction k using Fin.addCases with
    | left j =>
      rw [Fin.append_left, stackLevel_castAdd, cornerArc_two, lowerArc]
      congr 2
      funext b
      cases b
      · exact Fin.append_left _ _ j
      · exact Fin.append_left _ _ j
    | right i =>
      rw [Fin.append_right, stackLevel_natAdd, cornerArc_one, upperArc]
      congr 2
      funext b
      cases b
      · exact Fin.append_right _ _ i
      · exact Fin.append_right _ _ i
  rw [stackTangle, mk_levelStack, e, List.ofFn_fin_append, List.reverse_append, List.prod_append]

variable {R r}

/-- An algebra map from the presented algebra of the triangle that sends the generators to the
corner arcs of the model triangle sends the monomial of a word to the product of the corner
arcs along the word. -/
theorem apply_wordProd (ψ : TriangleAlgebra R r →ₐ[R] StatedSkein orientation R r)
    (hψ : ∀ g, ψ (TriangleAlgebra.gen R r g) = cornerArc R r g) (w : List TriangleGen) :
    ψ (TriangleAlgebra.wordProd R r w) = (w.map (cornerArc R r)).prod := by
  induction w with
  | nil => simp
  | cons g w ih =>
    rw [TriangleAlgebra.wordProd_cons, map_mul, hψ, ih, List.map_cons, List.prod_cons]

/-- **A word of upper arcs followed by lower arcs is a stack.**  An algebra map from the
presented algebra of the triangle that sends the generators to the corner arcs of the model
triangle sends the monomial of the generators `α_1(ηU i, μU i)`, in decreasing order of `i`,
followed by the generators `α_2(μD j, ηD j)`, in decreasing order of `j`, to the class of the
stack of upper arcs above lower arcs with these states. -/
theorem apply_wordProd_eq_mk_stackTangle
    (ψ : TriangleAlgebra R r →ₐ[R] StatedSkein orientation R r)
    (hψ : ∀ g, ψ (TriangleAlgebra.gen R r g) = cornerArc R r g)
    (ηD μD : Fin n → ℤˣ) (ηU μU : Fin m → ℤˣ) :
    ψ (TriangleAlgebra.wordProd R r
        ((List.ofFn fun i => ((1 : Fin 3), ηU i, μU i)).reverse ++
          (List.ofFn fun j => ((2 : Fin 3), μD j, ηD j)).reverse)) =
      StatedSkein.mk orientation R r (stackTangle ηD μD ηU μU) := by
  rw [apply_wordProd ψ hψ, mk_stackTangle, List.map_append, List.prod_append, List.map_reverse,
    List.map_reverse, List.map_ofFn, List.map_ofFn]
  rfl

/-- **A product of the two corner subalgebras is a stack.**  An algebra map from the presented
algebra of the triangle that sends the generators to the corner arcs of the model triangle
sends the product of the image of the word of `O_{q²}(SL(2))` with the signs `ηU`, `μU` in the
subalgebra of the corner `1` and the image of the word with the signs `ηD`, `μD` in the
subalgebra of the corner `2`, with the sides exchanged, to the class of the stack of upper arcs
above lower arcs with these states. -/
theorem apply_cornerAlgHom_mul_eq_mk_stackTangle
    (ψ : TriangleAlgebra R r →ₐ[R] StatedSkein orientation R r)
    (hψ : ∀ g, ψ (TriangleAlgebra.gen R r g) = cornerArc R r g)
    (ηD μD : Fin n → ℤˣ) (ηU μU : Fin m → ℤˣ) :
    ψ (TriangleAlgebra.cornerAlgHom R r 1 (OqSL2.signWord ηU μU) *
        TriangleAlgebra.cornerAlgHomSwap R r 2 (OqSL2.signWord ηD μD)) =
      StatedSkein.mk orientation R r (stackTangle ηD μD ηU μU) := by
  have hU : TriangleAlgebra.cornerAlgHom R r 1 (OqSL2.signWord ηU μU) =
      TriangleAlgebra.wordProd R r (List.ofFn fun i => ((1 : Fin 3), ηU i, μU i)).reverse := by
    rw [OqSL2.signWord, map_list_prod, TriangleAlgebra.wordProd, List.map_reverse,
      List.map_reverse, List.map_ofFn, List.map_ofFn]
    congr 3
    funext i
    exact TriangleAlgebra.cornerAlgHom_signGen 1 (ηU i) (μU i)
  have hD : TriangleAlgebra.cornerAlgHomSwap R r 2 (OqSL2.signWord ηD μD) =
      TriangleAlgebra.wordProd R r (List.ofFn fun j => ((2 : Fin 3), μD j, ηD j)).reverse := by
    rw [OqSL2.signWord, map_list_prod, TriangleAlgebra.wordProd, List.map_reverse,
      List.map_reverse, List.map_ofFn, List.map_ofFn]
    congr 3
    funext j
    exact TriangleAlgebra.cornerAlgHomSwap_signGen 2 (ηD j) (μD j)
  rw [hU, hD, ← TriangleAlgebra.wordProd_append]
  exact apply_wordProd_eq_mk_stackTangle ψ hψ ηD μD ηU μU

end BigonTriangle

end Skein
