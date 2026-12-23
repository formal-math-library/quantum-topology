import Canon.Lemmas.Soergel.RouquierModel
import Canon.Lemmas.Soergel.Rasmussen.Concentrated

/-!
# Towers of Bott–Samelson functors

For a list `u` of braid generators and a complex `Z` of graded bimodules,
`Soergel.BimoduleComplex.bsOn u Z` is the model of the tensor product of the Bott–Samelson
bimodule of `u` with `Z`: one functor `Bfun` for every letter. The terms of the model of the
Rouquier complex of a braid word are the towers of the sublists of the word. A linear map
between two complexes induces a map between the towers (`bsOnMap`), which commutes with the
multiplications by the variables that the map commutes with.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The model of the tensor product of the Bott–Samelson bimodule of a list of braid generators
with a complex `Z`: the functor `Bfun` of the two strands of every letter, the first letter
outermost. -/
def bsOn (u : List (Fin (n - 1))) (Z : BimoduleComplex k n) : BimoduleComplex k n :=
  u.foldr (fun i M => Bfun (lo n i) (hi n i) M) Z

/-- The tower of the empty list is the complex itself. -/
theorem bsOn_nil (Z : BimoduleComplex k n) : bsOn [] Z = Z := rfl

/-- The tower of a list that begins with a generator. -/
theorem bsOn_cons (i : Fin (n - 1)) (u : List (Fin (n - 1))) (Z : BimoduleComplex k n) :
    bsOn (i :: u) Z = Bfun (lo n i) (hi n i) (bsOn u Z) := rfl

/-- The tower of a concatenation is the tower of the first list over the tower of the
second. -/
theorem bsOn_append (u v : List (Fin (n - 1))) (Z : BimoduleComplex k n) :
    bsOn (u ++ v) Z = bsOn u (bsOn v Z) :=
  List.foldr_append

/-- The map induced on the towers of a list of generators by a linear map. -/
def bsOnMap : (u : List (Fin (n - 1))) → {Y Z : BimoduleComplex k n} →
    (Y.carrier →ₗ[k] Z.carrier) → ((bsOn u Y).carrier →ₗ[k] (bsOn u Z).carrier)
  | [], _, _, f => f
  | i :: u, _, _, f => Bfun.map (lo n i) (hi n i) (bsOnMap u f)

/-- The induced map on the tower of a list that begins with a generator. -/
theorem bsOnMap_cons (i : Fin (n - 1)) (u : List (Fin (n - 1))) {Y Z : BimoduleComplex k n}
    (f : Y.carrier →ₗ[k] Z.carrier) :
    bsOnMap (i :: u) f = Bfun.map (lo n i) (hi n i) (bsOnMap u f) := rfl

/-- The generator of the braid group on `n` strands with the index of a generator of the braid
group on `n + 1` strands: the same two strands are crossed. -/
def liftGen (i : Fin (n - 1)) : Fin (n + 1 - 1) := ⟨i.1, by omega⟩

/-- The lower strand of a generator read on one more strand. -/
theorem lo_liftGen (i : Fin (n - 1)) : lo (n + 1) (liftGen i) = (lo n i).castSucc := rfl

/-- The upper strand of a generator read on one more strand. -/
theorem hi_liftGen (i : Fin (n - 1)) : hi (n + 1) (liftGen i) = (hi n i).castSucc := rfl

end BimoduleComplex

end Soergel
