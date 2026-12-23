/-
The zigzag of an element on three strands and its folds onto two strands.
-/
import Canon.Lemmas.StrandChord.GlueLinear

/-!
# The zigzag of an associator and its folds

Gluing the three strands of an associator `Φ` end to end, the middle one turned upside down,
gives an element of the completed algebra of chord diagrams on one strand: the zigzag of `Φ`.
It is the correction that makes the closure of the image of a braid invariant under
stabilisation.  This file fixes the elements obtained from `Φ` by gluing that enter the proof.
With `Φ^{i,j,k}` for `Φ` placed on the strands `i, j, k`, each of which may be a cable:

* `StrandChord.zigzag`: `λ`, the three strands of `Φ` glued to one; the last strand at the
  bottom, the middle strand above it and turned, the first strand on top.
* `StrandChord.capFold`, `StrandChord.cupFold`: `ω` and `ω'`, on two strands: the last strand of
  `Φ^{0,1,2}`, turned, glued on top of the middle one, and the last strand of `Φ^{2,1,0}`,
  turned, glued below the middle one.
* `StrandChord.foldG`, `StrandChord.foldPhi`, `StrandChord.foldChi`, `StrandChord.foldKappa`,
  `StrandChord.foldKappa'`: the elements `G`, `φ`, `χ`, `κ`, `κ'` on two strands, glued from
  products of two placed copies of `Φ` on four strands, that relate `ω' * ω` to the zigzag.

In the gluing data `p s = (k, m)` the strand `s` becomes the piece number `m` of the strand `k`,
pieces of one strand being stacked by increasing number from the bottom; `r s` says that the
piece is turned upside down.
-/

namespace StrandChord

open CompletedChordAlgebra

variable (R : Type*) [CommRing R]

/-- `λ`: the zigzag of `Φ`.  The strands `0, 1, 2` of `Φ` become the pieces of one strand: the
strand `2` at the bottom, the strand `1` above it, turned upside down, the strand `0` on top. -/
noncomputable def zigzag (Φ : CompletedChordAlgebra R (Fin 3)) : CompletedChordAlgebra R (Fin 1) :=
  glue R ![((0 : Fin 1), 2), (0, 1), (0, 0)] ![false, true, false] Φ

/-- `ω`: `Φ` with its last strand turned upside down and glued on top of its middle strand. -/
noncomputable def capFold (Φ : CompletedChordAlgebra R (Fin 3)) : CompletedChordAlgebra R (Fin 2) :=
  glue R ![((0 : Fin 2), 0), (1, 0), (1, 1)] ![false, false, true] Φ

/-- `ω'`: `Φ^{2,1,0}`, which is the inverse of `Φ` when `Φ` is an associator, with its last strand
turned upside down and glued below its middle strand. -/
noncomputable def cupFold (Φ : CompletedChordAlgebra R (Fin 3)) : CompletedChordAlgebra R (Fin 2) :=
  glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, true] (permute R (Equiv.swap 0 2) Φ)

variable {R}

/-- `G`: the product `Φ^{a,u,y} * Φ^{z,y,(au)}` on the strands `a, u, y, z = 0, 1, 2, 3`, glued to
two strands: `z`, turned, on top of `a`, and `y`, turned, on top of `u`. -/
noncomputable def foldG (Φ : CompletedChordAlgebra R (Fin 3)) : CompletedChordAlgebra R (Fin 2) :=
  glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true]
    (pull R ![some 0, some 1, some 2, none] Φ * pull R ![some 2, some 2, some 1, some 0] Φ)

/-- `φ`: the product `Φ^{(yz),u,a} * Φ^{u,y,z}` on the strands `a, u, y, z = 0, 1, 2, 3`, glued
to two strands: `z`, turned, below `a`, and `y`, turned, below `u`. -/
noncomputable def foldPhi (Φ : CompletedChordAlgebra R (Fin 3)) :
    CompletedChordAlgebra R (Fin 2) :=
  glue R ![((0 : Fin 2), 1), (1, 1), (1, 0), (0, 0)] ![false, false, true, true]
    (pull R ![some 2, some 1, some 0, some 0] Φ * pull R ![none, some 0, some 1, some 2] Φ)

/-- `χ`: the product `Φ^{u',a',b} * Φ^{c,b,(a'u')}` on the strands `c, b, a', u' = 0, 1, 2, 3`,
glued to two strands: `b`, turned, on top of `a'`, and `c`, turned, on top of `u'`. -/
noncomputable def foldChi (Φ : CompletedChordAlgebra R (Fin 3)) :
    CompletedChordAlgebra R (Fin 2) :=
  glue R ![((1 : Fin 2), 1), (0, 1), (0, 0), (1, 0)] ![true, true, false, false]
    (pull R ![none, some 2, some 1, some 0] Φ * pull R ![some 0, some 1, some 2, some 2] Φ)

/-- `κ`: the element `Φ^{z,y,(au)}` on the strands `a, u, y, z = 0, 1, 2, 3`, glued as in
`foldG`. -/
noncomputable def foldKappa (Φ : CompletedChordAlgebra R (Fin 3)) :
    CompletedChordAlgebra R (Fin 2) :=
  glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true]
    (pull R ![some 2, some 2, some 1, some 0] Φ)

/-- `κ'`: the element `Φ^{(au),y,z}` on the strands `a, u, y, z = 0, 1, 2, 3`, glued as in
`foldPhi`. -/
noncomputable def foldKappa' (Φ : CompletedChordAlgebra R (Fin 3)) :
    CompletedChordAlgebra R (Fin 2) :=
  glue R ![((0 : Fin 2), 1), (1, 1), (1, 0), (0, 0)] ![false, false, true, true]
    (pull R ![some 0, some 0, some 1, some 2] Φ)

end StrandChord
