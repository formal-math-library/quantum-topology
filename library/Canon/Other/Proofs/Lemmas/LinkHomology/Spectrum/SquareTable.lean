import Canon.Other.Proofs.LinkHomology.Spectrum.CubeFunctor

/-!
# A table of forty-eight generators on the eight-dimensional cube

Nine generators over vertices of weight two, twenty-seven of weight three and twelve of weight
four, with the covering relation between neighbouring weights. This is the shape of the part of
the Khovanov functor of the `(3, 4)` torus knot in quantum degree `11` that carries a non-zero
Steenrod square.
-/

namespace Canon

namespace LinkHomology

namespace SquareTable

/-- For each generator, the number whose binary digits are the coordinates of its vertex. -/
def vertexCode : List ℕ :=
  [5, 5, 12, 65, 65, 68, 68, 129, 136, 7, 11, 13, 13, 67, 67, 69, 69, 69, 69, 69, 69, 70, 70, 73,
    73, 74, 76, 133, 133, 134, 137, 140, 193, 194, 196, 196, 71, 71, 75, 75, 77, 77, 141, 141,
    197, 197, 198, 198]

/-- The vertex of a generator. -/
def vertex (g : Fin 48) : CubeVertex 8 := fun i => (vertexCode.getD g 0).testBit i

/-- For each generator, the generators one weight below that it covers. -/
def coveredGenerators : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [],
    [0, 1], [], [0, 2], [1, 2], [3, 4], [], [0, 3], [1, 4], [4, 5], [], [0, 6], [1, 5], [],
    [5, 6], [3, 4], [], [], [2, 5], [0, 7], [1, 7], [], [7, 8], [2, 8], [4, 7], [], [], [5, 6],
    [9, 13, 15, 16, 21], [9, 14, 19, 20, 22], [10, 13, 23, 25], [10, 14, 24, 25],
    [11, 15, 17, 23, 26], [12, 18, 20, 24, 26], [11, 27, 30, 31], [12, 28, 30, 31],
    [16, 18, 28, 32, 34], [17, 19, 27, 32, 35], [21, 29, 33, 34], [22, 29, 33, 35]]

/-- Whether the generator `g` covers the generator `h`. -/
def covers (g h : Fin 48) : Bool := (coveredGenerators.getD g []).contains h.1

end SquareTable

end LinkHomology

end Canon
