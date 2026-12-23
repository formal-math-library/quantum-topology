import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Table
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.TableData
import Canon.Lemmas.Subfactor.Connection.Category

/-!
# The sub-connection at the vertex 2

A biunitary connection of the first extended Haagerup graph to itself whose only vertical edge out
of the base vertex ends at the vertex `2`, of dimension `l - 1`, with the cells in `ℤ[l][s]`
after rescaling. Biunitarity is checked by evaluation of the sparse tests.

## Main definitions

* `SmallIndexSubfactors.ExtendedHaagerup.depthTwoData`: the scaled data.
* `SmallIndexSubfactors.ExtendedHaagerup.depthTwo`: the connection.
-/

open Subfactor

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- The ends of the 38 vertical edges. -/
def depthTwoEndsTable : Table (ℕ × ℕ) :=
  (.branch 19
   (.branch 9
    (.branch 4
     (.branch 2
      (.branch 1
       (.leaf (0, 2))
       (.leaf (1, 1)))
      (.branch 3
       (.leaf (1, 3))
       (.leaf (2, 0))))
     (.branch 6
      (.branch 5
       (.leaf (2, 2))
       (.leaf (2, 4)))
      (.branch 7
       (.leaf (3, 1))
       (.branch 8
        (.leaf (3, 3))
        (.leaf (3, 5))))))
    (.branch 14
     (.branch 11
      (.branch 10
       (.leaf (4, 2))
       (.leaf (4, 4)))
      (.branch 12
       (.leaf (4, 6))
       (.branch 13
        (.leaf (5, 3))
        (.leaf (5, 5)))))
     (.branch 16
      (.branch 15
       (.leaf (5, 7))
       (.leaf (6, 4)))
      (.branch 17
       (.leaf (6, 6))
       (.branch 18
        (.leaf (6, 8))
        (.leaf (6, 11)))))))
   (.branch 28
    (.branch 23
     (.branch 21
      (.branch 20
       (.leaf (7, 5))
       (.leaf (7, 7)))
      (.branch 22
       (.leaf (7, 7))
       (.leaf (7, 9))))
     (.branch 25
      (.branch 24
       (.leaf (7, 12))
       (.leaf (8, 6)))
      (.branch 26
       (.leaf (8, 8))
       (.branch 27
        (.leaf (8, 11))
        (.leaf (8, 13))))))
    (.branch 33
     (.branch 30
      (.branch 29
       (.leaf (9, 7))
       (.leaf (9, 12)))
      (.branch 31
       (.leaf (10, 11))
       (.branch 32
        (.leaf (11, 6))
        (.leaf (11, 8)))))
     (.branch 35
      (.branch 34
       (.leaf (11, 10))
       (.leaf (11, 11)))
      (.branch 36
       (.leaf (12, 7))
       (.branch 37
        (.leaf (12, 9))
        (.leaf (13, 8))))))))

/-- The ends of an edge. -/
noncomputable def depthTwoEnds (e : ℕ) : ℕ × ℕ :=
  depthTwoEndsTable.get e

/-- The rows of the cells without their scales. -/
def depthTwoCellsTable : Table (List (ℕ × CellInt)) :=
  (.branch 19
   (.branch 9
    (.branch 4
     (.branch 2
      (.branch 1
       (.leaf [(1, ⟨⟨0, 0, 0⟩, ⟨-85, 40, -5⟩⟩), (2, ⟨⟨0, 0, 0⟩, ⟨-135, 75, -10⟩⟩)])
       (.leaf [(0, ⟨⟨0, 0, 0⟩, ⟨85, -40, 5⟩⟩), (3, ⟨⟨0, 0, 0⟩, ⟨17, -8, 1⟩⟩), (4, ⟨⟨0, 0,
           0⟩, ⟨-5, 0, 0⟩⟩)]))
      (.branch 3
       (.leaf [(0, ⟨⟨0, 0, 0⟩, ⟨135, -75, 10⟩⟩), (4, ⟨⟨0, 0, 0⟩, ⟨-5, 1, 0⟩⟩), (5, ⟨⟨-27,
           15, -2⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(1, ⟨⟨0, 0, 0⟩, ⟨-17, 8, -1⟩⟩), (6, ⟨⟨0, 0, 0⟩, ⟨-27, 15, -2⟩⟩)])))
     (.branch 6
      (.branch 5
       (.leaf [(1, ⟨⟨0, 0, 0⟩, ⟨5, 0, 0⟩⟩), (2, ⟨⟨0, 0, 0⟩, ⟨5, -1, 0⟩⟩), (6, ⟨⟨0, 0, 0⟩,
           ⟨5, -1, 0⟩⟩), (7, ⟨⟨0, -1, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(2, ⟨⟨-27, 15, -2⟩, ⟨0, 0, 0⟩⟩), (7, ⟨⟨0, 0, 0⟩, ⟨-16, 8, -1⟩⟩), (8, ⟨⟨0,
           0, 0⟩, ⟨-152, 83, -11⟩⟩)]))
      (.branch 7
       (.leaf [(3, ⟨⟨0, 0, 0⟩, ⟨27, -15, 2⟩⟩), (4, ⟨⟨0, 0, 0⟩, ⟨-5, 1, 0⟩⟩), (9, ⟨⟨-27,
           15, -2⟩, ⟨0, 0, 0⟩⟩)])
       (.branch 8
        (.leaf [(4, ⟨⟨0, -1, 0⟩, ⟨0, 0, 0⟩⟩), (5, ⟨⟨0, 0, 0⟩, ⟨16, -8, 1⟩⟩), (9, ⟨⟨0, 0,
            0⟩, ⟨16, -8, 1⟩⟩), (10, ⟨⟨0, 0, 0⟩, ⟨75, -25, 0⟩⟩)])
        (.leaf [(5, ⟨⟨0, 0, 0⟩, ⟨152, -83, 11⟩⟩), (10, ⟨⟨0, 0, 0⟩, ⟨675, -375, 50⟩⟩), (11,
            ⟨⟨85, -40, 5⟩, ⟨0, 0, 0⟩⟩)])))))
    (.branch 14
     (.branch 11
      (.branch 10
       (.leaf [(6, ⟨⟨-27, 15, -2⟩, ⟨0, 0, 0⟩⟩), (7, ⟨⟨0, 0, 0⟩, ⟨-16, 8, -1⟩⟩), (12, ⟨⟨0,
           0, 0⟩, ⟨-152, 83, -11⟩⟩)])
       (.leaf [(7, ⟨⟨0, 0, 0⟩, ⟨-75, 25, 0⟩⟩), (8, ⟨⟨0, 0, 0⟩, ⟨-675, 375, -50⟩⟩), (12,
           ⟨⟨0, 0, 0⟩, ⟨-675, 375, -50⟩⟩), (13, ⟨⟨0, 0, 0⟩, ⟨125, -70, 10⟩⟩)]))
      (.branch 12
       (.leaf [(8, ⟨⟨85, -40, 5⟩, ⟨0, 0, 0⟩⟩), (13, ⟨⟨-15, -1, 1⟩, ⟨0, 0, 0⟩⟩), (14, ⟨⟨1,
           0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.branch 13
        (.leaf [(9, ⟨⟨0, 0, 0⟩, ⟨152, -83, 11⟩⟩), (10, ⟨⟨0, 0, 0⟩, ⟨675, -375, 50⟩⟩), (15,
            ⟨⟨85, -40, 5⟩, ⟨0, 0, 0⟩⟩)])
        (.leaf [(10, ⟨⟨0, 0, 0⟩, ⟨-125, 70, -10⟩⟩), (11, ⟨⟨-15, -1, 1⟩, ⟨0, 0, 0⟩⟩), (15,
            ⟨⟨-15, -1, 1⟩, ⟨0, 0, 0⟩⟩), (16, ⟨⟨-10, 25, -5⟩, ⟨0, 0, 0⟩⟩)]))))
     (.branch 16
      (.branch 15
       (.leaf [(11, ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩), (16, ⟨⟨3, -5, 1⟩, ⟨0, 0, 0⟩⟩), (17, ⟨⟨1, 0,
           0⟩, ⟨0, 0, 0⟩⟩), (18, ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(12, ⟨⟨85, -40, 5⟩, ⟨0, 0, 0⟩⟩), (13, ⟨⟨-15, -1, 1⟩, ⟨0, 0, 0⟩⟩), (19, ⟨⟨1,
           0, 0⟩, ⟨0, 0, 0⟩⟩)]))
      (.branch 17
       (.leaf [(13, ⟨⟨-10, 25, -5⟩, ⟨0, 0, 0⟩⟩), (14, ⟨⟨3, -5, 1⟩, ⟨0, 0, 0⟩⟩), (19, ⟨⟨3,
           -5, 1⟩, ⟨0, 0, 0⟩⟩), (20, ⟨⟨-10, 10, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.branch 18
        (.leaf [(14, ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩), (20, ⟨⟨0, -9, 2⟩, ⟨0, 0, 0⟩⟩), (21, ⟨⟨0, 0,
            0⟩, ⟨-1, 0, 0⟩⟩), (22, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
        (.leaf [(14, ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩), (20, ⟨⟨0, -9, 2⟩, ⟨0, 0, 0⟩⟩), (21, ⟨⟨0, 0,
            0⟩, ⟨1, 0, 0⟩⟩), (23, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)]))))))
   (.branch 28
    (.branch 23
     (.branch 21
      (.branch 20
       (.leaf [(15, ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩), (16, ⟨⟨3, -5, 1⟩, ⟨0, 0, 0⟩⟩), (24, ⟨⟨1, 0,
           0⟩, ⟨0, 0, 0⟩⟩), (31, ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(16, ⟨⟨-10, 10, 0⟩, ⟨0, 0, 0⟩⟩), (17, ⟨⟨0, -9, 2⟩, ⟨0, 0, 0⟩⟩), (18, ⟨⟨0,
           -9, 2⟩, ⟨0, 0, 0⟩⟩), (24, ⟨⟨0, -9, 2⟩, ⟨0, 0, 0⟩⟩), (25, ⟨⟨0, 6, -2⟩, ⟨0, 0, 0⟩⟩),
           (26, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩), (31, ⟨⟨0, -9, 2⟩, ⟨0, 0, 0⟩⟩), (32, ⟨⟨10, 0, 0⟩, ⟨0,
           0, 0⟩⟩), (34, ⟨⟨0, 6, -2⟩, ⟨0, 0, 0⟩⟩)]))
      (.branch 22
       (.leaf [(17, ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩⟩), (18, ⟨⟨0, 0, 0⟩, ⟨-1, 0, 0⟩⟩), (24, ⟨⟨0, 0,
           0⟩, ⟨-1, 0, 0⟩⟩), (25, ⟨⟨-2, 0, 0⟩, ⟨0, 0, 0⟩⟩), (26, ⟨⟨-18, 4, 0⟩, ⟨12, 6, -2⟩⟩),
           (31, ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩⟩), (32, ⟨⟨-18, 4, 0⟩, ⟨-12, -6, 2⟩⟩), (34, ⟨⟨-2, 0, 0⟩,
           ⟨0, 0, 0⟩⟩)])
       (.leaf [(17, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩), (25, ⟨⟨0, 26, -6⟩, ⟨-10, 0, 0⟩⟩), (32,
           ⟨⟨-60, -30, 10⟩, ⟨-90, 20, 0⟩⟩), (33, ⟨⟨0, 0, 0⟩, ⟨-4, -8, 2⟩⟩)])))
     (.branch 25
      (.branch 24
       (.leaf [(18, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩), (26, ⟨⟨-60, -30, 10⟩, ⟨90, -20, 0⟩⟩), (27,
           ⟨⟨0, 0, 0⟩, ⟨-4, -8, 2⟩⟩), (34, ⟨⟨0, 26, -6⟩, ⟨10, 0, 0⟩⟩)])
       (.leaf [(19, ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩), (20, ⟨⟨0, -9, 2⟩, ⟨0, 0, 0⟩⟩), (21, ⟨⟨0, 0,
           0⟩, ⟨1, 0, 0⟩⟩), (28, ⟨⟨5, 0, 0⟩, ⟨0, 0, 0⟩⟩)]))
      (.branch 26
       (.leaf [(20, ⟨⟨0, 6, -2⟩, ⟨0, 0, 0⟩⟩), (21, ⟨⟨-2, 0, 0⟩, ⟨0, 0, 0⟩⟩), (22, ⟨⟨0, 26,
           -6⟩, ⟨10, 0, 0⟩⟩), (28, ⟨⟨0, 13, -3⟩, ⟨-5, 0, 0⟩⟩)])
       (.branch 27
        (.leaf [(20, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩), (21, ⟨⟨-18, 4, 0⟩, ⟨-12, -6, 2⟩⟩), (23,
            ⟨⟨-60, -30, 10⟩, ⟨-90, 20, 0⟩⟩), (28, ⟨⟨-30, -15, 5⟩, ⟨-45, 10, 0⟩⟩), (29, ⟨⟨0, 0,
            0⟩, ⟨-180, 40, 0⟩⟩)])
        (.leaf [(23, ⟨⟨0, 0, 0⟩, ⟨4, 8, -2⟩⟩), (29, ⟨⟨-17, 17, -3⟩, ⟨18, -13, 2⟩⟩)])))))
    (.branch 33
     (.branch 30
      (.branch 29
       (.leaf [(24, ⟨⟨5, 0, 0⟩, ⟨0, 0, 0⟩⟩), (25, ⟨⟨0, 13, -3⟩, ⟨5, 0, 0⟩⟩), (26, ⟨⟨-30,
           -15, 5⟩, ⟨45, -10, 0⟩⟩), (30, ⟨⟨0, 0, 0⟩, ⟨-2, -4, 1⟩⟩)])
       (.leaf [(26, ⟨⟨0, 0, 0⟩, ⟨180, -40, 0⟩⟩), (27, ⟨⟨-17, 17, -3⟩, ⟨-18, 13, -2⟩⟩),
           (30, ⟨⟨-17, 17, -3⟩, ⟨-18, 13, -2⟩⟩)]))
      (.branch 31
       (.leaf [(28, ⟨⟨0, 0, 0⟩, ⟨2, 4, -1⟩⟩), (29, ⟨⟨-17, 17, -3⟩, ⟨18, -13, 2⟩⟩)])
       (.branch 32
        (.leaf [(19, ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩), (20, ⟨⟨0, -9, 2⟩, ⟨0, 0, 0⟩⟩), (21, ⟨⟨0, 0,
            0⟩, ⟨-1, 0, 0⟩⟩), (35, ⟨⟨5, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
        (.leaf [(20, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩), (21, ⟨⟨-18, 4, 0⟩, ⟨12, 6, -2⟩⟩), (22,
            ⟨⟨-60, -30, 10⟩, ⟨90, -20, 0⟩⟩), (35, ⟨⟨-30, -15, 5⟩, ⟨45, -10, 0⟩⟩), (36, ⟨⟨0, 0,
            0⟩, ⟨-180, 40, 0⟩⟩)]))))
     (.branch 35
      (.branch 34
       (.leaf [(22, ⟨⟨0, 0, 0⟩, ⟨4, 8, -2⟩⟩), (36, ⟨⟨-17, 17, -3⟩, ⟨-18, 13, -2⟩⟩)])
       (.leaf [(20, ⟨⟨0, 6, -2⟩, ⟨0, 0, 0⟩⟩), (21, ⟨⟨-2, 0, 0⟩, ⟨0, 0, 0⟩⟩), (23, ⟨⟨0, 26,
           -6⟩, ⟨-10, 0, 0⟩⟩), (35, ⟨⟨0, 13, -3⟩, ⟨5, 0, 0⟩⟩)]))
      (.branch 36
       (.leaf [(31, ⟨⟨5, 0, 0⟩, ⟨0, 0, 0⟩⟩), (32, ⟨⟨-30, -15, 5⟩, ⟨-45, 10, 0⟩⟩), (34,
           ⟨⟨0, 13, -3⟩, ⟨-5, 0, 0⟩⟩), (37, ⟨⟨0, 0, 0⟩, ⟨-2, -4, 1⟩⟩)])
       (.branch 37
        (.leaf [(32, ⟨⟨0, 0, 0⟩, ⟨180, -40, 0⟩⟩), (33, ⟨⟨-17, 17, -3⟩, ⟨18, -13, 2⟩⟩),
            (37, ⟨⟨-17, 17, -3⟩, ⟨18, -13, 2⟩⟩)])
        (.leaf [(35, ⟨⟨0, 0, 0⟩, ⟨2, 4, -1⟩⟩), (36, ⟨⟨-17, 17, -3⟩, ⟨-18, 13, -2⟩⟩)])))))))

/-- The row of an edge. -/
noncomputable def depthTwoCells (e : ℕ) : List (ℕ × CellInt) :=
  depthTwoCellsTable.get e

/-- The scales. -/
def depthTwoScaleTable : Table IndexInt :=
  (.branch 19
   (.branch 9
    (.branch 4
     (.branch 2
      (.branch 1
       (.leaf ⟨0, 100, 0⟩)
       (.leaf ⟨320, -160, 20⟩))
      (.branch 3
       (.leaf ⟨120, -20, 0⟩)
       (.leaf ⟨0, 2500, 0⟩)))
     (.branch 6
      (.branch 5
       (.leaf ⟨22000, -11500, 1500⟩)
       (.leaf ⟨0, 2500, 0⟩))
      (.branch 7
       (.leaf ⟨120, -20, 0⟩)
       (.branch 8
        (.leaf ⟨1820, -940, 120⟩)
        (.leaf ⟨20, -4, 0⟩)))))
    (.branch 14
     (.branch 11
      (.branch 10
       (.leaf ⟨0, 2500, 0⟩)
       (.leaf ⟨380, -104, 4⟩))
      (.branch 12
       (.leaf ⟨4500, -1000, 0⟩)
       (.branch 13
        (.leaf ⟨20, -4, 0⟩)
        (.leaf ⟨520, -200, 20⟩))))
     (.branch 16
      (.branch 15
       (.leaf ⟨14000, -1000, -500⟩)
       (.leaf ⟨4500, -1000, 0⟩))
      (.branch 17
       (.leaf ⟨-3000, -1500, 500⟩)
       (.branch 18
        (.leaf ⟨-6500, 1500, 0⟩)
        (.leaf ⟨-6500, 1500, 0⟩))))))
   (.branch 28
    (.branch 23
     (.branch 21
      (.branch 20
       (.leaf ⟨14000, -1000, -500⟩)
       (.leaf ⟨1690, -780, 90⟩))
      (.branch 22
       (.leaf ⟨5750, -3500, 500⟩)
       (.leaf ⟨-180, 85, -10⟩)))
     (.branch 25
      (.branch 24
       (.leaf ⟨-180, 85, -10⟩)
       (.leaf ⟨-6500, 1500, 0⟩))
      (.branch 26
       (.leaf ⟨7750, -4500, 625⟩)
       (.branch 27
        (.leaf ⟨-125, -50, 25⟩)
        (.leaf ⟨-12500, -5000, 2500⟩)))))
    (.branch 33
     (.branch 30
      (.branch 29
       (.leaf ⟨-720, 340, -40⟩)
       (.leaf ⟨-65, 15, 0⟩))
      (.branch 31
       (.leaf ⟨-12500, -5000, 2500⟩)
       (.branch 32
        (.leaf ⟨-6500, 1500, 0⟩)
        (.leaf ⟨-125, -50, 25⟩))))
     (.branch 35
      (.branch 34
       (.leaf ⟨-12500, -5000, 2500⟩)
       (.leaf ⟨7750, -4500, 625⟩))
      (.branch 36
       (.leaf ⟨-720, 340, -40⟩)
       (.branch 37
        (.leaf ⟨-65, 15, 0⟩)
        (.leaf ⟨-12500, -5000, 2500⟩)))))))

/-- The scale of an edge. -/
noncomputable def depthTwoScale (e : ℕ) : IndexInt :=
  depthTwoScaleTable.get e

/-- The constant. -/
def depthTwoConst : IndexInt :=
  ⟨2500, 0, 0⟩

/-- The upper end. -/
noncomputable def depthTwoSource (e : Fin 38) : Fin 14 :=
  Fin.ofNat 14 (depthTwoEnds e).1

/-- The lower end. -/
noncomputable def depthTwoTarget (e : Fin 38) : Fin 14 :=
  Fin.ofNat 14 (depthTwoEnds e).2

/-- The tables pass the tests. -/
theorem depthTwo_checks : TableChecks upperGauge upperGauge 38 depthTwoSource depthTwoTarget
    depthTwoEnds depthTwoCells depthTwoScale depthTwoConst where
  start_iff := by decide +kernel
  ends_eq := by decide +kernel
  num_lt := by decide +kernel
  num_lt' := by decide +kernel
  Δ_pos := by decide +kernel
  k_pos := by decide +kernel
  cells := by decide +kernel
  left := by decide +kernel
  right := by decide +kernel

/-- The scaled data, of dimension `l - 1`. -/
@[reducible] noncomputable def depthTwoData : ComplexScaledData (RingHom.id ℂ) graph graph :=
  tableData upperGauge upperGauge depthTwo_checks
    (show indexValue * β = β * indexValue from mul_comm _ _) rfl
    (IndexInt.value ⟨-1, 1, 0⟩) (IndexInt.value_pos (by decide +kernel))
    (fun a => sum_weightOf_eq_mul (fun e => depthTwoSource e = a) depthTwoTarget ⟨-1, 1, 0⟩ a
      (by revert a; decide +kernel) (by revert a; decide +kernel))
    (fun b => sum_weightOf_eq_mul (fun e => depthTwoTarget e = b) depthTwoSource ⟨-1, 1, 0⟩ b
      (by revert b; decide +kernel) (by revert b; decide +kernel))

/-- The connection. -/
noncomputable def depthTwo : ConnCat graph :=
  depthTwoData.toConnection

end ExtendedHaagerup

end SmallIndexSubfactors
